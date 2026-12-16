"""Regression tests for `scripts/ci/check_layers.py`.

Exercises:
1. `parse_imports` across ordinary, `public`, `meta`, `public meta`, and `import all`
   directives, `module`/`prelude` headers, multi-line and inline-commented headers,
   nested block comments, line comments, trailing comments, guillemet-escaped module
   segments (including single-component names containing dots), and header termination.
2. Library-level external dependency rules on synthetic Lean trees (both in-process via
   `check_root`/`main` and via `LAYERS_ROOT` subprocess invocations):
   - `ForMathlib` may import only `ForMathlib` and `Mathlib`; ordinary, `public`, `meta`,
     `public meta`, and `all` imports of `Physlib`, `QuantumInfo`, `PhyslibAlpha` (both
     unreviewed and `PHYSLIB_ALPHA_ALLOWED`), and other external roots are rejected.
   - `QM` and `DFT` may import `Mathlib`, `Physlib`, `QuantumInfo`, and the exact
     `PHYSLIB_ALPHA_ALLOWED` exceptions, plus allowed local libraries; unreviewed
     `PhyslibAlpha` and unapproved external roots are rejected.
   - Library-order violations (`ForMathlib -> QM/DFT`, `QM -> DFT`), root `<lib>.lean`
     files, folder-level import cycles, and `--report-only` exit status.
   - `PHYSLIB_ALPHA_ALLOWED` retains the four approved modules unchanged.
3. The live repository under `scripts/ci/check_layers.py` via CLI.
"""
from __future__ import annotations

import contextlib
import importlib.util
import io
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
LAYERS_SCRIPT = ROOT / "scripts/ci/check_layers.py"

EXPECTED_PHYSLIB_ALPHA_ALLOWED = {
    "PhyslibAlpha.ProbabilisticTheory.HilbertSpace.TraceClass.Pairing",
    "PhyslibAlpha.ProbabilisticTheory.HilbertSpace.TraceClass.RankOne",
    "PhyslibAlpha.Mathematics.Geometry.Sphere.Fourier",
    "PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Unbounded.EssentialSpectrum.Defs",
}
APPROVED_ALPHA = "PhyslibAlpha.Mathematics.Geometry.Sphere.Fourier"


def _load_layers_module():
    spec = importlib.util.spec_from_file_location("check_layers_mod", LAYERS_SCRIPT)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def _write_tree(root: Path, files: dict[str, str]) -> None:
    for rel, content in files.items():
        path = root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(content, encoding="utf-8")


def _run_cli(root: Path, *extra_args: str) -> subprocess.CompletedProcess[str]:
    env = os.environ.copy()
    env["LAYERS_ROOT"] = str(root)
    return subprocess.run(
        [sys.executable, str(LAYERS_SCRIPT), *extra_args],
        cwd=ROOT,
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )


class TestCheckLayersCLI(unittest.TestCase):
    """Subprocess fixtures matching CI `python3 scripts/ci/check_layers.py` invocation."""

    def _run_fixture(self, files: dict[str, str], *extra_args: str) -> subprocess.CompletedProcess[str]:
        with tempfile.TemporaryDirectory() as tmp:
            tmp_root = Path(tmp)
            _write_tree(tmp_root, files)
            return _run_cli(tmp_root, *extra_args)

    def test_issue7_formathlib_ordinary_physlib_import_rejected(self) -> None:
        res = self._run_fixture({
            "ForMathlib/Analysis/Bottom.lean": (
                "import Physlib.QuantumMechanics.Operators.SpectralTheory.SelfAdjoint\n"
            ),
        })
        self.assertEqual(res.returncode, 1, msg=res.stdout + res.stderr)
        self.assertIn("Physlib.QuantumMechanics.Operators.SpectralTheory.SelfAdjoint", res.stdout)

    def test_formathlib_public_physlib_import_rejected(self) -> None:
        res = self._run_fixture({
            "ForMathlib/Analysis/Bottom.lean": (
                "module\npublic import Physlib.QuantumMechanics.Operators.SpectralTheory.SelfAdjoint\n"
            ),
        })
        self.assertEqual(res.returncode, 1, msg=res.stdout + res.stderr)
        self.assertIn("Physlib.QuantumMechanics.Operators.SpectralTheory.SelfAdjoint", res.stdout)

    def test_formathlib_public_without_module_keyword_rejected(self) -> None:
        res = self._run_fixture({
            "ForMathlib/Analysis/Bottom.lean": "public import Physlib.Basic\n",
        })
        self.assertEqual(res.returncode, 1, msg=res.stdout + res.stderr)
        self.assertIn("Physlib.Basic", res.stdout)

    def test_formathlib_quantum_info_ordinary_and_public_rejected(self) -> None:
        res = self._run_fixture({
            "ForMathlib/A.lean": "import QuantumInfo.States.Mixed.MState\n",
            "ForMathlib/B.lean": "module\npublic import QuantumInfo.Entropy.Relative\n",
        })
        self.assertEqual(res.returncode, 1, msg=res.stdout + res.stderr)
        self.assertIn("QuantumInfo.States.Mixed.MState", res.stdout)
        self.assertIn("QuantumInfo.Entropy.Relative", res.stdout)

    def test_formathlib_approved_physlib_alpha_still_rejected(self) -> None:
        res = self._run_fixture({
            "ForMathlib/A.lean": f"import {APPROVED_ALPHA}\n",
            "ForMathlib/B.lean": f"module\npublic import {APPROVED_ALPHA}\n",
        })
        self.assertEqual(res.returncode, 1, msg=res.stdout + res.stderr)
        self.assertIn("ForMathlib.A", res.stdout)
        self.assertIn("ForMathlib.B", res.stdout)

    def test_positive_fixture_allows_valid_ordinary_and_public_imports(self) -> None:
        res = self._run_fixture({
            "ForMathlib/A.lean": "import Mathlib.Topology.Basic\n",
            "ForMathlib/B.lean": (
                "module\n"
                "public import Mathlib.Analysis.InnerProductSpace.LinearPMap\n"
                "public import ForMathlib.A\n"
            ),
            "QM/A.lean": (
                "import Mathlib.Algebra.Group.Basic\n"
                "import ForMathlib.B\n"
                "import Physlib.QuantumMechanics.Operators.SpectralTheory.SelfAdjoint\n"
                "import QuantumInfo.States.Mixed.MState\n"
                f"import {APPROVED_ALPHA}\n"
            ),
            "QM/B.lean": (
                "module\n"
                "public import Physlib.SpaceAndTime.Space.Module\n"
                f"public import {APPROVED_ALPHA}\n"
                "import QM.A\n"
            ),
            "DFT/A.lean": (
                "import Mathlib\n"
                "import ForMathlib.A\n"
                "import QM.B\n"
                "import Physlib.SpaceAndTime.Space.Module\n"
                "import QuantumInfo.Entropy.Relative\n"
                f"import {APPROVED_ALPHA}\n"
            ),
            "ForMathlib.lean": "import ForMathlib.A\nimport ForMathlib.B\n",
            "QM.lean": "import QM.A\nimport QM.B\n",
            "DFT.lean": "import DFT.A\n",
        })
        self.assertEqual(res.returncode, 0, msg=res.stdout + res.stderr)
        self.assertIn("layering: 5 modules, 0 folder cycle(s), 0 library-order violation(s), 0 external-dependency violation(s)", res.stdout)

    def test_report_only_exits_zero_on_violation(self) -> None:
        res = self._run_fixture(
            {"ForMathlib/A.lean": "import Physlib.Foo\n"},
            "--report-only",
        )
        self.assertEqual(res.returncode, 0, msg=res.stdout + res.stderr)
        self.assertIn("Physlib.Foo", res.stdout)
        self.assertIn("1 external-dependency violation(s)", res.stdout)

    def test_live_repository_passes(self) -> None:
        res = subprocess.run(
            [sys.executable, str(LAYERS_SCRIPT)],
            cwd=ROOT,
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(res.returncode, 0, msg=res.stdout + res.stderr)
        self.assertIn("0 folder cycle(s)", res.stdout)
        self.assertIn("0 library-order violation(s)", res.stdout)
        self.assertIn("0 external-dependency violation(s)", res.stdout)


class TestCheckLayersInProcess(unittest.TestCase):
    """In-process unit tests covering parser edge cases and every layering rule."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.mod = _load_layers_module()

    def _check(self, files: dict[str, str]) -> dict:
        with tempfile.TemporaryDirectory() as tmp:
            tmp_root = Path(tmp)
            _write_tree(tmp_root, files)
            return self.mod.check_root(tmp_root)

    def test_physlib_alpha_allowed_unchanged(self) -> None:
        self.assertEqual(self.mod.PHYSLIB_ALPHA_ALLOWED, EXPECTED_PHYSLIB_ALPHA_ALLOWED)

    def test_parse_imports_modifiers_and_headers(self) -> None:
        src = (
            "/- copyright\n"
            "   /- nested import Physlib.Ignored -/\n"
            "   import QuantumInfo.Ignored\n"
            "-/\n"
            "-- import Physlib.LineComment\n"
            "module\n"
            "prelude\n"
            "import Mathlib.One\n"
            "public import Mathlib.Two\n"
            "meta import Mathlib.Three\n"
            "public meta import Mathlib.Four\n"
            "import all Mathlib.Five\n"
            "public import all Mathlib.Six\n"
            "meta import all Mathlib.Seven\n"
            "public meta import all Mathlib.Eight\n"
            "public /- inline -/ meta\n"
            "  import all «Physlib».Nine--trailing\n"
            "import «Mathlib.Spoof»/-block-/\n"
            "import all.Ten\n"
            "/-! # Docstring mentioning `import Physlib.Doc` -/\n"
            "public def f : Nat := 0\n"
            "import Physlib.AfterBody\n"
        )
        self.assertEqual(
            self.mod.parse_imports(src),
            [
                "Mathlib.One",
                "Mathlib.Two",
                "Mathlib.Three",
                "Mathlib.Four",
                "Mathlib.Five",
                "Mathlib.Six",
                "Mathlib.Seven",
                "Mathlib.Eight",
                "Physlib.Nine",
                "«Mathlib.Spoof»",
                "all.Ten",
            ],
        )

    def test_parse_imports_stops_on_non_import_modifiers_and_eof(self) -> None:
        self.assertEqual(self.mod.parse_imports("meta def x := 1\nimport Physlib.No\n"), [])
        self.assertEqual(self.mod.parse_imports("public meta theorem t : True := trivial\n"), [])
        self.assertEqual(self.mod.parse_imports("public\n"), [])
        self.assertEqual(self.mod.parse_imports("meta\n"), [])
        self.assertEqual(self.mod.parse_imports("import\n"), [])
        self.assertEqual(self.mod.parse_imports("import all\n"), [])
        self.assertEqual(self.mod.parse_imports("/- unterminated import Physlib.No"), [])
        self.assertEqual(self.mod.parse_imports("-- EOF without newline"), [])
        self.assertEqual(self.mod.parse_imports("prelude\nimport Mathlib.A\n"), ["Mathlib.A"])
        self.assertEqual(self.mod.parse_imports("prelude\nmodule\nimport Physlib.No\n"), [])
        self.assertEqual(self.mod.parse_imports("import «Physlib"), ["Physlib"])
        self.assertEqual(self.mod.parse_imports("«module»\nimport Physlib.No\n"), [])
        self.assertEqual(self.mod.parse_imports("import «all»\n"), ["all"])

    def test_formathlib_rejects_bare_and_modified_disallowed_imports(self) -> None:
        cases = [
            "import Physlib\n",
            "import QuantumInfo\n",
            "import PhyslibAlpha\n",
            "import PhyslibAlpha.Unreviewed\n",
            f"import {APPROVED_ALPHA}\n",
            "module\nmeta import Physlib.Foo\n",
            "module\npublic meta import all QuantumInfo.Bar\n",
            "import «Physlib».Foo\n",
            "import «Mathlib.Spoof»\n",
            "import checkdecls\n",
            "import SomeUnknownPkg.Mod\n",
        ]
        for src in cases:
            with self.subTest(src=src.strip()):
                rep = self._check({"ForMathlib/Bad.lean": src})
                self.assertEqual(len(rep["external_errors"]), 1, msg=rep)
                self.assertEqual(rep["library_errors"], [], msg=rep)

    def test_formathlib_allows_guillemet_mathlib_and_comments_only(self) -> None:
        rep = self._check({
            "ForMathlib/Good.lean": (
                "import «Mathlib».Data.Nat.Basic\n"
                "/-! import Physlib.Fake -/\n"
                "def s := \"import QuantumInfo.Fake\"\n"
            ),
        })
        self.assertEqual(rep["errors"], [])

    def test_qm_and_dft_rules_and_alpha_exceptions(self) -> None:
        for mod_name in EXPECTED_PHYSLIB_ALPHA_ALLOWED:
            rep = self._check({"QM/Ok.lean": f"import {mod_name}\n"})
            self.assertEqual(rep["errors"], [], msg=(mod_name, rep))

        rep_bad_qm = self._check({
            "QM/Bad.lean": (
                "import PhyslibAlpha.Unapproved\n"
                "import «PhyslibAlpha».Unapproved2\n"
                "import «PhyslibAlpha.Mathematics.Geometry.Sphere.Fourier»\n"
                "import checkdecls\n"
            ),
        })
        self.assertEqual(len(rep_bad_qm["library_errors"]), 2, msg=rep_bad_qm)
        self.assertEqual(len(rep_bad_qm["external_errors"]), 2, msg=rep_bad_qm)

        rep_bad_dft = self._check({
            "DFT/Bad.lean": "import PhyslibAlpha.Unapproved\nimport Other.Mod\n",
        })
        self.assertEqual(len(rep_bad_dft["library_errors"]), 1, msg=rep_bad_dft)
        self.assertEqual(len(rep_bad_dft["external_errors"]), 1, msg=rep_bad_dft)

    def test_library_order_root_files_and_folder_cycles(self) -> None:
        rep = self._check({
            "ForMathlib/A.lean": "import QM.A\nimport DFT.A\n",
            "QM/A.lean": "import DFT.A\n",
            "QM/F1/X.lean": "import QM.F2.Y\n",
            "QM/F2/Y.lean": "import QM.F1.X\n",
            "DFT/A.lean": "",
            "ForMathlib.lean": "import ForMathlib.A\nimport Physlib.RootLeak\n",
            "QM.lean": "import QM.A\nimport DFT.A\n",
        })
        self.assertEqual(len(rep["library_errors"]), 4, msg=rep)
        self.assertEqual(len(rep["external_errors"]), 1, msg=rep)
        self.assertEqual(rep["n_cycles"], 1, msg=rep)
        self.assertEqual(rep["n_modules"], 5)

    def test_main_in_process_return_codes(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tmp_root = Path(tmp)
            _write_tree(tmp_root, {"ForMathlib/A.lean": "import Physlib.Bad\n"})
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc_fail = self.mod.main([], root=tmp_root)
            self.assertEqual(rc_fail, 1)
            self.assertIn("Physlib.Bad", buf.getvalue())

            buf2 = io.StringIO()
            with contextlib.redirect_stdout(buf2):
                rc_rep = self.mod.main(["--report-only"], root=tmp_root)
            self.assertEqual(rc_rep, 0)

            _write_tree(tmp_root, {"ForMathlib/A.lean": "import Mathlib.Good\n"})
            buf3 = io.StringIO()
            with contextlib.redirect_stdout(buf3):
                rc_ok = self.mod.main([], root=tmp_root)
            self.assertEqual(rc_ok, 0)


if __name__ == "__main__":
    unittest.main()
