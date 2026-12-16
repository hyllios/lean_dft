"""Regression tests for `scripts/ci/check_hygiene.py` and `scripts/ci/AxiomCheck.lean`.

Exercises:
1. `check_hygiene.py` on synthetic Lean trees via both direct Python calls and `HYGIENE_ROOT`
   CLI invocations (bare and modified `axiom` declarations, attributes, `in`-prefixed commands,
   inline/nested comments, docstrings, strings, guillemets, identifier prefixes, and `--strict`).
2. The `AxiomCheck.lean` audit body on standalone Lean fixtures (public/private axioms, private
   dependents, `sorry`, escaped leading-underscore names, clean public/private proofs using
   standard axioms, imported regular and `module`-system project modules across `ForMathlib`,
   `QM`, and `DFT`, transitive private module imports, and external non-project modules using a
   `DFT` namespace), asserting the exact flagged declaration names and non-standard axiom sets.
3. The real repository under `scripts/ci/check_hygiene.py --strict`.
"""
from __future__ import annotations

import importlib.util
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest
import os

ROOT = Path(__file__).resolve().parents[1]
HYGIENE_SCRIPT = ROOT / "scripts/ci/check_hygiene.py"
AXIOM_CHECK_LEAN = ROOT / "scripts/ci/AxiomCheck.lean"
AUDIT_ANCHOR = "open Lean Elab Command"
FLAGGED_RE = re.compile(r"error: (.+?) uses non-standard axioms \[(.*)\]\s*$")
OK_RE = re.compile(r"axiom check OK: (\d+) declarations use only standard axioms")


def _load_hygiene_module():
    spec = importlib.util.spec_from_file_location("check_hygiene_mod", HYGIENE_SCRIPT)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def _audit_body() -> str:
    text = AXIOM_CHECK_LEAN.read_text(encoding="utf-8")
    idx = text.index(AUDIT_ANCHOR)
    return text[idx:]


def _lean_env(extra_path: Path | None = None) -> dict[str, str]:
    env = os.environ.copy()
    toolchain = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
    tc_dir = toolchain.replace("leanprover/lean4:", "leanprover--lean4---")
    elan_home = Path(env.get("ELAN_HOME") or (Path.home() / ".elan"))
    tc_bin = elan_home / "toolchains" / tc_dir / "bin"
    if tc_bin.is_dir():
        env["PATH"] = f"{tc_bin}{os.pathsep}{env.get('PATH', '')}"
    if extra_path is not None:
        libdir = subprocess.check_output(["lean", "--print-libdir"], env=env, text=True).strip()
        env["LEAN_PATH"] = f"{extra_path}{os.pathsep}{libdir}"
    return env


def _parse_flagged(output: str) -> tuple[dict[str, tuple[str, ...]], list[str]]:
    flagged: dict[str, tuple[str, ...]] = {}
    other_errors: list[str] = []
    for line in output.splitlines():
        match = FLAGGED_RE.search(line)
        if match:
            name = match.group(1)
            raw_axs = match.group(2).strip()
            axs = tuple(a.strip() for a in raw_axs.split(",") if a.strip()) if raw_axs else ()
            flagged[name] = axs
        elif ": error:" in line or line.startswith("error:"):
            other_errors.append(line)
    return flagged, other_errors


def _run_hygiene_cli(tmp_root: Path, strict: bool = True) -> subprocess.CompletedProcess[str]:
    env = os.environ.copy()
    env["HYGIENE_ROOT"] = str(tmp_root)
    cmd = [sys.executable, str(HYGIENE_SCRIPT)]
    if strict:
        cmd.append("--strict")
    return subprocess.run(cmd, cwd=ROOT, env=env, capture_output=True, text=True, check=False)


class TestCheckHygieneAxioms(unittest.TestCase):
    """Verify `check_hygiene.py` flags bare/modified axiom declarations and ignores non-code."""

    def _check_single_file(self, rel: str, content: str, strict: bool = True) -> tuple[list[str], int]:
        with tempfile.TemporaryDirectory() as tmp:
            tmp_root = Path(tmp)
            target = tmp_root / rel
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text(content, encoding="utf-8")
            result = _run_hygiene_cli(tmp_root, strict=strict)
            return result.stdout.splitlines(), result.returncode

    def test_issue6_private_axiom_reproducer_rejected(self) -> None:
        src = (
            "/-! # Audit fixture -/\n"
            "private axiom privateWitness : False\n"
            "private theorem privateResult : False := privateWitness\n"
        )
        lines, rc = self._check_single_file("ForMathlib/Audit.lean", src)
        self.assertEqual(rc, 1, msg="\n".join(lines))
        self.assertIn("ForMathlib/Audit.lean:2: forbidden `axiom declaration`", lines)

    def test_all_modified_axiom_forms_flagged(self) -> None:
        cases = [
            "axiom a0 : False",
            "  axiom a1 : False",
            "private axiom a2 : False",
            "public axiom a3 : False",
            "protected axiom a4 : False",
            "meta axiom a5 : False",
            "noncomputable axiom a6 : False",
            "unsafe axiom a7 : False",
            "partial axiom a8 : False",
            "nonrec axiom a9 : False",
            "private protected noncomputable axiom a10 : False",
            "public meta axiom a11 : False",
            "private unsafe axiom a12 : False",
            "@[simp] axiom a13 : True",
            "@[simp] private axiom a14 : True",
            "@[simp, inline] @[expose] public axiom a15 : True",
            "@[attr [nested, [1]]] private axiom a16 : True",
            '@[extern "foo]bar"] private unsafe axiom a17 : Nat',
            "/-- doc -/ private axiom a18 : False",
            "/-- doc -/axiom a19 : False",
            "private/-inline-/axiom a20 : False",
            "private /- outer /- inner -/ -/ axiom a21 : False",
            "open Foo in private axiom a22 : False",
            "set_option pp.all true in open Bar in @[simp] private axiom a23 : False",
            "private axiom «a24» : False",
            "private axiom«a25» : False",
            "private axiom\n  a26 : False",
            "@[simp,\n  ext] private axiom a27 : True",
            'def s := "/- not a comment"\nprivate axiom a28 : False',
            'def t := "-- not a comment"\nprivate axiom a29 : False',
            "def c := '\"'\nprivate axiom a30 : False",
            "set_option pp.all true in @[\n  simp] private axiom a31 : True",
            "@[simp,\n  ext,\n  norm_cast] private axiom a32 : True",
            "@[simp]\nprivate axiom a33 : True",
            "private\naxiom a34 : False",
            "def «/-» : Nat := 0\nprivate axiom a35 : False",
            "private axiom a36 : False",
        ]
        hygiene = _load_hygiene_module()
        with tempfile.TemporaryDirectory() as tmp:
            tmp_root = Path(tmp)
            qm_dir = tmp_root / "QM"
            qm_dir.mkdir(parents=True)
            for idx, snippet in enumerate(cases):
                suffix = "" if idx == len(cases) - 1 else "\n"
                (qm_dir / f"Case{idx}.lean").write_text(
                    f"/-! # Case {idx} -/\n{snippet}{suffix}",
                    encoding="utf-8",
                )
            report = hygiene.check_root(tmp_root)
        flagged_files = {
            err.split(":", 1)[0]
            for err in report["errors"]
            if "forbidden `axiom declaration`" in err
        }
        expected_files = {f"QM/Case{idx}.lean" for idx in range(len(cases))}
        self.assertEqual(flagged_files, expected_files, msg="\n".join(report["errors"]))

    def test_comments_docstrings_strings_and_identifiers_not_flagged(self) -> None:
        src = "\n".join([
            "/-! # Clean fixture",
            "axiom docBare : False",
            "private axiom docPriv : False",
            "/- nested comment",
            "   @[simp] public axiom docNested : False",
            "-/",
            "private axiom docAfterNested : False",
            "axiom bareAfterNested : False",
            'unmatched " quote inside module docstring',
            "-/",
            "-- axiom lineBare : False",
            "-- private axiom linePriv : False",
            "/--",
            "Docstring mentioning `private axiom docItem : False`.",
            "/- nested -/ private axiom docItemAfterNested : False",
            "-/",
            "theorem clean : True := trivial",
            "/-! /-/ private axiom stillInBlock : False -/ -/",
            'def msg1 : String := "private axiom inString : False"',
            'def msg2 : String := "escaped \\" private axiom inString2 : False"',
            'def msg3 : String := "',
            "private axiom inMultilineString : False",
            "axiom bareInMultilineString : False",
            '"',
            "def escChar : Char := '\\''",
            "def loneQuote := 'a' + '",
            "def unclosedGuillemet := «axiom",
            "inductive Kind | «axiom»",
            "def axiom_count : Nat := 0",
            "private def axiomOfChoiceAlias : Nat := 1",
            "private def axiom' : Nat := 2",
            "private def axiom? : Bool := false",
            "private def axiom! : Bool := true",
            "private def axiom₁ : Nat := 3",
            "theorem useAxiomIds : Nat :=",
            "  axiom_count +",
            "  axiom' +",
            "  axiomOfChoiceAlias",
            "def «sorry» : Nat := 0",
            "def x' (a' : Nat) : Nat := a'",
            "def foo := Foo.in.axiom",
            "def bar := Foo.in axiom",
            "def baz := main axiom",
            "def letExpr := let x := 1 in x",
            "@[simp,\n  ext]\ndef cleanWithMultilineAttr : Nat := 0",
            "",
        ])
        hygiene = _load_hygiene_module()
        with tempfile.TemporaryDirectory() as tmp:
            tmp_root = Path(tmp)
            target = tmp_root / "DFT/Clean.lean"
            target.parent.mkdir(parents=True)
            target.write_text(src, encoding="utf-8")
            report = hygiene.check_root(tmp_root)
            self.assertEqual(report["errors"], [], msg="\n".join(report["errors"]))
            cli = _run_hygiene_cli(tmp_root, strict=True)
            self.assertEqual(cli.returncode, 0, msg=cli.stdout + cli.stderr)
            self.assertIn("0 forbidden construct(s)/duplicate(s)", cli.stdout)

    def test_repository_passes_strict_hygiene(self) -> None:
        result = _run_hygiene_cli(ROOT, strict=True)
        self.assertEqual(result.returncode, 0, msg=result.stdout + result.stderr)
        self.assertIn("0 forbidden construct(s)/duplicate(s)", result.stdout)

    def test_strict_and_non_strict_helpers_and_strip_comments(self) -> None:
        hygiene = _load_hygiene_module()
        code, depth = hygiene.strip_comments("private/- a /- b -/ -/axiom x : False -- tail\n", False)
        self.assertEqual(depth, 0)
        self.assertIn("private", code)
        self.assertIn("axiom", code)
        self.assertNotIn("tail", code)
        # Prime inside an identifier must not be consumed as a character literal.
        primed, depth, in_str = hygiene.scan_lean_line("x'a' + y'\"'", 0, False)
        self.assertEqual(primed[:4], "x'a'")
        self.assertEqual((depth, in_str), (0, True))

        with tempfile.TemporaryDirectory() as tmp:
            tmp_root = Path(tmp)
            f1 = tmp_root / "ForMathlib/NoDoc.lean"
            f1.parent.mkdir(parents=True, exist_ok=True)
            f1.write_text(
                "set_option maxHeartbeats 100 in\ndef dupName : Nat := 0\n",
                encoding="utf-8",
            )
            f2 = tmp_root / "QM/Dup.lean"
            f2.parent.mkdir(parents=True, exist_ok=True)
            f2.write_text(
                "/-! # Dup -/\n-- heartbeats: explained\n"
                "set_option maxHeartbeats 100 in\ndef dupName : Nat := 1\n"
                "namespace NS\nprivate def helper : Nat := 0\nend NS\n",
                encoding="utf-8",
            )
            f3 = tmp_root / "DFT/PrivSame.lean"
            f3.parent.mkdir(parents=True, exist_ok=True)
            f3.write_text(
                "/-! # Ok -/\nnamespace NS\nprivate def helper : Nat := 2\nend NS\n",
                encoding="utf-8",
            )
            report = hygiene.check_root(tmp_root)
            self.assertEqual(len(report["no_doc"]), 1)
            self.assertEqual(len(report["hb_missing"]), 1)
            self.assertTrue(any("duplicate declaration `dupName`" in e for e in report["errors"]))
            self.assertFalse(any("helper" in e for e in report["errors"]))
            self.assertEqual(hygiene.main([], root=tmp_root), 1)

            # Size limits: > MAX_LINES_PER_FILE and > MAX_FILES_PER_FOLDER.
            big = tmp_root / "ForMathlib/Big.lean"
            big.write_text("/-! # Big -/\n" + "\n" * 1005, encoding="utf-8")
            crowded = tmp_root / "ForMathlib/Crowded"
            crowded.mkdir()
            for i in range(41):
                (crowded / f"M{i}.lean").write_text("/-! # M -/\n", encoding="utf-8")
            report_big = hygiene.check_root(tmp_root)
            self.assertTrue(any("Big.lean" in v for v in report_big["size_violations"]))
            self.assertTrue(any("Crowded" in v for v in report_big["size_violations"]))
            self.assertEqual(hygiene.main([], root=tmp_root), 1)

            # Clean non-strict vs strict on missing docstring alone.
            f2.unlink()
            big.unlink()
            for p in crowded.iterdir():
                p.unlink()
            crowded.rmdir()
            rc_relaxed = hygiene.main([], root=tmp_root)
            rc_strict = hygiene.main(["--strict"], root=tmp_root)
            self.assertEqual(rc_relaxed, 0)
            self.assertEqual(rc_strict, 1)


class TestAxiomCheckAuditBody(unittest.TestCase):
    """Verify `AxiomCheck.lean` audit logic against compiled standalone Lean fixtures."""

    @classmethod
    def setUpClass(cls) -> None:
        cls._tmpdir = tempfile.TemporaryDirectory()
        cls.tmp = Path(cls._tmpdir.name)
        cls.env = _lean_env(cls.tmp)
        cls.audit_body = _audit_body()

        modules = {
            "ForMathlib/AuditReg.lean": "\n".join([
                "private axiom regPrivAx : False",
                "private theorem regPrivUses : False := regPrivAx",
                "private theorem regPrivSorry : False := by sorry",
                "private theorem regPrivClean : (2 : Nat) + 2 = 4 := rfl",
                "private theorem regPrivStd (P : Prop) : P ∨ ¬ P := Classical.em P",
                "namespace ForeignNS",
                "private axiom regOtherNSAx : False",
                "end ForeignNS",
                "",
            ]),
            "QM/AuditModSub.lean": "\n".join([
                "module",
                "private axiom subPrivAx : False",
                "",
            ]),
            "QM/AuditMod.lean": "\n".join([
                "module",
                "import QM.AuditModSub",
                "public theorem modPubClean : True := trivial",
                "private axiom modPrivAx : False",
                "private theorem modPrivUses : False := modPrivAx",
                "private theorem modPrivClean : True := trivial",
                "theorem modImplicitPrivUses : False := modPrivAx",
                "",
            ]),
            "DFT/AuditClean.lean": "\n".join([
                "theorem dftPubClean : (1 : Nat) + 1 = 2 := rfl",
                "private theorem dftPrivClean (P : Prop) : P ∨ ¬ P := Classical.em P",
                "",
            ]),
            "ExternalSelfTest/Outside.lean": "\n".join([
                "axiom DFT.outsidePubAx : False",
                "private axiom DFT.outsidePrivAx : False",
                "private theorem DFT.outsidePrivUses : False := DFT.outsidePrivAx",
                "",
            ]),
        }
        for rel, content in modules.items():
            path = cls.tmp / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(content, encoding="utf-8")

        for rel in [
            "ForMathlib/AuditReg.lean",
            "QM/AuditModSub.lean",
            "QM/AuditMod.lean",
            "DFT/AuditClean.lean",
            "ExternalSelfTest/Outside.lean",
        ]:
            src = cls.tmp / rel
            olean = src.with_suffix(".olean")
            res = subprocess.run(
                ["lean", "-o", str(olean), str(src), f"--root={cls.tmp}"],
                env=cls.env,
                capture_output=True,
                text=True,
                check=False,
            )
            assert res.returncode == 0, f"Failed compiling {rel}:\n{res.stdout}\n{res.stderr}"

    @classmethod
    def tearDownClass(cls) -> None:
        cls._tmpdir.cleanup()

    def _run_audit_file(self, filename: str, header_and_decls: str) -> subprocess.CompletedProcess[str]:
        path = self.tmp / filename
        path.write_text(header_and_decls + "\n" + self.audit_body, encoding="utf-8")
        return subprocess.run(
            ["lean", str(path), f"--root={self.tmp}"],
            env=self.env,
            capture_output=True,
            text=True,
            check=False,
        )

    def test_issue6_current_file_private_reproducer(self) -> None:
        src = "\n".join([
            "import Lean",
            "private axiom privateWitness : False",
            "private theorem privateResult : False := privateWitness",
        ])
        res = self._run_audit_file("PrivateTest.lean", src)
        out = res.stdout + res.stderr
        self.assertNotEqual(res.returncode, 0, msg=out)
        self.assertIsNone(OK_RE.search(out), msg=out)
        flagged, other_errors = _parse_flagged(out)
        self.assertEqual(other_errors, [], msg=out)
        self.assertEqual(
            flagged,
            {
                "_private.PrivateTest.0.privateWitness": ("_private.PrivateTest.0.privateWitness",),
                "_private.PrivateTest.0.privateResult": ("_private.PrivateTest.0.privateWitness",),
            },
            msg=out,
        )

    def test_all_public_private_imported_and_external_cases_exact_names(self) -> None:
        src = "\n".join([
            "import Lean",
            "import ForMathlib.AuditReg",
            "import QM.AuditMod",
            "import DFT.AuditClean",
            "import ExternalSelfTest.Outside",
            "axiom DFT.fakeAxiom : 1 = 2",
            "theorem DFT.usesFake : 1 = 2 := DFT.fakeAxiom",
            "theorem Matrix.usesSorry_selfTest : (2 : Nat) + 2 = 5 := by sorry",
            "theorem DFT.clean_selfTest : (2 : Nat) + 2 = 4 := rfl",
            "private axiom privAx : False",
            "private theorem privUses : False := privAx",
            "private theorem privSorry : False := by sorry",
            "private theorem privClean : (2 : Nat) + 2 = 4 := rfl",
            "private theorem privCleanStd (P : Prop) : P ∨ ¬ P := Classical.em P",
            "private axiom «_underscoreAx» : False",
            "private theorem «_underscoreUses» : False := «_underscoreAx»",
            "axiom «_pubUnderscoreAx» : False",
            "private partial def privPartialSorry : Nat → Nat | n => if n = 0 then sorry else privPartialSorry n",
        ])
        res = self._run_audit_file("CombinedTest.lean", src)
        out = res.stdout + res.stderr
        self.assertNotEqual(res.returncode, 0, msg=out)
        self.assertIsNone(OK_RE.search(out), msg=out)
        flagged, other_errors = _parse_flagged(out)
        self.assertEqual(other_errors, [], msg=out)
        expected = {
            "DFT.fakeAxiom": ("DFT.fakeAxiom",),
            "DFT.usesFake": ("DFT.fakeAxiom",),
            "Matrix.usesSorry_selfTest": ("sorryAx",),
            "_private.CombinedTest.0.privAx": ("_private.CombinedTest.0.privAx",),
            "_private.CombinedTest.0.privUses": ("_private.CombinedTest.0.privAx",),
            "_private.CombinedTest.0.privSorry": ("sorryAx",),
            "_private.CombinedTest.0._underscoreAx": ("_private.CombinedTest.0._underscoreAx",),
            "_private.CombinedTest.0._underscoreUses": ("_private.CombinedTest.0._underscoreAx",),
            "_pubUnderscoreAx": ("_pubUnderscoreAx",),
            "_private.CombinedTest.0.privPartialSorry._unsafe_rec": ("sorryAx",),
            "_private.ForMathlib.AuditReg.0.regPrivAx": ("_private.ForMathlib.AuditReg.0.regPrivAx",),
            "_private.ForMathlib.AuditReg.0.regPrivUses": ("_private.ForMathlib.AuditReg.0.regPrivAx",),
            "_private.ForMathlib.AuditReg.0.regPrivSorry": ("sorryAx",),
            "_private.ForMathlib.AuditReg.0.ForeignNS.regOtherNSAx": (
                "_private.ForMathlib.AuditReg.0.ForeignNS.regOtherNSAx",
            ),
            "_private.QM.AuditModSub.0.subPrivAx": ("_private.QM.AuditModSub.0.subPrivAx",),
            "_private.QM.AuditMod.0.modPrivAx": ("_private.QM.AuditMod.0.modPrivAx",),
            "_private.QM.AuditMod.0.modPrivUses": ("_private.QM.AuditMod.0.modPrivAx",),
            "_private.QM.AuditMod.0.modImplicitPrivUses": ("_private.QM.AuditMod.0.modPrivAx",),
        }
        self.assertEqual(flagged, expected, msg=out)

    def test_clean_private_and_external_module_pass_with_positive_count(self) -> None:
        src = "\n".join([
            "import Lean",
            "import DFT.AuditClean",
            "import ExternalSelfTest.Outside",
            "theorem curPubClean : True := trivial",
            "private theorem curPrivClean (P : Prop) : P ∨ ¬ P := Classical.em P",
            "private def curPrivWf : Nat → Nat | 0 => 0 | n + 1 => curPrivWf n",
        ])
        res = self._run_audit_file("CleanTest.lean", src)
        out = res.stdout + res.stderr
        self.assertEqual(res.returncode, 0, msg=out)
        match = OK_RE.search(out)
        self.assertIsNotNone(match, msg=out)
        assert match is not None
        self.assertGreaterEqual(int(match.group(1)), 5, msg=out)


if __name__ == "__main__":
    unittest.main()
