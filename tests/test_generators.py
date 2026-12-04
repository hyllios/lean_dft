"""Regression tests for Lean certificate generators and `scripts/ci/check_generated.sh`.

Verifies that `scripts/gen/gen_hubbard_sym_lean.py` and `scripts/gen/gen_frustrated_square_lean.py`
emit the renamed folder-following namespaces and `open` directives matching the committed Lean
certificate modules byte-for-byte, and that `scripts/ci/check_generated.sh` exits 0.
"""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
HUBBARD_GEN = ROOT / "scripts/gen/gen_hubbard_sym_lean.py"
HUBBARD_OUT = ROOT / "DFT/Lattice/Spin/HubbardCertificates.lean"
SQUARE_GEN = ROOT / "scripts/gen/gen_frustrated_square_lean.py"
SQUARE_OUT = ROOT / "DFT/Lattice/Bridge/FrustratedSquareCertificates.lean"
CHECK_SCRIPT = ROOT / "scripts/ci/check_generated.sh"


class TestGeneratedCertificates(unittest.TestCase):
    """Check byte-for-byte reproducibility and namespace framing of generated certificates."""

    def test_hubbard_generator_matches_committed_and_namespaces(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tmp_root = Path(tmp)
            tmp_gen = tmp_root / "scripts/gen/gen_hubbard_sym_lean.py"
            tmp_out = tmp_root / "DFT/Lattice/Spin/HubbardCertificates.lean"
            tmp_gen.parent.mkdir(parents=True, exist_ok=True)
            tmp_out.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(HUBBARD_GEN, tmp_gen)

            res = subprocess.run(
                [sys.executable, str(tmp_gen)],
                cwd=tmp_root,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(res.returncode, 0, msg=res.stderr)
            generated = tmp_out.read_text(encoding="utf-8")

        self.assertIn("open DFT.Lattice.Genericity DFT.Lattice.HK\n\nopen QM.Finite\n", generated)
        self.assertIn("\nnamespace DFT.Lattice.Spin\n", generated)
        self.assertIn("\nend DFT.Lattice.Spin\n", generated)
        self.assertNotIn("\nnamespace DFT\n", generated)
        self.assertNotIn("\nend DFT\n", generated)
        self.assertEqual(generated, HUBBARD_OUT.read_text(encoding="utf-8"))

    def test_frustrated_square_generator_matches_committed_and_namespaces(self) -> None:
        res = subprocess.run(
            [sys.executable, str(SQUARE_GEN)],
            cwd=ROOT,
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(res.returncode, 0, msg=res.stderr)
        generated = res.stdout

        self.assertIn(
            "open DFT.Lattice.Fermions DFT.Lattice.GenericHK DFT.Lattice.Genericity "
            "DFT.Lattice.HK DFT.Lattice.KohnSham DFT.Lattice.PathSum DFT.Lattice.Spin "
            "DFT.Lattice.StrongPotential DFT.Lattice.TDDFT\n\n"
            "open QM.Finite QM.ManyBody\n",
            generated,
        )
        self.assertIn("\nnamespace DFT.Lattice.Bridge\n", generated)
        self.assertIn("\nnamespace Square\n", generated)
        self.assertIn("\nend Square\n", generated)
        self.assertIn("\nend DFT.Lattice.Bridge\n", generated)
        self.assertNotIn("\nnamespace DFT\n", generated)
        self.assertNotIn("\nnamespace Bridge.Square\n", generated)
        self.assertNotIn("\nend Bridge.Square\n", generated)
        self.assertNotIn("\nend DFT\n", generated)
        self.assertEqual(generated, SQUARE_OUT.read_text(encoding="utf-8"))

    def test_frustrated_square_only_flag_uses_renamed_namespaces(self) -> None:
        res = subprocess.run(
            [sys.executable, str(SQUARE_GEN), "--only", "1", "0"],
            cwd=ROOT,
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(res.returncode, 0, msg=res.stderr)
        generated = res.stdout

        self.assertIn("\nnamespace DFT.Lattice.Bridge\n", generated)
        self.assertIn("\nnamespace Square\n", generated)
        self.assertIn("\nend Square\n", generated)
        self.assertIn("\nend DFT.Lattice.Bridge\n", generated)
        self.assertIn("theorem hstar_sqHop_1_0 ", generated)
        self.assertNotIn("theorem hstar_sqHop_1_1 ", generated)

    def test_check_generated_script_passes(self) -> None:
        res = subprocess.run(
            ["bash", str(CHECK_SCRIPT), sys.executable],
            cwd=ROOT,
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(
            res.returncode,
            0,
            msg=f"check_generated.sh failed:\nSTDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}",
        )
        self.assertIn("reproducible: DFT/Lattice/Spin/HubbardCertificates.lean", res.stdout)
        self.assertIn(
            "reproducible: DFT/Lattice/Bridge/FrustratedSquareCertificates.lean", res.stdout
        )


if __name__ == "__main__":
    unittest.main()
