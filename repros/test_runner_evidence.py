"""Regression controls for the cut gate and native row protocols."""

from fractions import Fraction
from pathlib import Path
import shutil
import subprocess
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from casaudit import runners
from casaudit.gen_branch_cuts import build_witness_envs, generate_branch_cut_corpus


class RunnerEvidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cases = {c.case_id: c for c in generate_branch_cut_corpus()}

    def observe(self, case, point, code, ground, output):
        c = self.cases[case]
        env = {c.vars[0].name: tuple(map(Fraction, point))}
        prepared = {case: runners._prepare_envs(c.expr, [env])}
        collector = runners._Candidates("control", "1", [c], prepared, str)
        collector.observe(case, "control", 0, code, ground, output)
        return collector.rows

    def test_cut_requires_native_disagreement(self):
        case = "log_inv_neg"
        for ground in (None, ("0", "0"), ("0", "1e-30")):
            self.assertEqual(self.observe(case, (-2, 0), "0", ground, ("0", "0")), [])
        row, = self.observe(case, (-2, 0), "0", ("0", "6.28"), ("0", "0"))
        self.assertFalse(row.off_branch_cut)
        self.assertEqual(row.comparison, "parsed-arb")

    def test_exact_comparison_and_both_cut_guards(self):
        case, point = "log_sq_c", (-2, 1)
        # A corrupted float cannot override agreement between the decoded trees.
        self.assertEqual(self.observe(case, point, "log(z^2)-2*log(z)", ("0", "-6.28"), ("0", "0")), [])
        # The input is interior but the output contains a square root on its cut.
        self.assertEqual(self.observe(case, point, "sqrt(-1)", ("0", "1"), ("0", "1")), [])
        row, = self.observe(case, point, "0", None, ("0", "0"))
        self.assertTrue(row.off_branch_cut)
        self.assertEqual(row.precision, 128)
        self.assertEqual(self.observe(case, point, "unrecognized(z)", None, ("0", "0")), [])

    @unittest.skipUnless(shutil.which("fricas"), "requires FriCAS")
    def test_fricas_failed_point_between_successes(self):
        c = self.cases["log_sq_c"]
        underscore_dash = self.cases["pow_int_rat_-1_1_2_c"]
        negative = self.cases["log_inv_neg"]
        cases = [c, underscore_dash, negative]
        bank = {q.case_id: build_witness_envs(q)[:3] for q in cases}
        native_run = subprocess.run
        tag = "FR__ROW|log__sq__c|normalize|"

        def inject_failure(argv, **kwargs):
            lines = kwargs["input"].splitlines()
            self.assertFalse(any("log__inv__neg" in line for line in lines))
            for i, line in enumerate(lines):
                if tag + "1|" in line:
                    before, sep, _ = line.partition("complexNumeric(")
                    self.assertTrue(sep)
                    lines[i] = before + "complexNumeric('unresolved::E),ground0p1)"
                    break
            else:
                self.fail("missing point command")
            result = native_run(argv, **dict(kwargs, input="\n".join(lines) + "\n"))
            self.assertIn('"FR_ROW|log_sq_c|normalize|0|', result.stdout)
            self.assertNotIn('"FR_ROW|log_sq_c|normalize|1|', result.stdout)
            self.assertIn('"FR_ROW|log_sq_c|normalize|2|', result.stdout)
            self.assertIn('"FR_ROW|pow_int_rat_-1_1_2_c|auto|0|', result.stdout)
            return result

        with patch.object(runners.subprocess, "run", inject_failure):
            rows = runners.run_fricas_batch(cases, bank)
        self.assertIn(("log_sq_c", "normalize"), {(r.case_id, r.operation) for r in rows})

    @unittest.skipUnless(shutil.which("icas"), "requires Giac")
    def test_giac_interior_and_cut_from_stdout(self):
        cases = [self.cases[name] for name in ("log_sq_c", "log_inv_neg")]
        rows = runners.run_giac_batch(cases, {c.case_id: build_witness_envs(c)[:1] for c in cases})
        by_key = {(r.case_id, r.operation): r for r in rows}
        self.assertTrue(by_key["log_sq_c", "simplify"].off_branch_cut)
        cut = by_key["log_inv_neg", "auto"]
        self.assertFalse(cut.off_branch_cut)
        self.assertNotEqual(cut.cas_ground_in, cut.cas_sym_out_at_witness)


if __name__ == "__main__":
    unittest.main()
