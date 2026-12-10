#!/usr/bin/env python3
"""
test_adversarial.py
Adversarial negative-control pytest suite for the Quantum Max-Cut (C_50)
Equal-Norm 2-Qubit Singlet Extremal zero-float certification pipeline.
"""
import copy
import json
import os
from fractions import Fraction
import pytest

from verify_zero_float import (
    audit_zero_float_c,
    audit_zero_float_python,
    verify_certificate,
    verify_theorem1_exact_rational,
)

REPO_ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
CERT_PATH = os.path.join(REPO_ROOT, "cert_final.json")


@pytest.fixture(scope="module")
def valid_cert():
    with open(CERT_PATH, "r", encoding="utf-8") as fh:
        return json.load(fh)


def test_zero_float_audits():
    audit_zero_float_python(os.path.join(REPO_ROOT, "python", "verify_zero_float.py"))
    audit_zero_float_c(os.path.join(REPO_ROOT, "c", "cert_qmc_1d.c"))


def test_theorem1_exact_rational():
    verify_theorem1_exact_rational()


def test_valid_certificate_passes(valid_cert):
    res = verify_certificate(valid_cert)
    assert res["global_d1"] >= Fraction(61480, 100000)
    assert res["global_d14"] >= Fraction(61184, 100000)


def test_rejects_unreachable_target_d1(valid_cert):
    with pytest.raises(AssertionError):
        verify_certificate(valid_cert, target_d1=Fraction(61485, 100000))


def test_rejects_unreachable_target_d14(valid_cert):
    with pytest.raises(AssertionError):
        verify_certificate(valid_cert, target_d14=Fraction(61190, 100000))


def test_rejects_segment_gap(valid_cert):
    bad = copy.deepcopy(valid_cert)
    bad["segments"][1]["sa"] += 1
    with pytest.raises(AssertionError):
        verify_certificate(bad)


def test_rejects_left_endpoint_truncation(valid_cert):
    bad = copy.deepcopy(valid_cert)
    bad["segments"][0]["sa"] += 1
    with pytest.raises(AssertionError):
        verify_certificate(bad)


def test_rejects_right_endpoint_truncation(valid_cert):
    bad = copy.deepcopy(valid_cert)
    bad["segments"][-1]["sb"] = -333333333333334
    with pytest.raises(AssertionError):
        verify_certificate(bad)


def test_rejects_inflated_hypergeom_C1(valid_cert):
    bad = copy.deepcopy(valid_cert)
    bad["C_lo"][0] += 10**12
    with pytest.raises(AssertionError):
        verify_certificate(bad)


def test_rejects_inflated_M1_lo(valid_cert):
    bad = copy.deepcopy(valid_cert)
    bad["segments"][-1]["M1_lo"] += 10**11
    with pytest.raises(AssertionError):
        verify_certificate(bad)


def test_rejects_inflated_M1d_lo(valid_cert):
    bad = copy.deepcopy(valid_cert)
    bad["segments"][-1]["M1d_lo"] += 10**11
    with pytest.raises(AssertionError):
        verify_certificate(bad)


def test_rejects_nonconservative_A0(valid_cert):
    bad = copy.deepcopy(valid_cert)
    bad["segments"][1]["A0_1"] += 10**11
    with pytest.raises(AssertionError):
        verify_certificate(bad)


def test_rejects_corrupted_pi(valid_cert):
    bad = copy.deepcopy(valid_cert)
    bad["pi_lo"] += 10**12
    with pytest.raises(AssertionError):
        verify_certificate(bad)
