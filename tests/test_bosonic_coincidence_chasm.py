from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import verify_bosonic_coincidence_chasm as v  # noqa: E402


def test_theorem_1_n3_unitary_and_birkhoff() -> None:
    res = v.verify_n3_unitary_identity_and_birkhoff()
    assert res["gaussian_rational_su3_checked"] == 36
    assert res["F3_exact_R"] == "3/2"


def test_theorem_2_so3_quaternion_rigidity() -> None:
    res = v.verify_so3_quaternion_and_octahedral_rigidity()
    assert res["integer_quaternions_checked"] == 624
    assert res["B_R_3_exact"] == "1"


def test_theorem_3_benchmarks_and_hadamard() -> None:
    res = v.verify_benchmarks_and_householder()
    assert res["householder_O_n"]["4"]["R"] == "8/3"
    assert res["householder_O_n"]["6"]["R"] == "7569/1553"
    assert res["U5_gaussian_rational"]["R"] == "928560265/312341497"
    assert res["sylvester_hadamard"]["H_16"]["R"] == "123109376/1002375"
    assert res["F3_tensor_F3"]["R"] == "10125/896"


def test_theorems_4_5_chasm_certificates() -> None:
    res = v.verify_chasm_certificates()
    assert res["kappa_clean"] == "7/108"
    assert res["upper_gamma_C_clean"] == "11615/11664"


def test_zero_float_ast_purity() -> None:
    audit = v.ast_audit_zero_floats(ROOT / "scripts" / "verify_bosonic_coincidence_chasm.py")
    assert audit["status"] == "ZERO_FLOAT_AST_CLEAN"
