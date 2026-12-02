# Bosonic-vs-Classical Coincidence Advantage, Real-vs-Complex Phase Transition at $n=3$, Torus Log-Sobolev Stability, and the Universal Boson–Fermion Van der Waerden Exponent Chasm

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden)

## Overview
This repository accompanies the manuscript *"Bosonic-vs-Classical Coincidence Advantage, the Exact Real-vs-Complex Phase Transition at $n=3$, Quantitative Torus Log-Sobolev Stability, and the Universal Boson–Fermion Van der Waerden Exponent Chasm"*.

We study the bosonic-to-classical coincidence ratio
$$R(U) := \frac{|\operatorname{per}(U)|^2}{\operatorname{per}(|U|^{\circ 2})}, \qquad B_{\mathbb{R}}(n) := \sup_{O \in O(n)} R(O), \qquad B_{\mathbb{C}}(n) := \sup_{U \in U(n)} R(U),$$
and establish five core results:
1. **Exact $n=3$ Unitary Permanent Law & Birkhoff Cubic Stability ($B_{\mathbb{C}}(3) = 3/2$):** $|\operatorname{per}(U)|^2 = 1 + 6\operatorname{per}(B) - 2\|B\|_F^2$ for all $U \in U(3)$, and $4\|B\|_F^2 - 2 - 9\operatorname{per}(B) \ge \frac{1}{2}\|B - \frac{1}{3}J_3\|_F^2$ on the entire $3 \times 3$ Birkhoff polytope $\mathcal{B}_3$, attained uniquely by $F_3$ (maximal Jarlskog CP violation $|J| = 1/(6\sqrt{3})$).
2. **Exact Real-vs-Complex Phase Transition at $n=3$ ($B_{\mathbb{R}}(3) = 1 < 3/2 = B_{\mathbb{C}}(3)$):** Via the $SO(3)$ quaternion permanent identity $\operatorname{per}(O) = e_1^3 - 8 e_1 e_2 + 48 e_3$ and an explicit 5-square integer SOS certificate with 69 positive monomials, proving equality holds if and only if $O$ is a signed permutation matrix.
3. **Exact Complex Householder–Laguerre Law & Finite-$n$ Benchmarks:** Closed-form permanents for $U_n(\theta) = I_n - (1 - e^{i\theta})\frac{1}{n}J_n$, exact Gaussian-rational $n=5$ separation $R(U_5(\arccos(-4/5))) = 928560265/312341497 > 8/3$, $R(O_6) = 7569/1553$, $R(F_3^{\otimes 2}) = 10125/896$, and Sylvester Hadamard $R(H_{16}/4) = 123109376/1002375 \approx 122.8177$.
4. **Quantitative Torus Log-Sobolev Marcus–Newman Stability:** Combining Glynn's torus representation, derivative-free geodesic Lipschitz regularity ($L = 1/\sqrt{n}$ on $\mathbb{T}^n$), Weissler–Ledoux $S^1$ Log-Sobolev concentration ($\rho = 1$), and an exact cubic sixth-moment certificate ($\kappa = 7/108$, optimal $\kappa_* = (2-\sqrt{3})/4$), yielding an unconditional exponential upper bound on $|\operatorname{per}(H_n)|$ for every real and complex Hadamard matrix.
5. **Universal Boson–Fermion Van der Waerden Exponent Chasm ($\gamma_{\mathbb{R}} \le \gamma_{\mathbb{C}} < 1 = \gamma_{\mathrm{ferm}}$):** Combining Theorem 4 with Gurvits's Bethe–Schrijver permanental inequality ($\operatorname{per}(B) \ge \prod (1-B_{ij})^{1-B_{ij}} \ge e^{-n + \|B\|_F^2/2}$) proves $0.300668 < \gamma_{\mathbb{R}} \le \gamma_{\mathbb{C}} \le 1 - \kappa_*^2 \approx 0.995513 < 1 = \gamma_{\mathrm{ferm}}$.

## Verification
- **Lean 4.36.0 (standalone, 0 `sorry`, 0 warnings, 0 `Classical.choice`, 0 `Lean.ofReduceBool`):** `lean/BosonicCoincidenceChasmCore.lean` (18 theorems).
- **AST-pure zero-float Python suite:** `python scripts/verify_bosonic_coincidence_chasm.py && pytest -v`.

## License
Code and Lean 4 formalization: MIT. Manuscript and certificate data: CC-BY-4.0.
