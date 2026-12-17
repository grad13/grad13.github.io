# `Paper/JetWaveletClosure/` — Unified Order-`k_*` Jet Mother-Wavelet `(M2)` Closure & Premise Discharge

Pure-Mathlib (`v4.35.0`), strictly limit-purged (`0-P10`, `0 sorry`, `0 admit`, standard 3 axioms)
Lean 4 modules operating strictly above the unified Order-`k_*` (`k_* ≥ 2`) Jet Mother-Wavelet Axiom `(M2)`
abstraction barrier (zero concrete activation special-casing) and discharging earlier circular premises:

- `JetWaveletActivation.lean` — Finite-scale symmetric 1-jet secant `(L_σ / h)`-Lipschitzness,
  factor-`1/6` discrete-2-jet affine nonlinearity floor, zero-subdivision finite-step dual Bregman
  envelopes for `(M2)` secant-potential pairs and `LSE` (macro-step linear growth + micro-step
  basepoint-saturation self-attenuation), and arbitrary-depth `L ≥ 1` non-vanishing 2-jet parity escape.
- `OrderKMotherWavelet.lean` — Unified Order-`k_*` (`k_* ≥ 2`) discrete-jet mother-wavelet axiom
  `OrderKJetMotherWavelet`: exact annihilation of degree-`< k_*` polynomials, Vandermonde
  `(1 / (2 k_*).choose k_*)` polynomial & affine nonlinearity floor for arbitrary `k_* ≥ 2`,
  automatic pigeonhole descent from `|Δ_h^(k_*) σ(z_*)| ≥ κ > 0` to nonzero 2-jet & all-depth `L ≥ 1`
  parity escape, and quotient mother-wavelet dual frame `Ṽ^(k_*)_{j,a} = Δ_h^(k_*) σ(u_j) V_{j,a}`
  two-sided (`±∞`) RMSNorm spike silencing across all `k_* ≥ 2`.
- `HorizonFreeDeepClosure.lean` — Factorized self-adjoint Gauss–Newton contraction coupled with
  Cross-Entropy `O(1 / (1 + η μ_act t))` active-shell residual decay yielding `T`- and `η`-free
  polynomial `(L_0 / ε_goal)^(2 C_H L_0 / μ_act)` amplification up to stopping step `τ_hit(ε_goal)`
  (eliminating `LONO` `e^{2 Λ η T}`), plus row-delocalized `ℓ_2`-Markov `O(|S| / m)` Support-Hijack
  elimination across arbitrary `(M2)` activations.
- `RandomLabelDichotomy.lean` — First-principles uniform random-label ensemble (`Fin N → Fin C`)
  `t = 0` zero expected coarse drift and `(1 - r_task / N) E_tot` high-frequency memorization energy
  allocation, paired with all-step (`∀ t : ℕ`) unseen-test zero expected margin correlation and
  expected multi-class Cross-Entropy loss `≥ log C` (purging circular `m_s(t+1) ≤ m_s(t)` premises).
- `TrunkDispersionRatio.lean` — Within-valley trunk-dispersion-tolerant (`e^Δ (1 + η_gate) < 2`)
  multi-epoch Random-Reshuffling rotating-axis private-to-coherent sensitivity ratio law.
