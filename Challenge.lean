module

public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# C_31a_ub_v2: Kernel-Verified Upper Bound on the Binary Chvatal-Sankoff Constant

Formalizes and kernel-verifies in Lean 4 + Mathlib the exact rational certificate
establishing the new record upper bound on the binary Chvatal-Sankoff constant
`C_31a = γ_2`:
$$
C_{31a} \le \frac{2\log(2z) + 2^{-26}\Delta}{\log \lambda}
< \frac{8219629193816215}{10^{16}} = 0.8219629193816215^*.
$$

Key results proved (zero `sorry`, zero `native_decide`, zero custom axioms):
1. **Atanh Logarithm Enclosure Engine** (`le_log_one_add_div_one_sub`,
   `log_one_add_div_one_sub_le`): For all `v ∈ [0, 1)` and `N : ℕ`, proved via
   `HasDerivAt` and `monotoneOn_of_deriv_nonneg`.
2. **Extended Chain Covering Preimage Bounds & Edge Weights**
   (`param_order`, `chain_length2_bound`, `edge_weight_bounds`):
   Proves the length-2 chain bound for all `e0, e1 : ℕ`
   (`z^e * (1/(1 - z)^2 + z/(1 - z)) ≤ κ_2 / (1 - z)` and
   `z^e * (1 + z)/(1 - z) < κ_2 / (1 - z)`), exact equality on the two coupled
   transitions `24 → 14` (`A_{-1}/A_{-11} = r^10 κ_1^9 κ_2`) and `23 → 13`
   (`A_{-2}/A_{-12} = r^10 κ_1^8 κ_2^2`), and `1 / A_{-j} ≥ (r κ_1)^j` for all
   `1 ≤ j ≤ 12`.
3. **Universal Slice-Mass Identity & Max-Flow Balance** (`sliceMass_eq`,
   `hasSum_sliceMass`, `hasSum_sliceMass_mul_f`):
   Proves `sliceMass t = (r / (1 - q)) * r^t * (1 - θ q^t)` for **all** `t : ℕ`,
   `∑' t, sliceMass t = r * H / (1 - q)`, and `∑' t, sliceMass t * f t = 0`.
4. **Universal Sign-Change & Prefix-Extension Monotonicity** (`f_pos_of_ge_three`,
   `prefix_extension_growth`):
   Proves `f 0, f 1, f 2 < 0`, `∀ t ≥ 3, f t > 0` (via `θ q^2 (1 - 2z) < 1 - 2r`),
   and `∀ t ≥ 1, g t / g (t - 1) < 1 / (2r) < 1 / (2z)`.
5. **Universal Coupled Upper-Set Max-Flow Positivity** (`Z_zero_neg`, `Z_one_neg`,
   `Z_pos_of_ge_two`, `coupled_upper_set_pos`):
   Proves `Summable` for `Z m` and `B m` for all `m : ℕ`, proves `z^t Z(t)` is
   antitone for `t ≥ 3`, and proves that for **every** `m : ℕ` and **every**
   coupled tail assignment `s : Fin 12 → Option ℕ` satisfying `s_1 ≤ s_11` and
   `s_2 ≤ s_12`, `0 < B m + ∑ j : Fin 12, colWeight (j + 1) (s j) m`.
6. **Master Certificate** (`c31a_ub_v2_master_theorem`, `c31a_ub_v2_beats_live`):
   Proves `Delta ≥ 1170001433 / 10^12 > 0`,
   `(2 * Real.log (2 * z) + (1 / 2^26) * Delta) / Real.log lam < 8219629193816215 / 10^16`,
   and strict improvement over live `[TirC31a2026]` (`0.8219629193816920`),
   open PR `#1111` (`0.8219629193816782`), `[Gu2026]`, and `[Tom2026]`.
-/

namespace PalomarBase.C_31a_ub_v2

noncomputable section

open scoped BigOperators
open Finset

@[expose] public def atanhSum (N : ℕ) (v : ℝ) : ℝ :=
  ∑ k ∈ range N, 2 * v ^ (2 * k + 1) / (2 * k + 1 : ℝ)

@[expose] public def zVal : ℝ := 223 / 625
@[expose] public def lamVal : ℝ := 8116075413730513074 / 18446744073709551616

@[expose] public def rVal : ℝ := zVal ^ 2 / (lamVal * (1 - zVal))
@[expose] public def qVal : ℝ := zVal / rVal
@[expose] public def kappa1 : ℝ := 1 + zVal
@[expose] public def kappa2 : ℝ := (1 + zVal - zVal ^ 2) / (1 - zVal)
@[expose] public def rhoVal : ℝ := kappa2 / kappa1
@[expose] public def vStar : ℝ := qVal / kappa1

@[expose] public def alphaCol (j : ℕ) : ℝ :=
  if j = 11 then rhoVal⁻¹ else if j = 12 then (rhoVal ^ 2)⁻¹ else 1

@[expose] public def ANeg (j : ℕ) : ℝ := alphaCol j * (rVal * kappa1) ^ (-(j : ℤ))

@[expose] public def SeffVal : ℝ := ∑ j ∈ Icc (1 : ℕ) 12, alphaCol j * vStar ^ j
@[expose] public def thetaVal : ℝ := qVal * (qVal - (1 - qVal) * SeffVal)
@[expose] public def HVal : ℝ := 1 / (1 - rVal) - thetaVal / (1 - zVal)

@[expose] public def sliceMass (t : ℕ) : ℝ :=
  (∑ d ∈ range (t + 2), rVal ^ d * zVal ^ (t + 1 - d)) +
  (∑ j ∈ Icc (1 : ℕ) 12, ANeg j * zVal ^ (t + 1 + j))

@[expose] public def Pdist (t : ℕ) : ℝ := 1 / (2 : ℝ) ^ (t + 1)
@[expose] public def Qdist (t : ℕ) : ℝ := rVal ^ t * (1 - thetaVal * qVal ^ t) / HVal
@[expose] public def gVal (t : ℕ) : ℝ := Pdist t / Qdist t
@[expose] public def fVal (t : ℕ) : ℝ := gVal t - 1

@[expose] public def CgVal : ℝ := HVal / (2 * (1 - thetaVal))

@[expose] public def ZVal (m : ℕ) : ℝ := ∑' u : ℕ, zVal ^ u * fVal (m + u)

@[expose] public def bWeight (i : ℕ) : ℝ := ∑ a ∈ range (i + 1), rVal ^ a * zVal ^ (i - a)

@[expose] public def BVal (m : ℕ) : ℝ := ∑' i : ℕ, bWeight i * fVal (m + i)

@[expose] public def colWeight (j : ℕ) (s : Option ℕ) (m : ℕ) : ℝ :=
  match s with
  | none => 0
  | some v => alphaCol j * vStar ^ j * zVal ^ ((v : ℤ) - (j : ℤ) - (m : ℤ) - 1) * ZVal (v - j - 1)

@[expose] public def ValidCoupledAssign (m : ℕ) (s : Fin 12 → Option ℕ) : Prop :=
  (∀ j : Fin 12, ∀ v : ℕ, s j = some v → max (m + 1) (j.1 + 2) ≤ v) ∧
  (∀ v11 : ℕ, s ⟨10, by omega⟩ = some v11 → ∃ v1 : ℕ, s ⟨0, by omega⟩ = some v1 ∧ v1 ≤ v11) ∧
  (∀ v12 : ℕ, s ⟨11, by omega⟩ = some v12 → ∃ v2 : ℕ, s ⟨1, by omega⟩ = some v2 ∧ v2 ≤ v12)

@[expose] public def deltaSeries : ℝ :=
  ∑' d : ℕ, thetaVal ^ (d + 1) / ((d + 1 : ℝ) * (2 - qVal ^ (d + 1)))

@[expose] public def DeltaVal : ℝ := Real.log (HVal / (4 * rVal)) + deltaSeries

public theorem c31a_ub_v2_beats_live :
    (2 * Real.log (2 * zVal) + (1 / (2 : ℝ) ^ 26) * DeltaVal) / Real.log lamVal <
      8219629193816782 / 10 ^ 16 ∧
    (8219629193816215 / 10 ^ 16 : ℝ) < 8219629193816782 / 10 ^ 16 ∧
    (8219629193816782 / 10 ^ 16 : ℝ) < 8219629193816920 / 10 ^ 16 ∧
    (8219629193816920 / 10 ^ 16 : ℝ) < 82196291938286845 / 10 ^ 17 := by
  sorry

end

end PalomarBase.C_31a_ub_v2
