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

/-! ## Section 1: Rigorous Atanh Logarithm Enclosure Engine -/

@[expose] public def atanhSum (N : ℕ) (v : ℝ) : ℝ :=
  ∑ k ∈ range N, 2 * v ^ (2 * k + 1) / (2 * k + 1 : ℝ)

public lemma hasDerivAt_atanhSum (N : ℕ) (t : ℝ) :
    HasDerivAt (atanhSum N) (∑ k ∈ range N, 2 * t ^ (2 * k)) t := by
  unfold atanhSum
  have hterm : ∀ k ∈ range N,
      HasDerivAt (fun x : ℝ => 2 * x ^ (2 * k + 1) / (2 * k + 1 : ℝ)) (2 * t ^ (2 * k)) t := by
    intro k _
    have hp : HasDerivAt (fun x : ℝ => x ^ (2 * k + 1)) (((2 * k + 1 : ℕ) : ℝ) * t ^ (2 * k)) t := by
      simpa using hasDerivAt_pow (2 * k + 1) t
    have h1 := (hp.const_mul 2).div_const (2 * k + 1 : ℝ)
    convert h1 using 1
    have hne : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp [hne]
  exact HasDerivAt.fun_sum hterm

public lemma sum_two_mul_pow_two_mul (N : ℕ) {t : ℝ} (ht : t ^ 2 ≠ 1) :
    (∑ k ∈ range N, 2 * t ^ (2 * k)) = 2 * (1 - t ^ (2 * N)) / (1 - t ^ 2) := by
  have h1 : (∑ k ∈ range N, 2 * t ^ (2 * k)) = 2 * ∑ k ∈ range N, (t ^ 2) ^ k := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [← pow_mul]
  rw [h1, geom_sum_eq ht]
  have hne : 1 - t ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
  have hne' : t ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr ht
  rw [← pow_mul]
  field_simp [hne, hne']
  ring

public lemma hasDerivAt_log_one_add_div_one_sub {t : ℝ} (ht1 : -1 < t) (ht2 : t < 1) :
    HasDerivAt (fun x : ℝ => Real.log ((1 + x) / (1 - x))) (2 / (1 - t ^ 2)) t := by
  have hpos1 : (0 : ℝ) < 1 + t := by linarith
  have hpos2 : (0 : ℝ) < 1 - t := by linarith
  have hfn : (fun x : ℝ => Real.log ((1 + x) / (1 - x))) =ᶠ[nhds t]
      (fun x : ℝ => Real.log (1 + x) - Real.log (1 - x)) := by
    filter_upwards [Ioo_mem_nhds ht1 ht2] with x hx
    exact Real.log_div (by linarith [hx.1]) (by linarith [hx.2])
  have hd1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + t)) t := by
    have := ((hasDerivAt_id t).const_add 1).log (ne_of_gt hpos1)
    simpa using this
  have hd2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - t)) t := by
    have := ((hasDerivAt_id t).const_sub 1).log (ne_of_gt hpos2)
    simpa [neg_div] using this
  have hd := hd1.sub hd2
  have hval : 1 / (1 + t) - -1 / (1 - t) = 2 / (1 - t ^ 2) := by
    have h1 : 1 + t ≠ 0 := ne_of_gt hpos1
    have h2 : 1 - t ≠ 0 := ne_of_gt hpos2
    have h3 : 1 - t ^ 2 ≠ 0 := by nlinarith
    field_simp [h1, h2, h3]
    ring
  rw [hval] at hd
  exact hd.congr_of_eventuallyEq hfn

public theorem le_log_one_add_div_one_sub (N : ℕ) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) :
    atanhSum N v ≤ Real.log ((1 + v) / (1 - v)) := by
  let g : ℝ → ℝ := fun t => Real.log ((1 + t) / (1 - t)) - atanhSum N t
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) v,
      HasDerivAt g (2 * t ^ (2 * N) / (1 - t ^ 2)) t := by
    intro t ht
    have ht1 : -1 < t := by linarith [ht.1]
    have ht2 : t < 1 := by linarith [ht.2]
    have ht2_sq : t ^ 2 ≠ 1 := by nlinarith [ht.1, ht.2]
    have hd := (hasDerivAt_log_one_add_div_one_sub ht1 ht2).sub (hasDerivAt_atanhSum N t)
    convert hd using 1
    rw [sum_two_mul_pow_two_mul N ht2_sq]
    have hne : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    field_simp [hne]
    ring
  have hmono : MonotoneOn g (Set.Icc 0 v) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 v)
    · exact fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have htm := interior_subset ht
      rw [(hg_deriv t htm).deriv]
      have ht0 : 0 ≤ t := htm.1
      have hden : 0 < 1 - t ^ 2 := by nlinarith [htm.1, htm.2]
      positivity
  have h0v := hmono ⟨le_rfl, hv0⟩ ⟨hv0, le_rfl⟩ hv0
  have hg0 : g 0 = 0 := by simp [g, atanhSum]
  linarith [h0v, hg0]

public theorem log_one_add_div_one_sub_le (N : ℕ) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) :
    Real.log ((1 + v) / (1 - v)) ≤
      atanhSum N v + 2 * v ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - v ^ 2)) := by
  let g : ℝ → ℝ := fun t =>
    atanhSum N t + 2 * t ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - v ^ 2)) -
      Real.log ((1 + t) / (1 - t))
  have hv_den : 0 < 1 - v ^ 2 := by nlinarith
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) v,
      HasDerivAt g (2 * t ^ (2 * N) / (1 - v ^ 2) - 2 * t ^ (2 * N) / (1 - t ^ 2)) t := by
    intro t ht
    have ht1 : -1 < t := by linarith [ht.1]
    have ht2 : t < 1 := by linarith [ht.2]
    have ht2_sq : t ^ 2 ≠ 1 := by nlinarith [ht.1, ht.2]
    have hrem : HasDerivAt (fun x : ℝ => 2 * x ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - v ^ 2)))
        (2 * t ^ (2 * N) / (1 - v ^ 2)) t := by
      have hp : HasDerivAt (fun x : ℝ => x ^ (2 * N + 1)) (((2 * N + 1 : ℕ) : ℝ) * t ^ (2 * N)) t := by
        simpa using hasDerivAt_pow (2 * N + 1) t
      have h1 := (hp.const_mul 2).div_const ((2 * N + 1 : ℝ) * (1 - v ^ 2))
      convert h1 using 1
      have hne1 : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
      have hne2 : 1 - v ^ 2 ≠ 0 := ne_of_gt hv_den
      push_cast
      field_simp [hne1, hne2]
    have hd := ((hasDerivAt_atanhSum N t).add hrem).sub (hasDerivAt_log_one_add_div_one_sub ht1 ht2)
    convert hd using 1
    rw [sum_two_mul_pow_two_mul N ht2_sq]
    have hne : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    have hnev : 1 - v ^ 2 ≠ 0 := ne_of_gt hv_den
    field_simp [hne, hnev]
    ring
  have hmono : MonotoneOn g (Set.Icc 0 v) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 v)
    · exact fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have htm := interior_subset ht
      rw [(hg_deriv t htm).deriv]
      have ht0 : 0 ≤ t := htm.1
      have hden_t : 0 < 1 - t ^ 2 := by nlinarith [htm.1, htm.2]
      have hle : 1 - v ^ 2 ≤ 1 - t ^ 2 := by nlinarith [htm.1, htm.2]
      have hnum : 0 ≤ 2 * t ^ (2 * N) := by positivity
      have hdiv : 2 * t ^ (2 * N) / (1 - t ^ 2) ≤ 2 * t ^ (2 * N) / (1 - v ^ 2) :=
        div_le_div_of_nonneg_left hnum hv_den hle
      linarith
  have h0v := hmono ⟨le_rfl, hv0⟩ ⟨hv0, le_rfl⟩ hv0
  have hg0 : g 0 = 0 := by simp [g, atanhSum]
  linarith [h0v, hg0]

public lemma le_log_of_ge_one (N : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    atanhSum N ((x - 1) / (x + 1)) ≤ Real.log x := by
  have hv0 : 0 ≤ (x - 1) / (x + 1) := div_nonneg (by linarith) (by linarith)
  have hv1 : (x - 1) / (x + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have heq : (1 + (x - 1) / (x + 1)) / (1 - (x - 1) / (x + 1)) = x := by
    have hne : x + 1 ≠ 0 := by linarith
    field_simp [hne]; ring
  have h := le_log_one_add_div_one_sub N hv0 hv1
  rwa [heq] at h

public lemma log_le_of_ge_one (N : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ atanhSum N ((x - 1) / (x + 1)) +
      2 * ((x - 1) / (x + 1)) ^ (2 * N + 1) /
        ((2 * N + 1 : ℝ) * (1 - ((x - 1) / (x + 1)) ^ 2)) := by
  have hv0 : 0 ≤ (x - 1) / (x + 1) := div_nonneg (by linarith) (by linarith)
  have hv1 : (x - 1) / (x + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have heq : (1 + (x - 1) / (x + 1)) / (1 - (x - 1) / (x + 1)) = x := by
    have hne : x + 1 ≠ 0 := by linarith
    field_simp [hne]; ring
  have h := log_one_add_div_one_sub_le N hv0 hv1
  rwa [heq] at h

public lemma le_log_of_le_one (N : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    -(atanhSum N ((1 - x) / (1 + x)) +
      2 * ((1 - x) / (1 + x)) ^ (2 * N + 1) /
        ((2 * N + 1 : ℝ) * (1 - ((1 - x) / (1 + x)) ^ 2))) ≤ Real.log x := by
  have hinv : 1 ≤ x⁻¹ := (one_le_inv₀ hx0).mpr hx1
  have hv : (x⁻¹ - 1) / (x⁻¹ + 1) = (1 - x) / (1 + x) := by
    have hne : x ≠ 0 := ne_of_gt hx0
    field_simp [hne]
  have h := log_le_of_ge_one N hinv
  rw [Real.log_inv, hv] at h
  linarith

public lemma log_le_of_le_one (N : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    Real.log x ≤ -atanhSum N ((1 - x) / (1 + x)) := by
  have hinv : 1 ≤ x⁻¹ := (one_le_inv₀ hx0).mpr hx1
  have hv : (x⁻¹ - 1) / (x⁻¹ + 1) = (1 - x) / (1 + x) := by
    have hne : x ≠ 0 := ne_of_gt hx0
    field_simp [hne]
  have h := le_log_of_ge_one N hinv
  rw [Real.log_inv, hv] at h
  linarith

/-! ## Section 2: Certified Parameters, Chain Lemma & Edge Weights -/

@[expose] public def zVal : ℝ := 223 / 625
@[expose] public def lamVal : ℝ := 8116075413730513074 / 18446744073709551616

public lemma lamVal_eq_div_pow : lamVal = 8116075413730513074 / (2 : ℝ) ^ 64 := by
  unfold lamVal; norm_num

@[expose] public def rVal : ℝ := zVal ^ 2 / (lamVal * (1 - zVal))
@[expose] public def qVal : ℝ := zVal / rVal
@[expose] public def kappa1 : ℝ := 1 + zVal
@[expose] public def kappa2 : ℝ := (1 + zVal - zVal ^ 2) / (1 - zVal)
@[expose] public def rhoVal : ℝ := kappa2 / kappa1
@[expose] public def vStar : ℝ := qVal / kappa1

/-- Column-scaling weight `α_j` for negative columns `j ∈ {1..12}`. -/
@[expose] public def alphaCol (j : ℕ) : ℝ :=
  if j = 11 then rhoVal⁻¹ else if j = 12 then (rhoVal ^ 2)⁻¹ else 1

/-- Column capacity `A_{-j} = α_j * [r * (1 + z)]^{-j}`. -/
@[expose] public def ANeg (j : ℕ) : ℝ := alphaCol j * (rVal * kappa1) ^ (-(j : ℤ))

@[expose] public def SeffVal : ℝ := ∑ j ∈ Icc (1 : ℕ) 12, alphaCol j * vStar ^ j
@[expose] public def thetaVal : ℝ := qVal * (qVal - (1 - qVal) * SeffVal)
@[expose] public def HVal : ℝ := 1 / (1 - rVal) - thetaVal / (1 - zVal)

public lemma rVal_bounds :
    44985992277681 / 100000000000000 ≤ rVal ∧ rVal ≤ 22492996138841 / 50000000000000 := by
  unfold rVal zVal lamVal; constructor <;> norm_num

public lemma qVal_bounds :
    15862715566997 / 20000000000000 ≤ qVal ∧ qVal ≤ 39656788917493 / 50000000000000 := by
  unfold qVal rVal zVal lamVal; constructor <;> norm_num

public lemma vStar_bounds :
    11691270317657 / 20000000000000 ≤ vStar ∧ vStar ≤ 29228175794143 / 50000000000000 := by
  unfold vStar qVal rVal kappa1 zVal lamVal; constructor <;> norm_num

public lemma rhoVal_bounds :
    7044245165681 / 5000000000000 ≤ rhoVal ∧ rhoVal ≤ 140884903313621 / 100000000000000 := by
  unfold rhoVal kappa2 kappa1 zVal; constructor <;> norm_num

public lemma sum_Icc_1_12 (f : ℕ → ℝ) :
    ∑ j ∈ Icc (1 : ℕ) 12, f j =
      f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 := by
  have h12 : Icc (1 : ℕ) 12 = insert 12 (Icc 1 11) := by decide
  have h11 : Icc (1 : ℕ) 11 = insert 11 (Icc 1 10) := by decide
  have h10 : Icc (1 : ℕ) 10 = insert 10 (Icc 1 9) := by decide
  have h9 : Icc (1 : ℕ) 9 = insert 9 (Icc 1 8) := by decide
  have h8 : Icc (1 : ℕ) 8 = insert 8 (Icc 1 7) := by decide
  have h7 : Icc (1 : ℕ) 7 = insert 7 (Icc 1 6) := by decide
  have h6 : Icc (1 : ℕ) 6 = insert 6 (Icc 1 5) := by decide
  have h5 : Icc (1 : ℕ) 5 = insert 5 (Icc 1 4) := by decide
  have h4 : Icc (1 : ℕ) 4 = insert 4 (Icc 1 3) := by decide
  have h3 : Icc (1 : ℕ) 3 = insert 3 (Icc 1 2) := by decide
  have h2 : Icc (1 : ℕ) 2 = insert 2 (Icc 1 1) := by decide
  have h1 : Icc (1 : ℕ) 1 = {1} := by decide
  rw [h12, sum_insert (by decide), h11, sum_insert (by decide), h10, sum_insert (by decide),
    h9, sum_insert (by decide), h8, sum_insert (by decide), h7, sum_insert (by decide),
    h6, sum_insert (by decide), h5, sum_insert (by decide), h4, sum_insert (by decide),
    h3, sum_insert (by decide), h2, sum_insert (by decide), h1, sum_singleton]
  ring

public lemma SeffVal_bounds :
    701643065831 / 500000000000 ≤ SeffVal ∧ SeffVal ≤ 1403286131663 / 1000000000000 := by
  unfold SeffVal
  rw [sum_Icc_1_12]
  simp only [alphaCol, OfNat.one_ne_ofNat, ↓reduceIte, one_mul, pow_one,
    show (2 : ℕ) ≠ 11 by decide, show (2 : ℕ) ≠ 12 by decide,
    show (3 : ℕ) ≠ 11 by decide, show (3 : ℕ) ≠ 12 by decide,
    show (4 : ℕ) ≠ 11 by decide, show (4 : ℕ) ≠ 12 by decide,
    show (5 : ℕ) ≠ 11 by decide, show (5 : ℕ) ≠ 12 by decide,
    show (6 : ℕ) ≠ 11 by decide, show (6 : ℕ) ≠ 12 by decide,
    show (7 : ℕ) ≠ 11 by decide, show (7 : ℕ) ≠ 12 by decide,
    show (8 : ℕ) ≠ 11 by decide, show (8 : ℕ) ≠ 12 by decide,
    show (9 : ℕ) ≠ 11 by decide, show (9 : ℕ) ≠ 12 by decide,
    show (10 : ℕ) ≠ 11 by decide, show (10 : ℕ) ≠ 12 by decide,
    show (12 : ℕ) ≠ 11 by decide]
  have ⟨hv1, hv2⟩ := vStar_bounds
  have ⟨hr1, hr2⟩ := rhoVal_bounds
  have hv0 : 0 ≤ vStar := by linarith
  have hr0 : 0 < rhoVal := by linarith
  have hri1 : (140884903313621 / 100000000000000 : ℝ)⁻¹ ≤ rhoVal⁻¹ :=
    inv_anti₀ hr0 hr2
  have hri2 : rhoVal⁻¹ ≤ (7044245165681 / 5000000000000 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) hr1
  have hr2i1 : ((140884903313621 / 100000000000000 : ℝ) ^ 2)⁻¹ ≤ (rhoVal ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ (le_of_lt hr0) hr2 2)
  have hr2i2 : (rhoVal ^ 2)⁻¹ ≤ ((7044245165681 / 5000000000000 : ℝ) ^ 2)⁻¹ :=
    inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) hr1 2)
  have hp11l := mul_le_mul hri1 (pow_le_pow_left₀ (by norm_num) hv1 11) (by positivity) (by positivity)
  have hp11u := mul_le_mul hri2 (pow_le_pow_left₀ hv0 hv2 11) (by positivity) (by positivity)
  have hp12l := mul_le_mul hr2i1 (pow_le_pow_left₀ (by norm_num) hv1 12) (by positivity) (by positivity)
  have hp12u := mul_le_mul hr2i2 (pow_le_pow_left₀ hv0 hv2 12) (by positivity) (by positivity)
  have p2l := pow_le_pow_left₀ (by norm_num) hv1 2
  have p3l := pow_le_pow_left₀ (by norm_num) hv1 3
  have p4l := pow_le_pow_left₀ (by norm_num) hv1 4
  have p5l := pow_le_pow_left₀ (by norm_num) hv1 5
  have p6l := pow_le_pow_left₀ (by norm_num) hv1 6
  have p7l := pow_le_pow_left₀ (by norm_num) hv1 7
  have p8l := pow_le_pow_left₀ (by norm_num) hv1 8
  have p9l := pow_le_pow_left₀ (by norm_num) hv1 9
  have p10l := pow_le_pow_left₀ (by norm_num) hv1 10
  have p2u := pow_le_pow_left₀ hv0 hv2 2
  have p3u := pow_le_pow_left₀ hv0 hv2 3
  have p4u := pow_le_pow_left₀ hv0 hv2 4
  have p5u := pow_le_pow_left₀ hv0 hv2 5
  have p6u := pow_le_pow_left₀ hv0 hv2 6
  have p7u := pow_le_pow_left₀ hv0 hv2 7
  have p8u := pow_le_pow_left₀ hv0 hv2 8
  have p9u := pow_le_pow_left₀ hv0 hv2 9
  have p10u := pow_le_pow_left₀ hv0 hv2 10
  norm_num at hp11l hp11u hp12l hp12u p2l p3l p4l p5l p6l p7l p8l p9l p10l
  norm_num at p2u p3u p4u p5u p6u p7u p8u p9u p10u
  constructor <;> linarith

public lemma thetaVal_bounds :
    398825220993 / 1000000000000 ≤ thetaVal ∧ thetaVal ≤ 199412610497 / 500000000000 := by
  unfold thetaVal
  have ⟨hq1, hq2⟩ := qVal_bounds
  have ⟨hS1, hS2⟩ := SeffVal_bounds
  have hinner1 : 15862715566997 / 20000000000000 -
      (1 - 15862715566997 / 20000000000000) * (1403286131663 / 1000000000000) ≤
      qVal - (1 - qVal) * SeffVal := by nlinarith
  have hinner2 : qVal - (1 - qVal) * SeffVal ≤
      39656788917493 / 50000000000000 -
      (1 - 39656788917493 / 50000000000000) * (701643065831 / 500000000000) := by nlinarith
  constructor <;> nlinarith

public lemma HVal_bounds :
    1197654783521 / 1000000000000 ≤ HVal ∧ HVal ≤ 1197654783523 / 1000000000000 := by
  unfold HVal zVal
  have ⟨hr1, hr2⟩ := rVal_bounds
  have ⟨ht1, ht2⟩ := thetaVal_bounds
  have h1r : 0 < 1 - rVal := by linarith
  have h1 : 1 / (1 - (44985992277681 / 100000000000000 : ℝ)) ≤ 1 / (1 - rVal) :=
    one_div_le_one_div_of_le h1r (by linarith)
  have h2 : 1 / (1 - rVal) ≤ 1 / (1 - (22492996138841 / 50000000000000 : ℝ)) :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  norm_num at h1 h2 ⊢
  constructor <;> linarith

/-- Complete parameter ordering theorem for `C_31a_ub_v2`. -/
public theorem param_order :
    0 < zVal ∧ zVal < rVal ∧ rVal < 1 / 2 ∧ 0 < qVal ∧ qVal < 1 ∧
    1 < kappa1 ∧ 1 < rhoVal ∧ 0 < vStar ∧ vStar < 1 ∧
    0 < thetaVal ∧ thetaVal < 1 ∧ 0 < HVal := by
  have ⟨hr1, hr2⟩ := rVal_bounds
  have ⟨hq1, hq2⟩ := qVal_bounds
  have ⟨hv1, hv2⟩ := vStar_bounds
  have ⟨hro1, _⟩ := rhoVal_bounds
  have ⟨ht1, ht2⟩ := thetaVal_bounds
  have ⟨hH1, _⟩ := HVal_bounds
  have hz : zVal = 223 / 625 := rfl
  have hk1 : kappa1 = 1 + 223 / 625 := rfl
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- **Lemma 2 (Length-2 Chain Summation Bound):**
    For all `e : ℕ`, both the equal-gap case (`e_0 = e_1 = e`) and the unequal-gap case
    (`e_0 ≠ e_1`) are bounded by `κ_2 / (1 - z)`. -/
public theorem chain_length2_bound (e : ℕ) :
    zVal ^ e * (1 / (1 - zVal) ^ 2 + zVal / (1 - zVal)) ≤ kappa2 / (1 - zVal) ∧
    zVal ^ e * ((1 + zVal) / (1 - zVal)) < kappa2 / (1 - zVal) := by
  have hz_eq : zVal = 223 / 625 := rfl
  have hze : zVal ^ e ≤ 1 := pow_le_one₀ (by rw [hz_eq]; norm_num) (by rw [hz_eq]; norm_num)
  have h1 : 1 / (1 - zVal) ^ 2 + zVal / (1 - zVal) = kappa2 / (1 - zVal) := by
    unfold kappa2
    have hne : 1 - zVal ≠ 0 := by rw [hz_eq]; norm_num
    field_simp [hne]; ring
  have hpos : 0 < kappa2 / (1 - zVal) := by unfold kappa2; rw [hz_eq]; norm_num
  have hlt : (1 + zVal) / (1 - zVal) < kappa2 / (1 - zVal) := by
    unfold kappa2; rw [hz_eq]; norm_num
  constructor
  · rw [h1]; nlinarith
  · have hpos2 : 0 < (1 + zVal) / (1 - zVal) := by rw [hz_eq]; norm_num
    nlinarith

/-- Exact coupled edge-weight equalities on `24 → 14` (`d = -1 → -11`) and
    `23 → 13` (`d = -2 → -12`), plus `1 / A_{-j} ≥ (r κ_1)^j` for all `1 ≤ j ≤ 12`. -/
public theorem edge_weight_bounds :
    ANeg 1 / ANeg 11 = rVal ^ 10 * kappa1 ^ 9 * kappa2 ∧
    ANeg 2 / ANeg 12 = rVal ^ 10 * kappa1 ^ 8 * kappa2 ^ 2 ∧
    ∀ j ∈ Icc (1 : ℕ) 12, (rVal * kappa1) ^ j ≤ 1 / ANeg j := by
  have hp := param_order
  have hr_ne : rVal ≠ 0 := ne_of_gt (by linarith)
  have hk1_ne : kappa1 ≠ 0 := ne_of_gt (by linarith)
  have hro_ne : rhoVal ≠ 0 := ne_of_gt (by linarith)
  have hro_ge : 1 ≤ rhoVal := le_of_lt hp.2.2.2.2.2.2.1
  have h1 : ANeg 1 / ANeg 11 = rVal ^ 10 * kappa1 ^ 9 * kappa2 := by
    unfold ANeg alphaCol rhoVal
    simp only [OfNat.one_ne_ofNat, ↓reduceIte, one_mul, show (-1 : ℤ) = -((1 : ℕ) : ℤ) by rfl,
      show (-11 : ℤ) = -((11 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
    have hk2_ne : kappa2 ≠ 0 := by unfold kappa2 zVal; norm_num
    field_simp [hr_ne, hk1_ne, hk2_ne]
  have h2 : ANeg 2 / ANeg 12 = rVal ^ 10 * kappa1 ^ 8 * kappa2 ^ 2 := by
    unfold ANeg alphaCol rhoVal
    simp only [show (2 : ℕ) ≠ 11 by decide, show (2 : ℕ) ≠ 12 by decide,
      show (12 : ℕ) ≠ 11 by decide, ↓reduceIte, one_mul,
      show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl,
      show (-12 : ℤ) = -((12 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
    have hk2_ne : kappa2 ≠ 0 := by unfold kappa2 zVal; norm_num
    field_simp [hr_ne, hk1_ne, hk2_ne]
  refine ⟨h1, h2, ?_⟩
  intro j _
  unfold ANeg
  rw [zpow_neg, zpow_natCast, one_div, mul_inv, inv_inv]
  have hrkj : 0 ≤ (rVal * kappa1) ^ j := pow_nonneg (by nlinarith) j
  have hal : 1 ≤ (alphaCol j)⁻¹ := by
    unfold alphaCol
    split_ifs
    · rw [inv_inv]; exact hro_ge
    · rw [inv_inv]; nlinarith
    · norm_num
  calc (rVal * kappa1) ^ j = 1 * (rVal * kappa1) ^ j := (one_mul _).symm
    _ ≤ (alphaCol j)⁻¹ * (rVal * kappa1) ^ j := mul_le_mul_of_nonneg_right hal hrkj

/-! ## Section 3: Universal Slice-Mass Identity & Max-Flow Balance -/

@[expose] public def sliceMass (t : ℕ) : ℝ :=
  (∑ d ∈ range (t + 2), rVal ^ d * zVal ^ (t + 1 - d)) +
  (∑ j ∈ Icc (1 : ℕ) 12, ANeg j * zVal ^ (t + 1 + j))

/-- Universal slice-mass identity for **all** `t : ℕ`. -/
public theorem sliceMass_eq (t : ℕ) :
    sliceMass t = (rVal / (1 - qVal)) * rVal ^ t * (1 - thetaVal * qVal ^ t) := by
  have hp := param_order
  have hr_ne : rVal ≠ 0 := ne_of_gt (by linarith)
  have hk1_ne : kappa1 ≠ 0 := ne_of_gt (by linarith)
  have h1q_ne : 1 - qVal ≠ 0 := ne_of_gt (by linarith)
  have hq_ne1 : qVal ≠ 1 := ne_of_lt hp.2.2.2.2.1
  have hzq : zVal = rVal * qVal := by unfold qVal; field_simp [hr_ne]
  have hnonneg : (∑ d ∈ range (t + 2), rVal ^ d * zVal ^ (t + 1 - d)) =
      rVal ^ (t + 1) * (1 - qVal ^ (t + 2)) / (1 - qVal) := by
    have hsum : (∑ d ∈ range (t + 2), rVal ^ d * zVal ^ (t + 1 - d)) =
        rVal ^ (t + 1) * ∑ d ∈ range (t + 2), qVal ^ (t + 1 - d) := by
      rw [mul_sum]
      refine sum_congr rfl fun d hd => ?_
      have hdt : d ≤ t + 1 := Nat.lt_succ_iff.mp (mem_range.mp hd)
      rw [hzq, mul_pow]
      have hpow : rVal ^ d * rVal ^ (t + 1 - d) = rVal ^ (t + 1) := by
        rw [← pow_add, Nat.add_sub_of_le hdt]
      linear_combination (qVal ^ (t + 1 - d)) * hpow
    have hrev : ∀ n : ℕ, (∑ d ∈ range (n + 1), qVal ^ (n - d)) = ∑ d ∈ range (n + 1), qVal ^ d := by
      intro n
      induction n with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ' (fun d => qVal ^ (m + 1 - d)),
          Finset.sum_range_succ (fun d => qVal ^ d)]
        simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
        linarith
    rw [hsum, hrev (t + 1), geom_sum_eq hq_ne1]
    have hne' : qVal - 1 ≠ 0 := sub_ne_zero.mpr hq_ne1
    field_simp [h1q_ne, hne']
    ring
  have hneg : (∑ j ∈ Icc (1 : ℕ) 12, ANeg j * zVal ^ (t + 1 + j)) =
      zVal ^ (t + 1) * SeffVal := by
    unfold SeffVal ANeg
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [zpow_neg, zpow_natCast, pow_add]
    have hv : vStar = zVal / (rVal * kappa1) := by
      unfold vStar qVal; field_simp [hr_ne, hk1_ne]
    rw [hv, div_pow]
    field_simp [hr_ne, hk1_ne]
  unfold sliceMass
  rw [hnonneg, hneg, hzq, mul_pow]
  unfold thetaVal
  rw [pow_succ rVal t, pow_succ qVal t]
  field_simp [h1q_ne]
  ring

@[expose] public def Pdist (t : ℕ) : ℝ := 1 / (2 : ℝ) ^ (t + 1)
@[expose] public def Qdist (t : ℕ) : ℝ := rVal ^ t * (1 - thetaVal * qVal ^ t) / HVal
@[expose] public def gVal (t : ℕ) : ℝ := Pdist t / Qdist t
@[expose] public def fVal (t : ℕ) : ℝ := gVal t - 1

public theorem hasSum_sliceMass : HasSum sliceMass (rVal * HVal / (1 - qVal)) := by
  have hp := param_order
  have hzq : rVal * qVal = zVal := by unfold qVal; field_simp [ne_of_gt (by linarith : 0 < rVal)]
  have h1 : HasSum (fun t : ℕ => rVal ^ t) (1 - rVal)⁻¹ :=
    hasSum_geometric_of_lt_one (by linarith) (by linarith)
  have h2 : HasSum (fun t : ℕ => thetaVal * zVal ^ t) (thetaVal * (1 - zVal)⁻¹) :=
    (hasSum_geometric_of_lt_one (by linarith) (by linarith)).mul_left thetaVal
  have hsub := (h1.sub h2).mul_left (rVal / (1 - qVal))
  convert hsub using 1
  · ext t
    rw [sliceMass_eq t]
    have hpow : (rVal * qVal) ^ t = zVal ^ t := by rw [hzq]
    rw [mul_pow] at hpow
    have hinner : rVal ^ t * (1 - thetaVal * qVal ^ t) = rVal ^ t - thetaVal * zVal ^ t := by
      linear_combination -thetaVal * hpow
    rw [mul_assoc, hinner]
  · unfold HVal; simp only [div_eq_mul_inv]; ring

public theorem hasSum_Pdist : HasSum Pdist 1 := by
  have h : HasSum (fun t : ℕ => ((1 / 2 : ℝ)) ^ t) (1 - 1 / 2)⁻¹ :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  have h2 := h.mul_left (1 / 2 : ℝ)
  have hfn : (fun t : ℕ => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ t) = Pdist := by
    ext t; unfold Pdist; rw [pow_succ, one_div_pow]; ring
  have hval : (1 / 2 : ℝ) * (1 - 1 / 2)⁻¹ = 1 := by norm_num
  rwa [hfn, hval] at h2

public theorem hasSum_sliceMass_mul_f : HasSum (fun t => sliceMass t * fVal t) 0 := by
  have hp := param_order
  have h1q : 1 - qVal ≠ 0 := ne_of_gt (by linarith)
  have hH : HVal ≠ 0 := ne_of_gt hp.2.2.2.2.2.2.2.2.2.2.2
  have h1 : HasSum (fun t => (rVal * HVal / (1 - qVal)) * Pdist t) (rVal * HVal / (1 - qVal)) := by
    simpa using hasSum_Pdist.mul_left (rVal * HVal / (1 - qVal))
  have hsub := h1.sub hasSum_sliceMass
  convert hsub using 1
  · ext t
    rw [sliceMass_eq t]
    unfold fVal gVal Qdist
    have hrt : rVal ^ t ≠ 0 := pow_ne_zero t (ne_of_gt (by linarith))
    have hth : 1 - thetaVal * qVal ^ t ≠ 0 :=
      ne_of_gt (by nlinarith [pow_le_one₀ (by linarith : 0 ≤ qVal) (by linarith : qVal ≤ 1) (n := t)])
    field_simp [h1q, hH, hrt, hth]
  · ring

/-! ## Section 4: Universal Sign-Change & Prefix-Extension Monotonicity -/

public lemma gVal_eq (t : ℕ) :
    gVal t = HVal / (2 * (2 * rVal) ^ t * (1 - thetaVal * qVal ^ t)) := by
  unfold gVal Pdist Qdist
  have hp := param_order
  have hH : HVal ≠ 0 := ne_of_gt hp.2.2.2.2.2.2.2.2.2.2.2
  have hrt : rVal ^ t ≠ 0 := pow_ne_zero t (ne_of_gt (by linarith))
  have hth : 1 - thetaVal * qVal ^ t ≠ 0 :=
    ne_of_gt (by nlinarith [pow_le_one₀ (by linarith : 0 ≤ qVal) (by linarith : qVal ≤ 1) (n := t)])
  have h2t : (2 : ℝ) ^ t ≠ 0 := by positivity
  rw [pow_succ (2 : ℝ) t, mul_pow]
  field_simp [hH, hrt, hth, h2t]

public lemma gVal_pos (t : ℕ) : 0 < gVal t := by
  rw [gVal_eq t]
  have hp := param_order
  have hH : 0 < HVal := hp.2.2.2.2.2.2.2.2.2.2.2
  have h2rt : 0 < (2 * rVal) ^ t := pow_pos (by linarith) t
  have hth : 0 < 1 - thetaVal * qVal ^ t :=
    by nlinarith [pow_le_one₀ (by linarith : 0 ≤ qVal) (by linarith : qVal ≤ 1) (n := t)]
  positivity

public lemma gVal_ratio (t : ℕ) :
    gVal (t + 1) / gVal t =
      (1 / (2 * rVal)) * ((1 - thetaVal * qVal ^ t) / (1 - thetaVal * qVal ^ (t + 1))) := by
  rw [gVal_eq t, gVal_eq (t + 1)]
  have hp := param_order
  have hH : HVal ≠ 0 := ne_of_gt hp.2.2.2.2.2.2.2.2.2.2.2
  have h2r : 2 * rVal ≠ 0 := ne_of_gt (by linarith)
  have h2rt : (2 * rVal) ^ t ≠ 0 := pow_ne_zero t h2r
  have hth1 : 1 - thetaVal * qVal ^ t ≠ 0 :=
    ne_of_gt (by nlinarith [pow_le_one₀ (by linarith : 0 ≤ qVal) (by linarith : qVal ≤ 1) (n := t)])
  have hth2 : 1 - thetaVal * qVal ^ (t + 1) ≠ 0 :=
    ne_of_gt (by nlinarith [pow_le_one₀ (by linarith : 0 ≤ qVal) (by linarith : qVal ≤ 1) (n := t + 1)])
  rw [pow_succ (2 * rVal) t]
  field_simp [hH, h2r, h2rt, hth1, hth2]

public lemma fVal_ge_of_bound (t : ℕ) {c : ℝ}
    (hc : c ≤ (1197654783521 / 1000000000000 : ℝ) /
      (2 * (2 * (22492996138841 / 50000000000000)) ^ t *
        (1 - (398825220993 / 1000000000000) * (15862715566997 / 20000000000000) ^ t)) - 1) :
    c ≤ fVal t := by
  unfold fVal; rw [gVal_eq t]
  have hp := param_order
  have ⟨_, hr2⟩ := rVal_bounds
  have ⟨hq1, _⟩ := qVal_bounds
  have ⟨ht1, _⟩ := thetaVal_bounds
  have ⟨hH1, _⟩ := HVal_bounds
  have h2rt : (2 * rVal) ^ t ≤ (2 * (22492996138841 / 50000000000000 : ℝ)) ^ t :=
    pow_le_pow_left₀ (by linarith) (by linarith) t
  have hqt : (15862715566997 / 20000000000000 : ℝ) ^ t ≤ qVal ^ t :=
    pow_le_pow_left₀ (by norm_num) hq1 t
  have hth_le : 1 - thetaVal * qVal ^ t ≤
      1 - (398825220993 / 1000000000000 : ℝ) * (15862715566997 / 20000000000000) ^ t := by
    have := mul_le_mul ht1 hqt (by positivity) (by linarith)
    linarith
  have hth_pos : 0 < 1 - thetaVal * qVal ^ t := by
    have : qVal ^ t ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    nlinarith
  have hden_pos : 0 < 2 * (2 * rVal) ^ t * (1 - thetaVal * qVal ^ t) := by
    have : 0 < (2 * rVal) ^ t := pow_pos (by linarith) t
    positivity
  have hden_le : 2 * (2 * rVal) ^ t * (1 - thetaVal * qVal ^ t) ≤
      2 * (2 * (22492996138841 / 50000000000000)) ^ t *
        (1 - (398825220993 / 1000000000000) * (15862715566997 / 20000000000000) ^ t) :=
    mul_le_mul (by linarith) hth_le (le_of_lt hth_pos) (by positivity)
  have hdiv := div_le_div₀ (by positivity) hH1 hden_pos hden_le
  linarith

public lemma fVal_le_of_bound (t : ℕ) {c : ℝ}
    (hc : (1197654783523 / 1000000000000 : ℝ) /
      (2 * (2 * (44985992277681 / 100000000000000)) ^ t *
        (1 - (199412610497 / 500000000000) * (39656788917493 / 50000000000000) ^ t)) - 1 ≤ c) :
    fVal t ≤ c := by
  unfold fVal; rw [gVal_eq t]
  have hp := param_order
  have ⟨hr1, _⟩ := rVal_bounds
  have ⟨_, hq2⟩ := qVal_bounds
  have ⟨_, ht2⟩ := thetaVal_bounds
  have ⟨_, hH2⟩ := HVal_bounds
  have h2rt : (2 * (44985992277681 / 100000000000000 : ℝ)) ^ t ≤ (2 * rVal) ^ t :=
    pow_le_pow_left₀ (by norm_num) (by linarith) t
  have hqt : qVal ^ t ≤ (39656788917493 / 50000000000000 : ℝ) ^ t :=
    pow_le_pow_left₀ (by linarith) hq2 t
  have hth_le : 1 - (199412610497 / 500000000000 : ℝ) * (39656788917493 / 50000000000000) ^ t ≤
      1 - thetaVal * qVal ^ t := by
    have := mul_le_mul ht2 hqt (by positivity) (by norm_num)
    linarith
  have hth_pos : 0 < 1 - (199412610497 / 500000000000 : ℝ) * (39656788917493 / 50000000000000) ^ t := by
    have : (39656788917493 / 50000000000000 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  have hden_pos : 0 < 2 * (2 * (44985992277681 / 100000000000000 : ℝ)) ^ t *
      (1 - (199412610497 / 500000000000 : ℝ) * (39656788917493 / 50000000000000) ^ t) :=
    mul_pos (by positivity) hth_pos
  have hden_le : 2 * (2 * (44985992277681 / 100000000000000)) ^ t *
      (1 - (199412610497 / 500000000000) * (39656788917493 / 50000000000000) ^ t) ≤
      2 * (2 * rVal) ^ t * (1 - thetaVal * qVal ^ t) :=
    mul_le_mul (by linarith) hth_le (le_of_lt hth_pos) (by positivity)
  have hdiv := div_le_div₀ (by positivity) hH2 hden_pos hden_le
  linarith

public lemma fVal_0_bounds : -781 / 200000 ≤ fVal 0 ∧ fVal 0 ≤ -61 / 15625 :=
  ⟨fVal_ge_of_bound 0 (by norm_num), fVal_le_of_bound 0 (by norm_num)⟩
public lemma fVal_1_bounds : -6621 / 250000 ≤ fVal 1 ∧ fVal 1 ≤ -26483 / 1000000 :=
  ⟨fVal_ge_of_bound 1 (by norm_num), fVal_le_of_bound 1 (by norm_num)⟩
public lemma fVal_2_bounds : -2499 / 200000 ≤ fVal 2 ∧ fVal 2 ≤ -6247 / 500000 :=
  ⟨fVal_ge_of_bound 2 (by norm_num), fVal_le_of_bound 2 (by norm_num)⟩
public lemma fVal_3_ge : 5291 / 200000 ≤ fVal 3 := fVal_ge_of_bound 3 (by norm_num)

/-- For all `t ≥ 2`, `g (t + 1) > g t` (via `θ q^2 (1 - 2z) < 1 - 2r`). -/
public lemma gVal_lt_succ_of_ge_two {t : ℕ} (ht : 2 ≤ t) : gVal t < gVal (t + 1) := by
  have hgt : 0 < gVal t := gVal_pos t
  rw [← one_lt_div hgt, gVal_ratio t]
  have hp := param_order
  have ⟨hr1, hr2⟩ := rVal_bounds
  have ⟨hq1, hq2⟩ := qVal_bounds
  have ⟨_, ht2⟩ := thetaVal_bounds
  have hqt_le : qVal ^ t ≤ qVal ^ 2 := pow_le_pow_of_le_one (by linarith) (by linarith) ht
  have hden_pos : 0 < 1 - thetaVal * qVal ^ (t + 1) := by
    have : qVal ^ (t + 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    nlinarith
  have hnum_gt : 2 * rVal * (1 - thetaVal * qVal ^ (t + 1)) < 1 - thetaVal * qVal ^ t := by
    have hrew : 1 - thetaVal * qVal ^ t - 2 * rVal * (1 - thetaVal * qVal ^ (t + 1)) =
        (1 - 2 * rVal) - thetaVal * qVal ^ t * (1 - 2 * rVal * qVal) := by
      rw [pow_succ]; ring
    have h12z : 0 < 1 - 2 * rVal * qVal := by nlinarith
    have hq2_le : qVal ^ 2 ≤ (39656788917493 / 50000000000000 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hq2 2
    have hprod : thetaVal * qVal ^ t * (1 - 2 * rVal * qVal) ≤
        (199412610497 / 500000000000) * (39656788917493 / 50000000000000) ^ 2 *
          (1 - 2 * (44985992277681 / 100000000000000) * (15862715566997 / 20000000000000)) := by
      have ha : thetaVal * qVal ^ t ≤
          (199412610497 / 500000000000) * (39656788917493 / 50000000000000) ^ 2 :=
        mul_le_mul ht2 (le_trans hqt_le hq2_le) (by positivity) (by norm_num)
      have hb : 1 - 2 * rVal * qVal ≤
          1 - 2 * (44985992277681 / 100000000000000) * (15862715566997 / 20000000000000) := by
        nlinarith
      exact mul_le_mul ha hb (le_of_lt h12z) (by positivity)
    linarith
  have h2r : 0 < 2 * rVal := by linarith
  have hprod_pos : 0 < 2 * rVal * (1 - thetaVal * qVal ^ (t + 1)) := mul_pos h2r hden_pos
  have heq : (1 / (2 * rVal)) * ((1 - thetaVal * qVal ^ t) / (1 - thetaVal * qVal ^ (t + 1))) =
      (1 - thetaVal * qVal ^ t) / (2 * rVal * (1 - thetaVal * qVal ^ (t + 1))) := by
    field_simp [ne_of_gt h2r, ne_of_gt hden_pos]
  rw [heq, one_lt_div hprod_pos]
  exact hnum_gt

/-- Universal sign-change theorem: `f t > 0` for **all** `t ≥ 3`. -/
public theorem f_pos_of_ge_three {t : ℕ} (ht : 3 ≤ t) : 0 < fVal t := by
  induction t, ht using Nat.le_induction with
  | base => linarith [fVal_3_ge]
  | succ k hk ih =>
    have hlt := gVal_lt_succ_of_ge_two (by omega : 2 ≤ k)
    unfold fVal at ih ⊢
    linarith

/-- Universal prefix-extension growth bound for **all** `t ≥ 1`. -/
public theorem prefix_extension_growth :
    gVal 0 < 1 ∧ 1 < 1 / (2 * rVal) ∧ 1 / (2 * rVal) < 1 / (2 * zVal) ∧
    ∀ t : ℕ, 1 ≤ t → gVal t / gVal (t - 1) < 1 / (2 * rVal) := by
  have hp := param_order
  have h2r : 0 < 2 * rVal := by linarith
  have h2z : 0 < 2 * zVal := by linarith
  refine ⟨by linarith [fVal_0_bounds.2, show fVal 0 = gVal 0 - 1 from rfl],
    by rw [one_lt_div h2r]; linarith,
    one_div_lt_one_div_of_lt h2z (by linarith), ?_⟩
  intro t ht
  cases t with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel]
    rw [gVal_ratio k]
    have hqt_lt : qVal ^ (k + 1) < qVal ^ k := by
      rw [pow_succ]; have : 0 < qVal ^ k := pow_pos (by linarith) k; nlinarith
    have hden_pos : 0 < 1 - thetaVal * qVal ^ (k + 1) := by
      have : qVal ^ (k + 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith); nlinarith
    have hfrac : (1 - thetaVal * qVal ^ k) / (1 - thetaVal * qVal ^ (k + 1)) < 1 := by
      rw [div_lt_one hden_pos]; nlinarith
    nlinarith [one_div_pos.mpr h2r]

/-! ## Section 5: Rigorous Infinite-Series `Z(m)`, `B(m)` & Coupled Upper-Set Theorem -/

@[expose] public def CgVal : ℝ := HVal / (2 * (1 - thetaVal))

public lemma gVal_le_Cg (t : ℕ) : gVal t ≤ CgVal * (1 / (2 * rVal)) ^ t := by
  rw [gVal_eq t]; unfold CgVal
  have hp := param_order
  have h1t : 0 < 1 - thetaVal := by linarith
  have hqt : qVal ^ t ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hth_ge : 1 - thetaVal ≤ 1 - thetaVal * qVal ^ t := by nlinarith
  have h2rt : 0 < (2 * rVal) ^ t := pow_pos (by linarith) t
  have h2 : HVal / (2 * (1 - thetaVal)) * (1 / (2 * rVal)) ^ t =
      HVal / (2 * (2 * rVal) ^ t * (1 - thetaVal)) := by
    rw [one_div_pow]; field_simp [ne_of_gt h1t, ne_of_gt h2rt]
  rw [h2]
  have hden_le : 2 * (2 * rVal) ^ t * (1 - thetaVal) ≤
      2 * (2 * rVal) ^ t * (1 - thetaVal * qVal ^ t) :=
    mul_le_mul_of_nonneg_left hth_ge (by positivity)
  exact div_le_div₀ (by linarith) le_rfl (by positivity) hden_le

public lemma summable_Z_term (m : ℕ) : Summable (fun u : ℕ => zVal ^ u * fVal (m + u)) := by
  have hp := param_order
  have hz2r : 0 ≤ zVal / (2 * rVal) ∧ zVal / (2 * rVal) < 1 := by
    constructor
    · exact div_nonneg (by linarith) (by linarith)
    · rw [div_lt_one (by linarith)]; linarith
  have hgeom : Summable (fun u : ℕ => (CgVal * (1 / (2 * rVal)) ^ m) * (zVal / (2 * rVal)) ^ u) :=
    (summable_geometric_of_lt_one hz2r.1 hz2r.2).mul_left _
  have hdom : ∀ u : ℕ, 3 ≤ u → ‖zVal ^ u * fVal (m + u)‖ ≤
      (CgVal * (1 / (2 * rVal)) ^ m) * (zVal / (2 * rVal)) ^ u := by
    intro u hu
    have hfpos : 0 < fVal (m + u) := f_pos_of_ge_three (by omega)
    have hnn : 0 ≤ zVal ^ u * fVal (m + u) := mul_nonneg (pow_nonneg (by linarith) u) (le_of_lt hfpos)
    rw [Real.norm_of_nonneg hnn]
    have hfle : fVal (m + u) ≤ gVal (m + u) := by unfold fVal; linarith
    have hgle := gVal_le_Cg (m + u)
    calc zVal ^ u * fVal (m + u)
        ≤ zVal ^ u * (CgVal * (1 / (2 * rVal)) ^ (m + u)) :=
          mul_le_mul_of_nonneg_left (le_trans hfle hgle) (pow_nonneg (by linarith) u)
      _ = (CgVal * (1 / (2 * rVal)) ^ m) * (zVal / (2 * rVal)) ^ u := by
          rw [pow_add, show zVal / (2 * rVal) = zVal * (1 / (2 * rVal)) by ring, mul_pow]
          ring
  exact Summable.of_norm_bounded_eventually_nat hgeom (Filter.eventually_atTop.mpr ⟨3, hdom⟩)

@[expose] public def ZVal (m : ℕ) : ℝ := ∑' u : ℕ, zVal ^ u * fVal (m + u)

public lemma ZVal_ge_sum (m N : ℕ) (hN : 3 ≤ m + N) :
    (∑ u ∈ range N, zVal ^ u * fVal (m + u)) ≤ ZVal m := by
  unfold ZVal
  have hs := summable_Z_term m
  rw [← hs.sum_add_tsum_nat_add N]
  have htail : 0 ≤ ∑' u : ℕ, zVal ^ (u + N) * fVal (m + (u + N)) := by
    apply tsum_nonneg; intro u
    exact mul_nonneg (pow_nonneg (by linarith [param_order]) _) (le_of_lt (f_pos_of_ge_three (by omega)))
  linarith

public lemma ZVal_le_sum_add_tail (m N : ℕ) (hN : 3 ≤ m + N) :
    ZVal m ≤ (∑ u ∈ range N, zVal ^ u * fVal (m + u)) +
      CgVal * (1 / (2 * rVal)) ^ m * (zVal / (2 * rVal)) ^ N / (1 - zVal / (2 * rVal)) := by
  unfold ZVal
  have hp := param_order
  have hs := summable_Z_term m
  rw [← hs.sum_add_tsum_nat_add N]
  have hz2r : 0 ≤ zVal / (2 * rVal) ∧ zVal / (2 * rVal) < 1 :=
    ⟨div_nonneg (by linarith) (by linarith), by rw [div_lt_one (by linarith)]; linarith⟩
  have hgeom : HasSum
      (fun u : ℕ => (CgVal * (1 / (2 * rVal)) ^ m * (zVal / (2 * rVal)) ^ N) * (zVal / (2 * rVal)) ^ u)
      ((CgVal * (1 / (2 * rVal)) ^ m * (zVal / (2 * rVal)) ^ N) * (1 - zVal / (2 * rVal))⁻¹) :=
    (hasSum_geometric_of_lt_one hz2r.1 hz2r.2).mul_left _
  have hle : (∑' u : ℕ, zVal ^ (u + N) * fVal (m + (u + N))) ≤
      ∑' u : ℕ, (CgVal * (1 / (2 * rVal)) ^ m * (zVal / (2 * rVal)) ^ N) * (zVal / (2 * rVal)) ^ u := by
    apply (hs.comp_injective (add_left_injective N)).tsum_le_tsum _ hgeom.summable
    intro u
    have hfle : fVal (m + (u + N)) ≤ gVal (m + (u + N)) := by unfold fVal; linarith
    have hgle := gVal_le_Cg (m + (u + N))
    calc zVal ^ (u + N) * fVal (m + (u + N))
        ≤ zVal ^ (u + N) * (CgVal * (1 / (2 * rVal)) ^ (m + (u + N))) :=
          mul_le_mul_of_nonneg_left (le_trans hfle hgle) (pow_nonneg (by linarith) _)
      _ = (CgVal * (1 / (2 * rVal)) ^ m * (zVal / (2 * rVal)) ^ N) * (zVal / (2 * rVal)) ^ u := by
          rw [pow_add, pow_add, show zVal / (2 * rVal) = zVal * (1 / (2 * rVal)) by ring,
            mul_pow, mul_pow, pow_add]
          ring
  rw [hgeom.tsum_eq, ← div_eq_mul_inv] at hle
  linarith

/-- Key monotonicity: `z^(t+1) * Z(t+1) ≤ z^t * Z(t)` for all `t ≥ 3`. -/
public lemma zpow_mul_ZVal_antitone_step {t : ℕ} (ht : 3 ≤ t) :
    zVal ^ (t + 1) * ZVal (t + 1) ≤ zVal ^ t * ZVal t := by
  have hs := summable_Z_term t
  have hsplit : ZVal t = fVal t + zVal * ZVal (t + 1) := by
    unfold ZVal
    rw [← hs.sum_add_tsum_nat_add 1]
    simp only [range_one, sum_singleton, pow_zero, one_mul, add_zero]
    congr 1
    rw [← tsum_mul_left]
    refine tsum_congr fun u => ?_
    rw [pow_succ', add_comm u 1, ← add_assoc]
    ring
  rw [hsplit, pow_succ]
  have hf : 0 < fVal t := f_pos_of_ge_three ht
  have hz : 0 ≤ zVal ^ t := pow_nonneg (by linarith [param_order]) t
  nlinarith

public lemma zpow_mul_ZVal_antitone {a b : ℕ} (ha : 3 ≤ a) (hab : a ≤ b) :
    zVal ^ b * ZVal b ≤ zVal ^ a * ZVal a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact le_trans (zpow_mul_ZVal_antitone_step (by omega)) ih

/-- Weight `w_i = ∑_{a=0}^i r^a z^{i-a} = (r^{i+1} - z^{i+1}) / (r - z)` in `B(m)`. -/
@[expose] public def bWeight (i : ℕ) : ℝ := ∑ a ∈ range (i + 1), rVal ^ a * zVal ^ (i - a)

public lemma bWeight_nonneg (i : ℕ) : 0 ≤ bWeight i := by
  unfold bWeight
  apply sum_nonneg; intro a _
  have hp := param_order
  exact mul_nonneg (pow_nonneg (by linarith) a) (pow_nonneg (by linarith) (i - a))

public lemma bWeight_le (i : ℕ) : bWeight i ≤ rVal ^ i / (1 - qVal) := by
  have hp := param_order
  have hr_ne : rVal ≠ 0 := ne_of_gt (by linarith)
  have h1q : 0 < 1 - qVal := by linarith
  have hzq : zVal = rVal * qVal := by unfold qVal; field_simp [hr_ne]
  have hsum : bWeight i = rVal ^ i * ∑ a ∈ range (i + 1), qVal ^ (i - a) := by
    unfold bWeight; rw [mul_sum]
    refine sum_congr rfl fun a ha => ?_
    have hai : a ≤ i := Nat.lt_succ_iff.mp (mem_range.mp ha)
    rw [hzq, mul_pow]
    have hpow : rVal ^ a * rVal ^ (i - a) = rVal ^ i := by rw [← pow_add, Nat.add_sub_of_le hai]
    linear_combination (qVal ^ (i - a)) * hpow
  have hrev : ∀ n : ℕ, (∑ a ∈ range (n + 1), qVal ^ (n - a)) = ∑ a ∈ range (n + 1), qVal ^ a := by
    intro n; induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ' (fun a => qVal ^ (m + 1 - a)),
        Finset.sum_range_succ (fun a => qVal ^ a)]
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]; linarith
  rw [hsum, hrev i, geom_sum_eq (ne_of_lt hp.2.2.2.2.1)]
  have h1 : (qVal ^ (i + 1) - 1) / (qVal - 1) = (1 - qVal ^ (i + 1)) / (1 - qVal) := by
    rw [← neg_div_neg_eq]; congr 1 <;> ring
  rw [h1]
  have hle : (1 - qVal ^ (i + 1)) / (1 - qVal) ≤ 1 / (1 - qVal) :=
    div_le_div_of_nonneg_right (by linarith [pow_nonneg (by linarith : 0 ≤ qVal) (i + 1)]) (le_of_lt h1q)
  calc rVal ^ i * ((1 - qVal ^ (i + 1)) / (1 - qVal))
      ≤ rVal ^ i * (1 / (1 - qVal)) := mul_le_mul_of_nonneg_left hle (pow_nonneg (by linarith) i)
    _ = rVal ^ i / (1 - qVal) := by ring

public lemma summable_B_term (m : ℕ) : Summable (fun i : ℕ => bWeight i * fVal (m + i)) := by
  have hp := param_order
  have hgeom : Summable (fun i : ℕ => (CgVal * (1 / (2 * rVal)) ^ m / (1 - qVal)) * (1 / 2 : ℝ) ^ i) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hdom : ∀ i : ℕ, 3 ≤ i → ‖bWeight i * fVal (m + i)‖ ≤
      (CgVal * (1 / (2 * rVal)) ^ m / (1 - qVal)) * (1 / 2 : ℝ) ^ i := by
    intro i hi
    have hfpos : 0 < fVal (m + i) := f_pos_of_ge_three (by omega)
    have hnn : 0 ≤ bWeight i * fVal (m + i) := mul_nonneg (bWeight_nonneg i) (le_of_lt hfpos)
    rw [Real.norm_of_nonneg hnn]
    have hfle : fVal (m + i) ≤ gVal (m + i) := by unfold fVal; linarith
    have hgle := gVal_le_Cg (m + i)
    have hrr : rVal * (1 / (2 * rVal)) = 1 / 2 := by field_simp [ne_of_gt (by linarith : 0 < rVal)]
    calc bWeight i * fVal (m + i)
        ≤ (rVal ^ i / (1 - qVal)) * (CgVal * (1 / (2 * rVal)) ^ (m + i)) :=
          mul_le_mul (bWeight_le i) (le_trans hfle hgle) (le_of_lt hfpos)
            (div_nonneg (pow_nonneg (by linarith) i) (by linarith))
      _ = (CgVal * (1 / (2 * rVal)) ^ m / (1 - qVal)) * (rVal * (1 / (2 * rVal))) ^ i := by
          rw [pow_add, mul_pow]; ring
      _ = (CgVal * (1 / (2 * rVal)) ^ m / (1 - qVal)) * (1 / 2 : ℝ) ^ i := by rw [hrr]
  exact Summable.of_norm_bounded_eventually_nat hgeom (Filter.eventually_atTop.mpr ⟨3, hdom⟩)

@[expose] public def BVal (m : ℕ) : ℝ := ∑' i : ℕ, bWeight i * fVal (m + i)

public lemma BVal_ge_sum (m N : ℕ) (hN : 3 ≤ m + N) :
    (∑ i ∈ range N, bWeight i * fVal (m + i)) ≤ BVal m := by
  unfold BVal
  have hs := summable_B_term m
  rw [← hs.sum_add_tsum_nat_add N]
  have htail : 0 ≤ ∑' i : ℕ, bWeight (i + N) * fVal (m + (i + N)) := by
    apply tsum_nonneg; intro i
    exact mul_nonneg (bWeight_nonneg _) (le_of_lt (f_pos_of_ge_three (by omega)))
  linarith

public theorem B_pos_of_ge_three {m : ℕ} (hm : 3 ≤ m) : 0 < BVal m := by
  have h := BVal_ge_sum m 1 (by omega)
  simp only [range_one, sum_singleton, bWeight, zero_add, Nat.sub_zero, pow_zero, one_mul,
    add_zero] at h
  linarith [f_pos_of_ge_three hm]

/-! ### Finite rational enclosures for `fVal (0..27)`, `ZVal`, and `BVal` -/

public lemma fVal_ge_4 : 85099 / 1000000 ≤ fVal 4 := fVal_ge_of_bound 4 (by norm_num)
public lemma fVal_ge_5 : 20129 / 125000 ≤ fVal 5 := fVal_ge_of_bound 5 (by norm_num)
public lemma fVal_ge_6 : 253339 / 1000000 ≤ fVal 6 := fVal_ge_of_bound 6 (by norm_num)
public lemma fVal_ge_7 : 361977 / 1000000 ≤ fVal 7 := fVal_ge_of_bound 7 (by norm_num)
public lemma fVal_ge_8 : 487479 / 1000000 ≤ fVal 8 := fVal_ge_of_bound 8 (by norm_num)
public lemma fVal_ge_9 : 157699 / 250000 ≤ fVal 9 := fVal_ge_of_bound 9 (by norm_num)
public lemma fVal_ge_10 : 793227 / 1000000 ≤ fVal 10 := fVal_ge_of_bound 10 (by norm_num)
public lemma fVal_ge_11 : 7811 / 8000 ≤ fVal 11 := fVal_ge_of_bound 11 (by norm_num)
public lemma fVal_ge_12 : 591069 / 500000 ≤ fVal 12 := fVal_ge_of_bound 12 (by norm_num)
public lemma fVal_ge_13 : 282541 / 200000 ≤ fVal 13 := fVal_ge_of_bound 13 (by norm_num)
public lemma fVal_ge_14 : 1670573 / 1000000 ≤ fVal 14 := fVal_ge_of_bound 14 (by norm_num)
public lemma fVal_ge_15 : 979281 / 500000 ≤ fVal 15 := fVal_ge_of_bound 15 (by norm_num)
public lemma fVal_ge_16 : 569961 / 250000 ≤ fVal 16 := fVal_ge_of_bound 16 (by norm_num)
public lemma fVal_ge_17 : 2637973 / 1000000 ≤ fVal 17 := fVal_ge_of_bound 17 (by norm_num)
public lemma fVal_ge_18 : 1518461 / 500000 ≤ fVal 18 := fVal_ge_of_bound 18 (by norm_num)
public lemma fVal_ge_19 : 3481127 / 1000000 ≤ fVal 19 := fVal_ge_of_bound 19 (by norm_num)
public lemma fVal_ge_20 : 1987767 / 500000 ≤ fVal 20 := fVal_ge_of_bound 20 (by norm_num)
public lemma fVal_ge_21 : 4525651 / 1000000 ≤ fVal 21 := fVal_ge_of_bound 21 (by norm_num)
public lemma fVal_ge_22 : 1027523 / 200000 ≤ fVal 22 := fVal_ge_of_bound 22 (by norm_num)
public lemma fVal_ge_23 : 2909127 / 500000 ≤ fVal 23 := fVal_ge_of_bound 23 (by norm_num)
public lemma fVal_ge_24 : 1315033 / 200000 ≤ fVal 24 := fVal_ge_of_bound 24 (by norm_num)
public lemma fVal_ge_25 : 9271 / 1250 ≤ fVal 25 := fVal_ge_of_bound 25 (by norm_num)
public lemma fVal_ge_26 : 8352559 / 1000000 ≤ fVal 26 := fVal_ge_of_bound 26 (by norm_num)
public lemma fVal_ge_27 : 1878579 / 200000 ≤ fVal 27 := fVal_ge_of_bound 27 (by norm_num)

public lemma fVal_le_3 : fVal 3 ≤ 3307 / 125000 := fVal_le_of_bound 3 (by norm_num)
public lemma fVal_le_4 : fVal 4 ≤ 851 / 10000 := fVal_le_of_bound 4 (by norm_num)
public lemma fVal_le_5 : fVal 5 ≤ 161033 / 1000000 := fVal_le_of_bound 5 (by norm_num)
public lemma fVal_le_6 : fVal 6 ≤ 12667 / 50000 := fVal_le_of_bound 6 (by norm_num)
public lemma fVal_le_7 : fVal 7 ≤ 180989 / 500000 := fVal_le_of_bound 7 (by norm_num)
public lemma fVal_le_8 : fVal 8 ≤ 12187 / 25000 := fVal_le_of_bound 8 (by norm_num)
public lemma fVal_le_9 : fVal 9 ≤ 630797 / 1000000 := fVal_le_of_bound 9 (by norm_num)
public lemma fVal_le_10 : fVal 10 ≤ 198307 / 250000 := fVal_le_of_bound 10 (by norm_num)
public lemma fVal_le_11 : fVal 11 ≤ 122047 / 125000 := fVal_le_of_bound 11 (by norm_num)
public lemma fVal_le_12 : fVal 12 ≤ 1182139 / 1000000 := fVal_le_of_bound 12 (by norm_num)
public lemma fVal_le_13 : fVal 13 ≤ 706353 / 500000 := fVal_le_of_bound 13 (by norm_num)
public lemma fVal_le_14 : fVal 14 ≤ 835287 / 500000 := fVal_le_of_bound 14 (by norm_num)

public lemma CgVal_le : CgVal ≤ 997 / 1000 := by
  unfold CgVal
  have ⟨_, ht2⟩ := thetaVal_bounds
  have ⟨_, hH2⟩ := HVal_bounds
  rw [div_le_iff₀ (by linarith)]
  nlinarith

public lemma Z_0_bounds : -2603 / 250000 ≤ ZVal 0 ∧ ZVal 0 ≤ -1 / 100 := by
  constructor
  · have h := ZVal_ge_sum 0 14 (by omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
    have hz : zVal = 223 / 625 := rfl; rw [hz] at h; norm_num at h
    linarith [h, fVal_0_bounds.1, fVal_1_bounds.1, fVal_2_bounds.1, fVal_3_ge, fVal_ge_4,
      fVal_ge_5, fVal_ge_6, fVal_ge_7, fVal_ge_8, fVal_ge_9, fVal_ge_10, fVal_ge_11,
      fVal_ge_12, fVal_ge_13]
  · have h := ZVal_le_sum_add_tail 0 14 (by omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one] at h
    have hz : zVal = 223 / 625 := rfl; rw [hz] at h
    have ⟨hr1, _⟩ := rVal_bounds
    have hz2r : zVal / (2 * rVal) ≤ (223 / 625) / (2 * (44985992277681 / 100000000000000)) :=
      div_le_div_of_nonneg_left (by rw [hz]; norm_num) (by norm_num) (by linarith)
    have htail : CgVal * (zVal / (2 * rVal)) ^ 14 / (1 - zVal / (2 * rVal)) ≤ 1 / 10000 := by
      rw [hz] at hz2r ⊢
      have hnum : CgVal * ((223 / 625 : ℝ) / (2 * rVal)) ^ 14 ≤
          (997 / 1000) * ((223 / 625) / (2 * (44985992277681 / 100000000000000)) : ℝ) ^ 14 :=
        mul_le_mul CgVal_le (pow_le_pow_left₀ (by positivity) hz2r 14) (by positivity) (by norm_num)
      have hden : 0 < 1 - (223 / 625 : ℝ) / (2 * rVal) := by
        have : (223 / 625 : ℝ) / (2 * rVal) < 1 := by rw [div_lt_one (by linarith)]; linarith
        linarith
      rw [div_le_iff₀ hden]
      have h1 : (997 / 1000 : ℝ) * ((223 / 625) / (2 * (44985992277681 / 100000000000000))) ^ 14 ≤
          (1 / 10000) * (1 - (223 / 625) / (2 * (44985992277681 / 100000000000000))) := by norm_num
      nlinarith
    rw [hz] at htail
    linarith [h, htail, fVal_0_bounds.2, fVal_1_bounds.2, fVal_2_bounds.2, fVal_le_3, fVal_le_4,
      fVal_le_5, fVal_le_6, fVal_le_7, fVal_le_8, fVal_le_9, fVal_le_10, fVal_le_11,
      fVal_le_12, fVal_le_13]

public lemma Z_1_bounds : -9117 / 500000 ≤ ZVal 1 ∧ ZVal 1 ≤ -18 / 1000 := by
  constructor
  · have h := ZVal_ge_sum 1 14 (by omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
    have hz : zVal = 223 / 625 := rfl; rw [hz] at h; norm_num at h
    linarith [h, fVal_1_bounds.1, fVal_2_bounds.1, fVal_3_ge, fVal_ge_4, fVal_ge_5, fVal_ge_6,
      fVal_ge_7, fVal_ge_8, fVal_ge_9, fVal_ge_10, fVal_ge_11, fVal_ge_12, fVal_ge_13, fVal_ge_14]
  · have h := ZVal_le_sum_add_tail 1 14 (by omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_one] at h
    have hz : zVal = 223 / 625 := rfl; rw [hz] at h
    have ⟨hr1, _⟩ := rVal_bounds
    have h2r_le : 1 / (2 * rVal) ≤ 1 / (2 * (44985992277681 / 100000000000000)) :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hz2r : (223 / 625 : ℝ) / (2 * rVal) ≤
        (223 / 625) / (2 * (44985992277681 / 100000000000000)) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have htail : CgVal * (1 / (2 * rVal)) * ((223 / 625 : ℝ) / (2 * rVal)) ^ 14 /
        (1 - (223 / 625 : ℝ) / (2 * rVal)) ≤ 1 / 10000 := by
      have h1 : CgVal * (1 / (2 * rVal)) ≤
          (997 / 1000) * (1 / (2 * (44985992277681 / 100000000000000))) :=
        mul_le_mul CgVal_le h2r_le (by positivity) (by norm_num)
      have hnum : CgVal * (1 / (2 * rVal)) * ((223 / 625 : ℝ) / (2 * rVal)) ^ 14 ≤
          (997 / 1000) * (1 / (2 * (44985992277681 / 100000000000000))) *
            ((223 / 625) / (2 * (44985992277681 / 100000000000000)) : ℝ) ^ 14 :=
        mul_le_mul h1 (pow_le_pow_left₀ (by positivity) hz2r 14) (by positivity) (by norm_num)
      have hden : 0 < 1 - (223 / 625 : ℝ) / (2 * rVal) := by
        have : (223 / 625 : ℝ) / (2 * rVal) < 1 := by rw [div_lt_one (by linarith)]; linarith
        linarith
      rw [div_le_iff₀ hden]
      have h2 : (997 / 1000 : ℝ) * (1 / (2 * (44985992277681 / 100000000000000))) *
            ((223 / 625) / (2 * (44985992277681 / 100000000000000))) ^ 14 ≤
          (1 / 10000) * (1 - (223 / 625) / (2 * (44985992277681 / 100000000000000))) := by norm_num
      nlinarith
    norm_num at h
    rw [show rVal⁻¹ * (1 / 2) = 1 / (2 * rVal) by ring] at h
    linarith [h, htail, fVal_1_bounds.2, fVal_2_bounds.2, fVal_le_3, fVal_le_4, fVal_le_5,
      fVal_le_6, fVal_le_7, fVal_le_8, fVal_le_9, fVal_le_10, fVal_le_11, fVal_le_12,
      fVal_le_13, fVal_le_14]

public theorem Z_zero_neg : ZVal 0 < 0 := by linarith [Z_0_bounds.2]
public theorem Z_one_neg : ZVal 1 < 0 := by linarith [Z_1_bounds.2]

public lemma Z_2_ge : 23127 / 1000000 ≤ ZVal 2 := by
  have h := ZVal_ge_sum 2 14 (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  have hz : zVal = 223 / 625 := rfl; rw [hz] at h; norm_num at h
  linarith [h, fVal_2_bounds.1, fVal_3_ge, fVal_ge_4, fVal_ge_5, fVal_ge_6, fVal_ge_7,
    fVal_ge_8, fVal_ge_9, fVal_ge_10, fVal_ge_11, fVal_ge_12, fVal_ge_13, fVal_ge_14, fVal_ge_15]

public theorem Z_pos_of_ge_two {m : ℕ} (hm : 2 ≤ m) : 0 < ZVal m := by
  by_cases hm2 : m = 2
  · subst hm2; linarith [Z_2_ge]
  · have h := ZVal_ge_sum m 1 (by omega)
    simp only [range_one, sum_singleton, pow_zero, one_mul, add_zero] at h
    linarith [f_pos_of_ge_three (by omega : 3 ≤ m)]

public lemma Z_10_ge : 69733 / 50000 ≤ ZVal 10 := by
  have h := ZVal_ge_sum 10 6 (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  have hz : zVal = 223 / 625 := rfl; rw [hz] at h; norm_num at h
  linarith [h, fVal_ge_10, fVal_ge_11, fVal_ge_12, fVal_ge_13, fVal_ge_14, fVal_ge_15]

public lemma Z_11_ge : 339763 / 200000 ≤ ZVal 11 := by
  have h := ZVal_ge_sum 11 6 (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  have hz : zVal = 223 / 625 := rfl; rw [hz] at h; norm_num at h
  linarith [h, fVal_ge_11, fVal_ge_12, fVal_ge_13, fVal_ge_14, fVal_ge_15, fVal_ge_16]

/-- Bounds on `bWeight i` from `rVal_bounds`. -/
public lemma bWeight_ge (i : ℕ) :
    (∑ a ∈ range (i + 1), (44985992277681 / 100000000000000 : ℝ) ^ a * (223 / 625) ^ (i - a)) ≤
      bWeight i := by
  unfold bWeight zVal
  apply sum_le_sum; intro a _
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) rVal_bounds.1 a) (by positivity)

public lemma bWeight_le_hi (i : ℕ) :
    bWeight i ≤
      ∑ a ∈ range (i + 1), (22492996138841 / 50000000000000 : ℝ) ^ a * (223 / 625) ^ (i - a) := by
  unfold bWeight zVal
  apply sum_le_sum; intro a _
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by linarith [param_order]) rVal_bounds.2 a) (by positivity)

public lemma bWeight_mul_f_ge_of_nonneg {i m : ℕ} {c : ℝ} (hc : 0 ≤ c) (hf : c ≤ fVal (m + i)) :
    (∑ a ∈ range (i + 1), (44985992277681 / 100000000000000 : ℝ) ^ a * (223 / 625) ^ (i - a)) * c ≤
      bWeight i * fVal (m + i) :=
  mul_le_mul (bWeight_ge i) hf hc (bWeight_nonneg i)

public lemma bWeight_mul_f_ge_of_neg {i m : ℕ} {c : ℝ} (hc : c ≤ 0) (hf : c ≤ fVal (m + i)) :
    (∑ a ∈ range (i + 1), (22492996138841 / 50000000000000 : ℝ) ^ a * (223 / 625) ^ (i - a)) * c ≤
      bWeight i * fVal (m + i) := by
  have h1 : bWeight i * c ≤ bWeight i * fVal (m + i) :=
    mul_le_mul_of_nonneg_left hf (bWeight_nonneg i)
  have h2 : (∑ a ∈ range (i + 1), (22492996138841 / 50000000000000 : ℝ) ^ a * (223 / 625) ^ (i - a)) * c ≤
      bWeight i * c := by nlinarith [bWeight_le_hi i]
  linarith

/-- Helper to simplify `BVal m ≥ c` from 15 terms of `bWeight i * fVal (m + i)`. -/
public lemma bWeight_term_pos (i m : ℕ) (c : ℝ) (hc : 0 ≤ c) (hf : c ≤ fVal (m + i)) :
    ((44985992277681 / 100000000000000 : ℝ) ^ (i + 1) - (223 / 625) ^ (i + 1)) /
      (44985992277681 / 100000000000000 - 223 / 625) * c ≤ bWeight i * fVal (m + i) := by
  have hgeom : (∑ a ∈ range (i + 1), (44985992277681 / 100000000000000 : ℝ) ^ a * (223 / 625) ^ (i - a)) =
      ((44985992277681 / 100000000000000 : ℝ) ^ (i + 1) - (223 / 625) ^ (i + 1)) /
        (44985992277681 / 100000000000000 - 223 / 625) := by
    have hmul := geom_sum₂_mul (44985992277681 / 100000000000000 : ℝ) (223 / 625) (i + 1)
    have hne : (44985992277681 / 100000000000000 : ℝ) - 223 / 625 ≠ 0 := by norm_num
    rw [eq_div_iff hne]
    convert hmul using 2
    refine sum_congr rfl fun a _ => ?_
    simp only [Nat.add_sub_cancel]
  rw [← hgeom]
  exact bWeight_mul_f_ge_of_nonneg hc hf

public lemma bWeight_term_neg (i m : ℕ) (c : ℝ) (hc : c ≤ 0) (hf : c ≤ fVal (m + i)) :
    ((22492996138841 / 50000000000000 : ℝ) ^ (i + 1) - (223 / 625) ^ (i + 1)) /
      (22492996138841 / 50000000000000 - 223 / 625) * c ≤ bWeight i * fVal (m + i) := by
  have hgeom : (∑ a ∈ range (i + 1), (22492996138841 / 50000000000000 : ℝ) ^ a * (223 / 625) ^ (i - a)) =
      ((22492996138841 / 50000000000000 : ℝ) ^ (i + 1) - (223 / 625) ^ (i + 1)) /
        (22492996138841 / 50000000000000 - 223 / 625) := by
    have hmul := geom_sum₂_mul (22492996138841 / 50000000000000 : ℝ) (223 / 625) (i + 1)
    have hne : (22492996138841 / 50000000000000 : ℝ) - 223 / 625 ≠ 0 := by norm_num
    rw [eq_div_iff hne]
    convert hmul using 2
    refine sum_congr rfl fun a _ => ?_
    simp only [Nat.add_sub_cancel]
  rw [← hgeom]
  exact bWeight_mul_f_ge_of_neg hc hf

public lemma B_ge_0 : 197 / 10000 ≤ BVal 0 := by
  have h := BVal_ge_sum 0 15 (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  have t0 := bWeight_term_neg 0 0 (-781 / 200000) (by norm_num) fVal_0_bounds.1
  have t1 := bWeight_term_neg 1 0 (-6621 / 250000) (by norm_num) fVal_1_bounds.1
  have t2 := bWeight_term_neg 2 0 (-2499 / 200000) (by norm_num) fVal_2_bounds.1
  have t3 := bWeight_term_pos 3 0 (5291 / 200000) (by norm_num) fVal_3_ge
  have t4 := bWeight_term_pos 4 0 (85099 / 1000000) (by norm_num) fVal_ge_4
  have t5 := bWeight_term_pos 5 0 (20129 / 125000) (by norm_num) fVal_ge_5
  have t6 := bWeight_term_pos 6 0 (253339 / 1000000) (by norm_num) fVal_ge_6
  have t7 := bWeight_term_pos 7 0 (361977 / 1000000) (by norm_num) fVal_ge_7
  have t8 := bWeight_term_pos 8 0 (487479 / 1000000) (by norm_num) fVal_ge_8
  have t9 := bWeight_term_pos 9 0 (157699 / 250000) (by norm_num) fVal_ge_9
  have t10 := bWeight_term_pos 10 0 (793227 / 1000000) (by norm_num) fVal_ge_10
  have t11 := bWeight_term_pos 11 0 (7811 / 8000) (by norm_num) fVal_ge_11
  have t12 := bWeight_term_pos 12 0 (591069 / 500000) (by norm_num) fVal_ge_12
  have t13 := bWeight_term_pos 13 0 (282541 / 200000) (by norm_num) fVal_ge_13
  have t14 := bWeight_term_pos 14 0 (1670573 / 1000000) (by norm_num) fVal_ge_14
  linarith

public lemma B_ge_1 : 671 / 10000 ≤ BVal 1 := by
  have h := BVal_ge_sum 1 15 (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  have t0 := bWeight_term_neg 0 1 (-6621 / 250000) (by norm_num) fVal_1_bounds.1
  have t1 := bWeight_term_neg 1 1 (-2499 / 200000) (by norm_num) fVal_2_bounds.1
  have t2 := bWeight_term_pos 2 1 (5291 / 200000) (by norm_num) fVal_3_ge
  have t3 := bWeight_term_pos 3 1 (85099 / 1000000) (by norm_num) fVal_ge_4
  have t4 := bWeight_term_pos 4 1 (20129 / 125000) (by norm_num) fVal_ge_5
  have t5 := bWeight_term_pos 5 1 (253339 / 1000000) (by norm_num) fVal_ge_6
  have t6 := bWeight_term_pos 6 1 (361977 / 1000000) (by norm_num) fVal_ge_7
  have t7 := bWeight_term_pos 7 1 (487479 / 1000000) (by norm_num) fVal_ge_8
  have t8 := bWeight_term_pos 8 1 (157699 / 250000) (by norm_num) fVal_ge_9
  have t9 := bWeight_term_pos 9 1 (793227 / 1000000) (by norm_num) fVal_ge_10
  have t10 := bWeight_term_pos 10 1 (7811 / 8000) (by norm_num) fVal_ge_11
  have t11 := bWeight_term_pos 11 1 (591069 / 500000) (by norm_num) fVal_ge_12
  have t12 := bWeight_term_pos 12 1 (282541 / 200000) (by norm_num) fVal_ge_13
  have t13 := bWeight_term_pos 13 1 (1670573 / 1000000) (by norm_num) fVal_ge_14
  have t14 := bWeight_term_pos 14 1 (979281 / 500000) (by norm_num) fVal_ge_15
  linarith

public lemma B_ge_2 : 949 / 5000 ≤ BVal 2 := by
  have h := BVal_ge_sum 2 15 (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  have t0 := bWeight_term_neg 0 2 (-2499 / 200000) (by norm_num) fVal_2_bounds.1
  have t1 := bWeight_term_pos 1 2 (5291 / 200000) (by norm_num) fVal_3_ge
  have t2 := bWeight_term_pos 2 2 (85099 / 1000000) (by norm_num) fVal_ge_4
  have t3 := bWeight_term_pos 3 2 (20129 / 125000) (by norm_num) fVal_ge_5
  have t4 := bWeight_term_pos 4 2 (253339 / 1000000) (by norm_num) fVal_ge_6
  have t5 := bWeight_term_pos 5 2 (361977 / 1000000) (by norm_num) fVal_ge_7
  have t6 := bWeight_term_pos 6 2 (487479 / 1000000) (by norm_num) fVal_ge_8
  have t7 := bWeight_term_pos 7 2 (157699 / 250000) (by norm_num) fVal_ge_9
  have t8 := bWeight_term_pos 8 2 (793227 / 1000000) (by norm_num) fVal_ge_10
  have t9 := bWeight_term_pos 9 2 (7811 / 8000) (by norm_num) fVal_ge_11
  have t10 := bWeight_term_pos 10 2 (591069 / 500000) (by norm_num) fVal_ge_12
  have t11 := bWeight_term_pos 11 2 (282541 / 200000) (by norm_num) fVal_ge_13
  have t12 := bWeight_term_pos 12 2 (1670573 / 1000000) (by norm_num) fVal_ge_14
  have t13 := bWeight_term_pos 13 2 (979281 / 500000) (by norm_num) fVal_ge_15
  have t14 := bWeight_term_pos 14 2 (569961 / 250000) (by norm_num) fVal_ge_16
  linarith

public lemma B_ge_3 : 3707 / 10000 ≤ BVal 3 := by
  have h := BVal_ge_sum 3 15 (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  have t0 := bWeight_term_pos 0 3 (5291 / 200000) (by norm_num) fVal_3_ge
  have t1 := bWeight_term_pos 1 3 (85099 / 1000000) (by norm_num) fVal_ge_4
  have t2 := bWeight_term_pos 2 3 (20129 / 125000) (by norm_num) fVal_ge_5
  have t3 := bWeight_term_pos 3 3 (253339 / 1000000) (by norm_num) fVal_ge_6
  have t4 := bWeight_term_pos 4 3 (361977 / 1000000) (by norm_num) fVal_ge_7
  have t5 := bWeight_term_pos 5 3 (487479 / 1000000) (by norm_num) fVal_ge_8
  have t6 := bWeight_term_pos 6 3 (157699 / 250000) (by norm_num) fVal_ge_9
  have t7 := bWeight_term_pos 7 3 (793227 / 1000000) (by norm_num) fVal_ge_10
  have t8 := bWeight_term_pos 8 3 (7811 / 8000) (by norm_num) fVal_ge_11
  have t9 := bWeight_term_pos 9 3 (591069 / 500000) (by norm_num) fVal_ge_12
  have t10 := bWeight_term_pos 10 3 (282541 / 200000) (by norm_num) fVal_ge_13
  have t11 := bWeight_term_pos 11 3 (1670573 / 1000000) (by norm_num) fVal_ge_14
  have t12 := bWeight_term_pos 12 3 (979281 / 500000) (by norm_num) fVal_ge_15
  have t13 := bWeight_term_pos 13 3 (569961 / 250000) (by norm_num) fVal_ge_16
  have t14 := bWeight_term_pos 14 3 (2637973 / 1000000) (by norm_num) fVal_ge_17
  linarith

public lemma B_ge_4 : 753 / 1250 ≤ BVal 4 := by
  have h := BVal_ge_sum 4 15 (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  have t0 := bWeight_term_pos 0 4 (85099 / 1000000) (by norm_num) fVal_ge_4
  have t1 := bWeight_term_pos 1 4 (20129 / 125000) (by norm_num) fVal_ge_5
  have t2 := bWeight_term_pos 2 4 (253339 / 1000000) (by norm_num) fVal_ge_6
  have t3 := bWeight_term_pos 3 4 (361977 / 1000000) (by norm_num) fVal_ge_7
  have t4 := bWeight_term_pos 4 4 (487479 / 1000000) (by norm_num) fVal_ge_8
  have t5 := bWeight_term_pos 5 4 (157699 / 250000) (by norm_num) fVal_ge_9
  have t6 := bWeight_term_pos 6 4 (793227 / 1000000) (by norm_num) fVal_ge_10
  have t7 := bWeight_term_pos 7 4 (7811 / 8000) (by norm_num) fVal_ge_11
  have t8 := bWeight_term_pos 8 4 (591069 / 500000) (by norm_num) fVal_ge_12
  have t9 := bWeight_term_pos 9 4 (282541 / 200000) (by norm_num) fVal_ge_13
  have t10 := bWeight_term_pos 10 4 (1670573 / 1000000) (by norm_num) fVal_ge_14
  have t11 := bWeight_term_pos 11 4 (979281 / 500000) (by norm_num) fVal_ge_15
  have t12 := bWeight_term_pos 12 4 (569961 / 250000) (by norm_num) fVal_ge_16
  have t13 := bWeight_term_pos 13 4 (2637973 / 1000000) (by norm_num) fVal_ge_17
  have t14 := bWeight_term_pos 14 4 (1518461 / 500000) (by norm_num) fVal_ge_18
  linarith

public lemma B_ge_5 : 8821 / 10000 ≤ BVal 5 := by
  have h := BVal_ge_sum 5 15 (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  have t0 := bWeight_term_pos 0 5 (20129 / 125000) (by norm_num) fVal_ge_5
  have t1 := bWeight_term_pos 1 5 (253339 / 1000000) (by norm_num) fVal_ge_6
  have t2 := bWeight_term_pos 2 5 (361977 / 1000000) (by norm_num) fVal_ge_7
  have t3 := bWeight_term_pos 3 5 (487479 / 1000000) (by norm_num) fVal_ge_8
  have t4 := bWeight_term_pos 4 5 (157699 / 250000) (by norm_num) fVal_ge_9
  have t5 := bWeight_term_pos 5 5 (793227 / 1000000) (by norm_num) fVal_ge_10
  have t6 := bWeight_term_pos 6 5 (7811 / 8000) (by norm_num) fVal_ge_11
  have t7 := bWeight_term_pos 7 5 (591069 / 500000) (by norm_num) fVal_ge_12
  have t8 := bWeight_term_pos 8 5 (282541 / 200000) (by norm_num) fVal_ge_13
  have t9 := bWeight_term_pos 9 5 (1670573 / 1000000) (by norm_num) fVal_ge_14
  have t10 := bWeight_term_pos 10 5 (979281 / 500000) (by norm_num) fVal_ge_15
  have t11 := bWeight_term_pos 11 5 (569961 / 250000) (by norm_num) fVal_ge_16
  have t12 := bWeight_term_pos 12 5 (2637973 / 1000000) (by norm_num) fVal_ge_17
  have t13 := bWeight_term_pos 13 5 (1518461 / 500000) (by norm_num) fVal_ge_18
  have t14 := bWeight_term_pos 14 5 (3481127 / 1000000) (by norm_num) fVal_ge_19
  linarith

public lemma B_ge_6 : 6049 / 5000 ≤ BVal 6 := by
  have h := BVal_ge_sum 6 15 (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  have t0 := bWeight_term_pos 0 6 (253339 / 1000000) (by norm_num) fVal_ge_6
  have t1 := bWeight_term_pos 1 6 (361977 / 1000000) (by norm_num) fVal_ge_7
  have t2 := bWeight_term_pos 2 6 (487479 / 1000000) (by norm_num) fVal_ge_8
  have t3 := bWeight_term_pos 3 6 (157699 / 250000) (by norm_num) fVal_ge_9
  have t4 := bWeight_term_pos 4 6 (793227 / 1000000) (by norm_num) fVal_ge_10
  have t5 := bWeight_term_pos 5 6 (7811 / 8000) (by norm_num) fVal_ge_11
  have t6 := bWeight_term_pos 6 6 (591069 / 500000) (by norm_num) fVal_ge_12
  have t7 := bWeight_term_pos 7 6 (282541 / 200000) (by norm_num) fVal_ge_13
  have t8 := bWeight_term_pos 8 6 (1670573 / 1000000) (by norm_num) fVal_ge_14
  have t9 := bWeight_term_pos 9 6 (979281 / 500000) (by norm_num) fVal_ge_15
  have t10 := bWeight_term_pos 10 6 (569961 / 250000) (by norm_num) fVal_ge_16
  have t11 := bWeight_term_pos 11 6 (2637973 / 1000000) (by norm_num) fVal_ge_17
  have t12 := bWeight_term_pos 12 6 (1518461 / 500000) (by norm_num) fVal_ge_18
  have t13 := bWeight_term_pos 13 6 (3481127 / 1000000) (by norm_num) fVal_ge_19
  have t14 := bWeight_term_pos 14 6 (1987767 / 500000) (by norm_num) fVal_ge_20
  linarith

public lemma B_ge_7 : 15873 / 10000 ≤ BVal 7 := by
  have h := BVal_ge_sum 7 15 (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  have t0 := bWeight_term_pos 0 7 (361977 / 1000000) (by norm_num) fVal_ge_7
  have t1 := bWeight_term_pos 1 7 (487479 / 1000000) (by norm_num) fVal_ge_8
  have t2 := bWeight_term_pos 2 7 (157699 / 250000) (by norm_num) fVal_ge_9
  have t3 := bWeight_term_pos 3 7 (793227 / 1000000) (by norm_num) fVal_ge_10
  have t4 := bWeight_term_pos 4 7 (7811 / 8000) (by norm_num) fVal_ge_11
  have t5 := bWeight_term_pos 5 7 (591069 / 500000) (by norm_num) fVal_ge_12
  have t6 := bWeight_term_pos 6 7 (282541 / 200000) (by norm_num) fVal_ge_13
  have t7 := bWeight_term_pos 7 7 (1670573 / 1000000) (by norm_num) fVal_ge_14
  have t8 := bWeight_term_pos 8 7 (979281 / 500000) (by norm_num) fVal_ge_15
  have t9 := bWeight_term_pos 9 7 (569961 / 250000) (by norm_num) fVal_ge_16
  have t10 := bWeight_term_pos 10 7 (2637973 / 1000000) (by norm_num) fVal_ge_17
  have t11 := bWeight_term_pos 11 7 (1518461 / 500000) (by norm_num) fVal_ge_18
  have t12 := bWeight_term_pos 12 7 (3481127 / 1000000) (by norm_num) fVal_ge_19
  have t13 := bWeight_term_pos 13 7 (1987767 / 500000) (by norm_num) fVal_ge_20
  have t14 := bWeight_term_pos 14 7 (4525651 / 1000000) (by norm_num) fVal_ge_21
  linarith

public lemma B_ge_8 : 10087 / 5000 ≤ BVal 8 := by
  have h := BVal_ge_sum 8 15 (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  have t0 := bWeight_term_pos 0 8 (487479 / 1000000) (by norm_num) fVal_ge_8
  have t1 := bWeight_term_pos 1 8 (157699 / 250000) (by norm_num) fVal_ge_9
  have t2 := bWeight_term_pos 2 8 (793227 / 1000000) (by norm_num) fVal_ge_10
  have t3 := bWeight_term_pos 3 8 (7811 / 8000) (by norm_num) fVal_ge_11
  have t4 := bWeight_term_pos 4 8 (591069 / 500000) (by norm_num) fVal_ge_12
  have t5 := bWeight_term_pos 5 8 (282541 / 200000) (by norm_num) fVal_ge_13
  have t6 := bWeight_term_pos 6 8 (1670573 / 1000000) (by norm_num) fVal_ge_14
  have t7 := bWeight_term_pos 7 8 (979281 / 500000) (by norm_num) fVal_ge_15
  have t8 := bWeight_term_pos 8 8 (569961 / 250000) (by norm_num) fVal_ge_16
  have t9 := bWeight_term_pos 9 8 (2637973 / 1000000) (by norm_num) fVal_ge_17
  have t10 := bWeight_term_pos 10 8 (1518461 / 500000) (by norm_num) fVal_ge_18
  have t11 := bWeight_term_pos 11 8 (3481127 / 1000000) (by norm_num) fVal_ge_19
  have t12 := bWeight_term_pos 12 8 (1987767 / 500000) (by norm_num) fVal_ge_20
  have t13 := bWeight_term_pos 13 8 (4525651 / 1000000) (by norm_num) fVal_ge_21
  have t14 := bWeight_term_pos 14 8 (1027523 / 200000) (by norm_num) fVal_ge_22
  linarith

public lemma B_ge_9 : 12521 / 5000 ≤ BVal 9 := by
  have h := BVal_ge_sum 9 15 (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  have t0 := bWeight_term_pos 0 9 (157699 / 250000) (by norm_num) fVal_ge_9
  have t1 := bWeight_term_pos 1 9 (793227 / 1000000) (by norm_num) fVal_ge_10
  have t2 := bWeight_term_pos 2 9 (7811 / 8000) (by norm_num) fVal_ge_11
  have t3 := bWeight_term_pos 3 9 (591069 / 500000) (by norm_num) fVal_ge_12
  have t4 := bWeight_term_pos 4 9 (282541 / 200000) (by norm_num) fVal_ge_13
  have t5 := bWeight_term_pos 5 9 (1670573 / 1000000) (by norm_num) fVal_ge_14
  have t6 := bWeight_term_pos 6 9 (979281 / 500000) (by norm_num) fVal_ge_15
  have t7 := bWeight_term_pos 7 9 (569961 / 250000) (by norm_num) fVal_ge_16
  have t8 := bWeight_term_pos 8 9 (2637973 / 1000000) (by norm_num) fVal_ge_17
  have t9 := bWeight_term_pos 9 9 (1518461 / 500000) (by norm_num) fVal_ge_18
  have t10 := bWeight_term_pos 10 9 (3481127 / 1000000) (by norm_num) fVal_ge_19
  have t11 := bWeight_term_pos 11 9 (1987767 / 500000) (by norm_num) fVal_ge_20
  have t12 := bWeight_term_pos 12 9 (4525651 / 1000000) (by norm_num) fVal_ge_21
  have t13 := bWeight_term_pos 13 9 (1027523 / 200000) (by norm_num) fVal_ge_22
  have t14 := bWeight_term_pos 14 9 (2909127 / 500000) (by norm_num) fVal_ge_23
  linarith

public lemma B_ge_10 : 7631 / 2500 ≤ BVal 10 := by
  have h := BVal_ge_sum 10 15 (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  have t0 := bWeight_term_pos 0 10 (793227 / 1000000) (by norm_num) fVal_ge_10
  have t1 := bWeight_term_pos 1 10 (7811 / 8000) (by norm_num) fVal_ge_11
  have t2 := bWeight_term_pos 2 10 (591069 / 500000) (by norm_num) fVal_ge_12
  have t3 := bWeight_term_pos 3 10 (282541 / 200000) (by norm_num) fVal_ge_13
  have t4 := bWeight_term_pos 4 10 (1670573 / 1000000) (by norm_num) fVal_ge_14
  have t5 := bWeight_term_pos 5 10 (979281 / 500000) (by norm_num) fVal_ge_15
  have t6 := bWeight_term_pos 6 10 (569961 / 250000) (by norm_num) fVal_ge_16
  have t7 := bWeight_term_pos 7 10 (2637973 / 1000000) (by norm_num) fVal_ge_17
  have t8 := bWeight_term_pos 8 10 (1518461 / 500000) (by norm_num) fVal_ge_18
  have t9 := bWeight_term_pos 9 10 (3481127 / 1000000) (by norm_num) fVal_ge_19
  have t10 := bWeight_term_pos 10 10 (1987767 / 500000) (by norm_num) fVal_ge_20
  have t11 := bWeight_term_pos 11 10 (4525651 / 1000000) (by norm_num) fVal_ge_21
  have t12 := bWeight_term_pos 12 10 (1027523 / 200000) (by norm_num) fVal_ge_22
  have t13 := bWeight_term_pos 13 10 (2909127 / 500000) (by norm_num) fVal_ge_23
  have t14 := bWeight_term_pos 14 10 (1315033 / 200000) (by norm_num) fVal_ge_24
  linarith

public lemma B_ge_11 : 36677 / 10000 ≤ BVal 11 := by
  have h := BVal_ge_sum 11 15 (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  have t0 := bWeight_term_pos 0 11 (7811 / 8000) (by norm_num) fVal_ge_11
  have t1 := bWeight_term_pos 1 11 (591069 / 500000) (by norm_num) fVal_ge_12
  have t2 := bWeight_term_pos 2 11 (282541 / 200000) (by norm_num) fVal_ge_13
  have t3 := bWeight_term_pos 3 11 (1670573 / 1000000) (by norm_num) fVal_ge_14
  have t4 := bWeight_term_pos 4 11 (979281 / 500000) (by norm_num) fVal_ge_15
  have t5 := bWeight_term_pos 5 11 (569961 / 250000) (by norm_num) fVal_ge_16
  have t6 := bWeight_term_pos 6 11 (2637973 / 1000000) (by norm_num) fVal_ge_17
  have t7 := bWeight_term_pos 7 11 (1518461 / 500000) (by norm_num) fVal_ge_18
  have t8 := bWeight_term_pos 8 11 (3481127 / 1000000) (by norm_num) fVal_ge_19
  have t9 := bWeight_term_pos 9 11 (1987767 / 500000) (by norm_num) fVal_ge_20
  have t10 := bWeight_term_pos 10 11 (4525651 / 1000000) (by norm_num) fVal_ge_21
  have t11 := bWeight_term_pos 11 11 (1027523 / 200000) (by norm_num) fVal_ge_22
  have t12 := bWeight_term_pos 12 11 (2909127 / 500000) (by norm_num) fVal_ge_23
  have t13 := bWeight_term_pos 13 11 (1315033 / 200000) (by norm_num) fVal_ge_24
  have t14 := bWeight_term_pos 14 11 (9271 / 1250) (by norm_num) fVal_ge_25
  linarith

public lemma B_ge_12 : 2723 / 625 ≤ BVal 12 := by
  have h := BVal_ge_sum 12 15 (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  have t0 := bWeight_term_pos 0 12 (591069 / 500000) (by norm_num) fVal_ge_12
  have t1 := bWeight_term_pos 1 12 (282541 / 200000) (by norm_num) fVal_ge_13
  have t2 := bWeight_term_pos 2 12 (1670573 / 1000000) (by norm_num) fVal_ge_14
  have t3 := bWeight_term_pos 3 12 (979281 / 500000) (by norm_num) fVal_ge_15
  have t4 := bWeight_term_pos 4 12 (569961 / 250000) (by norm_num) fVal_ge_16
  have t5 := bWeight_term_pos 5 12 (2637973 / 1000000) (by norm_num) fVal_ge_17
  have t6 := bWeight_term_pos 6 12 (1518461 / 500000) (by norm_num) fVal_ge_18
  have t7 := bWeight_term_pos 7 12 (3481127 / 1000000) (by norm_num) fVal_ge_19
  have t8 := bWeight_term_pos 8 12 (1987767 / 500000) (by norm_num) fVal_ge_20
  have t9 := bWeight_term_pos 9 12 (4525651 / 1000000) (by norm_num) fVal_ge_21
  have t10 := bWeight_term_pos 10 12 (1027523 / 200000) (by norm_num) fVal_ge_22
  have t11 := bWeight_term_pos 11 12 (2909127 / 500000) (by norm_num) fVal_ge_23
  have t12 := bWeight_term_pos 12 12 (1315033 / 200000) (by norm_num) fVal_ge_24
  have t13 := bWeight_term_pos 13 12 (9271 / 1250) (by norm_num) fVal_ge_25
  have t14 := bWeight_term_pos 14 12 (8352559 / 1000000) (by norm_num) fVal_ge_26
  linarith

/-! ### Coupled Upper-Set Weight & Universal Positivity Theorem -/

/-- Exact column contribution for negative column `d = -j` (`1 ≤ j ≤ 12`) with tail start `s`. -/
@[expose] public def colWeight (j : ℕ) (s : Option ℕ) (m : ℕ) : ℝ :=
  match s with
  | none => 0
  | some v => alphaCol j * vStar ^ j * zVal ^ ((v : ℤ) - (j : ℤ) - (m : ℤ) - 1) * ZVal (v - j - 1)

/-- Valid coupled tail assignment for threshold `m`:
    every chosen `s_j = some v` satisfies `max (m + 1) (j + 1) ≤ v`, and the
    coupled edges `(-1, -11)` and `(-2, -12)` enforce `s_1 ≤ s_11` and `s_2 ≤ s_12`. -/
@[expose] public def ValidCoupledAssign (m : ℕ) (s : Fin 12 → Option ℕ) : Prop :=
  (∀ j : Fin 12, ∀ v : ℕ, s j = some v → max (m + 1) (j.1 + 2) ≤ v) ∧
  (∀ v11 : ℕ, s ⟨10, by omega⟩ = some v11 → ∃ v1 : ℕ, s ⟨0, by omega⟩ = some v1 ∧ v1 ≤ v11) ∧
  (∀ v12 : ℕ, s ⟨11, by omega⟩ = some v12 → ∃ v2 : ℕ, s ⟨1, by omega⟩ = some v2 ∧ v2 ≤ v12)

public lemma alphaCol_pos (j : ℕ) : 0 < alphaCol j := by
  unfold alphaCol
  have hro : 0 < rhoVal := by linarith [param_order]
  split_ifs <;> positivity

public lemma colWeight_nonneg_of_ge_two {j v m : ℕ} (hv : 2 ≤ v - j - 1) :
    0 ≤ colWeight j (some v) m := by
  unfold colWeight
  have h1 : 0 < alphaCol j := alphaCol_pos j
  have h2 : 0 < vStar := param_order.2.2.2.2.2.2.2.1
  have h3 : 0 < zVal := param_order.1
  have h4 : 0 < ZVal (v - j - 1) := Z_pos_of_ge_two hv
  positivity

/-- Lower bound for any single column `j` with `s = some v`, `max (m + 1) (j + 1) ≤ v`. -/
public lemma colWeight_ge_ind (j : ℕ) (s : Option ℕ) (m : ℕ)
    (hs : ∀ v, s = some v → max (m + 1) (j + 1) ≤ v) :
    (if m ≤ j then alphaCol j * vStar ^ j * zVal ^ (-(m : ℤ)) * (-2603 / 250000)
     else if m = j + 1 then alphaCol j * vStar ^ j * zVal ^ (-(j : ℤ)) * (-9117 / 500000)
     else 0) ≤ colWeight j s m := by
  cases s with
  | none =>
    simp only [colWeight]
    have h1 : 0 < alphaCol j := alphaCol_pos j
    have h2 : 0 < vStar := param_order.2.2.2.2.2.2.2.1
    have h3 : 0 < zVal := param_order.1
    split_ifs
    · have : 0 ≤ alphaCol j * vStar ^ j * zVal ^ (-(m : ℤ)) := by positivity
      nlinarith
    · have : 0 ≤ alphaCol j * vStar ^ j * zVal ^ (-(j : ℤ)) := by positivity
      nlinarith
    · exact le_rfl
  | some v =>
    have hv := hs v rfl
    by_cases h2 : 2 ≤ v - j - 1
    · have hnn := colWeight_nonneg_of_ge_two (j := j) (v := v) (m := m) h2
      have h1 : 0 < alphaCol j := alphaCol_pos j
      have h2' : 0 < vStar := param_order.2.2.2.2.2.2.2.1
      have h3 : 0 < zVal := param_order.1
      split_ifs
      · have : 0 ≤ alphaCol j * vStar ^ j * zVal ^ (-(m : ℤ)) := by positivity
        nlinarith
      · have : 0 ≤ alphaCol j * vStar ^ j * zVal ^ (-(j : ℤ)) := by positivity
        nlinarith
      · exact hnn
    · have hlt : v - j - 1 ≤ 1 := by omega
      have h1 : 0 < alphaCol j := alphaCol_pos j
      have h2' : 0 < vStar := param_order.2.2.2.2.2.2.2.1
      have h3 : 0 < zVal := param_order.1
      have h01 : v - j - 1 = 0 ∨ v - j - 1 = 1 := by omega
      rcases h01 with hv0 | hv1
      · -- v = j + 1, so m ≤ j
        have hmj : m ≤ j := by omega
        have heq : (v : ℤ) - (j : ℤ) - (m : ℤ) - 1 = -(m : ℤ) := by omega
        rw [if_pos hmj]
        dsimp only [colWeight]; rw [hv0, heq]
        exact mul_le_mul_of_nonneg_left Z_0_bounds.1 (by positivity)
      · -- v = j + 2, so m ≤ j + 1
        have hmj1 : m ≤ j + 1 := by omega
        have heq : (v : ℤ) - (j : ℤ) - (m : ℤ) - 1 = 1 - (m : ℤ) := by omega
        dsimp only [colWeight]; rw [hv1, heq]
        split_ifs with hmj hmeq
        · -- m ≤ j: z^(1 - m) * Z(1) ≥ z^(-m) * (-2603/250000) because z * (-9117/500000) ≥ -2603/250000
          have hz_eq : zVal ^ (1 - (m : ℤ)) = zVal * zVal ^ (-(m : ℤ)) := by
            rw [sub_eq_add_neg, zpow_add₀ (ne_of_gt h3), zpow_one]
          rw [hz_eq]
          have hstep : zVal * (-9117 / 500000) ≥ -2603 / 250000 := by unfold zVal; norm_num
          have hZ1 := Z_1_bounds.1
          have hzz : -2603 / 250000 ≤ zVal * ZVal 1 := by nlinarith
          have hpos : 0 ≤ alphaCol j * vStar ^ j * zVal ^ (-(m : ℤ)) := by positivity
          calc alphaCol j * vStar ^ j * zVal ^ (-(m : ℤ)) * (-2603 / 250000)
              ≤ alphaCol j * vStar ^ j * zVal ^ (-(m : ℤ)) * (zVal * ZVal 1) :=
                mul_le_mul_of_nonneg_left hzz hpos
            _ = alphaCol j * vStar ^ j * (zVal * zVal ^ (-(m : ℤ))) * ZVal 1 := by ring
        · subst hmeq
          have heq2 : (1 : ℤ) - ((j + 1 : ℕ) : ℤ) = -(j : ℤ) := by omega
          rw [heq2]
          exact mul_le_mul_of_nonneg_left Z_1_bounds.1 (by positivity)
        · omega

public lemma Z_3_le : ZVal 3 ≤ 11 / 100 := by
  have h := ZVal_le_sum_add_tail 3 6 (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  have hz : zVal = 223 / 625 := rfl
  rw [hz] at h
  have ⟨hr1, _⟩ := rVal_bounds
  have h2r : 1 / (2 * rVal) ≤ 1 / (2 * (44985992277681 / 100000000000000)) :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hz2r : (223 / 625 : ℝ) / (2 * rVal) ≤
      (223 / 625) / (2 * (44985992277681 / 100000000000000)) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have htail : CgVal * (1 / (2 * rVal)) ^ 3 * ((223 / 625 : ℝ) / (2 * rVal)) ^ 6 /
      (1 - (223 / 625 : ℝ) / (2 * rVal)) ≤ 1 / 100 := by
    have ha : CgVal * (1 / (2 * rVal)) ^ 3 ≤
        (997 / 1000) * (1 / (2 * (44985992277681 / 100000000000000)) : ℝ) ^ 3 :=
      mul_le_mul CgVal_le (pow_le_pow_left₀ (by positivity) h2r 3) (by positivity) (by norm_num)
    have hnum : CgVal * (1 / (2 * rVal)) ^ 3 * ((223 / 625 : ℝ) / (2 * rVal)) ^ 6 ≤
        (997 / 1000) * (1 / (2 * (44985992277681 / 100000000000000)) : ℝ) ^ 3 *
          ((223 / 625) / (2 * (44985992277681 / 100000000000000)) : ℝ) ^ 6 :=
      mul_le_mul ha (pow_le_pow_left₀ (by positivity) hz2r 6) (by positivity) (by norm_num)
    have hden : 0 < 1 - (223 / 625 : ℝ) / (2 * rVal) := by
      have : (223 / 625 : ℝ) / (2 * rVal) < 1 := by rw [div_lt_one (by linarith)]; linarith
      linarith
    rw [div_le_iff₀ hden]
    have h3 : (997 / 1000 : ℝ) * (1 / (2 * (44985992277681 / 100000000000000))) ^ 3 *
          ((223 / 625) / (2 * (44985992277681 / 100000000000000))) ^ 6 ≤
        (1 / 100) * (1 - (223 / 625) / (2 * (44985992277681 / 100000000000000))) := by norm_num
    nlinarith
  norm_num at h
  rw [show rVal⁻¹ * (1 / 2) = 1 / (2 * rVal) by ring] at h
  linarith [h, htail, fVal_le_3, fVal_le_4, fVal_le_5, fVal_le_6, fVal_le_7, fVal_le_8]

/-- Analytic lower bound for coupled pair `(1, 11)` when `m ≥ 3`. -/
public lemma coupled_pair_1_11_ge {m : ℕ} (hm : 3 ≤ m) {s1 s11 : Option ℕ}
    (hs1 : ∀ v, s1 = some v → max (m + 1) 2 ≤ v)
    (hs11 : ∀ v, s11 = some v → max (m + 1) 12 ≤ v)
    (hcoup : ∀ v11, s11 = some v11 → ∃ v1, s1 = some v1 ∧ v1 ≤ v11) :
    (if m ≤ 12 then (-8 / 10000000 : ℝ) * zVal ^ (-(m : ℤ)) else 0) ≤
      colWeight 1 s1 m + colWeight 11 s11 m := by
  have h1nn : 0 ≤ colWeight 1 s1 m := by
    cases s1 with
    | none => simp [colWeight]
    | some v1 =>
      have := hs1 v1 rfl
      exact colWeight_nonneg_of_ge_two (by omega)
  cases s11 with
  | none =>
    have h11 : colWeight 11 none m = 0 := rfl
    rw [h11, add_zero]
    have hz : 0 ≤ zVal ^ (-(m : ℤ)) := zpow_nonneg (le_of_lt param_order.1) _
    split_ifs <;> linarith
  | some v11 =>
    have hv11 := hs11 v11 rfl
    by_cases h14 : 14 ≤ v11
    · have h11nn := colWeight_nonneg_of_ge_two (j := 11) (v := v11) (m := m) (by omega)
      have hz : 0 ≤ zVal ^ (-(m : ℤ)) := zpow_nonneg (le_of_lt param_order.1) _
      split_ifs <;> linarith
    · have hm12 : m ≤ 12 := by omega
      rw [if_pos hm12]
      obtain ⟨v1, hv1_eq, hv1_le⟩ := hcoup v11 rfl
      have hv1 := hs1 v1 hv1_eq
      rw [hv1_eq]
      have hz0 : 0 < zVal := param_order.1
      have hz_ne : zVal ≠ 0 := ne_of_gt hz0
      have hro0 : 0 < rhoVal := by linarith [param_order.2.2.2.2.2.2.1]
      have hv0 : 0 ≤ vStar := le_of_lt param_order.2.2.2.2.2.2.2.1
      have hzm_nn : 0 ≤ zVal ^ (-(m : ℤ)) := zpow_nonneg (le_of_lt hz0) _
      have hv1_t : 2 ≤ v1 - 1 - 1 := by omega
      have hcol1 : colWeight 1 (some v1) m =
          (vStar * (zVal ^ (v1 - 2) * ZVal (v1 - 2))) * zVal ^ (-(m : ℤ)) := by
        unfold colWeight alphaCol
        simp only [OfNat.one_ne_ofNat, ↓reduceIte, one_mul, pow_one, Nat.cast_one]
        have hexp : (v1 : ℤ) - 1 - (m : ℤ) - 1 = ((v1 - 2 : ℕ) : ℤ) + -(m : ℤ) := by omega
        rw [hexp, zpow_add₀ hz_ne, zpow_natCast, show v1 - 1 - 1 = v1 - 2 by omega]
        ring
      have hv11_cases : v11 = 12 ∨ v11 = 13 := by omega
      rcases hv11_cases with rfl | rfl
      · -- v11 = 12: v1 - 2 ≤ 10
        have hz : zVal = 223 / 625 := rfl
        have ht10 : (223 / 625 : ℝ) ^ 10 * (69733 / 50000) ≤ zVal ^ (v1 - 2) * ZVal (v1 - 2) := by
          by_cases h2 : v1 - 2 = 2
          · rw [h2, hz]; linarith [Z_2_ge]
          · have h1 := zpow_mul_ZVal_antitone (a := v1 - 2) (b := 10) (by omega) (by omega)
            have h10 : (223 / 625 : ℝ) ^ 10 * (69733 / 50000) ≤ zVal ^ 10 * ZVal 10 := by
              rw [hz]; exact mul_le_mul_of_nonneg_left Z_10_ge (by positivity)
            exact le_trans h10 h1
        have hcol11 : colWeight 11 (some 12) m =
            (rhoVal⁻¹ * vStar ^ 11 * ZVal 0) * zVal ^ (-(m : ℤ)) := by
          unfold colWeight alphaCol
          simp only [↓reduceIte, Nat.cast_ofNat]
          have hexp : (12 : ℤ) - 11 - (m : ℤ) - 1 = -(m : ℤ) := by omega
          rw [hexp]; ring
        rw [hcol1, hcol11, ← add_mul]
        refine mul_le_mul_of_nonneg_right ?_ hzm_nn
        have h1 : (11691270317657 / 20000000000000 : ℝ) * ((223 / 625) ^ 10 * (69733 / 50000)) ≤
            vStar * (zVal ^ (v1 - 2) * ZVal (v1 - 2)) :=
          mul_le_mul vStar_bounds.1 ht10 (by positivity) hv0
        have h2 : (7044245165681 / 5000000000000 : ℝ)⁻¹ * (29228175794143 / 50000000000000) ^ 11 *
            (-2603 / 250000) ≤ rhoVal⁻¹ * vStar ^ 11 * ZVal 0 := by
          have hri : rhoVal⁻¹ ≤ (7044245165681 / 5000000000000 : ℝ)⁻¹ :=
            inv_anti₀ (by norm_num) rhoVal_bounds.1
          have hv11p : vStar ^ 11 ≤ (29228175794143 / 50000000000000 : ℝ) ^ 11 :=
            pow_le_pow_left₀ hv0 vStar_bounds.2 11
          have hprod : rhoVal⁻¹ * vStar ^ 11 ≤
              (7044245165681 / 5000000000000 : ℝ)⁻¹ * (29228175794143 / 50000000000000) ^ 11 :=
            mul_le_mul hri hv11p (pow_nonneg hv0 11) (by norm_num)
          have hnn : 0 ≤ rhoVal⁻¹ * vStar ^ 11 := mul_nonneg (inv_nonneg.mpr (le_of_lt hro0)) (pow_nonneg hv0 11)
          nlinarith [Z_0_bounds.1]
        linarith
      · -- v11 = 13: v1 - 2 ≤ 11
        have hz : zVal = 223 / 625 := rfl
        have ht11 : (223 / 625 : ℝ) ^ 11 * (339763 / 200000) ≤ zVal ^ (v1 - 2) * ZVal (v1 - 2) := by
          by_cases h2 : v1 - 2 = 2
          · rw [h2, hz]; linarith [Z_2_ge]
          · have h1 := zpow_mul_ZVal_antitone (a := v1 - 2) (b := 11) (by omega) (by omega)
            have h11 : (223 / 625 : ℝ) ^ 11 * (339763 / 200000) ≤ zVal ^ 11 * ZVal 11 := by
              rw [hz]; exact mul_le_mul_of_nonneg_left Z_11_ge (by positivity)
            exact le_trans h11 h1
        have hcol11 : colWeight 11 (some 13) m =
            (rhoVal⁻¹ * vStar ^ 11 * zVal * ZVal 1) * zVal ^ (-(m : ℤ)) := by
          unfold colWeight alphaCol
          simp only [↓reduceIte, Nat.cast_ofNat]
          have hexp : (13 : ℤ) - 11 - (m : ℤ) - 1 = 1 + -(m : ℤ) := by omega
          rw [hexp, zpow_add₀ hz_ne, zpow_one]; ring
        rw [hcol1, hcol11, ← add_mul]
        refine mul_le_mul_of_nonneg_right ?_ hzm_nn
        have h1 : (11691270317657 / 20000000000000 : ℝ) * ((223 / 625) ^ 11 * (339763 / 200000)) ≤
            vStar * (zVal ^ (v1 - 2) * ZVal (v1 - 2)) :=
          mul_le_mul vStar_bounds.1 ht11 (by positivity) hv0
        have h2 : (7044245165681 / 5000000000000 : ℝ)⁻¹ * (29228175794143 / 50000000000000) ^ 11 *
            (223 / 625) * (-9117 / 500000) ≤ rhoVal⁻¹ * vStar ^ 11 * zVal * ZVal 1 := by
          have hri : rhoVal⁻¹ ≤ (7044245165681 / 5000000000000 : ℝ)⁻¹ :=
            inv_anti₀ (by norm_num) rhoVal_bounds.1
          have hv11p : vStar ^ 11 ≤ (29228175794143 / 50000000000000 : ℝ) ^ 11 :=
            pow_le_pow_left₀ hv0 vStar_bounds.2 11
          have hprod : rhoVal⁻¹ * vStar ^ 11 * zVal ≤
              (7044245165681 / 5000000000000 : ℝ)⁻¹ * (29228175794143 / 50000000000000) ^ 11 * (223 / 625) := by
            rw [hz]; exact mul_le_mul_of_nonneg_right (mul_le_mul hri hv11p (pow_nonneg hv0 11) (by norm_num)) (by norm_num)
          have hnn : 0 ≤ rhoVal⁻¹ * vStar ^ 11 * zVal :=
            mul_nonneg (mul_nonneg (inv_nonneg.mpr (le_of_lt hro0)) (pow_nonneg hv0 11)) (le_of_lt hz0)
          nlinarith [Z_1_bounds.1]
        linarith

/-- Analytic nonnegativity for coupled pair `(2, 12)` when `m ≥ 4`. -/
public lemma coupled_pair_2_12_nonneg {m : ℕ} (hm : 4 ≤ m) {s2 s12 : Option ℕ}
    (hs2 : ∀ v, s2 = some v → max (m + 1) 3 ≤ v)
    (hs12 : ∀ v, s12 = some v → max (m + 1) 13 ≤ v)
    (hcoup : ∀ v12, s12 = some v12 → ∃ v2, s2 = some v2 ∧ v2 ≤ v12) :
    0 ≤ colWeight 2 s2 m + colWeight 12 s12 m := by
  have h2nn : 0 ≤ colWeight 2 s2 m := by
    cases s2 with
    | none => simp [colWeight]
    | some v2 =>
      have := hs2 v2 rfl
      exact colWeight_nonneg_of_ge_two (by omega)
  cases s12 with
  | none => simp only [colWeight, add_zero]; exact h2nn
  | some v12 =>
    have hv12 := hs12 v12 rfl
    by_cases h15 : 15 ≤ v12
    · linarith [colWeight_nonneg_of_ge_two (j := 12) (v := v12) (m := m) (by omega)]
    · obtain ⟨v2, hv2_eq, hv2_le⟩ := hcoup v12 rfl
      have hv2 := hs2 v2 hv2_eq
      rw [hv2_eq]
      have hz0 : 0 < zVal := param_order.1
      have hz_ne : zVal ≠ 0 := ne_of_gt hz0
      have hzm_nn : 0 ≤ zVal ^ (-(m : ℤ)) := zpow_nonneg (le_of_lt hz0) _
      have hcol2 : colWeight 2 (some v2) m =
          (vStar ^ 2 * (zVal ^ (v2 - 3) * ZVal (v2 - 3))) * zVal ^ (-(m : ℤ)) := by
        unfold colWeight alphaCol
        simp only [show (2 : ℕ) ≠ 11 by decide, show (2 : ℕ) ≠ 12 by decide, ↓reduceIte, one_mul,
          Nat.cast_ofNat]
        have hexp : (v2 : ℤ) - 2 - (m : ℤ) - 1 = ((v2 - 3 : ℕ) : ℤ) + -(m : ℤ) := by omega
        rw [hexp, zpow_add₀ hz_ne, zpow_natCast, show v2 - 2 - 1 = v2 - 3 by omega]
        ring
      have hv12_cases : v12 = 13 ∨ v12 = 14 := by omega
      rcases hv12_cases with rfl | rfl
      · -- v12 = 13: v2 - 3 ≤ 10, and v2 - 3 ≥ m - 2 ≥ 2
        have hcol12 : colWeight 12 (some 13) m =
            ((rhoVal ^ 2)⁻¹ * vStar ^ 12 * ZVal 0) * zVal ^ (-(m : ℤ)) := by
          unfold colWeight alphaCol
          simp only [show (12 : ℕ) ≠ 11 by decide, ↓reduceIte, Nat.cast_ofNat]
          have hexp : (13 : ℤ) - 12 - (m : ℤ) - 1 = -(m : ℤ) := by omega
          rw [hexp]; ring
        rw [hcol2, hcol12, ← add_mul]
        refine mul_nonneg ?_ hzm_nn
        have hz : zVal = 223 / 625 := rfl
        have ht10 : (223 / 625 : ℝ) ^ 10 * (69733 / 50000) ≤ zVal ^ (v2 - 3) * ZVal (v2 - 3) := by
          by_cases h2 : v2 - 3 = 2
          · rw [h2, hz]; linarith [Z_2_ge]
          · have h1 := zpow_mul_ZVal_antitone (a := v2 - 3) (b := 10) (by omega) (by omega)
            have h10 : (223 / 625 : ℝ) ^ 10 * (69733 / 50000) ≤ zVal ^ 10 * ZVal 10 := by
              rw [hz]; exact mul_le_mul_of_nonneg_left Z_10_ge (by positivity)
            exact le_trans h10 h1
        have h1 : (11691270317657 / 20000000000000 : ℝ) ^ 2 * ((223 / 625) ^ 10 * (69733 / 50000)) ≤
            vStar ^ 2 * (zVal ^ (v2 - 3) * ZVal (v2 - 3)) :=
          mul_le_mul (pow_le_pow_left₀ (by norm_num) vStar_bounds.1 2) ht10 (by positivity) (by positivity)
        have h2 : ((7044245165681 / 5000000000000 : ℝ) ^ 2)⁻¹ * (29228175794143 / 50000000000000) ^ 12 *
            (-2603 / 250000) ≤ (rhoVal ^ 2)⁻¹ * vStar ^ 12 * ZVal 0 := by
          have hr2i : (rhoVal ^ 2)⁻¹ ≤ ((7044245165681 / 5000000000000 : ℝ) ^ 2)⁻¹ :=
            inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) rhoVal_bounds.1 2)
          have hv12p : vStar ^ 12 ≤ (29228175794143 / 50000000000000 : ℝ) ^ 12 :=
            pow_le_pow_left₀ (by linarith [param_order]) vStar_bounds.2 12
          have hprod : (rhoVal ^ 2)⁻¹ * vStar ^ 12 ≤
              ((7044245165681 / 5000000000000 : ℝ) ^ 2)⁻¹ * (29228175794143 / 50000000000000) ^ 12 :=
            mul_le_mul hr2i hv12p (by positivity) (by norm_num)
          have hnn : 0 ≤ (rhoVal ^ 2)⁻¹ * vStar ^ 12 := by have := param_order; positivity
          nlinarith [Z_0_bounds.1]
        linarith
      · -- v12 = 14: v2 - 3 ≤ 11, and v2 - 3 ≥ 2
        have hcol12 : colWeight 12 (some 14) m =
            ((rhoVal ^ 2)⁻¹ * vStar ^ 12 * zVal * ZVal 1) * zVal ^ (-(m : ℤ)) := by
          unfold colWeight alphaCol
          simp only [show (12 : ℕ) ≠ 11 by decide, ↓reduceIte, Nat.cast_ofNat]
          have hexp : (14 : ℤ) - 12 - (m : ℤ) - 1 = 1 + -(m : ℤ) := by omega
          rw [hexp, zpow_add₀ hz_ne, zpow_one]; ring
        rw [hcol2, hcol12, ← add_mul]
        refine mul_nonneg ?_ hzm_nn
        have hz : zVal = 223 / 625 := rfl
        have ht11 : (223 / 625 : ℝ) ^ 11 * (339763 / 200000) ≤ zVal ^ (v2 - 3) * ZVal (v2 - 3) := by
          by_cases h2 : v2 - 3 = 2
          · rw [h2, hz]; linarith [Z_2_ge]
          · have h1 := zpow_mul_ZVal_antitone (a := v2 - 3) (b := 11) (by omega) (by omega)
            have h11 : (223 / 625 : ℝ) ^ 11 * (339763 / 200000) ≤ zVal ^ 11 * ZVal 11 := by
              rw [hz]; exact mul_le_mul_of_nonneg_left Z_11_ge (by positivity)
            exact le_trans h11 h1
        have h1 : (11691270317657 / 20000000000000 : ℝ) ^ 2 * ((223 / 625) ^ 11 * (339763 / 200000)) ≤
            vStar ^ 2 * (zVal ^ (v2 - 3) * ZVal (v2 - 3)) :=
          mul_le_mul (pow_le_pow_left₀ (by norm_num) vStar_bounds.1 2) ht11 (by positivity) (by positivity)
        have h2 : ((7044245165681 / 5000000000000 : ℝ) ^ 2)⁻¹ * (29228175794143 / 50000000000000) ^ 12 *
            (223 / 625) * (-9117 / 500000) ≤ (rhoVal ^ 2)⁻¹ * vStar ^ 12 * zVal * ZVal 1 := by
          have hr2i : (rhoVal ^ 2)⁻¹ ≤ ((7044245165681 / 5000000000000 : ℝ) ^ 2)⁻¹ :=
            inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) rhoVal_bounds.1 2)
          have hv12p : vStar ^ 12 ≤ (29228175794143 / 50000000000000 : ℝ) ^ 12 :=
            pow_le_pow_left₀ (by linarith [param_order]) vStar_bounds.2 12
          have hprod : (rhoVal ^ 2)⁻¹ * vStar ^ 12 * zVal ≤
              ((7044245165681 / 5000000000000 : ℝ) ^ 2)⁻¹ * (29228175794143 / 50000000000000) ^ 12 * (223 / 625) := by
            rw [hz]; exact mul_le_mul_of_nonneg_right (mul_le_mul hr2i hv12p (by positivity) (by norm_num)) (by norm_num)
          have hnn : 0 ≤ (rhoVal ^ 2)⁻¹ * vStar ^ 12 * zVal := by have := param_order; positivity
          nlinarith [Z_1_bounds.1]
        linarith

public lemma ind_col_bound {j : ℕ} (hj : j ≤ 10) {s : Option ℕ} {m : ℕ}
    (hs : ∀ v, s = some v → max (m + 1) (j + 1) ≤ v) :
    (if m ≤ j then (29228175794143 / 50000000000000 : ℝ) ^ j * zVal ^ (-(m : ℤ)) * (-2603 / 250000)
     else if m = j + 1 then (29228175794143 / 50000000000000 : ℝ) ^ j * zVal ^ (-(j : ℤ)) * (-9117 / 500000)
     else 0) ≤ colWeight j s m := by
  have h := colWeight_ge_ind j s m hs
  have hal : alphaCol j = 1 := by unfold alphaCol; split_ifs <;> first | omega | rfl
  rw [hal, one_mul] at h
  have hv : vStar ^ j ≤ (29228175794143 / 50000000000000 : ℝ) ^ j :=
    pow_le_pow_left₀ (by linarith [param_order]) vStar_bounds.2 j
  have hz0 : 0 < zVal := param_order.1
  split_ifs at h ⊢
  · have hz : 0 ≤ zVal ^ (-(m : ℤ)) := zpow_nonneg (le_of_lt hz0) _
    nlinarith [mul_le_mul_of_nonneg_right hv hz]
  · have hz : 0 ≤ zVal ^ (-(j : ℤ)) := zpow_nonneg (le_of_lt hz0) _
    nlinarith [mul_le_mul_of_nonneg_right hv hz]
  · exact h

public lemma col11_bound {s : Option ℕ} {m : ℕ} (hm : m ≤ 3)
    (hs : ∀ v, s = some v → max (m + 1) 12 ≤ v) :
    (7044245165681 / 5000000000000 : ℝ)⁻¹ * (29228175794143 / 50000000000000) ^ 11 *
      zVal ^ (-(m : ℤ)) * (-2603 / 250000) ≤ colWeight 11 s m := by
  have h := colWeight_ge_ind 11 s m hs
  rw [if_pos (by omega)] at h
  have hal : alphaCol 11 = rhoVal⁻¹ := by unfold alphaCol; simp
  rw [hal] at h
  have hri : rhoVal⁻¹ ≤ (7044245165681 / 5000000000000 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) rhoVal_bounds.1
  have hv0 : 0 ≤ vStar := by linarith [param_order]
  have hv : vStar ^ 11 ≤ (29228175794143 / 50000000000000 : ℝ) ^ 11 :=
    pow_le_pow_left₀ hv0 vStar_bounds.2 11
  have hz : 0 ≤ zVal ^ (-(m : ℤ)) := zpow_nonneg (le_of_lt param_order.1) _
  have hprod : rhoVal⁻¹ * vStar ^ 11 * zVal ^ (-(m : ℤ)) ≤
      (7044245165681 / 5000000000000 : ℝ)⁻¹ * (29228175794143 / 50000000000000) ^ 11 * zVal ^ (-(m : ℤ)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul hri hv (pow_nonneg hv0 11) (by norm_num)) hz
  nlinarith

public lemma col12_bound {s : Option ℕ} {m : ℕ} (hm : m ≤ 3)
    (hs : ∀ v, s = some v → max (m + 1) 13 ≤ v) :
    ((7044245165681 / 5000000000000 : ℝ) ^ 2)⁻¹ * (29228175794143 / 50000000000000) ^ 12 *
      zVal ^ (-(m : ℤ)) * (-2603 / 250000) ≤ colWeight 12 s m := by
  have h := colWeight_ge_ind 12 s m hs
  rw [if_pos (by omega)] at h
  have hal : alphaCol 12 = (rhoVal ^ 2)⁻¹ := by unfold alphaCol; simp
  rw [hal] at h
  have hr2i : (rhoVal ^ 2)⁻¹ ≤ ((7044245165681 / 5000000000000 : ℝ) ^ 2)⁻¹ :=
    inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) rhoVal_bounds.1 2)
  have hv : vStar ^ 12 ≤ (29228175794143 / 50000000000000 : ℝ) ^ 12 :=
    pow_le_pow_left₀ (by linarith [param_order]) vStar_bounds.2 12
  have hz : 0 ≤ zVal ^ (-(m : ℤ)) := zpow_nonneg (le_of_lt param_order.1) _
  have hprod : (rhoVal ^ 2)⁻¹ * vStar ^ 12 * zVal ^ (-(m : ℤ)) ≤
      ((7044245165681 / 5000000000000 : ℝ) ^ 2)⁻¹ * (29228175794143 / 50000000000000) ^ 12 * zVal ^ (-(m : ℤ)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul hr2i hv (by positivity) (by norm_num)) hz
  nlinarith

/-- **Universal Coupled Upper-Set Positivity Theorem (`C_31a_ub_v2`):**
    For **every** `m : ℕ` and **every** valid coupled tail assignment `s : Fin 12 → Option ℕ`,
    the total upper-set weight `B(m) + ∑_{j=1}^{12} colWeight j (s j) m` is strictly positive! -/
public theorem coupled_upper_set_pos (m : ℕ) (s : Fin 12 → Option ℕ) (hs : ValidCoupledAssign m s) :
    0 < BVal m + ∑ j : Fin 12, colWeight (j.1 + 1) (s j) m := by
  by_cases hm14 : 14 ≤ m
  · have hsum : 0 ≤ ∑ j : Fin 12, colWeight (j.1 + 1) (s j) m := by
      apply sum_nonneg; intro j _
      cases hsj : s j with
      | none => simp [colWeight]
      | some v =>
        have hv := hs.1 j v hsj
        have hj : j.1 ≤ 11 := by omega
        have hv1 : m + 1 ≤ v := le_trans (le_max_left _ _) hv
        exact colWeight_nonneg_of_ge_two (by omega)
    linarith [B_pos_of_ge_three (by omega : 3 ≤ m)]
  · have hsum_eq : (∑ j : Fin 12, colWeight (j.1 + 1) (s j) m) =
        colWeight 1 (s 0) m + colWeight 2 (s 1) m +
        colWeight 3 (s 2) m + colWeight 4 (s 3) m +
        colWeight 5 (s 4) m + colWeight 6 (s 5) m +
        colWeight 7 (s 6) m + colWeight 8 (s 7) m +
        colWeight 9 (s 8) m + colWeight 10 (s 9) m +
        colWeight 11 (s 10) m + colWeight 12 (s 11) m := by
      have huniv : (univ : Finset (Fin 12)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11} := by decide
      rw [huniv]
      rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
        sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
        sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
        sum_insert (by decide), sum_insert (by decide), sum_singleton]
      norm_num
      ring
    rw [hsum_eq]
    have hz : zVal = 223 / 625 := rfl
    have c3 := ind_col_bound (j := 3) (by omega) (hs.1 2)
    have c4 := ind_col_bound (j := 4) (by omega) (hs.1 3)
    have c5 := ind_col_bound (j := 5) (by omega) (hs.1 4)
    have c6 := ind_col_bound (j := 6) (by omega) (hs.1 5)
    have c7 := ind_col_bound (j := 7) (by omega) (hs.1 6)
    have c8 := ind_col_bound (j := 8) (by omega) (hs.1 7)
    have c9 := ind_col_bound (j := 9) (by omega) (hs.1 8)
    have c10 := ind_col_bound (j := 10) (by omega) (hs.1 9)
    interval_cases m
    · -- m = 0
      have c1 := ind_col_bound (j := 1) (by omega) (hs.1 0)
      have c2 := ind_col_bound (j := 2) (by omega) (hs.1 1)
      have c11 := col11_bound (by omega) (hs.1 10)
      have c12 := col12_bound (by omega) (hs.1 11)
      norm_num [hz] at c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12
      linarith [B_ge_0]
    · -- m = 1
      have c1 := ind_col_bound (j := 1) (by omega) (hs.1 0)
      have c2 := ind_col_bound (j := 2) (by omega) (hs.1 1)
      have c11 := col11_bound (by omega) (hs.1 10)
      have c12 := col12_bound (by omega) (hs.1 11)
      norm_num [hz] at c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12
      linarith [B_ge_1]
    · -- m = 2
      have c1 := ind_col_bound (j := 1) (by omega) (hs.1 0)
      have c2 := ind_col_bound (j := 2) (by omega) (hs.1 1)
      have c11 := col11_bound (by omega) (hs.1 10)
      have c12 := col12_bound (by omega) (hs.1 11)
      norm_num [hz] at c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12
      linarith [B_ge_2]
    · -- m = 3
      have p1 := coupled_pair_1_11_ge (m := 3) (by omega) (hs.1 0) (hs.1 10) hs.2.1
      have c2 := ind_col_bound (j := 2) (by omega) (hs.1 1)
      have c12 := col12_bound (by omega) (hs.1 11)
      norm_num [hz] at p1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c12
      linarith [B_ge_3]
    · -- m = 4
      have p1 := coupled_pair_1_11_ge (m := 4) (by omega) (hs.1 0) (hs.1 10) hs.2.1
      have p2 := coupled_pair_2_12_nonneg (m := 4) (by omega) (hs.1 1) (hs.1 11) hs.2.2
      norm_num [hz] at p1 c3 c4 c5 c6 c7 c8 c9 c10
      linarith [B_ge_4]
    · -- m = 5
      have p1 := coupled_pair_1_11_ge (m := 5) (by omega) (hs.1 0) (hs.1 10) hs.2.1
      have p2 := coupled_pair_2_12_nonneg (m := 5) (by omega) (hs.1 1) (hs.1 11) hs.2.2
      norm_num [hz] at p1 c3 c4 c5 c6 c7 c8 c9 c10
      linarith [B_ge_5]
    · -- m = 6
      have p1 := coupled_pair_1_11_ge (m := 6) (by omega) (hs.1 0) (hs.1 10) hs.2.1
      have p2 := coupled_pair_2_12_nonneg (m := 6) (by omega) (hs.1 1) (hs.1 11) hs.2.2
      norm_num [hz] at p1 c3 c4 c5 c6 c7 c8 c9 c10
      linarith [B_ge_6]
    · -- m = 7
      have p1 := coupled_pair_1_11_ge (m := 7) (by omega) (hs.1 0) (hs.1 10) hs.2.1
      have p2 := coupled_pair_2_12_nonneg (m := 7) (by omega) (hs.1 1) (hs.1 11) hs.2.2
      norm_num [hz] at p1 c3 c4 c5 c6 c7 c8 c9 c10
      linarith [B_ge_7]
    · -- m = 8
      have p1 := coupled_pair_1_11_ge (m := 8) (by omega) (hs.1 0) (hs.1 10) hs.2.1
      have p2 := coupled_pair_2_12_nonneg (m := 8) (by omega) (hs.1 1) (hs.1 11) hs.2.2
      norm_num [hz] at p1 c3 c4 c5 c6 c7 c8 c9 c10
      linarith [B_ge_8]
    · -- m = 9
      have p1 := coupled_pair_1_11_ge (m := 9) (by omega) (hs.1 0) (hs.1 10) hs.2.1
      have p2 := coupled_pair_2_12_nonneg (m := 9) (by omega) (hs.1 1) (hs.1 11) hs.2.2
      norm_num [hz] at p1 c3 c4 c5 c6 c7 c8 c9 c10
      linarith [B_ge_9]
    · -- m = 10
      have p1 := coupled_pair_1_11_ge (m := 10) (by omega) (hs.1 0) (hs.1 10) hs.2.1
      have p2 := coupled_pair_2_12_nonneg (m := 10) (by omega) (hs.1 1) (hs.1 11) hs.2.2
      norm_num [hz] at p1 c3 c4 c5 c6 c7 c8 c9 c10
      linarith [B_ge_10]
    · -- m = 11
      have p1 := coupled_pair_1_11_ge (m := 11) (by omega) (hs.1 0) (hs.1 10) hs.2.1
      have p2 := coupled_pair_2_12_nonneg (m := 11) (by omega) (hs.1 1) (hs.1 11) hs.2.2
      norm_num [hz] at p1 c3 c4 c5 c6 c7 c8 c9 c10
      linarith [B_ge_11]
    · -- m = 12
      have p1 := coupled_pair_1_11_ge (m := 12) (by omega) (hs.1 0) (hs.1 10) hs.2.1
      have p2 := coupled_pair_2_12_nonneg (m := 12) (by omega) (hs.1 1) (hs.1 11) hs.2.2
      norm_num [hz] at p1 c3 c4 c5 c6 c7 c8 c9 c10
      linarith [B_ge_12]
    · -- m = 13
      have p1 := coupled_pair_1_11_ge (m := 13) (by omega) (hs.1 0) (hs.1 10) hs.2.1
      have p2 := coupled_pair_2_12_nonneg (m := 13) (by omega) (hs.1 1) (hs.1 11) hs.2.2
      norm_num [hz] at p1 c3 c4 c5 c6 c7 c8 c9 c10
      linarith [B_pos_of_ge_three (m := 13) (by omega)]

/-! ## Section 6: Exact KL Divergence `Delta` & Master Theorem -/

@[expose] public def deltaSeries : ℝ :=
  ∑' d : ℕ, thetaVal ^ (d + 1) / ((d + 1 : ℝ) * (2 - qVal ^ (d + 1)))

@[expose] public def DeltaVal : ℝ := Real.log (HVal / (4 * rVal)) + deltaSeries

public lemma summable_deltaSeries :
    Summable (fun d : ℕ => thetaVal ^ (d + 1) / ((d + 1 : ℝ) * (2 - qVal ^ (d + 1)))) := by
  have hp := param_order
  have hq0 : 0 < qVal := hp.2.2.2.1
  have ht0 : 0 < thetaVal := hp.2.2.2.2.2.2.2.2.2.1
  have ht1 : thetaVal < 1 := hp.2.2.2.2.2.2.2.2.2.2.1
  have hgeom : Summable (fun d : ℕ => thetaVal ^ d) :=
    summable_geometric_of_lt_one (le_of_lt ht0) ht1
  refine Summable.of_nonneg_of_le (fun d => ?_) (fun d => ?_) hgeom
  · have hq : qVal ^ (d + 1) ≤ 1 := pow_le_one₀ (le_of_lt hq0) (le_of_lt hp.2.2.2.2.1)
    have hden : 0 < 2 - qVal ^ (d + 1) := by linarith
    positivity
  · have hq : qVal ^ (d + 1) ≤ 1 := pow_le_one₀ (le_of_lt hq0) (le_of_lt hp.2.2.2.2.1)
    have hden : (1 : ℝ) ≤ (d + 1 : ℝ) * (2 - qVal ^ (d + 1)) := by
      have hd1 : (1 : ℝ) ≤ d + 1 := by linarith
      nlinarith
    have htp : thetaVal ^ (d + 1) ≤ thetaVal ^ d := by
      rw [pow_succ]; nlinarith [pow_nonneg (le_of_lt ht0) d]
    rw [div_le_iff₀ (by linarith)]
    nlinarith [pow_nonneg (le_of_lt ht0) d]

/-- Exact geometric-series lower bound for `deltaSeries` via `-Real.log (1 - θ q^k)`. -/
public lemma deltaSeries_ge_log_sum (K : ℕ) :
    (∑ k ∈ range K, (1 / (2 : ℝ) ^ (k + 1)) * (-Real.log (1 - thetaVal * qVal ^ k))) ≤
      deltaSeries := by
  have hp := param_order
  have hq0 : 0 < qVal := hp.2.2.2.1
  have ht0 : 0 < thetaVal := hp.2.2.2.2.2.2.2.2.2.1
  have hlog : ∀ k : ℕ, HasSum (fun d : ℕ => (thetaVal * qVal ^ k) ^ (d + 1) / (d + 1 : ℝ))
      (-Real.log (1 - thetaVal * qVal ^ k)) := by
    intro k
    have hq : qVal ^ k ≤ 1 := pow_le_one₀ (le_of_lt hq0) (le_of_lt hp.2.2.2.2.1)
    have habs : |thetaVal * qVal ^ k| < 1 := by
      rw [abs_of_nonneg (by positivity)]; nlinarith
    simpa [Nat.cast_add, Nat.cast_one] using Real.hasSum_pow_div_log_of_abs_lt_one habs
  have hsum_k : HasSum
      (fun d : ℕ => ∑ k ∈ range K, (1 / (2 : ℝ) ^ (k + 1)) *
        ((thetaVal * qVal ^ k) ^ (d + 1) / (d + 1 : ℝ)))
      (∑ k ∈ range K, (1 / (2 : ℝ) ^ (k + 1)) * (-Real.log (1 - thetaVal * qVal ^ k))) := by
    simpa using hasSum_sum (s := range K) fun k _ => (hlog k).mul_left (1 / (2 : ℝ) ^ (k + 1))
  rw [← hsum_k.tsum_eq]
  unfold deltaSeries
  refine hsum_k.summable.tsum_le_tsum (fun d => ?_) summable_deltaSeries
  have hfact : (∑ k ∈ range K, (1 / (2 : ℝ) ^ (k + 1)) *
      ((thetaVal * qVal ^ k) ^ (d + 1) / (d + 1 : ℝ))) =
      (thetaVal ^ (d + 1) / (d + 1 : ℝ)) * ((1 / 2 : ℝ) * ∑ k ∈ range K, (qVal ^ (d + 1) / 2) ^ k) := by
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    have hpow : (thetaVal * qVal ^ k) ^ (d + 1) = thetaVal ^ (d + 1) * (qVal ^ (d + 1)) ^ k := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k (d + 1)]
    have h2 : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by rw [pow_succ]; ring
    rw [hpow, h2, div_pow]
    have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
    have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
    field_simp [hd1, h2k]
  rw [hfact]
  have hqd_nn : 0 ≤ qVal ^ (d + 1) / 2 := by positivity
  have hqd_lt : qVal ^ (d + 1) / 2 < 1 := by
    have : qVal ^ (d + 1) ≤ 1 := pow_le_one₀ (le_of_lt hq0) (le_of_lt hp.2.2.2.2.1)
    linarith
  have hgeom_le : ∑ k ∈ range K, (qVal ^ (d + 1) / 2) ^ k ≤ 1 / (1 - qVal ^ (d + 1) / 2) := by
    rw [geom_sum_eq (ne_of_lt hqd_lt)]
    have hden : 0 < 1 - qVal ^ (d + 1) / 2 := by linarith
    have h1 : ((qVal ^ (d + 1) / 2) ^ K - 1) / (qVal ^ (d + 1) / 2 - 1) =
        (1 - (qVal ^ (d + 1) / 2) ^ K) / (1 - qVal ^ (d + 1) / 2) := by
      rw [← neg_div_neg_eq]; congr 1 <;> ring
    rw [h1]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hqd_nn K]) (le_of_lt hden)
  have h2q : (1 / 2 : ℝ) * (1 / (1 - qVal ^ (d + 1) / 2)) = 1 / (2 - qVal ^ (d + 1)) := by
    have hne : 2 - qVal ^ (d + 1) ≠ 0 := by linarith
    have hne2 : 1 - qVal ^ (d + 1) / 2 ≠ 0 := by linarith
    field_simp [hne, hne2]
  have hstep : (1 / 2 : ℝ) * ∑ k ∈ range K, (qVal ^ (d + 1) / 2) ^ k ≤ 1 / (2 - qVal ^ (d + 1)) := by
    rw [← h2q]; exact mul_le_mul_of_nonneg_left hgeom_le (by norm_num)
  have hpre : 0 ≤ thetaVal ^ (d + 1) / (d + 1 : ℝ) := by positivity
  calc (thetaVal ^ (d + 1) / (d + 1 : ℝ)) * ((1 / 2 : ℝ) * ∑ k ∈ range K, (qVal ^ (d + 1) / 2) ^ k)
      ≤ (thetaVal ^ (d + 1) / (d + 1 : ℝ)) * (1 / (2 - qVal ^ (d + 1))) :=
        mul_le_mul_of_nonneg_left hstep hpre
    _ = thetaVal ^ (d + 1) / ((d + 1 : ℝ) * (2 - qVal ^ (d + 1))) := by
        rw [div_mul_div_comm, mul_one]

/-! ### High-precision `Real.log` rational enclosures -/

public lemma log_two_bounds :
    693147180559945309 / 1000000000000000000 ≤ Real.log 2 ∧
    Real.log 2 ≤ 69314718055994531 / 100000000000000000 := by
  have h2 : (2 : ℝ) = (5 / 4) ^ 3 * (128 / 125) := by norm_num
  have hlog : Real.log 2 = 3 * Real.log (5 / 4) + Real.log (128 / 125) := by
    rw [h2, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  rw [hlog]
  have h1lo := le_log_of_ge_one 10 (x := (5 / 4 : ℝ)) (by norm_num)
  have h1hi := log_le_of_ge_one 10 (x := (5 / 4 : ℝ)) (by norm_num)
  have h2lo := le_log_of_ge_one 5 (x := (128 / 125 : ℝ)) (by norm_num)
  have h2hi := log_le_of_ge_one 5 (x := (128 / 125 : ℝ)) (by norm_num)
  simp only [atanhSum, Finset.sum_range_succ, Finset.sum_range_zero] at h1lo h1hi h2lo h2hi
  norm_num at h1lo h1hi h2lo h2hi
  constructor <;> linarith

public lemma log_2z_ge : -337432697716337431 / 1000000000000000000 ≤ Real.log (2 * zVal) := by
  have hz : 2 * zVal = (5 / 7 : ℝ) * (3122 / 3125) := by unfold zVal; norm_num
  rw [hz, Real.log_mul (by norm_num) (by norm_num)]
  have h1 := le_log_of_le_one 11 (x := (5 / 7 : ℝ)) (by norm_num) (by norm_num)
  have h2 := le_log_of_le_one 2 (x := (3122 / 3125 : ℝ)) (by norm_num) (by norm_num)
  simp only [atanhSum, Finset.sum_range_succ, Finset.sum_range_zero] at h1 h2
  norm_num at h1 h2
  linarith

public lemma log_lam_le : Real.log lamVal ≤ -205260292010178117 / 250000000000000000 := by
  have hlam : lamVal = (2 : ℝ) ^ (-1 : ℤ) * (22 / 25) * (2 * lamVal * 25 / 22) := by
    unfold lamVal; norm_num
  have hrat : 2 * lamVal * 25 / 22 = 101450942671631413425 / 101457092405402533888 := by
    unfold lamVal; norm_num
  have hlog : Real.log lamVal = -Real.log 2 + Real.log (22 / 25) +
      Real.log (101450942671631413425 / 101457092405402533888) := by
    rw [hrat] at hlam
    rw [hlam, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_zpow]
    norm_num
  rw [hlog]
  have h1 := log_le_of_le_one 8 (x := (22 / 25 : ℝ)) (by norm_num) (by norm_num)
  have h2 := log_le_of_le_one 2 (x := (101450942671631413425 / 101457092405402533888 : ℝ))
    (by norm_num) (by norm_num)
  simp only [atanhSum, Finset.sum_range_succ, Finset.sum_range_zero] at h1 h2
  norm_num at h1 h2
  linarith [log_two_bounds.1]

public lemma log_H4r_ge : -203555018113 / 500000000000 ≤ Real.log (HVal / (4 * rVal)) := by
  have ⟨_, hr2⟩ := rVal_bounds
  have ⟨hH1, _⟩ := HVal_bounds
  have hle : (665570949357 / 1000000000000 : ℝ) ≤ HVal / (4 * rVal) := by
    rw [le_div_iff₀ (by linarith [param_order])]; nlinarith
  have h1 := Real.log_le_log (by norm_num) hle
  have hsplit : (665570949357 / 1000000000000 : ℝ) =
      (2 / 3) * (1996712848071 / 2000000000000) := by norm_num
  have hlog : Real.log (665570949357 / 1000000000000 : ℝ) =
      Real.log (2 / 3) + Real.log (1996712848071 / 2000000000000) := by
    rw [hsplit, Real.log_mul (by norm_num) (by norm_num)]
  have h2 := le_log_of_le_one 10 (x := (2 / 3 : ℝ)) (by norm_num) (by norm_num)
  have h3 := le_log_of_le_one 3 (x := (1996712848071 / 2000000000000 : ℝ))
    (by norm_num) (by norm_num)
  simp only [atanhSum, Finset.sum_range_succ, Finset.sum_range_zero] at h2 h3
  norm_num at h2 h3
  linarith

public lemma arg_hi_bound (k : ℕ) (arg_hi : ℝ)
    (h : 1 - (398825220993 / 1000000000000 : ℝ) * (15862715566997 / 20000000000000) ^ k ≤ arg_hi) :
    1 - thetaVal * qVal ^ k ≤ arg_hi := by
  have hq := pow_le_pow_left₀ (by norm_num) qVal_bounds.1 k
  have ht := thetaVal_bounds.1
  have hprod : (398825220993 / 1000000000000 : ℝ) * (15862715566997 / 20000000000000) ^ k ≤
      thetaVal * qVal ^ k :=
    mul_le_mul ht hq (by positivity) (by linarith [param_order])
  linarith

public lemma neg_log_sub_ge (N k m : ℕ) (arg_hi term_lo : ℝ)
    (harg : 1 - thetaVal * qVal ^ k ≤ arg_hi)
    (hpos : 0 < arg_hi)
    (hm_bound : term_lo ≤ (m : ℝ) * (693147180559945309 / 1000000000000000000) -
      if (2 : ℝ) ^ m * arg_hi ≥ 1 then
        (atanhSum N (((2 : ℝ) ^ m * arg_hi - 1) / ((2 : ℝ) ^ m * arg_hi + 1)) +
          2 * (((2 : ℝ) ^ m * arg_hi - 1) / ((2 : ℝ) ^ m * arg_hi + 1)) ^ (2 * N + 1) /
            ((2 * N + 1 : ℝ) * (1 - (((2 : ℝ) ^ m * arg_hi - 1) / ((2 : ℝ) ^ m * arg_hi + 1)) ^ 2)))
      else
        -atanhSum N ((1 - (2 : ℝ) ^ m * arg_hi) / (1 + (2 : ℝ) ^ m * arg_hi))) :
    term_lo ≤ -Real.log (1 - thetaVal * qVal ^ k) := by
  have hp := param_order
  have h1pos : 0 < 1 - thetaVal * qVal ^ k := by
    have : qVal ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    nlinarith
  have hle : Real.log (1 - thetaVal * qVal ^ k) ≤ Real.log arg_hi := Real.log_le_log h1pos harg
  have hshift : Real.log arg_hi = Real.log ((2 : ℝ) ^ m * arg_hi) - (m : ℝ) * Real.log 2 := by
    rw [Real.log_mul (by positivity) (ne_of_gt hpos), Real.log_pow]; ring
  have hlog2_m : (m : ℝ) * (693147180559945309 / 1000000000000000000) ≤ (m : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left log_two_bounds.1 (Nat.cast_nonneg m)
  split_ifs at hm_bound with hge
  · have hu := log_le_of_ge_one N hge
    linarith
  · have hlt : (2 : ℝ) ^ m * arg_hi < 1 := lt_of_not_ge hge
    have hu := log_le_of_le_one N (by positivity) (le_of_lt hlt)
    linarith

public lemma deltaSeries_ge :
    (1 / 2 ^ 1 : ℝ) * (508869573069 / 1000000000000) +
    (1 / 2 ^ 2 : ℝ) * (190134519973 / 500000000000) +
    (1 / 2 ^ 3 : ℝ) * (72216270833 / 250000000000) +
    (1 / 2 ^ 4 : ℝ) * (55469601953 / 250000000000) +
    (1 / 2 ^ 5 : ℝ) * (34353229103 / 200000000000) +
    (1 / 2 ^ 6 : ℝ) * (133732309157 / 1000000000000) +
    (1 / 2 ^ 7 : ℝ) * (20912476371 / 200000000000) +
    (1 / 2 ^ 8 : ℝ) * (82016915507 / 1000000000000) +
    (1 / 2 ^ 9 : ℝ) * (64489867707 / 1000000000000) +
    (1 / 2 ^ 10 : ℝ) * (50803738759 / 1000000000000) +
    (1 / 2 ^ 11 : ℝ) * (40080424481 / 1000000000000) +
    (1 / 2 ^ 12 : ℝ) * (7914100191 / 250000000000) +
    (1 / 2 ^ 13 : ℝ) * (5005021027 / 200000000000) +
    (1 / 2 ^ 14 : ℝ) * (2474584951 / 125000000000) +
    (1 / 2 ^ 15 : ℝ) * (15669180001 / 1000000000000) +
    (1 / 2 ^ 16 : ℝ) * (3101895981 / 250000000000) +
    (1 / 2 ^ 17 : ℝ) * (614264929 / 62500000000) +
    (1 / 2 ^ 18 : ℝ) * (6083741 / 781250000) +
    (1 / 2 ^ 19 : ℝ) * (1234263111 / 200000000000) +
    (1 / 2 ^ 20 : ℝ) * (4891563057 / 1000000000000) +
    (1 / 2 ^ 21 : ℝ) * (775541779 / 200000000000) +
    (1 / 2 ^ 22 : ℝ) * (3074315187 / 1000000000000) +
    (1 / 2 ^ 23 : ℝ) * (2437573549 / 1000000000000) +
    (1 / 2 ^ 24 : ℝ) * (15462713 / 8000000000) ≤ deltaSeries := by
  have hmain := deltaSeries_ge_log_sum 24
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hmain
  have h0 := neg_log_sub_ge 6 0 1 (601174779007 / 1000000000000) (508869573069 / 1000000000000)
    (arg_hi_bound 0 _ (by norm_num)) (by norm_num)
    (by simp only [atanhSum, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  have h1 := neg_log_sub_ge 6 1 1 (683677447923 / 1000000000000) (190134519973 / 500000000000)
    (arg_hi_bound 1 _ (by norm_num)) (by norm_num)
    (by simp only [atanhSum, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  have h2 := neg_log_sub_ge 6 2 0 (749113266449 / 1000000000000) (72216270833 / 250000000000)
    (arg_hi_bound 2 _ (by norm_num)) (by norm_num)
    (by simp only [atanhSum, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  have h3 := neg_log_sub_ge 6 3 0 (801012755307 / 1000000000000) (55469601953 / 250000000000)
    (arg_hi_bound 3 _ (by norm_num)) (by norm_num)
    (by simp only [atanhSum, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  have h4 := neg_log_sub_ge 6 4 0 (842176096799 / 1000000000000) (34353229103 / 200000000000)
    (arg_hi_bound 4 _ (by norm_num)) (by norm_num)
    (by simp only [atanhSum, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  have h5 := neg_log_sub_ge 6 5 0 (874824215693 / 1000000000000) (133732309157 / 1000000000000)
    (arg_hi_bound 5 _ (by norm_num)) (by norm_num)
    (by simp only [atanhSum, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  have h6 := neg_log_sub_ge 3 6 0 (900718606883 / 1000000000000) (20912476371 / 200000000000)
    (arg_hi_bound 6 _ (by norm_num)) (by norm_num)
    (by simp only [atanhSum, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  have h7 := neg_log_sub_ge 3 7 0 (460628187497 / 500000000000) (82016915507 / 1000000000000)
    (arg_hi_bound 7 _ (by norm_num)) (by norm_num)
    (by simp only [atanhSum, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  have h8 := neg_log_sub_ge 3 8 0 (937545613691 / 1000000000000) (64489867707 / 1000000000000)
    (arg_hi_bound 8 _ (by norm_num)) (by norm_num)
    (by simp only [atanhSum, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  have h9 := neg_log_sub_ge 3 9 0 (118808148963 / 125000000000) (50803738759 / 1000000000000)
    (arg_hi_bound 9 _ (by norm_num)) (by norm_num)
    (by simp only [atanhSum, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  have h10 := neg_log_sub_ge 3 10 0 (960712171267 / 1000000000000) (40080424481 / 1000000000000)
    (arg_hi_bound 10 _ (by norm_num)) (by norm_num)
    (by simp only [atanhSum, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  have h11 := neg_log_sub_ge 3 11 0 (484419708689 / 500000000000) (7914100191 / 250000000000)
    (arg_hi_bound 11 _ (by norm_num)) (by norm_num)
    (by simp only [atanhSum, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  have h12 := neg_log_sub_ge 3 12 0 (121910678381 / 125000000000) (5005021027 / 200000000000)
    (arg_hi_bound 12 _ (by norm_num)) (by norm_num)
    (by simp only [atanhSum, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  have h13 := neg_log_sub_ge 3 13 0 (490198993973 / 500000000000) (2474584951 / 125000000000)
    (arg_hi_bound 13 _ (by norm_num)) (by norm_num)
    (by simp only [atanhSum, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  have h14 := neg_log_sub_ge 3 14 0 (15382077233 / 15625000000) (15669180001 / 1000000000000)
    (arg_hi_bound 14 _ (by norm_num)) (by norm_num)
    (by simp only [atanhSum, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  have h15 := neg_log_sub_ge 3 15 0 (123458634097 / 125000000000) (3101895981 / 250000000000)
    (arg_hi_bound 15 _ (by norm_num)) (by norm_num)
    (by simp only [atanhSum, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  have h16 := neg_log_sub_ge 3 16 0 (495109950219 / 500000000000) (614264929 / 62500000000)
    (arg_hi_bound 16 _ (by norm_num)) (by norm_num)
    (by simp only [atanhSum, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  have h17 := neg_log_sub_ge 3 17 0 (496121526561 / 500000000000) (6083741 / 781250000)
    (arg_hi_bound 17 _ (by norm_num)) (by norm_num)
    (by simp only [atanhSum, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  have h18 := neg_log_sub_ge 3 18 0 (9938476879 / 10000000000) (1234263111 / 200000000000)
    (arg_hi_bound 18 _ (by norm_num)) (by norm_num)
    (by simp only [atanhSum, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  have h19 := neg_log_sub_ge 3 19 0 (497560190577 / 500000000000) (4891563057 / 1000000000000)
    (arg_hi_bound 19 _ (by norm_num)) (by norm_num)
    (by simp only [atanhSum, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  have h20 := neg_log_sub_ge 3 20 0 (996129799709 / 1000000000000) (775541779 / 200000000000)
    (arg_hi_bound 20 _ (by norm_num)) (by norm_num)
    (by simp only [atanhSum, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  have h21 := neg_log_sub_ge 3 21 0 (12461630071 / 12500000000) (3074315187 / 1000000000000)
    (arg_hi_bound 21 _ (by norm_num)) (by norm_num)
    (by simp only [atanhSum, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  have h22 := neg_log_sub_ge 3 22 0 (24939134873 / 25000000000) (2437573549 / 1000000000000)
    (arg_hi_bound 22 _ (by norm_num)) (by norm_num)
    (by simp only [atanhSum, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  have h23 := neg_log_sub_ge 3 23 0 (199613805521 / 200000000000) (15462713 / 8000000000)
    (arg_hi_bound 23 _ (by norm_num)) (by norm_num)
    (by simp only [atanhSum, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  linarith

/-- Certified lower bound `DeltaVal ≥ 1170001433 / 10^12 > 0`. -/
public theorem DeltaVal_ge : 1170001433 / 1000000000000 ≤ DeltaVal := by
  unfold DeltaVal
  linarith [log_H4r_ge, deltaSeries_ge]

/-- **Master Theorem (`C_31a_ub_v2`):**
    Certifies the exact upper bound `< 8219629193816215 / 10^16 = 0.8219629193816215`. -/
public theorem c31a_ub_v2_master_theorem :
    (2 * Real.log (2 * zVal) + (1 / (2 : ℝ) ^ 26) * DeltaVal) / Real.log lamVal <
      8219629193816215 / 10 ^ 16 := by
  have hlam : Real.log lamVal < 0 := by linarith [log_lam_le]
  rw [div_lt_iff_of_neg hlam]
  have hnum : (8219629193816215 / 10 ^ 16 : ℝ) * Real.log lamVal ≤
      (8219629193816215 / 10 ^ 16 : ℝ) * (-205260292010178117 / 250000000000000000) :=
    mul_le_mul_of_nonneg_left log_lam_le (by norm_num)
  have h2z := log_2z_ge
  have hD := DeltaVal_ge
  linarith

/-- Strict improvement over live `[TirC31a2026]` (`0.8219629193816920`),
    open PR `#1111` (`0.8219629193816782`), `[Gu2026]`, and `[Tom2026]`. -/
public theorem c31a_ub_v2_beats_live :
    (2 * Real.log (2 * zVal) + (1 / (2 : ℝ) ^ 26) * DeltaVal) / Real.log lamVal <
      8219629193816782 / 10 ^ 16 ∧
    (8219629193816215 / 10 ^ 16 : ℝ) < 8219629193816782 / 10 ^ 16 ∧
    (8219629193816782 / 10 ^ 16 : ℝ) < 8219629193816920 / 10 ^ 16 ∧
    (8219629193816920 / 10 ^ 16 : ℝ) < 82196291938286845 / 10 ^ 17 := by
  exact ⟨lt_trans c31a_ub_v2_master_theorem (by norm_num), by norm_num, by norm_num, by norm_num⟩

end


end PalomarBase.C_31a_ub_v2
