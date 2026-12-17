import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

/-! # Stationary weights and monotone rewards

The death coefficient indexed by n is the transition rate from n+1 to n.
Weights are not probabilities until normalized by their sum. -/

namespace QueueHeterogeneity

open scoped BigOperators
open Filter Finset

noncomputable def weight (arrival : ℝ) (death : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => weight arrival death n * (arrival / death n)

@[simp] theorem weight_zero (arrival : ℝ) (death : ℕ → ℝ) :
    weight arrival death 0 = 1 := rfl

theorem weight_succ (arrival : ℝ) (death : ℕ → ℝ) (n : ℕ) :
    weight arrival death (n + 1) = weight arrival death n * (arrival / death n) := rfl

theorem weight_pos {arrival : ℝ} {death : ℕ → ℝ}
    (ha : 0 < arrival) (hd : ∀ n, 0 < death n) (n : ℕ) :
    0 < weight arrival death n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [weight_succ]
    exact mul_pos ih (div_pos ha (hd n))

theorem weight_balance {arrival : ℝ} {death : ℕ → ℝ} {n : ℕ}
    (hd : death n ≠ 0) :
    death n * weight arrival death (n + 1) = arrival * weight arrival death n := by
  rw [weight_succ]
  field_simp

theorem weight_cross {arrival : ℝ} {fast slow : ℕ → ℝ}
    (ha : 0 < arrival) (hf : ∀ n, 0 < fast n) (hs : ∀ n, 0 < slow n)
    (hdom : ∀ n, slow n ≤ fast n) {i j : ℕ} (hij : i ≤ j) :
    weight arrival fast j * weight arrival slow i ≤
      weight arrival fast i * weight arrival slow j := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    subst i
    exact le_rfl
  | succ j ih =>
    by_cases hi : i ≤ j
    · have hdiv : arrival / fast j ≤ arrival / slow j :=
        div_le_div_of_nonneg_left ha.le (hs j) (hdom j)
      calc
        _ = (weight arrival fast j * weight arrival slow i) * (arrival / fast j) := by
          rw [weight_succ]; ring
        _ ≤ (weight arrival fast i * weight arrival slow j) * (arrival / fast j) :=
          mul_le_mul_of_nonneg_right (ih hi) (div_nonneg ha.le (hf j).le)
        _ ≤ (weight arrival fast i * weight arrival slow j) * (arrival / slow j) :=
          mul_le_mul_of_nonneg_left hdiv
            (mul_nonneg (weight_pos ha hf i).le (weight_pos ha hs j).le)
        _ = _ := by rw [weight_succ]; ring
    · have he : i = j + 1 := by omega
      subst i
      exact le_rfl

noncomputable def mass (w : ℕ → ℝ) : ℝ := ∑' n, w n
noncomputable def moment (w f : ℕ → ℝ) : ℝ := ∑' n, w n * f n
noncomputable def mean (w f : ℕ → ℝ) : ℝ := moment w f / mass w

noncomputable def partialMass (w : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ range N, w i

noncomputable def partialMoment (w f : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ range N, w i * f i

noncomputable def pairGap (a b f : ℕ → ℝ) (i j : ℕ) : ℝ :=
  (a i * b j - a j * b i) * (f j - f i)

private theorem pair_gap_nonneg {a b f : ℕ → ℝ} (hf : Monotone f)
    (hcross : ∀ i j, i ≤ j → a j * b i ≤ a i * b j) (i j : ℕ) :
    0 ≤ pairGap a b f i j := by
  unfold pairGap
  rcases le_total i j with h | h
  · exact mul_nonneg (sub_nonneg.mpr (hcross i j h)) (sub_nonneg.mpr (hf h))
  · exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (hcross j i h)) (sub_nonpos.mpr (hf h))

theorem pair_sum_identity (a b f : ℕ → ℝ) (N : ℕ) :
    (∑ i ∈ range N, ∑ j ∈ range N, pairGap a b f i j) =
      2 * (partialMoment b f N * partialMass a N -
        partialMoment a f N * partialMass b N) := by
  unfold partialMoment partialMass
  calc
    _ = ∑ i ∈ range N, ∑ j ∈ range N,
        (a i * (b j * f j) + (b i * f i) * a j -
          (a i * f i) * b j - b i * (a j * f j)) := by
        apply sum_congr rfl
        intro i hi
        apply sum_congr rfl
        intro j hj
        unfold pairGap
        ring
    _ = _ := by
        simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul]
        ring

theorem tendsto_partialMass {w : ℕ → ℝ} (hw : Summable w) :
    Tendsto (partialMass w) atTop (nhds (mass w)) := by
  exact hw.hasSum.tendsto_sum_nat

theorem tendsto_partialMoment {w f : ℕ → ℝ}
    (hw : Summable (fun n => w n * f n)) :
    Tendsto (partialMoment w f) atTop (nhds (moment w f)) := by
  exact hw.hasSum.tendsto_sum_nat

/-- Comparing one term of the nonnegative double sum preserves a strict margin in the limit. -/
theorem pair_to_moment_gap {a b f : ℕ → ℝ}
    (ha : Summable a) (hb : Summable b)
    (ham : Summable (fun n => a n * f n)) (hbm : Summable (fun n => b n * f n))
    (hf : Monotone f) (hcross : ∀ i j, i ≤ j → a j * b i ≤ a i * b j)
    (i j : ℕ) :
    pairGap a b f i j ≤ 2 * (moment b f * mass a - moment a f * mass b) := by
  have ht := (((tendsto_partialMoment hbm).mul (tendsto_partialMass ha)).sub
    ((tendsto_partialMoment ham).mul (tendsto_partialMass hb))).const_mul (2 : ℝ)
  apply ge_of_tendsto ht
  filter_upwards [eventually_ge_atTop (max i j + 1)] with N hN
  have hi : i ∈ range N := mem_range.mpr (by omega)
  have hj : j ∈ range N := mem_range.mpr (by omega)
  calc
    _ ≤ (∑ j' ∈ range N, pairGap a b f i j') :=
      single_le_sum (fun j' _ => pair_gap_nonneg hf hcross i j') hj
    _ ≤ (∑ i' ∈ range N, ∑ j' ∈ range N, pairGap a b f i' j') :=
      single_le_sum (fun i' _ => sum_nonneg fun j' _ => pair_gap_nonneg hf hcross i' j') hi
    _ = _ := pair_sum_identity a b f N

theorem mean_mono_likelihood {a b f : ℕ → ℝ}
    (ha : Summable a) (hb : Summable b)
    (ham : Summable (fun n => a n * f n)) (hbm : Summable (fun n => b n * f n))
    (hza : 0 < mass a) (hzb : 0 < mass b) (hf : Monotone f)
    (hcross : ∀ i j, i ≤ j → a j * b i ≤ a i * b j) :
    mean a f ≤ mean b f := by
  unfold mean
  apply (div_le_div_iff₀ hza hzb).2
  have h := pair_to_moment_gap ha hb ham hbm hf hcross 0 0
  simp [pairGap] at h
  linarith

theorem mean_strict_likelihood {a b f : ℕ → ℝ}
    (ha : Summable a) (hb : Summable b)
    (ham : Summable (fun n => a n * f n)) (hbm : Summable (fun n => b n * f n))
    (hza : 0 < mass a) (hzb : 0 < mass b) (hf : Monotone f)
    (hcross : ∀ i j, i ≤ j → a j * b i ≤ a i * b j)
    {i j : ℕ} (hwitness : 0 < pairGap a b f i j) :
    mean a f < mean b f := by
  unfold mean
  apply (div_lt_div_iff₀ hza hzb).2
  have h := hwitness.trans_le (pair_to_moment_gap ha hb ham hbm hf hcross i j)
  linarith

theorem weight_eventual_geometric {lam M : ℝ} {d : ℕ → ℝ} {N : ℕ}
    (h : ∀ n, N ≤ n → d n = M) (k : ℕ) :
    weight lam d (N + k) = weight lam d N * (lam / M) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, weight_succ, h (N + k) (by omega), ih, pow_succ]
    ring

theorem weight_summable {lam M : ℝ} {d : ℕ → ℝ} {N : ℕ}
    (h : ∀ n, N ≤ n → d n = M) (hr : ‖lam / M‖ < 1) :
    Summable (weight lam d) := by
  apply (summable_nat_add_iff N).1
  have hsum := (summable_geometric_of_norm_lt_one hr).mul_left (weight lam d N)
  simpa only [Nat.add_comm _ N, weight_eventual_geometric h] using hsum

theorem moment_summable_affine {lam M C : ℝ} {d : ℕ → ℝ} {f : ℕ → ℝ} {N : ℕ}
    (h : ∀ n, N ≤ n → d n = M) (hf : ∀ n, N ≤ n → f n = (n : ℝ) + C)
    (hr : ‖lam / M‖ < 1) :
    Summable (fun n => weight lam d n * f n) := by
  apply (summable_nat_add_iff N).1
  have h1 := (summable_geometric_of_norm_lt_one hr).mul_left ((N : ℝ) + C)
  have h2 := (hasSum_coe_mul_geometric_of_norm_lt_one hr).summable
  have hsum := (h1.add h2).mul_left (weight lam d N)
  convert hsum using 1
  funext k
  rw [Nat.add_comm k N, weight_eventual_geometric h k, hf (N + k) (by omega), Nat.cast_add]
  ring

theorem mass_pos_of_weight {lam : ℝ} {d : ℕ → ℝ}
    (ha : 0 < lam) (hd : ∀ n, 0 < d n) (hw : Summable (weight lam d)) :
    0 < mass (weight lam d) := by
  exact hw.tsum_pos (fun n => (weight_pos ha hd n).le) 0 (by simp)

noncomputable def stationary (lam : ℝ) (d : ℕ → ℝ) (n : ℕ) : ℝ :=
    weight lam d n / mass (weight lam d)

theorem stationary_normalized {lam : ℝ} {d : ℕ → ℝ}
    (ha : 0 < lam) (hd : ∀ n, 0 < d n) (hw : Summable (weight lam d)) :
    (∑' n, stationary lam d n) = 1 := by
  unfold stationary
  rw [tsum_div_const, ← mass]
  exact div_self (mass_pos_of_weight ha hd hw).ne'

theorem stationary_balance {lam : ℝ} {d : ℕ → ℝ}
    (hd : ∀ n, 0 < d n) (n : ℕ) :
    d n * stationary lam d (n + 1) = lam * stationary lam d n := by
  simpa only [stationary, mul_div_assoc] using
    congrArg (fun x => x / mass (weight lam d)) (weight_balance (arrival := lam) (hd n).ne')

end QueueHeterogeneity
