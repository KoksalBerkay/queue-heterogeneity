import QueueHeterogeneity.Policy

/-! # Eligibility, invariant probabilities, and the service occupancy identity -/

namespace QueueHeterogeneity

open scoped BigOperators
open Finset

theorem profile_admits_eventually {m : ℕ} (p : Profile m) (j : Fin (m+1)) :
    ∃ n, j.val < p.count n := by
  obtain ⟨N,hN⟩ := p.eventual
  exact ⟨N, by rw [hN N le_rfl]; exact j.isLt⟩

noncomputable def threshold {m : ℕ} (p : Profile m) (j : Fin (m+1)) : ℕ :=
  Nat.find (profile_admits_eventually p j)

theorem admits_iff_threshold {m : ℕ} (p : Profile m) (j : Fin (m+1)) (n : ℕ) :
    j.val < p.count n ↔ threshold p j ≤ n := by
  refine ⟨Nat.find_min' (profile_admits_eventually p j), ?_⟩
  intro hn
  exact (Nat.find_spec (profile_admits_eventually p j)).trans_le (p.count_mono hn)

def eligible {m : ℕ} (p : Profile m) (j : Fin (m+1)) (n : ℕ) : ℝ :=
  if j.val < p.count n then 1 else 0

theorem eligible_sum {m : ℕ} (p : Profile m) (n : ℕ) :
    (∑ j : Fin (m+1), eligible p j n) = (p.count n : ℝ) := by
  unfold eligible
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (if j < p.count n then 1 else 0 : ℝ))]
  calc
    _ = ∑ j ∈ range (p.count n), (if j < p.count n then 1 else 0 : ℝ) := by
      symm
      apply sum_subset (range_mono (p.count_le n))
      intro j h1 h2
      exact ite_eq_right (fun h => h2 (mem_range.mpr h))
    _ = _ := by
      have he : ∀ j ∈ range (p.count n), (if j < p.count n then 1 else 0 : ℝ) = 1 :=
        fun j hj => ite_eq_left (mem_range.mp hj)
      rw [sum_congr rfl he]
      simp

theorem stationary_unique_balance {lam : ℝ} {d q : ℕ → ℝ}
    (hlam : 0 < lam) (hd : ∀ n, 0 < d n)
    (hw : Summable (weight lam d)) (hq : (∑' n, q n) = 1)
    (hbalance : ∀ n, d n * q (n+1) = lam * q n) :
    q = stationary lam d := by
  have hshape (n : ℕ) : q n = q 0 * weight lam d n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [weight_succ]
      have he := congrArg (fun x : ℝ => x / d n) (hbalance n)
      have hp : d n ≠ 0 := (hd n).ne'
      field_simp [hp] at he ⊢
      rw [he,ih]; ring
  have hnorm : q 0 * mass (weight lam d) = 1 := by
    unfold mass
    rw [← tsum_mul_left, ← hq]
    congr 1
    funext n
    exact (hshape n).symm
  funext n
  rw [hshape,stationary]
  apply (eq_div_iff (mass_pos_of_weight hlam hd hw).ne').2
  rw [mul_right_comm, hnorm, one_mul]

/-- Each valid stationary occupancy mean is forced by the same waiting law.
The balance equation is exactly the expectation of a single event that resets
a server's service class. -/
theorem aggregate_reward {m : ℕ} (a : Staffing m) (p : Profile m) {lam : ℝ}
    (hlam : 0 < lam) (hstable : lam < capacity a)
    (busy : Fin (m+1) → ℝ)
    (hbalance : ∀ j, busy j =
      (1-a.rate j/(capacity a+lam))*busy j +
      (a.rate j/(capacity a+lam)) *
        (∑' n, stationary lam (deathRate a p) n * eligible p j n)) :
    (∑' n, stationary lam (deathRate a p) n * (n : ℝ)) + ∑ j, busy j =
      mean (weight lam (deathRate a p)) (reward p) := by
  let pi := stationary lam (deathRate a p)
  have h := queue_summable a p hlam hstable
  have hw := h.1
  have hp : ∀ n, 0 ≤ pi n := by
    intro n
    exact div_nonneg (weight_pos hlam (deathRate_pos a p) n).le
      (mass_pos_of_weight hlam (deathRate_pos a p) hw).le
  have hpsum : Summable pi := hw.div_const _
  have hpr : Summable (fun n => pi n * reward p n) := by
    simpa only [pi, stationary, div_mul_eq_mul_div] using
      h.2.div_const (mass (weight lam (deathRate a p)))
  have hwait : Summable (fun n => pi n * (n : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (hp n) (Nat.cast_nonneg n)) ?_ hpr
    intro n
    have hf : (n : ℝ) ≤ reward p n := by
      unfold reward
      exact le_add_of_nonneg_right (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_left hf (hp n)
  have he : ∀ j : Fin (m+1), Summable (fun n => pi n * eligible p j n) := by
    intro j
    refine Summable.of_nonneg_of_le ?_ ?_ hpsum
    · intro n
      unfold eligible
      split <;> simp [hp n]
    · intro n
      unfold eligible
      split <;> simp [hp n]
  have hbusy (j : Fin (m+1)) : busy j = ∑' n, pi n * eligible p j n :=
    occupancy_from_reset _ _ _ (div_pos (a.rate_pos j) (add_pos (capacity_pos a) hlam)) (hbalance j)
  change (∑' n, pi n * (n : ℝ)) + ∑ j, busy j = _
  calc
    _ = (∑' n, pi n * (n : ℝ)) + ∑' n, ∑ j : Fin (m+1), pi n * eligible p j n := by
      simp_rw [hbusy]
      rw [Summable.tsum_finsetSum (fun j _ => he j)]
    _ = ∑' n, (pi n * (n : ℝ) + ∑ j : Fin (m+1), pi n * eligible p j n) :=
      (hwait.tsum_add (summable_sum (fun j _ => he j))).symm
    _ = ∑' n, pi n * reward p n := by
      congr 1
      funext n
      rw [← mul_sum,eligible_sum,reward,mul_add]
    _ = _ := by
      simp only [pi,stationary,mean,moment,div_mul_eq_mul_div,tsum_div_const]

end QueueHeterogeneity
