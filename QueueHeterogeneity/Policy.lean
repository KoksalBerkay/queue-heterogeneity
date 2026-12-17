import QueueHeterogeneity.Comparison

/-! # The sorted threshold class and its optimum -/

namespace QueueHeterogeneity

open scoped BigOperators
open Finset

/-- Rates are indexed in nonincreasing order when interpreting a staffing comparison.
The algebra of ordered prefixes does not need a separate sorting hypothesis. -/
structure Staffing (m : ℕ) where
  rate : Fin (m + 1) → ℝ
  rate_pos : ∀ j, 0 < rate j

/-- The total speed among the first k servers, indexed from zero. -/
noncomputable def prefixRate {m : ℕ} (a : Staffing m) (k : ℕ) : ℝ :=
  ∑ j : Fin (m + 1), if j.val < k then a.rate j else 0

noncomputable def capacity {m : ℕ} (a : Staffing m) : ℝ :=
  prefixRate a (m + 1)

theorem prefix_nonneg {m : ℕ} (a : Staffing m) (k : ℕ) :
    0 ≤ prefixRate a k := by
  unfold prefixRate
  exact sum_nonneg fun j _ => by split <;> simp [(a.rate_pos j).le]

theorem prefix_pos {m : ℕ} (a : Staffing m) {k : ℕ} (hk : 0 < k) :
    0 < prefixRate a k := by
  let j : Fin (m + 1) := ⟨0, by omega⟩
  have hterm : 0 < (if j.val < k then a.rate j else 0) := by
    simpa [j, hk] using a.rate_pos j
  apply hterm.trans_le
  unfold prefixRate
  apply single_le_sum (f := fun j : Fin (m + 1) => if j.val < k then a.rate j else 0)
  · intro i hi
    split <;> simp [(a.rate_pos i).le]
  · exact mem_univ j

theorem capacity_pos {m : ℕ} (a : Staffing m) : 0 < capacity a :=
  prefix_pos a (Nat.zero_lt_succ m)

/-- The first count(n) ordered servers admit a primary at waiting level n.
Every ordered finite threshold vector with its fastest threshold equal to one
has this form, and conversely. There are m+1 servers. -/
structure Profile (m : ℕ) where
  count : ℕ → ℕ
  count_zero : count 0 = 0
  count_mono : Monotone count
  count_pos : ∀ n, 0 < count (n + 1)
  count_le : ∀ n, count n ≤ m + 1
  eventual : ∃ N, ∀ n, N ≤ n → count n = m + 1

def allActive (m : ℕ) : Profile m where
  count n := if n = 0 then 0 else m + 1
  count_zero := by simp
  count_mono := by
    intro a b hab
    by_cases ha : a = 0
    · simp [ha]
    · have hb : b ≠ 0 := by omega
      simp [ha, hb]
  count_pos := by simp
  count_le := by intro n; split <;> omega
  eventual := ⟨1, by
    intro n hn
    have h : n ≠ 0 := by omega
    simp [h]⟩

noncomputable def deathRate {m : ℕ} (a : Staffing m) (p : Profile m) (n : ℕ) : ℝ :=
  prefixRate a (p.count (n + 1))

theorem deathRate_pos {m : ℕ} (a : Staffing m) (p : Profile m) (n : ℕ) :
    0 < deathRate a p n :=
  prefix_pos a (p.count_pos n)

def reward {m : ℕ} (p : Profile m) (n : ℕ) : ℝ :=
  (n : ℝ) + (p.count n : ℝ)

theorem reward_strictMono {m : ℕ} (p : Profile m) : StrictMono (reward p) := by
  intro i j hij
  have h1 : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
  have h2 : (p.count i : ℝ) ≤ (p.count j : ℝ) := by exact_mod_cast p.count_mono hij.le
  exact add_lt_add_of_lt_of_le h1 h2

theorem reward_nonneg {m : ℕ} (p : Profile m) (n : ℕ) : 0 ≤ reward p n := by
  unfold reward
  positivity

theorem queue_summable {m : ℕ} (a : Staffing m) (p : Profile m)
    {lam : ℝ} (hlam : 0 < lam) (hstable : lam < capacity a) :
    Summable (weight lam (deathRate a p)) ∧
      Summable (fun n => weight lam (deathRate a p) n * reward p n) := by
  obtain ⟨N, hN⟩ := p.eventual
  have htail : ∀ n, N ≤ n → deathRate a p n = capacity a := by
    intro n hn
    unfold deathRate capacity
    rw [hN (n + 1) (by omega)]
  have hr : ‖lam / capacity a‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (div_pos hlam (capacity_pos a))]
    exact (div_lt_one (capacity_pos a)).2 hstable
  refine ⟨weight_summable htail hr, moment_summable_affine (C := ((m+1 : ℕ) : ℝ)) htail ?_ hr⟩
  intro n hn
  unfold reward
  rw [hN n hn]

noncomputable def response {m : ℕ} (lam : ℝ) (a : Staffing m) (p : Profile m) : ℝ :=
  mean (weight lam (deathRate a p)) (reward p) / lam

theorem response_nonneg {m : ℕ} (a : Staffing m) (p : Profile m)
    {lam : ℝ} (hlam : 0 < lam) (hstable : lam < capacity a) :
    0 ≤ response lam a p := by
  have h := (queue_summable a p hlam hstable).1
  unfold response mean moment
  exact div_nonneg (div_nonneg (tsum_nonneg fun n =>
    mul_nonneg (weight_pos hlam (deathRate_pos a p) n).le (reward_nonneg p n))
    (mass_pos_of_weight hlam (deathRate_pos a p) h).le) hlam.le

/-- Increasing every ordered prefixRate rate weakly improves the same threshold profile. -/
theorem response_mono_prefix {m : ℕ} {a b : Staffing m} (p : Profile m)
    {lam : ℝ} (hlam : 0 < lam) (ha : lam < capacity a) (hb : lam < capacity b)
    (hdom : ∀ k, prefixRate b k ≤ prefixRate a k) :
    response lam a p ≤ response lam b p := by
  obtain ⟨hwa, hma⟩ := queue_summable a p hlam ha
  obtain ⟨hwb, hmb⟩ := queue_summable b p hlam hb
  unfold response
  apply div_le_div_of_nonneg_right _ hlam.le
  apply mean_mono_likelihood hwa hwb hma hmb
    (mass_pos_of_weight hlam (deathRate_pos a p) hwa)
    (mass_pos_of_weight hlam (deathRate_pos b p) hwb)
    (reward_strictMono p).monotone
  intro i j hij
  exact weight_cross hlam (deathRate_pos a p) (deathRate_pos b p)
    (fun n => hdom (p.count (n + 1))) hij

/-- A strict improvement in the first death rate suffices for a strict improvement. -/
theorem response_strict_first {m : ℕ} {a b : Staffing m} (p : Profile m)
    {lam : ℝ} (hlam : 0 < lam) (ha : lam < capacity a) (hb : lam < capacity b)
    (hdom : ∀ k, prefixRate b k ≤ prefixRate a k)
    (hstrict : deathRate b p 0 < deathRate a p 0) :
    response lam a p < response lam b p := by
  obtain ⟨hwa, hma⟩ := queue_summable a p hlam ha
  obtain ⟨hwb, hmb⟩ := queue_summable b p hlam hb
  unfold response
  apply div_lt_div_of_pos_right _ hlam
  apply mean_strict_likelihood hwa hwb hma hmb
    (mass_pos_of_weight hlam (deathRate_pos a p) hwa)
    (mass_pos_of_weight hlam (deathRate_pos b p) hwb)
    (reward_strictMono p).monotone
    (fun i j hij => weight_cross hlam (deathRate_pos a p) (deathRate_pos b p)
      (fun n => hdom (p.count (n + 1))) hij) (i := 0) (j := 1)
  unfold pairGap
  apply mul_pos
  · simp only [weight_zero, one_mul, mul_one, weight_succ, weight_zero]
    exact sub_pos.mpr (div_lt_div_of_pos_left hlam (deathRate_pos b p 0) hstrict)
  · exact sub_pos.mpr ((reward_strictMono p) (by omega))

noncomputable def optimum {m : ℕ} (lam : ℝ) (a : Staffing m) : ℝ :=
  sInf (Set.range (response lam a))

theorem response_bddBelow {m : ℕ} (a : Staffing m) {lam : ℝ}
    (hlam : 0 < lam) (ha : lam < capacity a) :
    BddBelow (Set.range (response lam a)) := by
  refine ⟨0, ?_⟩
  rintro x ⟨p, rfl⟩
  exact response_nonneg a p hlam ha

theorem optimum_le_response {m : ℕ} (a : Staffing m) (p : Profile m) {lam : ℝ}
    (hlam : 0 < lam) (ha : lam < capacity a) :
    optimum lam a ≤ response lam a p :=
  csInf_le (response_bddBelow a hlam ha) ⟨p, rfl⟩

theorem le_optimum {m : ℕ} (a : Staffing m) {lam x : ℝ}
    (h : ∀ p, x ≤ response lam a p) : x ≤ optimum lam a := by
  unfold optimum
  have hnon : (Set.range (response lam a)).Nonempty :=
    ⟨response lam a (allActive m), Set.mem_range_self (allActive m)⟩
  apply le_csInf hnon
  rintro y ⟨p, rfl⟩
  exact h p

/-- The formal many-server majorization theorem. More concentrated (a)
has no larger minimal stationary primary sojourn than more balanced (b). -/
theorem optimum_majorization {m : ℕ} {a b : Staffing m} {lam : ℝ}
    (hlam : 0 < lam) (hstable : lam < capacity a)
    (hTotal : capacity a = capacity b)
    (hdom : ∀ k, prefixRate b k ≤ prefixRate a k) :
    optimum lam a ≤ optimum lam b := by
  have hb := hTotal ▸ hstable
  apply le_optimum b
  intro p
  exact (optimum_le_response a p hlam hstable).trans (response_mono_prefix p hlam hstable hb hdom)

/-- The service occupancy identity from one uniformized state update. -/
theorem occupancy_from_reset (busy accepted completionProb : ℝ)
    (hp : 0 < completionProb)
    (hbalance : busy = (1 - completionProb) * busy + completionProb * accepted) :
    busy = accepted := by
  by_contra hne
  have hzero : completionProb * (busy - accepted) = 0 := by linarith
  exact hne (sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hp.ne'))

end QueueHeterogeneity
