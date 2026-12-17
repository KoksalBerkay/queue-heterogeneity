import QueueHeterogeneity.Policy
import Mathlib.Algebra.BigOperators.Fin

/-! # Two servers: identification of cutoffs and strict comparisons -/

namespace QueueHeterogeneity

open scoped BigOperators
open Finset

/-- The ordered two-server vector (M-s,s), omitting the endpoint s=0. -/
def twoStaff (M s : ℝ) (hf : 0 < M-s) (hs : 0 < s) : Staffing 1 where
  rate j := if j.val = 0 then M-s else s
  rate_pos := by intro j; split <;> assumption

theorem two_prefix_zero {M s : ℝ} (hf : 0 < M-s) (hs : 0 < s) :
    prefixRate (twoStaff M s hf hs) 0 = 0 := by
  simp [prefixRate]

theorem two_prefix_one {M s : ℝ} (hf : 0 < M-s) (hs : 0 < s) :
    prefixRate (twoStaff M s hf hs) 1 = M-s := by
  simp [prefixRate, twoStaff]

theorem two_prefix_large {M s : ℝ} (hf : 0 < M-s) (hs : 0 < s)
    {k : ℕ} (hk : 2 ≤ k) : prefixRate (twoStaff M s hf hs) k = M := by
  have h0 : 0 < k := by omega
  have h1 : 1 < k := by omega
  simp [prefixRate, twoStaff, Fin.sum_univ_two, h0, h1]

theorem two_capacity {M s : ℝ} (hf : 0 < M-s) (hs : 0 < s) :
    capacity (twoStaff M s hf hs) = M :=
  two_prefix_large hf hs (by decide)

theorem two_prefix_comparison {M s t : ℝ} (hf : 0 < M-s) (hs : 0 < s)
    (hg : 0 < M-t) (ht : 0 < t) (hst : s ≤ t) (k : ℕ) :
    prefixRate (twoStaff M t hg ht) k ≤ prefixRate (twoStaff M s hf hs) k := by
  cases k with
  | zero => simp [two_prefix_zero]
  | succ k =>
    cases k with
    | zero =>
      change prefixRate (twoStaff M t hg ht) 1 ≤ prefixRate (twoStaff M s hf hs) 1
      rw [two_prefix_one, two_prefix_one]
      linarith
    | succ k => rw [two_prefix_large hg ht (by omega), two_prefix_large hf hs (by omega)]

/-- Slow-server cutoff k+1; k waiting states use only the fast server. -/
def twoProfile (k : ℕ) : Profile 1 where
  count n := if n = 0 then 0 else if n ≤ k then 1 else 2
  count_zero := by simp
  count_mono := by
    intro a b hab
    by_cases ha : a = 0
    · simp [ha]
    · have hb : b ≠ 0 := by omega
      by_cases hb' : b ≤ k
      · simp [ha, hb, hb', le_trans hab hb']
      · simp [ha, hb, hb']; split <;> omega
  count_pos := by intro n; simp; split <;> omega
  count_le := by
    intro n
    by_cases hn : n = 0
    · simp [hn]
    · by_cases h : n ≤ k <;> simp [hn, h]
  eventual := ⟨k+1, by
    intro n hn
    have hn' : n ≠ 0 := by omega
    have hn'' : ¬n ≤ k := by omega
    simp [hn', hn'']⟩

@[simp] theorem twoProfile_zero_eq_allActive : twoProfile 0 = allActive 1 := by
  have hc : (twoProfile 0).count = (allActive 1).count := by
    funext n
    cases n <;> simp [twoProfile, allActive]
  cases h₁ : twoProfile 0
  cases h₂ : allActive 1
  simp only [h₁, h₂] at hc ⊢
  subst_vars
  rfl

theorem profiles_two_exhaustive (p : Profile 1) : ∃ k, p = twoProfile k := by
  have hex : ∃ n, p.count n = 2 := by
    obtain ⟨N,hN⟩ := p.eventual
    exact ⟨N, hN N le_rfl⟩
  let T := Nat.find hex
  have hT : p.count T = 2 := Nat.find_spec hex
  have hTpos : 0 < T := by
    by_contra! h
    have he : T=0 := by omega
    rw [he, p.count_zero] at hT
    omega
  refine ⟨T - 1, ?_⟩
  have hc : p.count = (twoProfile (T-1)).count := by
    funext n
    change p.count n = if n = 0 then 0 else if n ≤ T-1 then 1 else 2
    by_cases hn : n=0
    · simp [hn,p.count_zero]
    · simp only [hn, ite_false]
      have hpos : 0 < p.count n := by
        obtain ⟨i,hi⟩ : ∃ i, n=i+1 := ⟨n-1, by omega⟩
        rw [hi]; exact p.count_pos i
      have hle : p.count n ≤ 2 := p.count_le n
      split
      · rename_i h
        have h' : n < T := by omega
        have hmin : ¬p.count n = 2 := Nat.find_min hex h'
        omega
      · rename_i h
        have hm : p.count T ≤ p.count n := p.count_mono (by omega)
        omega
  cases hp : p
  cases hq : twoProfile (T - 1)
  simp only [hp, hq] at hc ⊢
  subst_vars
  rfl

theorem two_death {M s : ℝ} (hf : 0 < M-s) (hs : 0 < s) (k n : ℕ) :
    deathRate (twoStaff M s hf hs) (twoProfile k) n =
      (if n + 1 ≤ k then M - s else M) := by
  unfold deathRate
  simp only [twoProfile, Nat.succ_ne_zero, ite_false]
  split
  · exact two_prefix_one hf hs
  · exact two_prefix_large hf hs le_rfl

theorem two_reward (k n : ℕ) : reward (twoProfile k) n =
    (n : ℝ) + if n = 0 then 0 else if n ≤ k then 1 else 2 := by
  unfold reward
  by_cases hn : n=0
  · simp [twoProfile, hn]
  · by_cases h : n ≤ k <;> simp [twoProfile, hn,h]

theorem two_opt_mono_pos {lam M s t : ℝ} (hlam : 0 < lam) (hstable : lam < M)
    (hf : 0 < M-s) (hs : 0 < s) (hg : 0 < M-t) (ht : 0 < t) (hst : s ≤ t) :
    optimum lam (twoStaff M s hf hs) ≤ optimum lam (twoStaff M t hg ht) := by
  apply optimum_majorization hlam
  · simpa only [two_capacity] using hstable
  · simp only [two_capacity]
  · exact two_prefix_comparison hf hs hg ht hst

theorem two_fixed_strict {lam M s t : ℝ} (hlam : 0 < lam) (hstable : lam < M)
    (hf : 0 < M-s) (hs : 0 < s) (hg : 0 < M-t) (ht : 0 < t) (hst : s < t)
    {k : ℕ} (hk : 0 < k) :
    response lam (twoStaff M s hf hs) (twoProfile k) <
      response lam (twoStaff M t hg ht) (twoProfile k) := by
  apply response_strict_first (twoProfile k) hlam
  · simpa only [two_capacity] using hstable
  · simpa only [two_capacity] using hstable
  · exact two_prefix_comparison hf hs hg ht hst.le
  · rw [two_death, two_death, ite_eq_left (by omega), ite_eq_left (by omega)]
    linarith

noncomputable def twoWeight (a r : ℝ) (k n : ℕ) : ℝ :=
  a ^ min n k * r ^ (n-k)

theorem two_weight_eq {lam M s : ℝ} (hf : 0 < M-s) (hs : 0 < s) (k n : ℕ) :
    weight lam (deathRate (twoStaff M s hf hs) (twoProfile k)) n =
      twoWeight (lam / (M-s)) (lam / M) k n := by
  induction n with
  | zero => simp [twoWeight]
  | succ n ih =>
    rw [weight_succ, two_death, ih]
    by_cases h : n+1 ≤ k
    · simp [twoWeight, h, Nat.min_eq_left (show n ≤ k by omega),
        Nat.sub_eq_zero_of_le (show n ≤ k by omega), Nat.sub_eq_zero_of_le h, pow_succ]
    · have h' : k ≤ n := by omega
      simp [twoWeight, h, Nat.min_eq_right h', Nat.min_eq_right (show k ≤ n+1 by omega),
        show n+1-k = (n-k)+1 by omega, pow_succ, mul_assoc]

end QueueHeterogeneity
