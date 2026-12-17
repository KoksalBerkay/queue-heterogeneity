import QueueHeterogeneity.Plateau

/-! # Optimized two-server response: plateau, attainment, strict improvement -/

namespace QueueHeterogeneity

open scoped BigOperators
open Finset

structure TwoParameters where
  lam : ℝ
  total : ℝ
  slow : ℝ
  arrival_pos : 0 < lam
  stable : lam < total
  slow_pos : 0 < slow
  fast_pos : 0 < total-slow

namespace TwoParameters

def staff (p : TwoParameters) : Staffing 1 :=
  twoStaff p.total p.slow p.fast_pos p.slow_pos

noncomputable def r (p : TwoParameters) : ℝ := p.lam / p.total
noncomputable def a (p : TwoParameters) : ℝ := p.lam / (p.total-p.slow)
noncomputable def x (p : TwoParameters) : ℝ := p.slow / p.total

theorem total_pos (p : TwoParameters) : 0 < p.total := p.arrival_pos.trans p.stable
theorem r_pos (p : TwoParameters) : 0 < p.r := div_pos p.arrival_pos p.total_pos
theorem r_lt_one (p : TwoParameters) : p.r < 1 := (div_lt_one p.total_pos).2 p.stable
theorem r_norm (p : TwoParameters) : ‖p.r‖ < 1 := by
  rw [Real.norm_eq_abs, abs_of_pos p.r_pos]
  exact p.r_lt_one
theorem a_pos (p : TwoParameters) : 0 < p.a := div_pos p.arrival_pos p.fast_pos
theorem x_pos (p : TwoParameters) : 0 < p.x := div_pos p.slow_pos p.total_pos
theorem relation (p : TwoParameters) : p.r = (1-p.x)*p.a := by
  unfold r x a
  field_simp [p.total_pos.ne',p.fast_pos.ne']

noncomputable def cutoff (p : TwoParameters) : ℝ :=
    1 / (2+1/(1-p.r))

noncomputable def baseResponse (p : TwoParameters) : ℝ := baseMean p.r / p.lam

theorem capacity_eq (p : TwoParameters) : capacity p.staff = p.total :=
  two_capacity p.fast_pos p.slow_pos

theorem stable_staff (p : TwoParameters) : p.lam < capacity p.staff := by
  rw [p.capacity_eq]
  exact p.stable

theorem weight_eq (p : TwoParameters) (k : ℕ) :
    weight p.lam (deathRate p.staff (twoProfile k)) = twoWeight p.a p.r k := by
  funext n
  exact two_weight_eq p.fast_pos p.slow_pos k n

theorem two_mass_pos (p : TwoParameters) (k : ℕ) :
    0 < mass (twoWeight p.a p.r k) := by
  rw [← p.weight_eq k]
  exact mass_pos_of_weight p.arrival_pos (deathRate_pos p.staff (twoProfile k))
    (queue_summable p.staff (twoProfile k) p.arrival_pos p.stable_staff).1

theorem exact_response_gap (p : TwoParameters) (k : ℕ) :
    response p.lam p.staff (twoProfile k) =
      (baseMean p.r + centered p.a p.r k / mass (twoWeight p.a p.r k)) / p.lam := by
  unfold response
  rw [p.weight_eq k]
  congr 1
  have h := mean_baseline_gap p.a p.r_norm k (p.two_mass_pos k)
  linarith

theorem all_active_response (p : TwoParameters) :
    response p.lam p.staff (twoProfile 0) = p.baseResponse := by
  rw [p.exact_response_gap 0, centered_zero p.a p.r_norm]
  simp [baseResponse]

theorem response_plateau (p : TwoParameters) (h : p.cutoff ≤ p.x) :
    optimum p.lam p.staff = p.baseResponse := by
  apply le_antisymm
  · rw [← p.all_active_response]
    exact optimum_le_response p.staff (twoProfile 0) p.arrival_pos p.stable_staff
  · apply le_optimum p.staff
    intro prof
    obtain ⟨k, rfl⟩ := profiles_two_exhaustive prof
    rw [p.exact_response_gap k, baseResponse]
    apply div_le_div_of_nonneg_right _ p.arrival_pos.le
    apply le_add_of_nonneg_right
    apply div_nonneg _ (p.two_mass_pos k).le
    rw [centered_sum p.r_norm p.relation]
    apply sum_nonneg
    intro i hi
    apply mul_nonneg (pow_nonneg p.a_pos.le _)
    apply sub_nonneg.mpr
    have h0 : 0 < 1-p.r := sub_pos.mpr p.r_lt_one
    have hden : 0 < 2+1/(1-p.r) := by positivity
    have hstart := (div_le_iff₀ hden).1 h
    have hincr : (2 + 1/(1-p.r)) ≤ 2 + ((i : ℝ)+1)/(1-p.r) :=
      add_le_add_right (div_le_div_of_nonneg_right (show (1 : ℝ) ≤ (i : ℝ)+1 by
        have hi0 : 0 ≤ (i : ℝ) := by positivity
        linarith) h0.le) _
    exact hstart.trans (by simpa only [mul_comm p.x] using
      mul_le_mul_of_nonneg_left hincr p.x_pos.le)

theorem below_cutoff_beats_all_active (p : TwoParameters) (h : p.x < p.cutoff) :
    response p.lam p.staff (twoProfile 1) < p.baseResponse := by
  rw [p.exact_response_gap 1, baseResponse]
  apply div_lt_div_of_pos_right _ p.arrival_pos
  apply add_lt_of_neg_right
  apply div_neg_of_neg_of_pos _ (p.two_mass_pos 1)
  rw [centered_sum p.r_norm p.relation]
  simp only [sum_range_one, Nat.cast_zero, zero_add, zero_add, pow_one]
  apply mul_neg_of_pos_of_neg p.a_pos
  apply sub_neg.mpr
  have h0 : 0 < 1-p.r := sub_pos.mpr p.r_lt_one
  have hd : 0 < 2+1/(1-p.r) := by positivity
  exact (lt_div_iff₀ hd).1 h

theorem plateau_iff (p : TwoParameters) :
    optimum p.lam p.staff = p.baseResponse ↔ p.cutoff ≤ p.x := by
  refine ⟨?_, p.response_plateau⟩
  intro he
  by_contra! h
  have hs := (optimum_le_response p.staff (twoProfile 1) p.arrival_pos p.stable_staff).trans_lt
    (p.below_cutoff_beats_all_active h)
  exact (ne_of_lt hs) he

theorem mass_mono (p : TwoParameters) : Monotone (fun k => mass (twoWeight p.a p.r k)) := by
  apply monotone_nat_of_le_succ
  intro k
  unfold mass
  refine (twoWeight_summable p.a p.r_norm k).tsum_le_tsum ?_
    (twoWeight_summable p.a p.r_norm (k+1))
  intro n
  apply sub_nonneg.mp
  rw [twoWeight_step p.relation]
  unfold shifted
  split
  · exact mul_nonneg (mul_nonneg p.x_pos.le (pow_nonneg p.a_pos.le _)) (pow_nonneg p.r_pos.le _)
  · exact le_rfl

theorem centered_tail_monotone (p : TwoParameters) :
    ∃ K : ℕ, ∀ k ≥ K, centered p.a p.r K ≤ centered p.a p.r k := by
  obtain ⟨K, hK⟩ := exists_nat_ge (1 / p.x)
  refine ⟨K, ?_⟩
  have hs : Monotone (fun n : ℕ => centered p.a p.r (n+K)) := by
    apply monotone_nat_of_le_succ
    intro n
    apply sub_nonneg.mp
    rw [show n+1+K=(n+K)+1 by omega, centered_step p.r_norm p.relation]
    refine mul_nonneg (pow_nonneg p.a_pos.le _) (sub_nonneg.mpr ?_)
    have hr : 0 < 1-p.r := sub_pos.mpr p.r_lt_one
    have hn : (K : ℝ) ≤ ((n+K : ℕ) : ℝ) := by exact_mod_cast (show K≤n+K by omega)
    have hd : ((n+K : ℕ) : ℝ) ≤ (((n+K : ℕ) : ℝ)+1)/(1-p.r) := by
      apply (le_div_iff₀ hr).2
      have hnn : 0 ≤ ((n+K : ℕ) : ℝ) := by positivity
      nlinarith [mul_nonneg hnn p.r_pos.le]
    have hlast : ((n+K : ℕ) : ℝ) ≤ 2 + (((n+K : ℕ) : ℝ)+1)/(1-p.r) := by linarith
    have h1 := (div_le_iff₀ p.x_pos).1 (hK.trans (hn.trans hlast))
    simpa only [mul_comm] using h1
  intro k hk
  have h := hs (show 0 ≤ k-K by omega)
  simpa [show k-K+K=k by omega] using h

/-- The threshold infimum is attained; no assertion of an optimizer is added as an axiom. -/
theorem optimum_attained_two (p : TwoParameters) :
    ∃ k, optimum p.lam p.staff = response p.lam p.staff (twoProfile k) := by
  obtain ⟨K,hK⟩ := p.centered_tail_monotone
  let f := fun k => response p.lam p.staff (twoProfile k)
  obtain ⟨k,hk,hmin⟩ := exists_min_image (range (K+1)) f ⟨0,by simp⟩
  refine ⟨k,le_antisymm (optimum_le_response p.staff (twoProfile k) p.arrival_pos p.stable_staff) ?_⟩
  apply le_optimum p.staff
  intro prof
  obtain ⟨u,rfl⟩ := profiles_two_exhaustive prof
  change f k ≤ f u
  by_cases hu : u ≤ K
  · exact hmin u (mem_range.mpr (by omega))
  · have hku := hK u (by omega)
    by_cases hg : centered p.a p.r K ≤ 0
    · apply (hmin K (mem_range.mpr (by omega))).trans
      dsimp [f]
      rw [p.exact_response_gap K, p.exact_response_gap u]
      apply div_le_div_of_nonneg_right _ p.arrival_pos.le
      apply add_le_add_right
      calc
        _ ≤ centered p.a p.r K / mass (twoWeight p.a p.r u) := by
          apply (div_le_div_iff₀ (p.two_mass_pos K) (p.two_mass_pos u)).2
          have hm := p.mass_mono (show K ≤ u by omega)
          nlinarith [mul_nonneg (neg_nonneg.mpr hg) (sub_nonneg.mpr hm)]
        _ ≤ _ := div_le_div_of_nonneg_right hku (p.two_mass_pos u).le
    · apply (hmin 0 (by simp)).trans
      dsimp [f]
      rw [p.all_active_response, p.exact_response_gap u, baseResponse]
      apply div_le_div_of_nonneg_right _ p.arrival_pos.le
      apply le_add_of_nonneg_right
      exact div_nonneg ((le_of_lt (lt_of_not_ge hg)).trans hku) (p.two_mass_pos u).le

theorem optimum_strict_below_cutoff {lam M s t : ℝ}
    (hlam : 0 < lam) (hstable : lam < M)
    (hs : 0 < s) (hf : 0 < M-s) (ht : 0 < t) (hg : 0 < M-t) (hst : s < t)
    (htbelow : (⟨lam,M,t,hlam,hstable,ht,hg⟩ : TwoParameters).x <
      (⟨lam,M,t,hlam,hstable,ht,hg⟩ : TwoParameters).cutoff) :
    optimum lam (twoStaff M s hf hs) < optimum lam (twoStaff M t hg ht) := by
  let p : TwoParameters := ⟨lam,M,t,hlam,hstable,ht,hg⟩
  obtain ⟨k, hk⟩ := p.optimum_attained_two
  have hkp : 0 < k := by
    by_contra! he
    have hz : k=0 := by omega
    rw [hz, p.all_active_response] at hk
    exact (not_le.mpr htbelow) (p.plateau_iff.mp hk)
  change optimum lam (twoStaff M s hf hs) < optimum p.lam p.staff
  rw [hk]
  exact (optimum_le_response _ _ hlam (by simpa [two_capacity] using hstable)).trans_lt
    (two_fixed_strict hlam hstable hf hs hg ht hst hkp)

end TwoParameters

end QueueHeterogeneity
