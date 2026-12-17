import QueueHeterogeneity.Result

/-! # Boundary and one-server endpoint -/

namespace QueueHeterogeneity

open scoped BigOperators
open Finset

theorem two_mass_closed {a r x : ℝ} (hr : ‖r‖ < 1) (hrel : r = (1-x)*a) (k : ℕ) :
    mass (twoWeight a r k) =
      (1 + x * (∑ i ∈ range k, a^(i+1))) / (1-r) := by
  induction k with
  | zero =>
    simp only [mass, twoWeight, Nat.min_zero, pow_zero, Nat.sub_zero, one_mul, sum_range_zero,
      mul_zero, add_zero, one_div]
    exact tsum_geometric_of_norm_lt_one hr
  | succ k ih =>
    have hdiff : mass (twoWeight a r (k+1)) - mass (twoWeight a r k) =
        (x*a^(k+1)) * (1-r)⁻¹ := by
      unfold mass
      rw [← (twoWeight_summable a hr (k+1)).tsum_sub (twoWeight_summable a hr k)]
      simp_rw [twoWeight_step hrel]
      rw [shifted_tsum (k+1) ((summable_geometric_of_norm_lt_one hr).mul_left (x*a^(k+1))),
        tsum_mul_left, tsum_geometric_of_norm_lt_one hr]
    rw [ih] at hdiff
    rw [sum_range_succ]
    have h : (1 + x * ((∑ i ∈ range k, a ^ (i + 1)) + a ^ (k + 1))) / (1-r) =
        (1+x*(∑ i ∈ range k, a^(i+1)))/(1-r)+(x*a^(k+1))*(1-r)⁻¹ := by
      simp only [div_eq_mul_inv]
      ring
    rw [h]
    linarith

namespace TwoParameters

theorem cutoff_simplified (p : TwoParameters) :
    p.cutoff = (1-p.r)/(3-2*p.r) := by
  have h1 : 0 < 1-p.r := sub_pos.mpr p.r_lt_one
  have h2 : 0 < 2+1/(1-p.r) := by positivity
  have h3 : 0 < 3-2*p.r := by linarith [p.r_lt_one]
  unfold cutoff
  field_simp [h1.ne',h2.ne',h3.ne']; ring

theorem dimensional_cutoff (p : TwoParameters) :
    p.total * p.cutoff = p.total*(p.total-p.lam)/(3*p.total-2*p.lam) := by
  rw [p.cutoff_simplified]
  have hm : p.total ≠ 0 := p.total_pos.ne'
  have hd : 3*p.total-2*p.lam ≠ 0 := by
    have hp := p.total_pos
    have hs := p.stable
    exact (show 0 < 3*p.total-2*p.lam by linarith).ne'
  have hnorm : 3-2*p.r ≠ 0 := (show 0 < 3-2*p.r by linarith [p.r_lt_one]).ne'
  unfold r at hnorm ⊢
  field_simp [hm,hd,hnorm]

theorem baseResponse_simplified (p : TwoParameters) :
    p.baseResponse = 1/(p.total-p.lam)+2/p.total := by
  have hm : p.total ≠ 0 := p.total_pos.ne'
  have h1 : 1-p.r ≠ 0 := (sub_pos.mpr p.r_lt_one).ne'
  have h2 : p.total-p.lam ≠ 0 := (sub_pos.mpr p.stable).ne'
  unfold baseResponse baseMean r
  unfold r at h1
  field_simp [p.arrival_pos.ne',hm,h1,h2]

/-- Strict improvement for a move from below the plateau even if the new point is on it. -/
theorem optimum_strict_to_plateau {lam M s t : ℝ}
    (hlam : 0 < lam) (hstable : lam < M)
    (hs : 0 < s) (hf : 0 < M-s) (ht : 0 < t) (hg : 0 < M-t) (hst : s < t)
    (hsbelow : s/M < 1/(2+1/(1-lam/M))) :
    optimum lam (twoStaff M s hf hs) < optimum lam (twoStaff M t hg ht) := by
  let z : ℝ := 1/(2+1/(1-lam/M))
  change s/M < z at hsbelow
  by_cases htbelow : t/M < z
  · exact optimum_strict_below_cutoff hlam hstable hs hf ht hg hst htbelow
  · have hm := hlam.trans hstable
    have hsb : s < M*z := by
      simpa [mul_comm] using (div_lt_iff₀ hm).1 hsbelow
    have htb : M*z ≤ t := by
      simpa [mul_comm] using (le_div_iff₀ hm).1 (not_lt.mp htbelow)
    let u := (s+M*z)/2
    have hsu : s < u := by dsimp [u]; linarith
    have huz : u < M*z := by dsimp [u]; linarith
    have hut : u < t := huz.trans_le htb
    have hup : 0 < u := hs.trans hsu
    have huf : 0 < M-u := by linarith
    have hub : u/M < z := (div_lt_iff₀ hm).2 (by simpa [mul_comm] using huz)
    exact (optimum_strict_below_cutoff hlam hstable hs hf hup huf hsu hub).trans_le
      (two_opt_mono_pos hlam hstable huf hup hg ht hut.le)

end TwoParameters

def oneReward (n : ℕ) : ℝ := (n : ℝ) + if n=0 then 0 else 1

noncomputable def oneServerResponse (lam M : ℝ) : ℝ :=
    mean (weight lam (fun _ => M)) oneReward / lam

theorem single_weight (lam M : ℝ) (n : ℕ) :
    weight lam (fun _ => M) n = (lam/M)^n := by
  induction n with
  | zero => simp
  | succ n ih => simp [weight_succ, ih, pow_succ]

theorem oneServer_closed {lam M : ℝ} (hlam : 0 < lam) (hstable : lam < M) :
    oneServerResponse lam M = 1/(M-lam)+1/M := by
  have hm := hlam.trans hstable
  let r := lam/M
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (div_pos hlam hm)]
    exact (div_lt_one hm).2 hstable
  have hr1 : 1-r ≠ 0 := (sub_pos.mpr ((div_lt_one hm).2 hstable)).ne'
  have he : (fun n : ℕ => r^n * oneReward n) =
      fun n : ℕ => (n : ℝ)*r^n + shifted 1 (fun j => r*r^j) n := by
    funext n
    cases n with
    | zero => simp [oneReward,shifted]
    | succ n =>
      rw [oneReward, ite_eq_right (by omega), shifted, ite_eq_left (by omega),
        Nat.add_sub_cancel, pow_succ]
      ring
  unfold oneServerResponse mean moment mass
  simp_rw [single_weight]
  change ((∑' n, r^n * oneReward n) / (∑' n : ℕ, r^n)) / lam = _
  rw [he, (hasSum_coe_mul_geometric_of_norm_lt_one hr).summable.tsum_add
    (shifted_summable 1 ((summable_geometric_of_norm_lt_one hr).mul_left r)),
    shifted_tsum 1 ((summable_geometric_of_norm_lt_one hr).mul_left r),
    tsum_coe_mul_geometric_of_norm_lt_one hr, tsum_mul_left, tsum_geometric_of_norm_lt_one hr]
  have hrat : (r/(1-r)^2+r*(1-r)⁻¹)/(1-r)⁻¹ = r/(1-r)+r := by
    rw [div_inv_eq_mul]
    field_simp [hr1]
  rw [hrat]
  have h1 : 1-lam/M ≠ 0 := hr1
  have h2 : M-lam ≠ 0 := (sub_pos.mpr hstable).ne'
  have hrat2 : r/(1-r) = lam/(M-lam) := by
    dsimp [r]
    field_simp [hm.ne',h1,h2]
  rw [hrat2]
  dsimp [r]
  field_simp [hlam.ne',hm.ne',h2]

/-- Removing the slow server is strictly better than any positive two-server split. -/
theorem oneServer_strict (p : TwoParameters) :
    oneServerResponse p.lam p.total < optimum p.lam p.staff := by
  obtain ⟨k, hk⟩ := p.optimum_attained_two
  rw [hk]
  let w := weight p.lam (fun _ => p.total)
  let g := reward (twoProfile k)
  have hw : Summable w := weight_summable (N := 0) (fun _ _ => rfl) p.r_norm
  have hwg : Summable (fun n => w n * g n) := by
    apply moment_summable_affine (N := k+1) (C := 2) (fun _ _ => rfl) _ p.r_norm
    intro n hn
    dsimp [g]
    rw [two_reward, ite_eq_right (by omega), ite_eq_right (by omega)]
  have hwo : Summable (fun n => w n * oneReward n) := by
    apply moment_summable_affine (N := 1) (C := 1) (fun _ _ => rfl) _ p.r_norm
    intro n hn
    simp [oneReward, show n ≠ 0 by omega]
  have hwpos : ∀ n, 0 < w n := weight_pos p.arrival_pos (fun _ => p.total_pos)
  have hmass := mass_pos_of_weight p.arrival_pos (fun _ => p.total_pos) hw
  have hstrict : mean w oneReward < mean w g := by
    unfold mean moment
    apply div_lt_div_of_pos_right _ hmass
    refine Summable.tsum_lt_tsum ?_ ?_ hwo hwg (i := k+1)
    · intro n
      apply mul_le_mul_of_nonneg_left _ (hwpos n).le
      dsimp [g]
      rw [two_reward,oneReward]
      by_cases h0 : n=0
      · simp [h0]
      · by_cases hn : n ≤ k <;> simp [h0,hn]
    · apply mul_lt_mul_of_pos_left _ (hwpos (k+1))
      dsimp [g]
      rw [two_reward,oneReward,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
      linarith
  have hstay : mean w g ≤ mean (weight p.lam (deathRate p.staff (twoProfile k))) g := by
    obtain ⟨ha,hag⟩ := queue_summable p.staff (twoProfile k) p.arrival_pos p.stable_staff
    exact mean_mono_likelihood hw ha hwg hag hmass
      (mass_pos_of_weight p.arrival_pos (deathRate_pos p.staff (twoProfile k)) ha)
      (reward_strictMono (twoProfile k)).monotone (by
        intro i j hij
        apply weight_cross p.arrival_pos (fun _ => p.total_pos)
          (deathRate_pos p.staff (twoProfile k)) _ hij
        intro n
        change deathRate (twoStaff p.total p.slow p.fast_pos p.slow_pos) (twoProfile k) n ≤ p.total
        rw [two_death]
        split <;> linarith [p.slow_pos])
  exact div_lt_div_of_pos_right (hstrict.trans_le hstay) p.arrival_pos

end QueueHeterogeneity
