import QueueHeterogeneity.Two

/-! # Exact two-server plateau by geometric-tail arithmetic -/

namespace QueueHeterogeneity

open scoped BigOperators
open Finset

def shifted (i : ℕ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  if i ≤ n then f (n-i) else 0

theorem shifted_add (i : ℕ) (f : ℕ → ℝ) (n : ℕ) :
    shifted i f (n+i) = f n := by
  simp [shifted, show i ≤ n+i by omega]

theorem shifted_summable (i : ℕ) {f : ℕ → ℝ} (hf : Summable f) :
    Summable (shifted i f) := by
  apply (summable_nat_add_iff i).1
  simpa only [shifted_add] using hf

theorem shifted_tsum (i : ℕ) {f : ℕ → ℝ} (hf : Summable f) :
    (∑' n, shifted i f n) = ∑' n, f n := by
  have h := (shifted_summable i hf).sum_add_tsum_nat_add i
  have hzero : (∑ n ∈ range i, shifted i f n) = 0 := by
    apply sum_eq_zero
    intro n hn
    have hni := mem_range.mp hn
    simp [shifted, show ¬ i ≤ n by omega]
  simpa only [hzero, shifted_add, zero_add] using h.symm

theorem affine_geom_summable {r : ℝ} (hr : ‖r‖ < 1) (C : ℝ) :
    Summable (fun n : ℕ => r ^ n * ((n : ℝ) + C)) := by
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one hr).summable.add
    ((summable_geometric_of_norm_lt_one hr).mul_left C)
  convert h using 1
  funext n
  ring

theorem affine_geom_tsum {r : ℝ} (hr : ‖r‖ < 1) (C : ℝ) :
    (∑' n : ℕ, r ^ n * ((n : ℝ) + C)) =
      r / (1-r)^2 + C * (1-r)⁻¹ := by
  have he : (fun n : ℕ => r ^ n * ((n : ℝ) + C)) =
      (fun n : ℕ => (n : ℝ) * r ^ n + C * r ^ n) := by
    funext n
    ring
  rw [he, (hasSum_coe_mul_geometric_of_norm_lt_one hr).summable.tsum_add
    ((summable_geometric_of_norm_lt_one hr).mul_left C)]
  rw [tsum_coe_mul_geometric_of_norm_lt_one hr, tsum_mul_left, tsum_geometric_of_norm_lt_one hr]

noncomputable def baseMean (r : ℝ) : ℝ := r / (1-r) + 2*r

noncomputable def centered (a r : ℝ) (k : ℕ) : ℝ :=
  ∑' n, twoWeight a r k n * (reward (twoProfile k) n - baseMean r)

theorem twoWeight_at_or_above {a r : ℝ} {k n : ℕ} (hn : k ≤ n) :
    twoWeight a r k n = a^k * r^(n-k) := by simp [twoWeight, Nat.min_eq_right hn]

theorem twoWeight_at_or_below {a r : ℝ} {k n : ℕ} (hn : n ≤ k) :
    twoWeight a r k n = a^n := by
  simp [twoWeight, Nat.min_eq_left hn, Nat.sub_eq_zero_of_le hn]

theorem twoWeight_summable (a : ℝ) {r : ℝ} (hr : ‖r‖ < 1) (k : ℕ) :
    Summable (twoWeight a r k) := by
  apply (summable_nat_add_iff k).1
  have h := (summable_geometric_of_norm_lt_one hr).mul_left (a^k)
  convert h using 1
  funext n
  rw [twoWeight_at_or_above (show k ≤ n+k by omega), Nat.add_sub_cancel]

theorem centered_summable (a : ℝ) {r : ℝ} (hr : ‖r‖ < 1) (k : ℕ) :
    Summable (fun n => twoWeight a r k n * (reward (twoProfile k) n-baseMean r)) := by
  apply (summable_nat_add_iff (k+1)).1
  have h := (affine_geom_summable hr ((k : ℝ)+3-baseMean r)).mul_left (a^k*r)
  convert h using 1
  funext n
  have hn : k < n+(k+1) := by omega
  have hn' : n+(k+1) ≠ 0 := by omega
  rw [twoWeight_at_or_above hn.le, two_reward, ite_eq_right hn', ite_eq_right (not_le.mpr hn)]
  rw [show n+(k+1)-k = n+1 by omega, pow_succ]
  push_cast
  ring

theorem twoMoment_summable (a : ℝ) {r : ℝ} (hr : ‖r‖ < 1) (k : ℕ) :
    Summable (fun n => twoWeight a r k n * reward (twoProfile k) n) := by
  have h := (centered_summable a hr k).add
    ((twoWeight_summable a hr k).mul_right (baseMean r))
  convert h using 1
  funext n
  ring

theorem centered_eq (a : ℝ) {r : ℝ} (hr : ‖r‖ < 1) (k : ℕ) :
    centered a r k = moment (twoWeight a r k) (reward (twoProfile k)) -
      baseMean r * mass (twoWeight a r k) := by
  unfold centered moment mass
  simp only [mul_sub]
  rw [(twoMoment_summable a hr k).tsum_sub ((twoWeight_summable a hr k).mul_right (baseMean r)),
    tsum_mul_right]
  ring

theorem twoWeight_step {a r x : ℝ} (hrel : r = (1-x)*a) (k n : ℕ) :
    twoWeight a r (k+1) n - twoWeight a r k n =
      shifted (k+1) (fun j => x*a^(k+1)*r^j) n := by
  by_cases hn : n ≤ k
  · rw [twoWeight_at_or_below hn, twoWeight_at_or_below (show n ≤ k+1 by omega)]
    simp [shifted, show ¬k+1 ≤ n by omega]
  · have hk : k+1 ≤ n := by omega
    rw [twoWeight_at_or_above hk, twoWeight_at_or_above (show k ≤ n by omega)]
    have hrpow : a^k * r^(n-k) = (1-x)*a^(k+1)*r^(n-(k+1)) := by
      have hfactor : a^k * r = (1-x)*a^(k+1) := by
        rw [hrel, pow_succ]
        ring
      rw [show n-k = (n-(k+1))+1 by omega, pow_succ]
      calc
        _ = (a^k*r)*r^(n-(k+1)) := by ring
        _ = _ := by rw [hfactor]
    rw [hrpow, shifted, ite_eq_left hk]
    ring

theorem two_reward_step (k n : ℕ) :
    reward (twoProfile (k+1)) n - reward (twoProfile k) n =
      (if n = k+1 then -1 else 0) := by
  simp only [two_reward]
  by_cases h0 : n = 0
  · simp [h0]
  · by_cases h1 : n = k+1
    · norm_num [h0, h1]
    · by_cases hk : n ≤ k
      · simp [h0, h1, hk, show n ≤ k+1 by omega]
      · simp [h0, h1, hk, show ¬n ≤ k+1 by omega]

theorem centered_point_step {a r x : ℝ} (hrel : r = (1-x)*a) (k n : ℕ) :
    twoWeight a r (k+1) n * (reward (twoProfile (k+1)) n-baseMean r) -
      twoWeight a r k n * (reward (twoProfile k) n-baseMean r) =
    shifted (k+1) (fun j => (x*a^(k+1)) *
      (r^j * ((j : ℝ)+((k : ℝ)+3-baseMean r)))) n -
      (if n = k+1 then a^(k+1) else 0) := by
  calc
    _ = (twoWeight a r (k+1) n-twoWeight a r k n) *
          (reward (twoProfile k) n-baseMean r) +
        twoWeight a r (k+1) n *
          (reward (twoProfile (k+1)) n-reward (twoProfile k) n) := by ring
    _ = _ := by
      rw [twoWeight_step hrel, two_reward_step]
      by_cases hn : k+1 ≤ n
      · rw [shifted, ite_eq_left hn, shifted, ite_eq_left hn, two_reward,
            ite_eq_right (show n ≠ 0 by omega), ite_eq_right (show ¬n ≤ k by omega)]
        have hcast : (n : ℝ) = ((n-(k+1) : ℕ) : ℝ) + (k : ℝ) + 1 := by
          exact_mod_cast (show n = n-(k+1)+k+1 by omega)
        by_cases he : n = k+1
        · rw [ite_eq_left he, ite_eq_left he, he, twoWeight_at_or_below le_rfl]
          simp only [Nat.sub_self, pow_zero, Nat.cast_zero, Nat.cast_add, Nat.cast_one]
          ring
        · rw [ite_eq_right he, ite_eq_right he, hcast]; ring
      · simp [shifted, hn, show n ≠ k+1 by omega]

theorem centered_step {a r x : ℝ} (hr : ‖r‖ < 1) (hrel : r = (1-x)*a) (k : ℕ) :
    centered a r (k+1) - centered a r k =
      a^(k+1)*(x*(2+((k : ℝ)+1)/(1-r))-1) := by
  have hf := (affine_geom_summable hr ((k : ℝ)+3-baseMean r)).mul_left (x*a^(k+1))
  unfold centered
  rw [← (centered_summable a hr (k+1)).tsum_sub (centered_summable a hr k)]
  simp_rw [centered_point_step hrel]
  rw [(shifted_summable (k+1) hf).tsum_sub (hasSum_ite_eq (k+1) (a^(k+1))).summable,
    shifted_tsum (k+1) hf, tsum_mul_left, affine_geom_tsum hr,
    (hasSum_ite_eq (k+1) (a^(k+1))).tsum_eq]
  have hr' : r ≠ 1 := by
    intro he; rw [he, norm_one] at hr; exact (lt_irrefl _ hr)
  have hn : 1-r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr')
  unfold baseMean
  field_simp; ring

theorem centered_zero (a : ℝ) {r : ℝ} (hr : ‖r‖ < 1) :
    centered a r 0 = 0 := by
  rw [centered_eq a hr]
  unfold moment mass
  simp only [twoWeight, Nat.min_zero, pow_zero, Nat.sub_zero, one_mul]
  have he : (fun n : ℕ => r^n * reward (twoProfile 0) n) =
      (fun n : ℕ => (n : ℝ)*r^n + shifted 1 (fun j => (2*r)*r^j) n) := by
    funext n
    cases n with
    | zero => simp [shifted, reward, allActive]
    | succ n =>
      rw [two_reward, ite_eq_right (by omega), ite_eq_right (by omega),
          shifted, ite_eq_left (by omega), Nat.add_sub_cancel, pow_succ]
      ring
  rw [he, (hasSum_coe_mul_geometric_of_norm_lt_one hr).summable.tsum_add
    (shifted_summable 1 ((summable_geometric_of_norm_lt_one hr).mul_left (2*r))),
    tsum_coe_mul_geometric_of_norm_lt_one hr,
    shifted_tsum 1 ((summable_geometric_of_norm_lt_one hr).mul_left (2*r)),
    tsum_mul_left, tsum_geometric_of_norm_lt_one hr]
  have hr' : r ≠ 1 := by intro he; subst r; norm_num at hr
  have hn : 1-r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr')
  unfold baseMean
  field_simp; ring

theorem centered_sum {a r x : ℝ} (hr : ‖r‖ < 1) (hrel : r = (1-x)*a) (k : ℕ) :
    centered a r k =
      ∑ i ∈ range k, a^(i+1)*(x*(2+((i : ℝ)+1)/(1-r))-1) := by
  induction k with
  | zero => simpa using centered_zero a hr
  | succ k ih =>
    have hh := centered_step hr hrel k
    rw [sum_range_succ, ← ih]
    linarith

theorem mean_baseline_gap (a : ℝ) {r : ℝ} (hr : ‖r‖ < 1) (k : ℕ)
    (hp : 0 < mass (twoWeight a r k)) :
    mean (twoWeight a r k) (reward (twoProfile k)) - baseMean r =
      centered a r k / mass (twoWeight a r k) := by
  rw [centered_eq a hr]
  unfold mean
  field_simp

end QueueHeterogeneity
