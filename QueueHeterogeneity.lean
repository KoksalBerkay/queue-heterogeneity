import QueueHeterogeneity.Endpoints
import QueueHeterogeneity.Flow

/-! # Conjecture 1 in the original dimensional parameters -/

namespace QueueHeterogeneity

/-- Response on the physical domain 0 ≤ s ≤ M/2. The zero case omits the second server. -/
noncomputable def responseAt (lam M s : ℝ) : ℝ :=
  if h : 0 < s ∧ s < M
  then optimum lam (twoStaff M s (sub_pos.mpr h.2) h.1)
  else oneServerResponse lam M

noncomputable def critical (lam M : ℝ) : ℝ :=
  M*(M-lam)/(3*M-2*lam)

theorem responseAt_pos {lam M s : ℝ} (hs : 0<s) (hf : 0<M-s) :
    responseAt lam M s = optimum lam (twoStaff M s hf hs) := by
  unfold responseAt
  rw [dite_eq_left ⟨hs,sub_pos.mp hf⟩]

@[simp] theorem responseAt_zero (lam M : ℝ) : responseAt lam M 0 = oneServerResponse lam M := by
  simp [responseAt]

/-- Conjecture 1 of Kim--Ahn--Righter (2011) over the entire closed interval. -/
theorem kim_ahn_righter_conjecture {lam M s t : ℝ}
    (hlam : 0 < lam) (hstable : lam < M)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ M/2) :
    responseAt lam M s ≤ responseAt lam M t := by
  have hm := hlam.trans hstable
  have htf : 0 < M-t := by linarith
  have hsf : 0 < M-s := by linarith
  by_cases hs0 : s=0
  · subst s
    by_cases ht0 : t=0
    · subst t; exact le_rfl
    · have htpos := lt_of_le_of_ne hst (Ne.symm ht0)
      rw [responseAt_zero,responseAt_pos htpos htf]
      exact (oneServer_strict (⟨lam,M,t,hlam,hstable,htpos,htf⟩ : TwoParameters)).le
  · have hspos := lt_of_le_of_ne hs (Ne.symm hs0)
    have htpos := hspos.trans_le hst
    rw [responseAt_pos hspos hsf,responseAt_pos htpos htf]
    exact two_opt_mono_pos hlam hstable hsf hspos htf htpos hst

theorem kim_ahn_righter_strict {lam M s t : ℝ}
    (hlam : 0 < lam) (hstable : lam < M)
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ M/2) (hbelow : s < critical lam M) :
    responseAt lam M s < responseAt lam M t := by
  have hm := hlam.trans hstable
  have htf : 0 < M-t := by linarith
  have hsf : 0 < M-s := by linarith
  have htpos := hs.trans_lt hst
  by_cases hs0 : s=0
  · subst s
    rw [responseAt_zero,responseAt_pos htpos htf]
    exact oneServer_strict (⟨lam,M,t,hlam,hstable,htpos,htf⟩ : TwoParameters)
  · have hspos := lt_of_le_of_ne hs (Ne.symm hs0)
    rw [responseAt_pos hspos hsf,responseAt_pos htpos htf]
    let p : TwoParameters := ⟨lam,M,s,hlam,hstable,hspos,hsf⟩
    have hcrit : M * p.cutoff = critical lam M := p.dimensional_cutoff
    have hd : s/M < p.cutoff := (div_lt_iff₀ hm).2 (by rwa [mul_comm, hcrit])
    exact TwoParameters.optimum_strict_to_plateau hlam hstable hspos hsf htpos htf hst hd

theorem kim_ahn_righter_plateau {lam M s : ℝ}
    (hlam : 0 < lam) (hstable : lam < M) (hs : critical lam M ≤ s) (hu : s ≤ M/2) :
    responseAt lam M s = 1/(M-lam)+2/M := by
  have hm := hlam.trans hstable
  have hden : 0 < 3*M-2*lam := by linarith
  have hcrit : 0 < critical lam M := div_pos (mul_pos hm (sub_pos.mpr hstable)) hden
  have hspos := hcrit.trans_le hs
  have hsf : 0 < M-s := by linarith
  let p : TwoParameters := ⟨lam,M,s,hlam,hstable,hspos,hsf⟩
  have he : M * p.cutoff = critical lam M := p.dimensional_cutoff
  have hd : p.cutoff ≤ p.x := (le_div_iff₀ hm).2 (by rwa [mul_comm, he])
  rw [responseAt_pos hspos hsf]
  exact (p.response_plateau hd).trans p.baseResponse_simplified

theorem kim_ahn_righter_zero {lam M : ℝ} (hlam : 0<lam) (hstable : lam<M) :
    responseAt lam M 0 = 1/(M-lam)+1/M := by
  rw [responseAt_zero]
  exact oneServer_closed hlam hstable

end QueueHeterogeneity
