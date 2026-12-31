import ScaledShift

/-! Keep the quantitative bound on the lifted third coordinate after
passing to the real linear form. -/
noncomputable section
namespace GB18.GeneralArc
open Finset GB18.Mesh
open scoped Classical
set_option maxHeartbeats 1300000

variable {U V Z ε δ a b : ℝ}

theorem local_size (hf : localForm U V Z ε a b) (he : 0<ε) (hg : gridApprox U V ε)
    (hs : narrow U V Z (3*ε) δ) (hδ : δ ≤ 1/10) :
    (|a|+|b|)*ε ≤ δ := by
  let q (c : ℝ) := if 0 ≤ c then 2*ε else -(2*ε)
  have aux (c x : ℝ) (h : |x-q c| ≤ ε) : |x| ≤ 3*ε ∧ |c| * ε ≤ c*x := by
    rw [abs_le] at h
    by_cases hc : 0 ≤ c
    · simp only [q,hc,ite_true] at h
      rw [abs_le,abs_of_nonneg hc]
      exact ⟨⟨by linarith,by linarith⟩,mul_le_mul_of_nonneg_left (by linarith) hc⟩
    · simp only [q,hc,ite_false] at h
      rw [abs_le,abs_of_neg (lt_of_not_ge hc)]
      refine ⟨⟨by linarith,by linarith⟩,?_⟩
      linarith only [mul_le_mul_of_nonpos_left (show x ≤ -ε by linarith) (lt_of_not_ge hc).le]
  obtain ⟨h,m,n,hm,hn⟩ := hg (q a) (q b)
  obtain ⟨hx,hx'⟩ := aux a _ hm
  obtain ⟨hy,hy'⟩ := aux b _ hn
  obtain ⟨l,hl,hl'⟩ := hf h m n hx hy
  obtain ⟨k,hk⟩ := hs h m n hx hy
  have hi : |((k-l:ℤ):ℝ)| < 1 := by
    rw [Int.cast_sub,abs_lt]
    constructor <;> linarith only [hδ,(abs_le.mp hk).1,(abs_le.mp hk).2,
      (abs_le.mp hl').1,(abs_le.mp hl').2]
  have ht : |k-l| < 1 := by exact_mod_cast hi
  rw [abs_lt] at ht
  obtain rfl : k=l := by omega
  linarith only [hl,(abs_le.mp hk).2,hx',hy']

theorem short_form_scaled {t : ℝ} (ht : 0<t) (ht' : t ≤ 1)
    (hg : gridApprox U V (t/80)) (hs : narrow U V Z (t*(3/80)) (t/10)) :
    ∃ A B l : ℤ, |A|+|B| ≤ 8 ∧ Z-l = A*U+B*V := by
  rw [show t*(3/80) = 3*(t/80) by ring] at hs
  have hδ : t/10 ≤ 1/10 := by linarith only [ht']
  have hw : smallLift U V Z (3*(t/80)) := by
    intro h m n hx hy
    obtain ⟨l,hl⟩ := hs h m n hx hy
    exact ⟨l,hl.trans hδ⟩
  obtain ⟨a,b,hf⟩ := localForm_of_gridApprox (by positivity) hg hw
  obtain ⟨A,B,hA,hB,l,hl⟩ := hf.integral (by positivity) hg
  refine ⟨A,B,l,?_,hl⟩
  have he : |(A:ℝ)|+|(B:ℝ)| ≤ 8 := by
    rw [hA,hB]
    apply le_of_mul_le_mul_left _ ht
    linarith only [local_size hf (by positivity) hg hs hδ]
  exact_mod_cast he

end GB18.GeneralArc
