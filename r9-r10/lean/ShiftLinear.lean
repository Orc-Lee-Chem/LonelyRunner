import ShiftRound

/-! From two independent corner points to a short integral character. -/
noncomputable section
namespace GB18.Mesh
open Finset
open scoped Classical
set_option maxHeartbeats 1200000

variable {U V Z ε a b : ℝ}

def localForm (U V Z ε a b : ℝ) : Prop :=
  ∀ h m n : ℤ, |h*U-m| ≤ 3*ε → |h*V-n| ≤ 3*ε →
    ∃ l : ℤ, h*Z-l = a*(h*U-m)+b*(h*V-n) ∧ |h*Z-l| ≤ 1/10

theorem corner_coordinates {A B C D x y : ℝ}
    (he : 0 < ε) (hA : ε ≤ A) (hB : ε ≤ B) (hC : ε ≤ C) (hD : ε ≤ D)
    (hx : |x| ≤ 3*ε) (hy : |y| ≤ 3*ε) :
    ∃ α β : ℝ, |α| ≤ 3 ∧ |β| ≤ 3 ∧ x = α*A+β*C ∧ y = α*B+β*(-D) := by
  have hA' := he.trans_le hA
  have hB' := he.trans_le hB
  have hC' := he.trans_le hC
  have hD' := he.trans_le hD
  have hd : 0 < A*D+B*C := by positivity
  refine ⟨(D*x+C*y)/(A*D+B*C),(B*x-A*y)/(A*D+B*C),?_,?_,?_,?_⟩
  · rw [abs_div,abs_of_pos hd,div_le_iff₀ hd]
    apply le_trans (abs_add_le ..)
    rw [abs_mul,abs_mul,abs_of_pos hD',abs_of_pos hC']
    linarith only [mul_le_mul_of_nonneg_left hx hD'.le,mul_le_mul_of_nonneg_left hy hC'.le,
      mul_le_mul_of_nonneg_right hA hD'.le,mul_le_mul_of_nonneg_right hB hC'.le]
  · rw [abs_div,abs_of_pos hd,div_le_iff₀ hd]
    apply le_trans (abs_sub ..)
    rw [abs_mul,abs_mul,abs_of_pos hB',abs_of_pos hA']
    linarith only [mul_le_mul_of_nonneg_left hx hB'.le,mul_le_mul_of_nonneg_left hy hA'.le,
      mul_le_mul_of_nonneg_left hD hA'.le,mul_le_mul_of_nonneg_left hC hB'.le]
  · field_simp
    ring
  · field_simp
    ring

theorem localForm_of_gridApprox (he : 0<ε) (hg : gridApprox U V ε)
    (hs : smallLift U V Z (3*ε)) : ∃ a b : ℝ, localForm U V Z ε a b := by
  obtain ⟨h,m,n,hx,hy⟩ := hg (2*ε) (2*ε)
  obtain ⟨h',m',n',hx',hy'⟩ := hg (2*ε) (-(2*ε))
  let A := h*U-m
  let B := h*V-n
  let C := h'*U-m'
  let D := -(h'*V-n')
  rw [abs_le] at hx hy hx' hy'
  have hA : ε ≤ A := by unfold A; linarith only [hx.1]
  have hB : ε ≤ B := by unfold B; linarith only [hy.1]
  have hC : ε ≤ C := by unfold C; linarith only [hx'.1]
  have hD : ε ≤ D := by unfold D; linarith only [hy'.2]
  have hA' : |A| ≤ 3*ε := by unfold A; rw [abs_le]; constructor <;> linarith [hx.1,hx.2]
  have hB' : |B| ≤ 3*ε := by unfold B; rw [abs_le]; constructor <;> linarith [hy.1,hy.2]
  have hC' : |C| ≤ 3*ε := by unfold C; rw [abs_le]; constructor <;> linarith [hx'.1,hx'.2]
  have hD' : |-D| ≤ 3*ε := by unfold D; rw [neg_neg,abs_le]; constructor <;> linarith [hy'.1,hy'.2]
  obtain ⟨l,hl⟩ := hs h m n hA' hB'
  obtain ⟨l',hl'⟩ := hs h' m' n' hC' (by simpa only [D,neg_neg] using hD')
  let P := h*Z-l
  let Q := h'*Z-l'
  have ha : liftedGrid U V Z A B P := ⟨h,m,n,l,rfl,rfl,rfl⟩
  have hb : liftedGrid U V Z C (-D) Q := ⟨h',m',n',l',rfl,neg_neg _,rfl⟩
  have hd : 0 < A*D+B*C := add_pos
    (mul_pos (he.trans_le hA) (he.trans_le hD))
    (mul_pos (he.trans_le hB) (he.trans_le hC))
  let a := (D*P+B*Q)/(A*D+B*C)
  let b := (C*P-A*Q)/(A*D+B*C)
  have hP : P = a*A+b*B := by
    unfold a b
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,eq_div_iff hd.ne']
    ring
  have hQ : Q = a*C+b*(-D) := by
    unfold a b
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,eq_div_iff hd.ne']
    ring
  refine ⟨a,b,?_⟩
  intro k i j hi hj
  obtain ⟨t,ht⟩ := hs k i j hi hj
  obtain ⟨α,β,hα,hβ,h₁,h₂⟩ := corner_coordinates he hA hB hC hD hi hj
  have hc : liftedGrid U V Z (k*U-i) (k*V-j) (k*Z-t) := ⟨k,i,j,t,rfl,rfl,rfl⟩
  have h₃ := liftRound_linear hs ha hb hc hA' hB' hC' hD' hl hl' ht hα hβ h₁ h₂
  refine ⟨t,?_,ht⟩
  rw [h₃,h₁,h₂,hP,hQ]
  ring

theorem localForm.extend (hf : localForm U V Z ε a b) (he : 0<ε) (hg : gridApprox U V ε)
    (h m n : ℤ) : ∃ l : ℤ, h*Z-l = a*(h*U-m)+b*(h*V-n) := by
  have step (k : ℕ) : ∀ i j t : ℤ, |i*U-j| ≤ (3+k)*ε → |i*V-t| ≤ (3+k)*ε →
      ∃ l : ℤ, i*Z-l = a*(i*U-j)+b*(i*V-t) := by
    induction k with
    | zero =>
      intro i j t hu hv
      simp only [Nat.cast_zero,add_zero] at hu hv
      obtain ⟨l,hl,_⟩ := hf i j t hu hv
      exact ⟨l,hl⟩
    | succ k ih =>
      intro i j t hu hv
      obtain ⟨u,v,w,hu',hv'⟩ := hg ((i*U-j)/2) ((i*V-t)/2)
      rw [Nat.cast_succ,abs_le] at hu hv
      rw [abs_le] at hu' hv'
      have hk := mul_nonneg (Nat.cast_nonneg k (α:=ℝ)) he.le
      obtain ⟨l,hl⟩ := ih u v w
        (by rw [abs_le];constructor <;> linarith only [hk,hu.1,hu.2,hu'.1,hu'.2])
        (by rw [abs_le];constructor <;> linarith only [hk,hv.1,hv.2,hv'.1,hv'.2])
      obtain ⟨l',hl'⟩ := ih (i-u) (j-v) (t-w)
        (by rw [abs_le];push_cast;constructor <;> linarith only [hk,hu.1,hu.2,hu'.1,hu'.2])
        (by rw [abs_le];push_cast;constructor <;> linarith only [hk,hv.1,hv.2,hv'.1,hv'.2])
      refine ⟨l+l',?_⟩
      push_cast at hl' ⊢
      linarith only [hl,hl']
  obtain ⟨k,hk⟩ := exists_nat_gt ((|h*U-m|+|h*V-n|)/ε)
  have h' := (div_lt_iff₀ he).mp hk
  exact step k h m n (by linarith only [h',he,abs_nonneg (h*V-n)])
    (by linarith only [h',he,abs_nonneg (h*U-m)])

theorem localForm.integral (hf : localForm U V Z ε a b) (he : 0<ε) (hg : gridApprox U V ε) :
    ∃ A B : ℤ, (A:ℝ) = a ∧ (B:ℝ) = b ∧ ∃ l : ℤ, Z-l = A*U+B*V := by
  obtain ⟨A,hA⟩ := hf.extend he hg 0 1 0
  obtain ⟨B,hB⟩ := hf.extend he hg 0 0 1
  obtain ⟨l,hl⟩ := hf.extend he hg 1 0 0
  push_cast at hA hB hl
  refine ⟨A,B,by linarith only [hA],by linarith only [hB],l,?_⟩
  rw [show (A:ℝ) = a by linarith only [hA],show (B:ℝ) = b by linarith only [hB]]
  linarith only [hl]

theorem localForm.size (hf : localForm U V Z ε a b) (he : 0<ε) (hg : gridApprox U V ε) :
    (|a|+|b|)*ε ≤ 1/10 := by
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
  linarith only [hl,(abs_le.mp hl').2,hx',hy']

theorem short_form (hg : gridApprox U V (1/80)) (hs : smallLift U V Z (3/80)) :
    ∃ A B l : ℤ, |A|+|B| ≤ 8 ∧ Z-l = A*U+B*V := by
  obtain ⟨a,b,hf⟩ := localForm_of_gridApprox (by norm_num) hg
    (by rw [show (3:ℝ)*(1/80)=3/80 by ring]; exact hs)
  obtain ⟨A,B,hA,hB,l,hl⟩ := hf.integral (by norm_num) hg
  refine ⟨A,B,l,?_,hl⟩
  have ht : |(A:ℝ)|+|(B:ℝ)| ≤ 8 := by
    rw [hA,hB]
    linarith only [hf.size (by norm_num) hg]
  exact_mod_cast ht

end GB18.Mesh
