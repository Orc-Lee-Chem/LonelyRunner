import SlopeOuter

/-! Separate the outer strips by sign and retain disjoint inner payments. -/
noncomputable section
namespace GB18.Multi
open Finset GB18.Mesh GB18.Blend GB18.Label PrimeBlockTools
open scoped Classical
set_option maxHeartbeats 850000
variable {p u v w j : ℕ} {e : ℤ} {s : ℝ}

def outerSide (p : ℕ) (s : ℝ) (u v : ℕ) (e : ℤ) : Finset ℕ :=
  (arc 20 p s v).filter fun j => ∃ x : ℤ, (p:ℤ) ∣ (u:ℤ)*j-e*x ∧
    (p:ℝ)/20 < x+(e:ℝ)*u*s ∧ x+(e:ℝ)*u*s ≤ 3*(p:ℝ)/50

def innerSide (p : ℕ) (s : ℝ) (u v w : ℕ) (e : ℤ) : Finset ℕ :=
  ((arc 20 p s u ∩ arc 20 p s v) \ arc 20 p s w).filter fun j =>
    ∃ x : ℤ, badPoint p s u j x ∧ 0 < (e:ℝ)*((x:ℝ)+u*s)

theorem slope_sign (he : |e|=1) : e=1 ∨ e= -1 := by
  rcases le_total 0 e with h|h
  · exact Or.inl (by rwa [abs_of_nonneg h] at he)
  · rw [abs_of_nonpos h] at he
    omega

theorem slope_sign_sq (he : |e|=1) : e*e=1 := by
  rcases slope_sign he with h|h <;> rw [h] <;> norm_num

theorem slope_outer_split (hp : 0<p) (s : ℝ) (u v : ℕ) :
    (outer p s u ∩ arc 20 p s v).card ≤
      (outerSide p s u v 1).card + (outerSide p s u v (-1)).card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro j hj
  obtain ⟨hj,hv⟩ := mem_inter.mp hj
  obtain ⟨_,k,h₁,h₂⟩ := mem_filter.mp hj
  have hpR : (0:ℝ)<p := by positivity
  let x := (u:ℤ)*j-p*k
  have h : (x:ℝ)+u*s = ((u:ℝ)*((j+s)/p)-k)*p := by
    unfold x
    push_cast
    field_simp
    ring
  have hd : (p:ℤ) ∣ (u:ℤ)*j-x := ⟨k,by unfold x; ring⟩
  apply mem_union.mpr
  rcases le_total 0 ((u:ℝ)*((j+s)/p)-k) with he|he
  · left
    refine mem_filter.mpr ⟨hv,x,by simpa using hd,?_⟩
    rw [abs_of_nonneg he] at h₁ h₂
    push_cast
    constructor <;> linarith only [h,mul_lt_mul_of_pos_right h₁ hpR,
      mul_le_mul_of_nonneg_right h₂ hpR.le]
  · right
    refine mem_filter.mpr ⟨hv,-x,by simpa using hd,?_⟩
    rw [abs_of_nonpos he] at h₁ h₂
    push_cast
    constructor <;> linarith only [h,mul_lt_mul_of_pos_right h₁ hpR,
      mul_le_mul_of_nonneg_right h₂ hpR.le]

theorem slope_inner_split (p : ℕ) (s : ℝ) (u v w : ℕ) :
    (innerSide p s u v w 1).card + (innerSide p s u v w (-1)).card ≤
      ((arc 20 p s u ∩ arc 20 p s v) \ arc 20 p s w).card := by
  have hd : Disjoint (innerSide p s u v w 1) (innerSide p s u v w (-1)) := by
    apply disjoint_left.mpr
    intro j hj hj'
    obtain ⟨_,x,hx,h⟩ := mem_filter.mp hj
    obtain ⟨_,y,hy,h'⟩ := mem_filter.mp hj'
    rw [bad_unique hy hx] at h'
    push_cast at h h'
    linarith only [h,h']
  rw [← card_union_of_disjoint hd]
  exact card_le_card (union_subset (filter_subset ..) (filter_subset ..))

#check outerSide
#print axioms outerSide
#check innerSide
#print axioms innerSide
#check slope_sign
#print axioms slope_sign
#check slope_sign_sq
#print axioms slope_sign_sq
#check slope_outer_split
#print axioms slope_outer_split
#check slope_inner_split
#print axioms slope_inner_split

end GB18.Multi
