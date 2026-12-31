import SlopeShift

/-! Separate the partition by labels from the bound on each part.
The partition proof is adapted from Increment10/JointBound.joint_upper. -/
namespace GB18.Multi
open Finset GB18.Mesh GB18.Blend GB18.Label PrimeBlockTools
open scoped Classical
set_option maxHeartbeats 850000
variable {p u v w a b : ℕ} {σ : ℤ} {s : ℝ}

theorem slope_partition (hp : 0<p) (hσ : |σ|=1)
    (hs : (p:ℤ) ∣ (b:ℤ)*σ*v-a*u) (s : ℝ) :
    ∃ (R : Finset ℤ) (B : ℤ → Finset ℕ),
      (∀ r j, j ∈ B r ↔ inBranch p u a b s (σ*v) r j) ∧
      (∀ r ∈ R, (B r).Nonempty) ∧
      arc 20 p s u ∩ arc 20 p s v = R.biUnion B ∧
      Set.PairwiseDisjoint (R : Set ℤ) B ∧ R.card ≤ (a+b)/10+1 := by
  let V := σ*v
  let D := arc 20 p s u ∩ arc 20 p s v
  let B := fun r : ℤ => (range p).filter (inBranch p u a b s V r)
  have he : (p:ℤ) ∣ (b:ℤ)*V-a*u := by simpa [V,mul_assoc] using hs
  have hmem (r : ℤ) (j : ℕ) : j ∈ B r ↔ inBranch p u a b s V r j := by
    constructor
    · exact fun h => (mem_filter.mp h).2
    · rintro h
      obtain ⟨x,y,hx,hy,hr⟩ := h
      exact mem_filter.mpr ⟨mem_range.mpr hx.1,x,y,hx,hy,hr⟩
  have hex (j) (hj : j ∈ D) : ∃ r, j ∈ B r := by
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hj
    obtain ⟨x,hx⟩ := (bad_point_iff hp).mp h₁
    obtain ⟨y,hy⟩ := (signed_bad_iff hp hσ).mp h₂
    obtain ⟨r,hr⟩ := pair_label he hx hy
    exact ⟨r,(hmem _ _).mpr ⟨x,y,hx,hy,hr⟩⟩
  let f := fun j => if h : j ∈ D then (hex j h).choose else 0
  let R := D.image f
  have hr (r) (h : r ∈ R) : (B r).Nonempty := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact ⟨j,by simpa only [f,dite_eq_left hj] using (hex j hj).choose_spec⟩
  have heq : D=R.biUnion B := by
    ext j
    constructor
    · intro hj
      exact mem_biUnion.mpr ⟨f j,mem_image_of_mem _ hj,by
        simpa only [f,dite_eq_left hj] using (hex j hj).choose_spec⟩
    · intro hj
      obtain ⟨r,_,hb⟩ := mem_biUnion.mp hj
      obtain ⟨x,y,hx,hy,_⟩ := (hmem _ _).mp hb
      exact mem_inter.mpr ⟨(bad_point_iff hp).mpr ⟨x,hx⟩,(signed_bad_iff hp hσ).mpr ⟨y,hy⟩⟩
  refine ⟨R,B,hmem,hr,heq,?_,?_⟩
  · intro r _ r' _ hne
    apply disjoint_left.mpr
    intro j hj hj'
    obtain ⟨x,y,hx,hy,h⟩ := (hmem _ _).mp hj
    obtain ⟨x',y',hx',hy',h'⟩ := (hmem _ _).mp hj'
    rw [bad_unique hx' hx,bad_unique hy' hy,h] at h'
    exact hne (mul_left_cancel₀ (show (p:ℤ)≠0 by omega) h')
  · apply labels_card
    intro r hr₁ t ht₁
    obtain ⟨j,hj⟩ := hr _ hr₁
    obtain ⟨k,hk⟩ := hr _ ht₁
    obtain ⟨x,y,hx,hy,h⟩ := (hmem _ _).mp hj
    obtain ⟨x',y',hx',hy',h'⟩ := (hmem _ _).mp hk
    exact label_span hp hx hy hx' hy' h h'


theorem slope_sum_bound {D Z : Finset ℕ} {R : Finset ℤ} {B : ℤ → Finset ℕ}
    (hD : D=R.biUnion B) (hd : Set.PairwiseDisjoint (R: Set ℤ) B) :
    D.card = ∑ r ∈ R, (B r).card ∧ (D ∩ Z).card ≤ ∑ r ∈ R, (B r ∩ Z).card := by
  constructor
  · rw [hD,card_biUnion hd]
  have hs : D ∩ Z ⊆ R.biUnion (fun r => B r ∩ Z) := by
    intro j hj
    obtain ⟨hj,hj'⟩ := mem_inter.mp hj
    rw [hD] at hj
    obtain ⟨r,hr,hb⟩ := mem_biUnion.mp hj
    exact mem_biUnion.mpr ⟨r,hr,mem_inter.mpr ⟨hb,hj'⟩⟩
  exact (card_le_card hs).trans card_biUnion_le

theorem slope_difference (hp : 0<p) (hu : u.Coprime p)
    (hc : a.Coprime b) (hb : 0<b) (hb' : b<400)
    (hσ : |σ|=1) (hs : (p:ℤ) ∣ (b:ℤ)*σ*v-a*u) (hf : free2 p 400 u w) (s : ℝ) :
    (arc 20 p s u ∩ arc 20 p s v).card ≤
      2*((arc 20 p s u ∩ arc 20 p s v) \ arc 20 p s w).card +
      ((a+b)/10+1)*(p/4000+1) := by
  obtain ⟨R,B,hmem,_,heq,hd,hK⟩ := slope_partition hp hσ hs s
  obtain ⟨hcD,ht⟩ := slope_sum_bound (Z:=arc 20 p s w) heq hd
  have hbnd (r) (_ : r ∈ R) : 2*(B r ∩ arc 20 p s w).card ≤ (B r).card+(p/4000+1) :=
    slope_branch_bound hp hu hc hb (by simpa [mul_assoc] using hs) hf hb' (hmem r)
  have h := sum_le_sum hbnd
  rw [← mul_sum,sum_add_distrib,← hcD,sum_const,smul_eq_mul] at h
  have hk := Nat.mul_le_mul_right (p/4000+1) hK
  have ht' := card_sdiff_add_card_inter (arc 20 p s u ∩ arc 20 p s v) (arc 20 p s w)
  omega

#check slope_partition
#print axioms slope_partition
#check slope_sum_bound
#print axioms slope_sum_bound
#check slope_difference
#print axioms slope_difference

end GB18.Multi
