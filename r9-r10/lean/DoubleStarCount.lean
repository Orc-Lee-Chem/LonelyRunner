import FibreCriterion

/-! Counting in a double star on finite sets. The surplus is taken for
one fixed pair of centres, even when both sides contribute. -/
namespace GB18.DoubleStar
open Finset GB18.Multi
open scoped Classical
set_option maxHeartbeats 700000

variable {ι : Type} [DecidableEq ι] {p : ℕ}
variable {E : ι → Finset ℕ} {A B : Finset ι} {u z x y : ι}

def restrictHits (A : Finset ι) (E : ι → Finset ℕ) (S : Finset ℕ) (j : ℕ) :=
  if j ∈ S then hits A E j else 0

omit [DecidableEq ι] in
theorem restrictHits_total (A : Finset ι) (hs : ∀ i, E i ⊆ range p) (S : Finset ℕ) :
    (∑ j ∈ range p, restrictHits A E S j) = ∑ i ∈ A, (E i ∩ S).card := by
  have he : restrictHits A E S = hits A (fun i => E i ∩ S) := by
    funext j
    by_cases hj : j ∈ S <;> simp [hits,restrictHits,hj]
  rw [he, total_hits _ _ (fun i => inter_subset_left.trans (hs i))]

theorem erase_hits {j : ℕ} (hu : u ∈ A) :
    hits A E j = hits (A.erase u) E j + if j ∈ E u then 1 else 0 := by
  simp only [hits, card_filter]
  exact (sum_erase_add _ _ hu).symm

theorem leaf_hit {j : ℕ} (hx : x ∈ A.erase u) (hj : j ∈ E x) :
    1 ≤ hits (A.erase u) E j :=
  card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,hj⟩⟩

def tree (A B : Finset ι) (E : ι → Finset ℕ) (u z : ι) (j : ℕ) :=
  restrictHits A E (E z) j + restrictHits (B.erase z) E (E u) j

def surplus (A B : Finset ι) (E : ι → Finset ℕ) (u z : ι) (j : ℕ) :=
  hits A E j + hits B E j - (tree A B E u z j + 1)

theorem tree_identity (hu : u ∈ A) (hz : z ∈ B) {j : ℕ}
    (hc : 1 ≤ hits A E j + hits B E j) :
    surplus A B E u z j + tree A B E u z j + 1 = hits A E j + hits B E j := by
  have ha := erase_hits (E:=E) (j:=j) hu
  have hb := erase_hits (E:=E) (j:=j) hz
  unfold surplus tree restrictHits
  by_cases h : j ∈ E u <;> by_cases k : j ∈ E z <;>
    simp only [h,k,ite_true,ite_false] at * <;> omega

theorem stars_point (hu : u ∈ A) (hz : z ∈ B) (E : ι → Finset ℕ) (j : ℕ) :
    restrictHits (A.erase u) E (E u \ E z) j + restrictHits (B.erase z) E (E z \ E u) j ≤
      surplus A B E u z j := by
  have ha := erase_hits (E:=E) (j:=j) hu
  have hb := erase_hits (E:=E) (j:=j) hz
  unfold surplus tree restrictHits
  by_cases h : j ∈ E u <;> by_cases k : j ∈ E z <;>
    simp only [mem_sdiff,h,k,not_true_eq_false,not_false_eq_true,and_true,and_false,
      ite_true,ite_false] at * <;> omega

/-- Two opposite leaves are in different components unless both centres hit. -/
theorem leaves_point (hu : u ∈ A) (hz : z ∈ B) (hx : x ∈ A.erase u) (hy : y ∈ B.erase z)
    (E : ι → Finset ℕ) (j : ℕ) :
    (if j ∈ (E x ∩ E y) \ (E u ∩ E z) then 1 else 0) ≤ surplus A B E u z j := by
  split
  · rename_i h
    obtain ⟨hxy,hn⟩ := mem_sdiff.mp h
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hxy
    have hl := leaf_hit hx h₁
    have hr := leaf_hit hy h₂
    have ha := erase_hits (E:=E) (j:=j) hu
    have hb := erase_hits (E:=E) (j:=j) hz
    rw [mem_inter] at hn
    unfold surplus tree restrictHits
    by_cases h : j ∈ E u <;> by_cases k : j ∈ E z <;>
      simp only [h,k,ite_true,ite_false] at * <;> first | omega | tauto
  · exact Nat.zero_le _


def charges (A : Finset ι) (E : ι → Finset ℕ) (u z : ι) :=
  ∑ i ∈ A.erase u, ((E u ∩ E i) \ E z).card

theorem charges_eq (A : Finset ι) (u z : ι) (hs : ∀ i, E i ⊆ range p) :
    charges A E u z = ∑ j ∈ range p, restrictHits (A.erase u) E (E u \ E z) j := by
  rw [restrictHits_total _ hs]
  apply sum_congr rfl
  intro i _
  congr 1
  ext j
  simp only [mem_inter,mem_sdiff]
  tauto

theorem stars_sum (hs : ∀ i, E i ⊆ range p) (hu : u ∈ A) (hz : z ∈ B) :
    charges A E u z + charges B E z u ≤ ∑ j ∈ range p, surplus A B E u z j := by
  rw [charges_eq _ _ _ hs, charges_eq _ _ _ hs, ← sum_add_distrib]
  exact sum_le_sum fun j _ => stars_point hu hz E j

theorem four_sum (hs : ∀ i, E i ⊆ range p) (hu : u ∈ A) (hz : z ∈ B)
    (hx : x ∈ A.erase u) (hy : y ∈ B.erase z) :
    (E x ∩ E y).card ≤ ((E x ∩ E y) ∩ (E u ∩ E z)).card +
      ∑ j ∈ range p, surplus A B E u z j := by
  let S := (E x ∩ E y) \ (E u ∩ E z)
  have he : (range p).filter (fun j => j ∈ S) = S := by
    ext j
    rw [mem_filter]
    exact and_iff_right_of_imp (fun h => hs x (mem_inter.mp (mem_sdiff.mp h).1).1)
  have hle : S.card ≤ ∑ j ∈ range p, surplus A B E u z j := by
    rw [← he, card_filter]
    exact sum_le_sum fun j _ => leaves_point hu hz hx hy E j
  have hh := card_sdiff_add_card_inter (E x ∩ E y) (E u ∩ E z)
  unfold S at hle
  omega

/-- Arbitrary sizes. The grid has p points, the scale is L and each crossing
edge has at least F units of weight. -/
theorem tree_budget (hs : ∀ i, E i ⊆ range p) (hu : u ∈ A) (hz : z ∈ B)
    (hc : ∀ j < p, 1 ≤ hits A E j + hits B E j) {L F : ℕ}
    (hf : ∀ i ∈ A, ∀ k ∈ B, F ≤ L*(E i ∩ E k).card) :
    L*((∑ j ∈ range p, surplus A B E u z j)+p) + (A.card+(B.erase z).card)*F ≤
      L*(∑ j ∈ range p, (hits A E j + hits B E j)) := by
  have ht := sum_congr (s₁:=range p) rfl fun j hj =>
    tree_identity hu hz (hc j (mem_range.mp hj))
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_id,mul_one] at ht
  have hA : A.card*F ≤ L*∑ i ∈ A, (E i ∩ E z).card := by
    rw [mul_sum]
    simpa using sum_le_sum (s:=A) fun i hi => hf i hi z hz
  have hB : (B.erase z).card*F ≤ L*∑ i ∈ B.erase z, (E i ∩ E u).card := by
    rw [mul_sum]
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using
      sum_le_sum (s:=B.erase z) fun i hi => show F ≤ L*(E i ∩ E u).card by
        rw [inter_comm]
        exact hf u hu i (mem_erase.mp hi).2
  unfold tree at ht
  rw [sum_add_distrib,restrictHits_total _ hs,restrictHits_total _ hs] at ht
  rw [sum_add_distrib,← ht]
  linarith only [hA,hB]

#check restrictHits_total
#print axioms restrictHits_total
#check erase_hits
#print axioms erase_hits
#check leaf_hit
#print axioms leaf_hit
#check tree_identity
#print axioms tree_identity
#check stars_point
#print axioms stars_point
#check leaves_point
#print axioms leaves_point
#check charges_eq
#print axioms charges_eq
#check stars_sum
#print axioms stars_sum
#check four_sum
#print axioms four_sum
#check tree_budget
#print axioms tree_budget

end GB18.DoubleStar
