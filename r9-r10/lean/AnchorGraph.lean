import DoubleStarBudget

/-! Choosing one directed edge at each vertex suffices to locate a vertex
with no free neighbour. Two orientations of one edge are both counted. -/
namespace GB18.Anchor
open Finset GB18.Mesh GB18.Multi GB18.DoubleStar PrimeBlockTools
open scoped Classical
set_option maxHeartbeats 750000

variable {ι : Type} [DecidableEq ι] {A : Finset ι} {z : ι} {p : ℕ}
variable {E : ι → Finset ℕ} {g : ι → ι}

def outgoing (E : ι → Finset ℕ) (z : ι) (g : ι → ι) (i : ι) :=
  (E i ∩ E (g i)) \ E z

theorem directed_point (hg : ∀ i ∈ A, g i ∈ A.erase i) (z : ι) (E : ι → Finset ℕ)
    (j : ℕ) :
    hits A (outgoing E z g) j ≤ 2*(if j ∈ E z then 0 else hits A E j-1) := by
  by_cases hz : j ∈ E z
  · simp [outgoing,hits,hz]
  rw [ite_eq_right hz]
  have hl : hits A (outgoing E z g) j ≤ hits A E j := by
    apply card_le_card
    intro i hi
    obtain ⟨ha,hj⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨ha,(mem_inter.mp (mem_sdiff.mp hj).1).1⟩
  by_cases he : 0 < hits A (outgoing E z g) j
  · obtain ⟨i,hi⟩ := card_pos.mp he
    obtain ⟨ha,hj⟩ := mem_filter.mp hi
    obtain ⟨h₁,h₂⟩ := mem_inter.mp (mem_sdiff.mp hj).1
    have hone := leaf_hit (hg i ha) h₂
    have htwo := erase_hits (E:=E) (j:=j) ha
    rw [ite_eq_left h₁] at htwo
    omega
  · omega

theorem singleton_surplus (A : Finset ι) (u z : ι) (E : ι → Finset ℕ) (j : ℕ) :
    (if j ∈ E z then 0 else hits A E j-1) = surplus A {z} E u z j := by
  have he : hits {z} E j = if j ∈ E z then 1 else 0 := by
    rw [hits,card_filter,sum_singleton]
  by_cases hz : j ∈ E z <;>
    simp only [surplus,tree,restrictHits,he,hz,erase_singleton,ite_true,ite_false] <;>
    simp [hits]

theorem directed_sum (hs : ∀ i, E i ⊆ range p)
    (hg : ∀ i ∈ A, g i ∈ A.erase i) (u z : ι) :
    (∑ i ∈ A, (outgoing E z g i).card) ≤ 2*∑ j ∈ range p, surplus A {z} E u z j := by
  have hs' : ∀ i, outgoing E z g i ⊆ range p :=
    fun i _ hi => hs i (mem_inter.mp (mem_sdiff.mp hi).1).1
  rw [← total_hits A _ hs',mul_sum]
  apply sum_le_sum
  intro j _
  rw [← singleton_surplus]
  exact directed_point hg z E j

section
variable {A : Finset (Fin 19)} {v : Fin 19 → ℕ} {z : Fin 19}

/-- The common pointwise three-arc input used by both cut sizes. -/
def ThreeArc (p : ℕ) : Prop :=
  160000 ≤ p → ∀ u v z : ℕ, ¬p ∣ u → ¬p ∣ v → ¬p ∣ z →
    free2 p 400 u z → free2 p 400 v z → free2 p 10 u v → ∀ s : ℝ,
    1014*p < 1000000*((arc 20 p s u ∩ arc 20 p s v) \ arc 20 p s z).card

theorem isolated_vertex (hp : p.Prime) (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 8)
    (hU : A ∪ {z} = units (N:=20) p v) (hd : Disjoint A {z})
    (h : separated (N:=20) p v A {z}) (htri : ThreeArc p) (hl : ¬ lonely 20 v) :
    ∃ u ∈ A, ∀ i ∈ A.erase u, ¬free2 p 10 (v u) (v i) := by
  obtain ⟨s,hs⟩ := safe_phase_for_block 20 p (by decide) v hv hm
  have hm' : A.card+({z} : Finset (Fin 19)).card=11 :=
    (unit_cut_totals (N:=20) (by decide) hp hm hU hd s).1
  rw [card_singleton] at hm'
  have ha : A.card=10 := by omega
  have hA : A.Nonempty := card_pos.mp (by omega)
  obtain ⟨u,hu⟩ := hA
  have hp' : 160000 ≤ p := (h.large hp ⟨u,hu⟩ (singleton_nonempty z)).le
  have hz : z ∈ ({z} : Finset (Fin 19)) := mem_singleton_self _
  have hz' : ¬p ∣ v z := nondiv_left (A:={z}) (B:=A)
      (by rw [union_comm]; exact hU : {z} ∪ A = units (N:=20) p v) hz
  by_contra! hn
  choose! g hg hf using hn
  let E := grid 20 p v s
  have hh (i) (hi : i ∈ A) : 1014*p < 1000000*(outgoing E z g i).card := by
    have hk := (mem_erase.mp (hg i hi)).2
    exact htri hp' _ _ _ (nondiv_left hU hi) (nondiv_left hU hk) hz'
      (h i hi z hz) (h _ hk z hz) (hf i hi) s
  have he := sum_lt_sum_of_nonempty (show A.Nonempty from ⟨u,hu⟩) hh
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,ha,← mul_sum] at he
  have hl' := directed_sum (grid_sub 20 p v s) hg u z
  have hc := budget_twenty hp hm hU hd h hs hl hu hz
  unfold E at he
  omega

end

#check directed_point
#print axioms directed_point
#check singleton_surplus
#print axioms singleton_surplus
#check directed_sum
#print axioms directed_sum
#check isolated_vertex
#print axioms isolated_vertex

end GB18.Anchor
