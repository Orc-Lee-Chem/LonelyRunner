import DoubleStarCount

/-! Every safe phase satisfies the budget. Neither the grid nor the
choice of centres changes within an application of the two-star inequality. -/
namespace GB18.DoubleStar
open Finset GB18.Mesh GB18.Multi PrimeBlockTools
open scoped Classical
set_option maxHeartbeats 750000

variable {p : ℕ} {v : Fin 19 → ℕ} {s : ℝ} {A B : Finset (Fin 19)}
variable {u z x y : Fin 19}

theorem other_side (h : separated (N:=20) p v A B) :
    separated (N:=20) p v B A := by
  intro i hi k hk a b ha hb hd
  exact (h k hk i hi b a hb ha (by rwa [add_comm])).symm

theorem nondiv_left (hU : A ∪ B = units (N:=20) p v) (hu : u ∈ A) : ¬p ∣ v u := by
  have hh : u ∈ units (N:=20) p v := hU ▸ mem_union_left _ hu
  exact (mem_filter.mp hh).2

theorem budget_twenty (hp : p.Prime)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 8)
    (hU : A ∪ B = units (N:=20) p v) (hd : Disjoint A B)
    (h : separated (N:=20) p v A B) (hs : safePhase 20 p v s)
    (hl : ¬ lonely 20 v) (hu : u ∈ A) (hz : z ∈ B) :
    160000*(∑ j ∈ range p, surplus A B (grid 20 p v s) u z j) ≤ 811*p := by
  have hlarge : 160000 ≤ p := (h.large hp ⟨u,hu⟩ ⟨z,hz⟩).le
  obtain ⟨hm',ht⟩ := unit_cut_totals (N:=20) (by decide) hp hm hU hd s
  have hc := shift_cover hp.pos hs hU hl
  have he := tree_budget (grid_sub 20 p v s) hu hz hc (h.floor hp (by decide) s)
  have ha : A.card+B.card=11 := hm'
  have hb : A.card+(B.erase z).card=10 := by
    rw [card_erase_of_mem hz]
    have := card_pos.mpr (show B.Nonempty from ⟨z,hz⟩)
    omega
  rw [ha] at ht
  rw [hb] at he
  omega

theorem star_bound (hp : p.Prime)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 8)
    (hU : A ∪ B = units (N:=20) p v) (hd : Disjoint A B)
    (h : separated (N:=20) p v A B) (hs : safePhase 20 p v s)
    (hl : ¬ lonely 20 v) (hu : u ∈ A) (hz : z ∈ B) :
    let E := grid 20 p v s
    160000*(charges A E u z + charges B E z u) ≤ 811*p :=
  (Nat.mul_le_mul_left _ (stars_sum (grid_sub 20 p v s) hu hz)).trans
    (budget_twenty hp hm hU hd h hs hl hu hz)

theorem four_floor (hp : p.Prime)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 8)
    (hU : A ∪ B = units (N:=20) p v) (hd : Disjoint A B)
    (h : separated (N:=20) p v A B) (hs : safePhase 20 p v s)
    (hl : ¬ lonely 20 v) (hu : u ∈ A) (hz : z ∈ B)
    (hx : x ∈ A.erase u) (hy : y ∈ B.erase z) :
    let E := grid 20 p v s
    709*p ≤ 160000*((E x ∩ E y) ∩ (E u ∩ E z)).card := by
  have ht := four_sum (grid_sub 20 p v s) hu hz hx hy
  have he := budget_twenty hp hm hU hd h hs hl hu hz
  have hf := h.floor hp (by decide) s x (mem_erase.mp hx).2 y (mem_erase.mp hy).2
  dsimp only
  omega

theorem triple_constraints (hp : p.Prime)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 8)
    (hU : A ∪ B = units (N:=20) p v) (hd : Disjoint A B)
    (h : separated (N:=20) p v A B) (hs : safePhase 20 p v s)
    (hl : ¬ lonely 20 v) (hb : 2 ≤ B.card)
    (hu : u ∈ A) (hz : z ∈ B) (hx : x ∈ A.erase u) :
    let D := arc 20 p s (v u) ∩ arc 20 p s (v x)
    let Z := arc 20 p s (v z)
    709*p ≤ 160000*(D ∩ Z).card ∧ 160000*(D \ Z).card ≤ 811*p := by
  let E := grid 20 p v s
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (B.erase z).card by rw [card_erase_of_mem hz]; omega)
  have ht := four_floor hp hm hU hd h hs hl hu hz hx hy
  have he := star_bound hp hm hU hd h hs hl hu hz
  constructor
  · apply ht.trans
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro j hj
    simp only [mem_inter] at hj
    exact mem_inter.mpr ⟨mem_inter.mpr ⟨hj.2.1,hj.1.1⟩,hj.2.2⟩
  · apply le_trans _ he
    apply Nat.mul_le_mul_left
    apply le_trans _ (Nat.le_add_right _ _)
    exact single_le_sum (f:=fun i => ((E u ∩ E i) \ E z).card) (fun _ _ => Nat.zero_le _) hx

#check other_side
#print axioms other_side
#check nondiv_left
#print axioms nondiv_left
#check budget_twenty
#print axioms budget_twenty
#check star_bound
#print axioms star_bound
#check four_floor
#print axioms four_floor
#check triple_constraints
#print axioms triple_constraints

end GB18.DoubleStar
