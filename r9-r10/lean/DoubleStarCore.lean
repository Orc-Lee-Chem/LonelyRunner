import DoubleStarShort

/-! The two-sided case reduces to a three-arc estimate with weaker
constants than the one needed by a singleton cut. -/
namespace GB18.DoubleStar
open Finset GB18.Mesh GB18.Multi PrimeBlockTools
open scoped Classical
set_option maxHeartbeats 800000

variable {p : ℕ} {v : Fin 19 → ℕ} {s : ℝ} {A B : Finset (Fin 19)}
variable {u z : Fin 19}

/-- The full comparison at one phase. Only triples with large overlap and
separated same-side members are relevant. -/
def ThreeArcTest (p : ℕ) (s : ℝ) : Prop :=
  ∀ u v z : ℕ, ¬p ∣ u → ¬p ∣ v → ¬p ∣ z →
    free2 p 400 u z → free2 p 400 v z → free2 p 20 u v →
    709*p ≤ 160000*((arc 20 p s u ∩ arc 20 p s v) ∩ arc 20 p s z).card →
    811*p < 1440000*((arc 20 p s u ∩ arc 20 p s v) \ arc 20 p s z).card

theorem charge_lower (hp : p.Prime)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 8)
    (hU : A ∪ B = units (N:=20) p v) (hd : Disjoint A B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (h : separated (N:=20) p v A B) (hs : safePhase 20 p v s)
    (hl : ¬ lonely 20 v) (hu : u ∈ A) (hz : z ∈ B)
    (ht : ThreeArcTest p s) :
    (A.card-1)*(811*p) < 1440000*charges A (grid 20 p v s) u z := by
  have he : (A.erase u).Nonempty := card_pos.mp (by rw [card_erase_of_mem hu]; omega)
  have hz' := nondiv_left (A:=B) (B:=A) (by rw [union_comm]; exact hU : B ∪ A =
    units (N:=20) p v) hz
  let E := grid 20 p v s
  have hh : ∀ i ∈ A.erase u, 811*p < 1440000*((E u ∩ E i) \ E z).card := by
    intro i hi
    have ha' := (mem_erase.mp hi).2
    exact ht _ _ _ (nondiv_left hU hu) (nondiv_left hU ha') hz' (h u hu z hz) (h i ha' z hz)
      (within_free hp hm hU hd h hs hl hb hu hi)
      (triple_constraints hp hm hU hd h hs hl hb hu hz hi).1
  unfold charges
  rw [mul_sum]
  simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,card_erase_of_mem hu] using
    sum_lt_sum_of_nonempty he hh

theorem two_sided_at_phase (hp : p.Prime)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 8)
    (hU : A ∪ B = units (N:=20) p v) (hd : Disjoint A B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (h : separated (N:=20) p v A B) (hs : safePhase 20 p v s) (ht : ThreeArcTest p s) :
    lonely 20 v := by
  by_contra hl
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < B.card by omega)
  have hu' : B ∪ A = units (N:=20) p v := by rw [union_comm]; exact hU
  have h₁ := charge_lower hp hm hU hd ha hb h hs hl hu hz ht
  have h₂ := charge_lower hp hm hu' hd.symm hb ha (other_side h) hs hl hz hu ht
  have h₃ := star_bound hp hm hU hd h hs hl hu hz
  have hm' : A.card+B.card=11 := (unit_cut_totals (N:=20) (by decide) hp hm hU hd s).1
  have hh := Nat.add_lt_add h₁ h₂
  rw [← add_mul,show A.card-1+(B.card-1)=9 by omega,← mul_add] at hh
  dsimp only at h₃
  omega

/-- Conditional on the explicit pointwise three-arc test. -/
theorem twenty_two_sides (hp : p.Prime) (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 8)
    (hU : A ∪ B = units (N:=20) p v) (hd : Disjoint A B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (h : separated (N:=20) p v A B)
    (htri : 160000 ≤ p → ∀ u v z : ℕ, ¬p ∣ u → ¬p ∣ v → ¬p ∣ z →
      free2 p 400 u z → free2 p 400 v z → free2 p 10 u v → ∀ s : ℝ,
      1014*p < 1000000*((arc 20 p s u ∩ arc 20 p s v) \ arc 20 p s z).card) :
    lonely 20 v := by
  obtain ⟨s,hs⟩ := safe_phase_for_block 20 p (by decide) v hv hm
  have hp' : 160000 ≤ p := (h.large hp (card_pos.mp (by omega)) (card_pos.mp (by omega))).le
  apply two_sided_at_phase hp hm hU hd ha hb h hs
  intro i k z hi hk hz h₁ h₂ h₃ _
  have h₄ : free2 p 10 i k := fun a b ha hb => h₃ a b (by omega) (by omega)
  have ht := htri hp' i k z hi hk hz h₁ h₂ h₄ s
  omega

/-- A further necessary condition for a counterexample, independent of
any general three-arc estimate. -/
theorem mixed_short (hp : p.Prime)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 8)
    (hU : A ∪ B = units (N:=20) p v) (hd : Disjoint A B) (hb : 2 ≤ B.card)
    (h : separated (N:=20) p v A B) (hs : safePhase 20 p v s) (hl : ¬ lonely 20 v)
    (hu : u ∈ A) (hz : z ∈ B) {x : Fin 19} (hx : x ∈ A.erase u) :
    ¬free3 p 20 (v u) (v x) (v z) := by
  intro h₀
  have hh : ArcMesh 20 2 20 := ⟨by decide, by decide, by decide, by norm_num⟩
  have ht := grid_triple_bound hh hp.pos s _ _ _ h₀
  norm_num only [Nat.cast_ofNat] at ht
  have he := (triple_constraints hp hm hU hd h hs hl hb hu hz hx).1
  have he' : 709*(p:ℝ) ≤ 160000*((arc 20 p s (v u) ∩ arc 20 p s (v x)) ∩ arc 20 p s (v z)).card :=
    by exact_mod_cast he
  have hp' : (0:ℝ)<p := by exact_mod_cast hp.pos
  linarith only [ht,he',hp']

#check charge_lower
#print axioms charge_lower
#check two_sided_at_phase
#print axioms two_sided_at_phase
#check twenty_two_sides
#print axioms twenty_two_sides
#check mixed_short
#print axioms mixed_short

end GB18.DoubleStar
