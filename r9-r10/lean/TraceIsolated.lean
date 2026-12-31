import TraceNear
namespace GB18.ForestFlat
open Finset Module GB18.Mesh GB18.Multi GB18.Blend GB18.Label GB18.ForestField
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {I J : Type} [DecidableEq I] [Fintype J] [DecidableEq J]
variable {N M p : ℕ} [Fact p.Prime] {U A S : Finset I} {v : I → ℕ}
variable {e : I → J} {r : J → ZMod p}


variable {w : Fin (N-1) → ℕ}

def isolated (N p : ℕ) (w : Fin (N-1) → ℕ) (i : Fin (N-1)) : Prop :=
  sparseAway p (20*N) (20*N) 2 w ((units p w).erase i) (w i)

theorem odd_isolated (hc : N=21 ∨ N=23) (h : residual N p w) :
    ∃ i ∈ units p w, isolated N p w i := by
  obtain ⟨B,hb,hne,h₁,h⟩ := h
  have := card_pos.mpr hne
  obtain ⟨i,rfl⟩ := card_eq_one.mp (show B.card=1 by split at h₁ <;> omega)
  refine ⟨i,hb (mem_singleton_self _),?_⟩
  simpa only [isolated,sdiff_singleton_eq_erase] using h i (mem_singleton_self _)

theorem pad_three {c : I → ℤ} (hS : S ⊆ U) (hu : 3 ≤ U.card) (hs : S.card ≤ 3)
    (hM : 0<M) (hc : ∀ x ∈ S, |c x| < (M:ℤ))
    (he : (p:ℤ) ∣ ∑ i ∈ S, c i*v i)
    {i : I} (hi : i ∈ S) (hne : c i ≠ 0) :
    ∃ A ⊆ U, S ⊆ A ∧ A.card=3 ∧ ∃ d : I → ℤ, (∀ x ∈ A, |d x| < (M:ℤ)) ∧
      (p:ℤ) ∣ ∑ x ∈ A, d x*v x ∧ d i ≠ 0 := by
  have hle : 3-S.card ≤ (U \ S).card := by rw [card_sdiff_of_subset hS];omega
  obtain ⟨R,hr,hr'⟩ := exists_subset_card_eq hle
  let d := fun x => if x∈S then c x else 0
  have hd : Disjoint S R := Disjoint.mono_right hr disjoint_sdiff_self_right
  have ht : S ⊆ S ∪ R := subset_union_left
  refine ⟨S ∪ R,union_subset hS (hr.trans sdiff_subset),ht,?_,d,?_,?_,?_⟩
  · rw [card_union_of_disjoint hd,hr']; omega
  · intro x _
    unfold d
    split
    · exact hc _ (by assumption)
    rw [abs_zero];omega
  · rw [← sum_subset ht (fun x _ hx => by simp [d,hx])]
    rw [sum_congr (s₂:=S) (g:=fun x => c x*(v x:ℤ)) rfl (fun x hx => by simp [d,hx])]
    exact he
  · simpa [d,hi] using hne

theorem disjoint_blocks {B C : Finset (Fin (N-1))}
    (hN : 20 ≤ N) (hc : N=21 ∨ N=22 ∨ N=23)
    (hp : p.Prime) (hp' : 20*N ≤ p) (hv : ∀ i, 0 < w i)
    (hm : (univ.filter (fun i => p ∣ w i)).card = 2*N/5)
    (hB : B ⊆ units p w) (hC : C ⊆ units p w) (hd : Disjoint B C)
    (hb : ∀ y ∈ B, sparseAway p (20*N) (20*N) 2 w (units p w \ B) (w y))
    (hc' : ∀ y ∈ C, sparseAway p (20*N) (20*N) 2 w (units p w \ C) (w y))
    (ha : 3≤B.card+C.card) (ha' : B.card+C.card ≤4) : lonely N w := by
  let U := units p w
  let D := B ∪ C
  let A := U \ D
  have hs : D ⊆ U := union_subset hB hC
  have he : A ∪ D=units p w := by rw [union_comm];exact union_sdiff_of_subset hs
  have ht : A.card+D.card=N-1-2*N/5 := by
    have h := units_card hN hm
    rw [← he,card_union_of_disjoint disjoint_sdiff_self_left] at h
    exact h
  have hx : D.card=B.card+C.card := card_union_of_disjoint hd
  have h₁ : 3≤A.card := by omega
  have h₂ : 3≤D.card := by omega
  refine quad_core hN hp hp' hv hm he (by omega) (by omega)
    (nearby_admissible hc ht (by split <;> omega) (by split <;> omega)) ?_
  intro y hy T hT ht
  rcases mem_union.mp hy with h|h
  · apply hb y h T _ ht
    intro j hj
    obtain ⟨hj,hj'⟩ := mem_sdiff.mp (hT hj)
    exact mem_sdiff.mpr ⟨hj,fun h => hj' (mem_union_left _ h)⟩
  · apply hc' y h T _ ht
    intro j hj
    obtain ⟨hj,hj'⟩ := mem_sdiff.mp (hT hj)
    exact mem_sdiff.mpr ⟨hj,fun h => hj' (mem_union_right _ h)⟩

end
end GB18.ForestFlat
