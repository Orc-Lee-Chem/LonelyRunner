import TraceSplit
import ForestSparseR10

/-! A uniform rank reduction at the adjacent sizes 21 through 23. -/
namespace GB18.ForestFlat
open Finset Module GB18.Mesh GB18.Multi GB18.Blend GB18.Label GB18.ForestField
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {I J : Type} [DecidableEq I] [Fintype J] [DecidableEq J]
variable {N M p : ℕ} [Fact p.Prime] {U A S : Finset I} {v : I → ℕ}
variable {e : I → J} {r : J → ZMod p}

open GB18.Forest

variable {w : Fin (N-1) → ℕ}

def residual (N p : ℕ) (w : Fin (N-1) → ℕ) : Prop :=
  ∃ B ⊆ units p w, B.Nonempty ∧ B.card < (if N=22 then 3 else 2) ∧
    ∀ y ∈ B, sparseAway p (20*N) (20*N) 2 w (units p w \ B) (w y)

theorem near_rows (hN : 20 ≤ N) (hc : N=21 ∨ N=22 ∨ N=23)
    (hp : p.Prime) (hp' : 20*N ≤ p) (hv : ∀ i, 0 < w i) (h : Function.Injective w)
    (hm : (univ.filter (fun i => p ∣ w i)).card = 2*N/5)
    (hd : finrank (ZMod p) (shortSpace (20*N) (sorted hN h hm))+
      (if N=22 then 3 else 2) ≤ N-1-2*N/5)
    (hl : ¬ lonely N w) (hn : ¬residual N p w)
    {T : Finset (Fin (N-1))} (ht : T ⊆ units p w) (hs : T.card=(if N=22 then 3 else 2))
    {c : Fin (N-1) → ℤ} (hb : ∀ j ∈ T, |c j| < ((20*N:ℕ):ℤ))
    (he : (p:ℤ) ∣ ∑ j ∈ T, c j*w j) :
    ∀ i ∈ T, c i=0 := by
  obtain ⟨g,hin,hr⟩ := numbering hN h hm
  intro i hi
  by_contra hne
  obtain ⟨B,hu,hp'',hb,_,hh⟩ := rank_split hN hc hp hp' hv hm hin hr
    (Fintype.card_fin _) hd hl ht hs hb he hi hne
  exact hn ⟨B,hu,hp'',hb,hh⟩

theorem odd_reduction (hN : 20 ≤ N) (hc : N=21 ∨ N=23)
    (hp : p.Prime) (hp' : 20*N ≤ p) (hv : ∀ i, 0 < w i) (h : Function.Injective w)
    (hm : (univ.filter (fun i => p ∣ w i)).card = 2*N/5)
    (hd : finrank (ZMod p) (shortSpace (20*N) (sorted hN h hm))+2 ≤ N-1-2*N/5)
    (hl : ¬ lonely N w) :
    residual N p w ∨ ∀ i ∈ units p w, ∀ j ∈ units p w, i≠j → free2 p (20*N) (w i) (w j) := by
  by_cases hn : residual N p w
  · exact Or.inl hn
  right
  have h₂ : (if N=22 then 3 else 2 : ℕ) = 2 := by split <;> omega
  intro i hi j hj hij a b ha hb he
  let T : Finset (Fin (N-1)) := {i,j}
  let c := fun x => if x=i then a else b
  have ht : T ⊆ units p w := insert_subset hi (singleton_subset_iff.mpr hj)
  have hs : T.card=(if N=22 then 3 else 2) := by simp [T,hij,h₂]
  have hb' : ∀ x ∈ T, |c x| < ((20*N:ℕ):ℤ) := by
    intro x _
    unfold c
    split <;> assumption
  have he' : (p:ℤ) ∣ ∑ j ∈ T, c j*w j := by simpa [T,c,hij,hij.symm] using he
  have hz := near_rows hN (by omega) hp hp' hv h hm (by rwa [h₂]) hl hn ht hs hb' he'
  exact ⟨by simpa [c] using hz i (by simp [T]),by simpa [c,hij.symm] using hz j (by simp [T])⟩

theorem even_reduction {u : Fin (22-1) → ℕ}
    (hp : p.Prime) (hp' : 440 ≤ p) (hv : ∀ i, 0 < u i) (h : Function.Injective u)
    (hm : (univ.filter (fun i => p ∣ u i)).card = 8)
    (hd : finrank (ZMod p) (shortSpace 440 (sorted (N:=22) (by decide) h hm)) ≤ 10)
    (hl : ¬ lonely 22 u) : residual 22 p u := by
  by_contra hn
  let U := units (N:=22) p u
  have hU : U.card=13 := units_card (N:=22) (by decide) hm
  have hs : ∀ y ∈ U, cone p 440 u y (U.erase y) := by
    intro y hy i hi j hj a b c ha hb hc he
    obtain ⟨hji,hj⟩ := mem_erase.mp hj
    obtain ⟨hiy,hi⟩ := mem_erase.mp hi
    obtain ⟨hjy,hj⟩ := mem_erase.mp hj
    let T : Finset (Fin (22-1)) := {i,j,y}
    let d := fun x => if x=i then a else if x=j then b else c
    have ht : T ⊆ U := insert_subset hi (insert_subset hj (singleton_subset_iff.mpr hy))
    have hT : T.card=3 := by simp [T,hji.symm,hiy,hjy]
    have hd' : ∀ x ∈ T, |d x| < (440:ℤ) := by
      intro x _
      unfold d
      split
      · assumption
      split <;> assumption
    have he' : (p:ℤ) ∣ ∑ j ∈ T, d j*u j := by
      simpa [T,d,hji,hji.symm,hiy,hiy.symm,hjy,hjy.symm,add_assoc] using he
    have h₀ : finrank (ZMod p) (shortSpace 440 (sorted (N:=22) (by decide) h hm))+3 ≤ 13 :=
      by omega
    have hz := near_rows (N:=22) (by decide) (by decide) hp hp' hv h hm h₀ hl hn ht hT hd' he'
    exact ⟨by simpa [d] using hz i (by simp [T]),
      by simpa [d,hji] using hz j (by simp [T]),
      by simpa [d,hiy.symm,hjy.symm] using hz y (by simp [T])⟩
  apply hl
  apply GB18.Forest.local_core (N:=22) (P:=U) (Q:=∅) (R:=fun y => U.erase y)
    (by decide) hp hv hm (union_empty _) (disjoint_empty_right _) (by omega)
    (fun y _ => erase_subset _ _) (fun _ _ => rfl)
  · rw [union_empty]
    exact fun y hy => ⟨card_erase_of_mem hy,hs y hy⟩
  · rw [hU]
    unfold GB18.Forest.budget
    decide

end
end GB18.ForestFlat
