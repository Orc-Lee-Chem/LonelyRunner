import PairThirty
import DoubleSurplus

/-! Two distinct short-tested edges, including two edges with a common vertex. -/
namespace GB18.Multi
open Finset GB18.Mesh GB18.Blend GB18.Label PrimeBlockTools
open scoped Classical
set_option maxHeartbeats 850000
variable {p : ℕ}


variable {v : Fin 19 → ℕ} {a b c d z : Fin 19}

theorem singleton_thirty (hp : p.Prime) (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 8)
    (hz : z ∈ units (N:=20) p v)
    (hf : ∀ i ∈ (units (N:=20) p v).erase z, free2 p 400 (v i) (v z))
    (ha : a ∈ (units (N:=20) p v).erase z) (hb : b ∈ (units (N:=20) p v).erase z)
    (hc : c ∈ (units (N:=20) p v).erase z) (hd : d ∈ (units (N:=20) p v).erase z)
    (hab : a ≠ b) (hcd : c ≠ d) (hn : ({a,b} : Finset (Fin 19)) ≠ {c,d})
    (ht : free3 p 30 (v a) (v b) (v z)) (ht' : free3 p 30 (v c) (v d) (v z)) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1/(20:ℝ) ≤ min (Int.fract ((v i:ℝ)*t)) (1-Int.fract ((v i:ℝ)*t)) := by
  let A := (units (N:=20) p v).erase z
  have h : separated (N:=20) p v A {z} := by
    intro i hi k hk
    rw [mem_singleton.mp hk]
    exact hf _ hi
  have he : A ∪ {z} = units (N:=20) p v := by
    unfold A
    rw [union_comm,singleton_union,insert_erase hz]
  have hdis : Disjoint A {z} := by simp [A]
  have hp' : 160000 ≤ p := square_pack hp.pos (hf _ ha)
  obtain ⟨s,hs⟩ := safe_phase_for_block 20 p (by decide) v hv hm
  change lonely 20 v
  by_contra hl
  have hg := double_excess (z:=z) _ (grid_sub 20 p v s) ha hb hc hd hab hcd hn
    (shift_cover hp.pos hs he hl)
  obtain ⟨hsize,hu⟩ := unit_cut_totals (N:=20) (by decide) hp hm he hdis s
  have hx := grid_cross (h.floor hp (by decide) s)
  rw [card_singleton] at hsize hu hx
  rw [show A.card=10 by omega] at hu hx
  have h₀ := thirty_outside hp.pos s _ _ _ ht
  have h₁ := thirty_outside hp.pos s _ _ _ ht'
  have hh : 200*(((grid 20 p v s a ∩ grid 20 p v s b) \ grid 20 p v s z).card +
      ((grid 20 p v s c ∩ grid 20 p v s d) \ grid 20 p v s z).card) ≤ p+2200 := by
    linarith! only [hg,hu,hx]
  unfold grid at hh
  unfold arc at h₀ h₁
  omega

def atMostOnePair (p : ℕ) (v : Fin 19 → ℕ) (A : Finset (Fin 19)) :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a ≠ b → c ≠ d →
    free2 p 30 (v a) (v b) → free2 p 30 (v c) (v d) → ({a,b} : Finset (Fin 19)) = {c,d}

theorem rank_two_thirty (hp : p.Prime) (hp' : 400 ≤ p) (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 8)
    (hd : 2 ≤ sparseCorank (N:=20) p 400 3 v) (hl : ¬ lonely 20 v) :
    sparseCorank (N:=20) p 400 3 v = 2 ∧
      ∃ z, loneColumn p v z ∧ atMostOnePair p v ((units (N:=20) p v).erase z) ∧
        ∀ a ∈ (units (N:=20) p v).erase z, ∀ b ∈ (units (N:=20) p v).erase z,
          a ≠ b → ¬ free2 p 50 (v a) (v b) := by
  obtain ⟨he,z,hz,h₅⟩ := rank_two_short hp hp' hv hm hd hl
  refine ⟨he,z,hz,?_,h₅⟩
  intro a ha b hb c hc d hd hab hcd ht ht'
  by_contra hn
  exact hl (singleton_thirty hp hv hm hz.1 (fun _ hi => lone_column_pair hp hp' hz hi)
    ha hb hc hd hab hcd hn (lone_column_thirty hz ha hb hab ht) (lone_column_thirty hz hc hd hcd ht'))

end GB18.Multi
