import FoldedPhase
import FoldedWindow
import SingletonThirty

/-! A completely folded block of ten indices cannot obstruct the separated singleton. -/
namespace GB18.Multi
open Finset GB18.Mesh GB18.Blend GB18.Label PrimeBlockTools
open scoped Classical
set_option maxHeartbeats 850000
variable {p : ℕ}


variable {v : Fin 19 → ℕ} {a z : Fin 19}

def sameFold (p u w : ℕ) := (p:ℤ) ∣ (w:ℤ)-u ∨ (p:ℤ) ∣ (w:ℤ)+u

theorem choose_drift {A : Finset (Fin 19)} (ha : a ∈ A)
    (hs : ∀ i ∈ A, sameFold p (v a) (v i)) :
    ∃ d : Fin 19 → ℤ, (∀ i ∈ A, drift p (v a) (v i) (d i)) ∧ ∃ i ∈ A, d i=0 := by
  have hh (i : Fin 19) : ∃ x : ℤ, (i ∈ A → drift p (v a) (v i) x) ∧ (i=a → x=0) := by
    by_cases he : i=a
    · subst i
      exact ⟨0,by simp [drift]⟩
    by_cases hi : i ∈ A
    · rcases hs i hi with ⟨x,hx⟩|⟨x,hx⟩
      · exact ⟨x,fun _ => Or.inl (by linarith),fun h => (he h).elim⟩
      · exact ⟨-x,fun _ => Or.inr (by linarith),fun h => (he h).elim⟩
    · exact ⟨0,fun h => (hi h).elim,fun _ => rfl⟩
  exact ⟨fun i => (hh i).choose,fun i hi => (hh i).choose_spec.1 hi,
    a,ha,(hh a).choose_spec.2 rfl⟩

theorem singleton_folded (hp : p.Prime) (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 8)
    (hz : z ∈ units (N:=20) p v) (ha : a ∈ (units (N:=20) p v).erase z)
    (hf : free2 p 200 (v a) (v z))
    (hs : ∀ i ∈ (units (N:=20) p v).erase z, sameFold p (v a) (v i)) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1/(20:ℝ) ≤ min (Int.fract ((v i:ℝ)*t)) (1-Int.fract ((v i:ℝ)*t)) := by
  let A := (units (N:=20) p v).erase z
  have he : A ∪ {z} = units (N:=20) p v := by
    unfold A
    rw [union_comm,singleton_union,insert_erase hz]
  have hc : A.card ≤ 10 := by
    unfold A
    rw [card_erase_of_mem hz,units_card (N:=20) (by decide) hm]
  have hu := (hp.coprime_iff_not_dvd.mpr (mem_filter.mp (mem_erase.mp ha).2).2).symm
  obtain ⟨d,hd,h₀⟩ := choose_drift ha hs
  change lonely 20 v
  by_contra hl
  exact impossible_tight hv hm hc d h₀ (fun _ ht => covered_tight hp hu hf ht he hl d hd h₀)

theorem rank_two_fold (hp : p.Prime) (hp' : 400 ≤ p) (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 8)
    (hd : 2 ≤ sparseCorank (N:=20) p 400 3 v) (hl : ¬ lonely 20 v) :
    sparseCorank (N:=20) p 400 3 v = 2 ∧
      ∃ z, loneColumn p v z ∧ atMostOnePair p v ((units (N:=20) p v).erase z) ∧
        (∀ a ∈ (units (N:=20) p v).erase z, ∃ b ∈ (units (N:=20) p v).erase z,
          ¬ sameFold p (v a) (v b)) ∧
        ∀ a ∈ (units (N:=20) p v).erase z, ∀ b ∈ (units (N:=20) p v).erase z,
          a ≠ b → ¬ free2 p 50 (v a) (v b) := by
  obtain ⟨he,z,hz,h30,h50⟩ := rank_two_thirty hp hp' hv hm hd hl
  refine ⟨he,z,hz,h30,?_,h50⟩
  intro a ha
  by_contra! hs
  have hf : free2 p 200 (v a) (v z) := by
    intro r t hr ht
    exact lone_column_pair hp hp' hz ha r t (by omega) (by omega)
  exact hl (singleton_folded hp hv hm hz.1 ha hf hs)

end GB18.Multi
