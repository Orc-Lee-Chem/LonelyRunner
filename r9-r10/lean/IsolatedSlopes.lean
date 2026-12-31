import PrimitiveSlope
import BranchCount

/-! The same isolated column and maximal anchor work throughout.
At most one denominator may exceed 29. -/
namespace GB18.Multi
open Finset GB18.Mesh GB18.Blend GB18.Label PrimeBlockTools
open scoped Classical
set_option maxHeartbeats 850000
variable {p : ℕ}


variable {v : Fin 19 → ℕ} {A : Finset (Fin 19)} {z o : Fin 19}

theorem one_exception (hh : atMostOnePair p v A) (ho : o ∈ A) :
    ∃ e : Fin 19, ∀ i ∈ A.erase o, i ≠ e → ¬ free2 p 30 (v o) (v i) := by
  by_cases he : ∃ i ∈ A.erase o, free2 p 30 (v o) (v i)
  · obtain ⟨e,he,hf⟩ := he
    refine ⟨e,?_⟩
    intro i hi hne hi'
    obtain ⟨hio,hi⟩ := mem_erase.mp hi
    obtain ⟨heo,he⟩ := mem_erase.mp he
    have heq := hh o ho i hi o ho e he hio.symm heo.symm hi' hf
    have hm : i ∈ ({o,e} : Finset (Fin 19)) := by rw [← heq]; simp
    simp [hio,hne] at hm
  · exact ⟨o,fun i hi _ h => he ⟨i,hi,h⟩⟩

def slopeData (p u w v : ℕ) (i e : Fin 19) :=
  ∃ (a b : ℕ) (σ d T : ℤ), 0<a ∧ a ≤ b ∧ b ≤ 49 ∧ (i ≠ e → b ≤ 29) ∧
    a.Coprime b ∧ |σ|=1 ∧ (b:ℤ)*σ*v=(a:ℤ)*u+p*d ∧
    (p:ℤ) ∣ (u:ℤ)*T-b*w ∧ freeRect p (branchWidth a b) 400 1 T

theorem isolated_slopes (hp : p.Prime) (hp' : 400 ≤ p) (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 8)
    (hz : loneColumn p v z) (hl : ¬ lonely 20 v) :
    160000 ≤ p ∧ ∃ o ∈ (units (N:=20) p v).erase z, ∃ e : Fin 19,
      ∀ i ∈ ((units (N:=20) p v).erase z).erase o, slopeData p (v o) (v z) (v i) i e := by
  let A := (units (N:=20) p v).erase z
  have hn : 2 < A.card := by
    unfold A
    rw [card_erase_of_mem hz.1,units_card (N:=20) (by decide) hm]
    decide
  have hu : ∀ i ∈ A, (v i).Coprime p :=
    fun _ hi => (hp.coprime_iff_not_dvd.mpr (mem_filter.mp (mem_erase.mp hi).2).2).symm
  have hA : A.Nonempty := card_pos.mp (by omega)
  have hf : ∀ i ∈ A, free2 p 400 (v i) (v z) := fun _ hi => lone_column_pair hp hp' hz hi
  have hp₀ : 160000 ≤ p := square_pack hp.pos (hf _ hA.choose_spec)
  have hh : atMostOnePair p v A := by
    intro a ha b hb c hc d hd hab hcd ht ht'
    by_contra he
    exact hl (singleton_thirty hp hv hm hz.1 hf ha hb hc hd hab hcd he
      (lone_column_thirty hz ha hb hab ht) (lone_column_thirty hz hc hd hcd ht'))
  obtain ⟨_,_,g,x,_,hx⟩ := short_axis hp hp₀ hn hh hu
  obtain ⟨o,ho,hmax⟩ := exists_max_image A (fun i => |x i|) hA
  obtain ⟨e,he⟩ := one_exception hh ho
  refine ⟨hp₀,o,ho,e,?_⟩
  intro i hi
  let M := if i=e then 50 else 30
  have hf' : ¬ free2 p M (v o) (v i) := by
    unfold M
    split
    · obtain ⟨hne,hi⟩ := mem_erase.mp hi
      intro ht
      exact hl (singleton_fifty hp hv hm hz.1 hf ho hi hne.symm
        (lone_column_triple hz ho hi hne.symm ht))
    · exact he i hi (by assumption)
  obtain ⟨hne,hi⟩ := mem_erase.mp hi
  obtain ⟨a,b,σ,ha,hab,hb,hc,hσ,hs⟩ := primitive_slope hp hp₀ (hu _ ho) (hu _ hi)
    (hx _ ho) (hx _ hi) (hmax i hi) (M:=M) (by unfold M; split <;> decide) hf'
  have hb' : b ≤ 49 := by unfold M at hb; split at hb <;> omega
  obtain ⟨T,ht⟩ := branch_frequency (hu _ ho) b (v z)
  have hr := branch_free hp hp₀ hz ho hi hne.symm hc (by omega) (by omega) hb' hσ hs ht
  obtain ⟨d,hd⟩ := hs
  refine ⟨a,b,σ,d,T,ha,hab,hb',?_,hc,hσ,by omega,ht,hr⟩
  intro hie
  simp [M,hie] at hb
  omega

theorem rank_two_slopes (hp : p.Prime) (hp' : 400 ≤ p) (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 8)
    (hd : 2 ≤ sparseCorank (N:=20) p 400 3 v) (hl : ¬ lonely 20 v) :
    sparseCorank (N:=20) p 400 3 v = 2 ∧
      ∃ z, loneColumn p v z ∧ 160000 ≤ p ∧ ∃ o ∈ (units (N:=20) p v).erase z,
        ∃ e : Fin 19, ∀ i ∈ ((units (N:=20) p v).erase z).erase o,
          slopeData p (v o) (v z) (v i) i e := by
  obtain ⟨he,z,hz,_⟩ := rank_two_reduction hp hp' hv hm hd hl
  exact ⟨he,z,hz,isolated_slopes hp hp' hv hm hz hl⟩

end GB18.Multi
