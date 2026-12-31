import TenLarge
import TenRigid
import TenEven
import OrbitClock

/-! Full original-speed conclusion for ten common signed unit residues
and one unrestricted, non-divisible exceptional speed. -/
noncomputable section
open scoped Classical BigOperators
open PrimeBlockTools R9Corank Finset
namespace GB18.Ten
set_option maxHeartbeats 2000000


variable {p w b : ℕ} {D : ℤ} {v : Fin 19 → ℕ}

theorem bounded_coefficient {A : Finset ℤ}
    (hp : 160000 ≤ p) (hw : w.Coprime p) (hv : ∀ i, 0<v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 8)
    (hb : 2≤b) (hu : b≤38) (hn : A.Nonempty) (hc : A.card≤10)
    (hf : ∀ c∈remaining p v, (∃ i∈A, Fold p w c 1 i) ∨ Fold p w c b D) :
    ∃ t : ℝ, 0<t ∧ ∀ i, 1/20 < rho ((v i:ℝ)*t) := by
  by_contra h
  have hd := frequent_tours hp hw hv hm hb hu hn hc hf h
  by_cases h₁ : 9≤b
  · exact exclude_middle hd hc h₁
  by_cases h₂ : b=5
  · subst b
    exact exclude_five hd hc
  by_cases h₃ : b=3 ∨ b=7
  · exact exclude_odd hd hc h₃
  exact exclude_even hd hc (by omega)

theorem ten_and_one {e : Fin 19} (hp : 160000 ≤ p) (hw : w.Coprime p)
    (hv : ∀ i, 0<v i) (hm : (univ.filter (fun i => p ∣ v i)).card = 8)
    (he : ¬p ∣ v e) (hf : ∀ i, i≠e → ¬p ∣ v i → ∃ d : ℤ, Fold p w (v i) 1 d) :
    ∃ t : ℝ, 0<t ∧ ∀ i, 1/20 < rho ((v i:ℝ)*t) := by
  obtain ⟨b,D,hb,hbp,hx⟩ := centered (by omega) hw he
  obtain ⟨A,hn,hc,hfold⟩ := drift_list hm he hf hx
  by_cases h : b=1
  · subst b
    apply Orbit.signed_twenty (by omega) hw hv hm
    intro c hmem
    rcases hfold _ hmem with ⟨i,_,h'⟩|h'
    · exact ⟨i,h'⟩
    · exact ⟨D,h'⟩
  by_cases hu : b≤38
  · exact bounded_coefficient hp hw hv hm (by omega) hu hn hc hfold
  exact large_case hp hw hv hm (by omega) hbp hn hc hfold

#check bounded_coefficient
#print axioms bounded_coefficient
#check ten_and_one
#print axioms ten_and_one

end GB18.Ten
