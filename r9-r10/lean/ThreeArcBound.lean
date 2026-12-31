import ShiftTriple
import SlopeModerate
import UnitResonance

open Finset GB18.Mesh GB18.Multi
open scoped Classical
namespace GB18.Assembly

theorem triple {p u v z : ℕ} (hp : p.Prime) (hP : 160000 ≤ p)
    (hu : ¬p ∣ u) (hv : ¬p ∣ v)
    (huz : free2 p 400 u z) (hvz : free2 p 400 v z)
    (huv : free2 p 10 u v) (s : ℝ) :
    1014*p < 1000000*((arc 20 p s u ∩ arc 20 p s v) \ arc 20 p s z).card := by
  by_cases h : free2 p 80 u v
  · rcases large_or_unit_general hp.pos huz hvz h s with h' | ⟨a,b,ha,hb,he⟩
    · exact h'
    have := GB18.Triangle.unit_resonance hp.pos huz ha hb he s
    omega
  exact slope_short_edge hp hP (hp.coprime_iff_not_dvd.mpr hu).symm
    (hp.coprime_iff_not_dvd.mpr hv).symm huz hvz huv h s

#check triple
#print axioms triple
end GB18.Assembly
