import ShellSlopes
import SlopeAverage

/-! The short-slope case uses no assumption about arbitrary three-arc
intersections. The singleton reduction above it uses ThreeArc p. -/
namespace GB18.Anchor
open Finset GB18.Mesh GB18.Multi GB18.DoubleStar PrimeBlockTools
open scoped Classical
set_option maxHeartbeats 900000
variable {p : ℕ} {v : Fin 19 → ℕ} {A : Finset (Fin 19)} {o z : Fin 19}

theorem singleton_short_slopes (hp : p.Prime) (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 8)
    (hU : A ∪ {z} = units (N:=20) p v) (hd : Disjoint A {z})
    (h : separated (N:=20) p v A {z}) (ho : o ∈ A)
    (ht : shortSlopes p v A o) : lonely 20 v := by
  have hp' : 160000 ≤ p := (h.large hp ⟨o,ho⟩ (singleton_nonempty z)).le
  have hco := (hp.coprime_iff_not_dvd.mpr (nondiv_left hU ho)).symm
  have hf := h o ho z (mem_singleton_self z)
  apply singleton_of_uniform_fee hp hv hm hU hd h ho (c:=1350) (by decide)
  intro i hi
  obtain ⟨a,b,σ,d,ha,hab,hb,hc,hσ,he⟩ := ht i hi
  refine ⟨d.natAbs,?_⟩
  intro Q S hQ hQ' hd' hS hS'
  have hd'': |d| < (Q:ℤ) := by rw [← Int.natCast_natAbs]; omega
  exact slope_average_uncapped hp hp' hco hf ha hab hb hc hσ he hQ hQ' hd'' hS hS'

theorem twenty_singleton (hp : p.Prime) (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 8)
    (hU : A ∪ {z} = units (N:=20) p v) (hd : Disjoint A {z})
    (h : separated (N:=20) p v A {z}) (htri : ThreeArc p) : lonely 20 v := by
  by_contra hl
  obtain ⟨o,ho,ht⟩ := anchor_slopes hp hv hm hU hd h htri hl
  exact hl (singleton_short_slopes hp hv hm hU hd h ho ht)

#check singleton_short_slopes
#print axioms singleton_short_slopes
#check twenty_singleton
#print axioms twenty_singleton

end GB18.Anchor
