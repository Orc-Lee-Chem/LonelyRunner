import ThreeArcBound
import DoubleStarCore
import AnchorGraph

namespace GB18.Assembly
open Finset GB18.Mesh GB18.Multi GB18.Anchor
open scoped Classical

variable {p : ℕ} {v : Fin 19 → ℕ} {A B : Finset (Fin 19)}

theorem unrestricted_triple {u v z : ℕ} (hp : p.Prime)
    (huz : free2 p 400 u z) (hvz : free2 p 400 v z)
    (huv : free2 p 10 u v) (s : ℝ) :
    1014*p < 1000000*((arc 20 p s u ∩ arc 20 p s v) \ arc 20 p s z).card := by
  have hnd (x : ℕ) (h : free2 p 400 x z) : ¬ p ∣ x := by
    intro hdx
    have e := (h 1 0 (by norm_num) (by norm_num) (by simp; exact_mod_cast hdx)).1
    omega
  exact triple hp (square_pack hp.pos huz) (hnd u huz) (hnd v hvz) huz hvz huv s

theorem all_three (hp : p.Prime) : ThreeArc p :=
  fun _ _ _ _ _ _ _ huz hvz huv s => unrestricted_triple hp huz hvz huv s

theorem exchange (h : separated (N:=20) p v A B) : separated (N:=20) p v B A := by
  intro j hj i hi x y hx hy he
  exact (h i hi j hj y x hy hx (by rwa [add_comm])).symm

theorem double_cut (hp : p.Prime) (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 8)
    (hU : A ∪ B = units (N:=20) p v) (hd : Disjoint A B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (h : separated (N:=20) p v A B) : lonely 20 v :=
  GB18.DoubleStar.twenty_two_sides hp hv hm hU hd ha hb h (all_three hp)

#check unrestricted_triple
#print axioms unrestricted_triple
#check all_three
#print axioms all_three
#check exchange
#print axioms exchange
#check double_cut
#print axioms double_cut
end GB18.Assembly
