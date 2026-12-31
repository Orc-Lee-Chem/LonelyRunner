import CutBase
import ShellCore

namespace GB18.Assembly
open Finset GB18.Mesh GB18.Multi GB18.Anchor
open scoped Classical

variable {p : ℕ} {v : Fin 19 → ℕ} {A B : Finset (Fin 19)}

theorem single_cut {z : Fin 19} (hp : p.Prime) (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 8)
    (hU : A ∪ {z} = units (N:=20) p v) (hd : Disjoint A {z})
    (h : separated (N:=20) p v A {z}) : lonely 20 v :=
  twenty_singleton hp hv hm hU hd h (all_three hp)

theorem any_cut (hp : p.Prime) (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 8)
    (hU : A ∪ B = units (N:=20) p v) (hd : Disjoint A B)
    (ha : A.Nonempty) (hb : B.Nonempty)
    (h : separated (N:=20) p v A B) : lonely 20 v := by
  by_cases hA : A.card = 1
  · obtain ⟨z,rfl⟩ := card_eq_one.mp hA
    exact single_cut hp hv hm ((union_comm B {z}).trans hU) hd.symm (exchange h)
  by_cases hB : B.card = 1
  · obtain ⟨z,rfl⟩ := card_eq_one.mp hB
    exact single_cut hp hv hm hU hd h
  have := card_pos.mpr ha
  have := card_pos.mpr hb
  exact double_cut hp hv hm hU hd (by omega) (by omega) h

theorem nontrivial_partition (hp : p.Prime) (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 8)
    (hcut : ∃ A B : Finset (Fin 19), A ∪ B = univ.filter (fun i => ¬p ∣ v i) ∧
      Disjoint A B ∧ A.Nonempty ∧ B.Nonempty ∧
      ∀ i ∈ A, ∀ j ∈ B, ∀ a b : ℤ, |a| < 400 → |b| < 400 →
        (p:ℤ) ∣ a*v i+b*v j → a=0 ∧ b=0) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1/(20:ℝ) ≤
      min (Int.fract ((v i:ℝ)*t)) (1-Int.fract ((v i:ℝ)*t)) := by
  obtain ⟨A,B,hU,hd,ha,hb,h⟩ := hcut
  exact any_cut hp hv hm (A:=A) (B:=B) hU hd ha hb h

#check single_cut
#print axioms single_cut
#check any_cut
#print axioms any_cut
#check nontrivial_partition
#print axioms nontrivial_partition
end GB18.Assembly
