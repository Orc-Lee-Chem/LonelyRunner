-- Short rows over the residue field, with arbitrary numbering of the unit indices.
import RankTwo
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace GB18.Modular
open Finset Module
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

variable {p : ℕ} [Fact p.Prime]
abbrev I := Fin 19
abbrev J := Fin 11
abbrev V (p : ℕ) := J → ZMod p

def shortSpace (r : V p) : Submodule (ZMod p) (V p) :=
  Submodule.span (ZMod p) {y | ∃ a : J → ℤ,
    (univ.filter (fun j => a j ≠ 0)).card ≤ 3 ∧
    (∀ j, (a j).natAbs ≤ 399) ∧
    (∑ j, (a j : ZMod p) * r j) = 0 ∧
    ∀ j, y j = (a j : ZMod p)}

def axis (p : ℕ) (j : J) : V p := Pi.single j 1

theorem row_mem {r : V p} {v : I → ℕ} {S : Finset I} {e : I → J}
    (hin : Set.InjOn e ↑S) (hr : ∀ i ∈ S, r (e i) = (v i : ZMod p))
    (ht : S.card ≤ 3) {c : I → ℤ} (hc : ∀ i ∈ S, |c i| < (400:ℤ))
    (he : (p:ℤ) ∣ ∑ i ∈ S, c i * v i) :
    (∑ i ∈ S, (c i : ZMod p) • axis p (e i)) ∈ shortSpace r := by
  let a (j : J) : ℤ := if h : ∃ i ∈ S, e i = j then c h.choose else 0
  have hae (i : I) (hi : i ∈ S) : a (e i) = c i := by
    have h : ∃ u ∈ S, e u = e i := ⟨i,hi,rfl⟩
    simp only [a,dite_eq_left h]
    exact congrArg c (hin h.choose_spec.1 hi h.choose_spec.2)
  have hzero (j : J) (hj : j ∉ S.image e) : a j = 0 := by
    exact dite_eq_right (fun h => hj (mem_image.mpr h))
  have rewrite_row {E : Type} [AddCommMonoid E] (F : J → ℤ → E)
      (hz : ∀ j, F j 0 = 0) :
      (∑ j, F j (a j)) = ∑ i ∈ S, F (e i) (c i) := by
    rw [← sum_subset (subset_univ (S.image e)) (fun j _ hj => by rw [hzero j hj, hz])]
    rw [sum_image hin]
    exact sum_congr rfl (fun i hi => by rw [hae i hi])
  apply Submodule.subset_span
  refine ⟨a, ?_, ?_, ?_, ?_⟩
  · have hh : (univ.filter fun j => a j ≠ 0) ⊆ S.image e := by
      intro j hj
      by_contra h
      exact (mem_filter.mp hj).2 (hzero j h)
    exact (card_le_card hh).trans (card_image_le.trans ht)
  · intro j
    by_cases h : j ∈ S.image e
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      rw [hae i hi]
      have := abs_lt.mp (hc i hi)
      omega
    · simp [hzero j h]
  · have eq := rewrite_row (fun j b => (b : ZMod p)*r j) (by simp)
    rw [eq]
    have hh : ((∑ i ∈ S, c i * (v i : ℤ) : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr he
    push_cast at hh
    exact (sum_congr rfl (fun i hi => by rw [hr i hi])).trans hh
  · intro j
    have eq := rewrite_row (fun j b => (b : ZMod p) • axis p j) (by simp)
    rw [← eq]
    simp [axis,Finset.sum_apply,Pi.single_apply]

private theorem add_one {K E : Type} [Field K] [AddCommGroup E] [Module K E]
    [Module.Finite K E] (W : Submodule K E) (x : E) :
    finrank K (W ⊔ Submodule.span K {x} : Submodule K E) ≤ finrank K W + 1 := by
  by_cases h : x ∈ W
  · have hle : Submodule.span K {x} ≤ W :=
      Submodule.span_le.mpr (by intro u hu; rw [Set.mem_singleton_iff.mp hu]; exact h)
    rw [sup_eq_left.mpr hle]
    omega
  · exact (Submodule.finrank_sup_span_singleton (K:=K) (V:=E) (p:=W) (v:=x) h).le

set_option maxHeartbeats 200000 in
theorem span_cost (W : Submodule (ZMod p) (V p)) (j : J) :
    finrank (ZMod p) (W ⊔ Submodule.span (ZMod p) {axis p j} : Submodule (ZMod p) (V p)) ≤
      finrank (ZMod p) W + 1 :=
  add_one (K:=ZMod p) (E:=V p) W (axis p j)

theorem not_all {W : Submodule (ZMod p) (V p)}
    (hd : finrank (ZMod p) W ≤ 9) (j : J) :
    ∃ k : J, axis p k ∉ W ⊔ Submodule.span (ZMod p) {axis p j} := by
  let P := W ⊔ Submodule.span (ZMod p) {axis p j}
  have hm : finrank (ZMod p) P ≤ 10 := (span_cost W j).trans (by omega)
  by_contra! ha
  have ht : P = ⊤ := by
    apply top_unique
    intro x _
    have he : (∑ j : J, x j • axis p j) = x := by
      funext u
      simp [axis,Finset.sum_apply,Pi.single_apply]
    rw [← he]
    exact P.sum_mem (fun j _ => P.smul_mem _ (ha j))
  rw [ht,finrank_top] at hm
  simp [V,J] at hm

end
end GB18.Modular
