import FieldRows

/-! The residue-field row space from R9/ModularBridge, with an arbitrary
numbering and a variable height. -/
namespace GB18.ForestField
open Finset Module
open scoped Classical
noncomputable section
set_option maxHeartbeats 1450000

variable {I J : Type} [Fintype J] [DecidableEq J] {M p : ℕ} [Fact p.Prime]

def shortSpace (M : ℕ) (r : J → ZMod p) : Submodule (ZMod p) (J → ZMod p) :=
  Submodule.span (ZMod p) {y | ∃ a : J → ℤ,
    (univ.filter (fun j => a j ≠ 0)).card ≤ 3 ∧
    (∀ j, (a j).natAbs < M) ∧
    (∑ j, (a j : ZMod p) * r j) = 0 ∧
    ∀ j, y j = (a j : ZMod p)}

def axis (p : ℕ) (j : J) : J → ZMod p := Pi.single j 1

theorem row_mem {r : J → ZMod p} {v : I → ℕ} {S : Finset I} {e : I → J}
    (hM : 0<M) (hin : Set.InjOn e ↑S) (hr : ∀ i ∈ S, r (e i) = (v i : ZMod p))
    (ht : S.card ≤ 3) {c : I → ℤ} (hc : ∀ i ∈ S, |c i| < M)
    (he : (p:ℤ) ∣ ∑ i ∈ S, c i * v i) :
    (∑ i ∈ S, (c i : ZMod p) • axis p (e i)) ∈ shortSpace M r := by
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
    · simp [hzero j h,hM]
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

end
end GB18.ForestField
