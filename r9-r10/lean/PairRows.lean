import FieldT2

namespace GB18.Modular
open Finset Module GB18.Mesh GB18.Multi
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

variable {p : ℕ} [Fact p.Prime] {r : V p} {j k : J}

def pairSpace (r : V p) : Submodule (ZMod p) (V p) :=
  Submodule.span (ZMod p) {y | ∃ a : J → ℤ,
    (univ.filter (fun j => a j ≠ 0)).card ≤ 2 ∧
    (∀ j, (a j).natAbs ≤ 399) ∧
    (∑ j, (a j : ZMod p) * r j) = 0 ∧
    ∀ j, y j = (a j : ZMod p)}

theorem pair_le_short (r : V p) : pairSpace r ≤ shortSpace r := by
  apply Submodule.span_le.mpr
  rintro y ⟨a,hs,ha,hr,hy⟩
  exact Submodule.subset_span ⟨a,by omega,ha,hr,hy⟩

theorem pair_mem {a b : ℤ} (hne : j ≠ k) (ha : |a| < 400) (hb : |b| < 400)
    (he : (a:ZMod p) * r j + (b:ZMod p) * r k = 0) :
    (a:ZMod p) • axis p j + (b:ZMod p) • axis p k ∈ pairSpace r := by
  let f (i : J) : ℤ := (if j=i then a else 0) + (if k=i then b else 0)
  apply Submodule.subset_span
  refine ⟨f,?_,?_,?_,?_⟩
  · have hsub : (univ.filter fun i => f i ≠ 0) ⊆ {j,k} := by
      intro i hi
      by_contra h
      simp only [mem_insert, mem_singleton, not_or] at h
      exact (mem_filter.mp hi).2 (by simp [f,Ne.symm h.1,Ne.symm h.2])
    exact (card_le_card hsub).trans (by simp [hne])
  · intro i
    have ha' := abs_lt.mp ha
    have hb' := abs_lt.mp hb
    by_cases h : j=i
    · subst i; simp [f,hne.symm]; omega
    · by_cases h' : k=i
      · subst i; simp [f,hne]; omega
      · simp [f,h,h']
  · simp [f,add_mul,sum_add_distrib,ite_mul,he]
  · intro i
    simp [axis, Pi.single_apply, f, eq_comm]

#check pairSpace
#print axioms pairSpace
#check pair_le_short
#print axioms pair_le_short
#check pair_mem
#print axioms pair_mem

end
end GB18.Modular
