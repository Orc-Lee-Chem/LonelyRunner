import BernoulliBand
import UniformLabels

/-! The nullspace limited to short rows of small support. -/
noncomputable section
namespace GB18.Label
open Finset Module GB18.Mesh GB18.Blend
open scoped Classical
set_option maxHeartbeats 850000

variable {ι : Type} {U A : Finset ι} {v : ι → ℕ} {p M d : ℕ}

def clip (S : Finset ι) (f : ι → ℚ) (i : ι) := if i ∈ S then f i else 0

def sparseLabels (p M d : ℕ) (v : ι → ℕ) (U : Finset ι) : Submodule ℚ (ι → ℚ) where
  carrier := {f | (∀ i, i ∉ U → f i = 0) ∧
    ∀ S ⊆ U, S.card ≤ d → clip S f ∈ labels p M v S}
  zero_mem' := by
    refine ⟨fun _ _ => rfl,?_⟩
    intro S _ _
    have he : clip S (0 : ι → ℚ) = 0 := by ext; simp [clip]
    rw [he]
    exact Submodule.zero_mem _
  add_mem' := by
    intro f g hf hg
    refine ⟨fun i hi => by rw [Pi.add_apply,hf.1 i hi,hg.1 i hi,add_zero],?_⟩
    intro S hs hd
    have he : clip S (f+g) = clip S f + clip S g := by
      ext i
      by_cases hi : i ∈ S <;> simp [clip,hi]
    rw [he]
    exact Submodule.add_mem _ (hf.2 S hs hd) (hg.2 S hs hd)
  smul_mem' := by
    intro q f hf
    refine ⟨fun i hi => by rw [Pi.smul_apply,hf.1 i hi,smul_zero],?_⟩
    intro S hs hd
    have he : clip S (q • f) = q • clip S f := by
      ext i
      by_cases hi : i ∈ S <;> simp [clip,hi]
    rw [he]
    exact Submodule.smul_mem _ _ (hf.2 S hs hd)

theorem sparse_flat_away [DecidableEq ι] (h : flat U (sparseLabels p M (d+1) v U) A) :
    ∀ i ∈ U \ A, sparseAway p M M d v A (v i) := by
  intro i hi T ht hd
  obtain ⟨hu,hn⟩ := mem_sdiff.mp hi
  obtain ⟨f,hf,hz,he⟩ := h.2 i hu hn
  have hh : clip (insert i T) f ∈ labels p M v (insert i T) :=
    hf.2 _ (insert_subset hu (ht.trans h.1)) ((card_insert_le ..).trans (by omega))
  apply (mem_labels.mp hh).away (subset_insert i T) (mem_insert_self i T)
  · intro j hj
    simp [clip,hz j (ht hj)]
  · simpa [clip] using he

theorem sparse_dimension_cut [Fintype ι] [DecidableEq ι] {k : ℕ} (hk : 0 < k)
    (hm : k ≤ (U.card+2-2*k)*(finrank ℚ (sparseLabels p M (d+1) v U)-k))
    (hd : k < finrank ℚ (sparseLabels p M (d+1) v U)) :
    ∃ A B, A ∪ B = U ∧ Disjoint A B ∧ k ≤ A.card ∧ k ≤ B.card ∧
      ∀ i ∈ B, sparseAway p M M d v A (v i) := by
  obtain ⟨A,hf,ha,hb⟩ := flat_exists hk hm (V:=sparseLabels p M (d+1) v U)
    (fun _ hf => hf.1) hd
  refine ⟨A,U \ A,union_sdiff_of_subset hf.1,
    disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp hy).2 hx),ha,?_,sparse_flat_away hf⟩
  rw [card_sdiff_of_subset hf.1]
  omega

end GB18.Label

