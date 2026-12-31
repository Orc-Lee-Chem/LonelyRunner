import EchoFactor
import TraceAxial
noncomputable section
namespace GB18.Harmonic
open Finset Module GB18.ForestField
open scoped Classical
set_option maxHeartbeats 1800000
variable {N p M H : ℕ} [Fact p.Prime]
variable {J : Type} [DecidableEq J]
variable {W : Submodule (ZMod p) (J → ZMod p)}
variable {X Y Z T : J → ZMod p}

open GB18.ForestFlat GB18.Mesh
variable {I : Type} [DecidableEq I] {U : Finset I}
variable {z : I → J → ZMod p}

theorem axes_independent (hn : ¬parallel W) {i j : J} (hij : i≠j) :
    independent W (axis p i) (axis p j) := by
  have aux (i j : J) (hij : i≠j) (a b : ZMod p)
      (h : a • axis p i + b • axis p j ∈ W) : a=0 := by
    by_contra ha
    apply hn
    refine ⟨i,j,hij,-(a⁻¹*b),?_⟩
    simpa [smul_add,smul_smul,inv_mul_cancel₀ ha,sub_eq_add_neg] using W.smul_mem a⁻¹ h
  intro a b h
  exact ⟨aux i j hij a b h,aux j i hij.symm b a (by rwa [add_comm])⟩

omit [DecidableEq J] in
theorem aligned_sum (S : Finset I) (hS : S ⊆ U)
    (hz : ∀ i ∈ U, ∀ j ∈ U, i≠j → independent W (z i) (z j))
    (hx : X ∉ W) :
    (∑ k ∈ S, if aligned W X (z k) then 1 else 0) ≤ (1:ℕ) := by
  rw [← card_filter]
  apply card_le_one.mpr
  intro i hi j hj
  by_contra hij
  obtain ⟨hi,h₁⟩ := mem_filter.mp hi
  obtain ⟨hj,h₂⟩ := mem_filter.mp hj
  exact aligned_unique (hz i (hS hi) j (hS hj) hij) hx h₁ h₂

omit [DecidableEq J] in
theorem score_sum (S : Finset I) (hS : S ⊆ U)
    (hz : ∀ i ∈ U, ∀ j ∈ U, i≠j → independent W (z i) (z j))
    (h : independent W X Y) :
    (∑ k ∈ S, (score W X Y (z k):ℝ)) ≤ 2 := by
  have h₁ := aligned_sum S hS hz h.outside.1
  have h₂ := aligned_sum S hS hz h.outside.2
  have hs : (∑ k ∈ S, score W X Y (z k)) ≤ 2 := by
    unfold score
    rw [sum_add_distrib]
    exact Nat.add_le_add h₁ h₂
  exact_mod_cast hs

omit [DecidableEq J] in
theorem projected_pair {u v w : ℤ} (hM : 0<M) (hp : p.Prime)
    (h : independent W X Y) (hr : recognizes W M u v w X Y Z) :
    free2 p M u v ∧ M^2 ≤ p := by
  let H := min M p
  have hp' : (H:ℤ) ≤ p := by exact_mod_cast (show H≤p from min_le_right _ _)
  have hm : (H:ℤ) ≤ M := by exact_mod_cast (show H≤M from min_le_left _ _)
  have aux (a : ℤ) (ha : |a| < H) (h : (a:ZMod p)=0) : a=0 := by
    by_contra hn
    have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
    have hd : (p:ℤ) ∣ |a| := by
      rcases le_total 0 a with h|h
      · rwa [abs_of_nonneg h]
      · rwa [abs_of_nonpos h,dvd_neg]
    exact (ha.trans_le hp').not_ge (Int.le_of_dvd (abs_pos.mpr hn) hd)
  have hf : free2 p H u v := by
    intro a b ha hb he
    have hx := hr a b 0 (ha.trans_le hm) (hb.trans_le hm) (by rw [abs_zero];omega)
      (by simpa using he)
    obtain ⟨h₁,h₂⟩ := h (a:ZMod p) (b:ZMod p) (by simpa using hx)
    exact ⟨aux a ha h₁,aux b hb h₂⟩
  have hsq := GB18.Multi.square_pack hp.pos hf
  have hle : M ≤ p := by
    by_contra! h
    rw [show H=p from min_eq_right h.le] at hsq
    nlinarith [hp.two_le]
  rw [show H=M from min_eq_left hle] at hf hsq
  exact ⟨hf,hsq⟩

end GB18.Harmonic
