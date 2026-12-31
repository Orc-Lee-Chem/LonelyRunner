import FlatExists
import ProductBand

/-! Rational labels annihilating the short modular rows on the unit indices. -/
noncomputable section
namespace GB18.Label
open Finset Module GB18.Mesh
open scoped Classical
set_option maxHeartbeats 800000

variable {ι : Type} {U A : Finset ι} {v : ι → ℕ} {p M : ℕ}

def compatible (p M : ℕ) (v : ι → ℕ) (U : Finset ι) (f : ι → ℚ) : Prop :=
  (∀ i, i ∉ U → f i = 0) ∧
  ∀ A ⊆ U, ∀ i ∈ U, i ∉ A → ∀ b : ℤ, ∀ c : ι → ℤ,
  |b| < M → (∀ k ∈ A, |c k| < M) →
  (p:ℤ) ∣ b*v i + ∑ k ∈ A, c k*v k → (b:ℚ)*f i + ∑ k ∈ A, (c k:ℚ)*f k = 0

def labels (p M : ℕ) (v : ι → ℕ) (U : Finset ι) : Submodule ℚ (ι → ℚ) where
  carrier := {f | compatible p M v U f}
  zero_mem' := by
    refine ⟨fun _ _ => rfl,?_⟩
    intros
    simp
  add_mem' := by
    intro f g hf hg
    change compatible p M v U f at hf
    change compatible p M v U g at hg
    refine ⟨fun i hi => by simp [hf.1 i hi,hg.1 i hi],?_⟩
    intro A ha i hi hn b c hb hc hd
    have h₁ := hf.2 A ha i hi hn b c hb hc hd
    have h₂ := hg.2 A ha i hi hn b c hb hc hd
    simp only [Pi.add_apply,mul_add,sum_add_distrib]
    linarith
  smul_mem' := by
    intro q f hf
    change compatible p M v U f at hf
    refine ⟨fun i hi => by simp [hf.1 i hi],?_⟩
    intro A ha i hi hn b c hb hc hd
    have h₁ := congrArg (fun x : ℚ => q*x) (hf.2 A ha i hi hn b c hb hc hd)
    simp only [Pi.smul_apply,smul_eq_mul]
    simpa only [mul_add,mul_sum,mul_zero,mul_left_comm q] using h₁

theorem mem_labels {f : ι → ℚ} : f ∈ labels p M v U ↔ compatible p M v U f := Iff.rfl

theorem compatible.away {i : ι} {f : ι → ℚ} (hf : compatible p M v U f)
    (ha : A ⊆ U) (hi : i ∈ U) (hz : zeroOn A f) (hn : f i ≠ 0) :
    away p M M v A (v i) := by
  intro b hb hbm c hc hd
  have he := hf.2 A ha i hi (fun h => hn (hz i h)) b c hbm hc hd
  have h₀ : ∑ k ∈ A, (c k:ℚ)*f k = 0 := sum_eq_zero (fun k hk => by simp [hz k hk])
  simp [h₀,hb,hn] at he

theorem flat_away [DecidableEq ι] (h : flat U (labels p M v U) A) :
    ∀ i ∈ U \ A, away p M M v A (v i) := by
  intro i hi
  obtain ⟨hu,hn⟩ := mem_sdiff.mp hi
  obtain ⟨f,hf,hz,he⟩ := h.2 i hu hn
  exact (mem_labels.mp hf).away h.1 hu hz he

theorem dimension_cut [Fintype ι] [DecidableEq ι] {k : ℕ} (hk : 0 < k)
    (hm : k ≤ (U.card+2-2*k)*(finrank ℚ (labels p M v U)-k))
    (hd : k < finrank ℚ (labels p M v U)) :
    ∃ A B, A ∪ B = U ∧ Disjoint A B ∧ k ≤ A.card ∧ k ≤ B.card ∧
      ∀ i ∈ B, away p M M v A (v i) := by
  obtain ⟨A,hf,ha,hb⟩ := flat_exists hk hm (V:=labels p M v U)
    (fun _ hf => (mem_labels.mp hf).1) hd
  refine ⟨A,U \ A,union_sdiff_of_subset hf.1,disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp hy).2 hx),ha,?_,flat_away hf⟩
  rw [card_sdiff_of_subset hf.1]
  omega

end GB18.Label

