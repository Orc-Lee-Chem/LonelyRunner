import BernoulliBand

/-! A one-sided polynomial budget allowing larger errors at high multiplicity.
The residual parameter β < 1 can exploit an independent lower bound on ∏ F_i. -/
noncomputable section
namespace GB18.Blend
open Finset GB18.Mesh
open scoped Classical
set_option maxHeartbeats 850000

variable {ι : Type} {S : Finset ι} {F : ι → ℝ} {f : ℕ → ℝ} {r c β : ℝ}

def misses (S : Finset ι) (F : ι → ℝ) := ∑ i ∈ S, (1-F i)

def linearTest (a d : ℕ) (r c β : ℝ) (f : ℕ → ℝ) : Prop :=
  f 0 = 1 ∧ (∀ n, 0<n → n ≤ a → 0 ≤ f n ∧ r*f n ≤ c*n+r-β) ∧
  ∀ n, d < n → diff f n 0 = 0

theorem lift_linear (hh : ∀ i, 0 ≤ F i ∧ F i ≤ 1) {b : ℝ}
    (hf : ∀ n ≤ S.card, 0 ≤ f n ∧ r*f n ≤ c*n+b) :
    0 ≤ liftMask S F f ∧ r*liftMask S F f ≤ c*misses S F+b := by
  induction S using Finset.induction_on generalizing f b with
  | empty => simpa [lift_empty,misses] using hf 0 (Nat.zero_le _)
  | @insert i S hi ih =>
    rw [lift_insert hi,misses,sum_insert hi]
    rw [card_insert_of_notMem hi] at hf
    obtain ⟨hl,hu⟩ := ih (f:=f) (b:=b) (fun n hn => hf n (by omega))
    have hg : ∀ n ≤ S.card, 0 ≤ f (n+1) ∧ r*f (n+1) ≤ c*n+(c+b) := by
      intro n hn
      obtain ⟨h₁,h₂⟩ := hf (n+1) (by omega)
      push_cast at h₂
      exact ⟨h₁,by linarith⟩
    obtain ⟨hl',hu'⟩ := ih (f:=fun k => f (k+1)) (b:=c+b) hg
    unfold misses at hu hu'
    have h₁ := (hh i).1
    have h₂ := sub_nonneg.mpr (hh i).2
    exact ⟨add_nonneg (mul_nonneg h₁ hl) (mul_nonneg h₂ hl'),
      by linarith only [mul_le_mul_of_nonneg_left hu h₁,mul_le_mul_of_nonneg_left hu' h₂]⟩

theorem lift_budget {d : ℕ} (hh : ∀ i, 0 ≤ F i ∧ F i ≤ 1)
    (hf : linearTest S.card d r c β f) :
    (∏ i ∈ S, F i) ≤ liftMask S F f ∧
    r*liftMask S F f ≤ β*(∏ i ∈ S, F i)+c*misses S F+r-β := by
  induction S using Finset.induction_on with
  | empty => rw [lift_empty,hf.1,prod_empty]; simp [misses]
  | @insert i S hi ih =>
    rw [lift_insert hi,prod_insert hi,misses,sum_insert hi]
    rw [card_insert_of_notMem hi] at hf
    obtain ⟨hl,hu⟩ := ih ⟨hf.1,fun n hn hn' => hf.2.1 n hn (by omega),hf.2.2⟩
    have hg : ∀ n ≤ S.card, 0 ≤ f (n+1) ∧ r*f (n+1) ≤ c*n+(c+r-β) := by
      intro n hn
      obtain ⟨h₁,h₂⟩ := hf.2.1 (n+1) (by omega) (by omega)
      push_cast at h₂
      exact ⟨h₁,by linarith⟩
    obtain ⟨hl',hu'⟩ := lift_linear (f:=fun k => f (k+1)) (c:=c) (b:=c+r-β) hh hg
    unfold misses at hu hu'
    have h₁ := (hh i).1
    have h₂ := sub_nonneg.mpr (hh i).2
    constructor
    · exact (mul_le_mul_of_nonneg_left hl h₁).trans (le_add_of_nonneg_right (mul_nonneg h₂ hl'))
    · linarith only [mul_le_mul_of_nonneg_left hu h₁,mul_le_mul_of_nonneg_left hu' h₂]

end GB18.Blend

