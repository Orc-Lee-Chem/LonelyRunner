import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Multilinear extension of the symmetric Boolean function T ↦ f |T|.
The variables are the failure probabilities 1 - F i. The formula only
uses products on subsets of cardinality at most the discrete degree of f. -/
noncomputable section
namespace GB18.Blend
open Finset
open scoped Classical
set_option maxHeartbeats 850000

variable {ι : Type} {S : Finset ι} {F : ι → ℝ} {f : ℕ → ℝ} {ε : ℝ}

def diff (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => f
  | n+1 => fun k => diff f n (k+1) - diff f n k

def liftMask (S : Finset ι) (F : ι → ℝ) (f : ℕ → ℝ) :=
  ∑ T ∈ S.powerset, diff f T.card 0 * ∏ i ∈ T, (1-F i)

def approx (a d : ℕ) (ε : ℝ) (f : ℕ → ℝ) : Prop :=
  f 0 = 1 ∧ (∀ n, 0 < n → n ≤ a → 0 ≤ f n ∧ f n ≤ ε) ∧
  ∀ n, d < n → diff f n 0 = 0

theorem diff_shift (f : ℕ → ℝ) (n k : ℕ) :
    diff (fun x => f (x+1)) n k = diff f n (k+1) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp only [diff,ih]

theorem lift_empty : liftMask (∅ : Finset ι) F f = f 0 := by
  simp [liftMask,diff]

theorem lift_insert [DecidableEq ι] {i : ι} (hi : i ∉ S) (F : ι → ℝ) (f : ℕ → ℝ) :
    liftMask (insert i S) F f =
      F i*liftMask S F f + (1-F i)*liftMask S F (fun k => f (k+1)) := by
  unfold liftMask
  rw [sum_powerset_insert hi,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro T ht
  have hn := notMem_mono (mem_powerset.mp ht) hi
  rw [card_insert_of_notMem hn,prod_insert hn,diff,diff_shift]
  ring

theorem lift_interval (hh : ∀ i, 0 ≤ F i ∧ F i ≤ 1)
    (hf : ∀ n ≤ S.card, 0 ≤ f n ∧ f n ≤ ε) :
    0 ≤ liftMask S F f ∧ liftMask S F f ≤ ε := by
  induction S using Finset.induction_on generalizing f with
  | empty => rw [lift_empty]; exact hf _ (Nat.zero_le _)
  | @insert i S hi ih =>
    rw [lift_insert hi]
    rw [card_insert_of_notMem hi] at hf
    obtain ⟨hl,hu⟩ := ih (f:=f) (fun n hn => hf n (by omega))
    obtain ⟨hl',hu'⟩ := ih (f:=fun k => f (k+1)) (fun n hn => hf (n+1) (by omega))
    have h₁ := (hh i).1
    have h₂ := sub_nonneg.mpr (hh i).2
    exact ⟨add_nonneg (mul_nonneg h₁ hl) (mul_nonneg h₂ hl'),
      by linarith only [mul_le_mul_of_nonneg_left hu h₁,mul_le_mul_of_nonneg_left hu' h₂]⟩

theorem lift_product (hh : ∀ i, 0 ≤ F i ∧ F i ≤ 1)
    (h₀ : f 0 = 1) (hf : ∀ n, 0<n → n ≤ S.card → 0 ≤ f n ∧ f n ≤ ε) :
    (∏ i ∈ S, F i) ≤ liftMask S F f ∧
    liftMask S F f ≤ (1-ε)*(∏ i ∈ S, F i)+ε := by
  induction S using Finset.induction_on with
  | empty => rw [lift_empty,h₀,prod_empty]; constructor <;> linarith
  | @insert i S hi ih =>
    rw [lift_insert hi,prod_insert hi]
    rw [card_insert_of_notMem hi] at hf
    obtain ⟨hl,hu⟩ := ih (fun n hn hn' => hf n hn (by omega))
    obtain ⟨hl',hu'⟩ := lift_interval (S:=S) (f:=fun k => f (k+1)) hh
      (fun n hn => hf (n+1) (by omega) (by omega))
    have h₁ := (hh i).1
    have h₂ := sub_nonneg.mpr (hh i).2
    constructor
    · exact (mul_le_mul_of_nonneg_left hl h₁).trans (le_add_of_nonneg_right (mul_nonneg h₂ hl'))
    · linarith only [mul_le_mul_of_nonneg_left hu h₁,mul_le_mul_of_nonneg_left hu' h₂]

end GB18.Blend

