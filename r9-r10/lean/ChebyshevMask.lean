import BernoulliMask
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Degree.Monomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! A Chebyshev polynomial for the soft exclusion of a whole block.
All estimates are exact, and are uniform on the full integer interval. -/
noncomputable section
namespace GB18.Blend
open Polynomial
set_option maxHeartbeats 850000

theorem poly_diff (P : ℝ[X]) (n : ℕ) :
    ∃ Q : ℝ[X], Q.natDegree ≤ P.natDegree-n ∧
      ∀ k, diff (fun x => P.eval x) n k = Q.eval (k:ℝ) := by
  induction n with
  | zero => exact ⟨P,le_rfl,fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨Q,hq,he⟩ := ih
    refine ⟨taylor 1 Q-Q,?_,?_⟩
    · have h₁ : (taylor 1 Q-Q).natDegree ≤ Q.natDegree := by
        simpa only [natDegree_taylor,max_self] using natDegree_sub_le (taylor 1 Q) Q
      have h₂ : (taylor 1 Q-Q).coeff Q.natDegree = 0 := by
        rw [coeff_sub,coeff_taylor_natDegree,coeff_natDegree,sub_self]
      have := natDegree_le_pred h₁ h₂
      omega
    · intro k
      simp only [diff,he,eval_sub,taylor_eval,Nat.cast_add,Nat.cast_one]

theorem diff_zero (P : ℝ[X]) (n : ℕ) (hn : P.natDegree < n) :
    diff (fun x => P.eval x) n 0 = 0 := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨Q,hq,he⟩ := poly_diff P n
    have hc := eq_C_of_natDegree_eq_zero (p:=Q) (by omega)
    simp only [diff,he]
    rw [hc,eval_C,eval_C,sub_self]

def T : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | n+2 => 2 * X * T (n+1) - T n

theorem T_eval (x : ℝ) (n : ℕ) :
    (T (n+2)).eval x = 2*x*(T (n+1)).eval x - (T n).eval x := by
  rw [T]
  simp

theorem T_degree (n : ℕ) : (T n).natDegree ≤ n ∧ (T (n+1)).natDegree ≤ n+1 := by
  induction n with
  | zero => simp [T]
  | succ n ih =>
    refine ⟨ih.2,?_⟩
    rw [show n.succ+1 = n+2 by omega,T]
    apply le_trans (natDegree_sub_le ..)
    apply max_le
    · apply le_trans (natDegree_mul_le ..)
      have hh : (2 * X : ℝ[X]).natDegree ≤ 1 := by simp
      omega
    · omega

theorem T_cos (θ : ℝ) (n : ℕ) :
    (T n).eval (Real.cos θ) = Real.cos (n*θ) ∧
    (T (n+1)).eval (Real.cos θ) = Real.cos ((n+1)*θ) := by
  induction n with
  | zero => simp [T]
  | succ n ih =>
    refine ⟨by simpa using ih.2,?_⟩
    rw [show n.succ+1 = n+2 by omega,T_eval,ih.1,ih.2]
    have ha := Real.cos_add (((n:ℝ)+1)*θ) θ
    have hb := Real.cos_sub (((n:ℝ)+1)*θ) θ
    rw [show ((n:ℝ)+1)*θ-θ = n*θ by ring] at hb
    rw [Nat.cast_succ,show ((n:ℝ)+1+1)*θ = ((n:ℝ)+1)*θ+θ by ring]
    linarith only [ha,hb]

theorem cheb_growth (n : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    1+n^2*(x-1) ≤ (T n).eval x ∧
    (2*n+1)*(x-1) ≤ (T (n+1)).eval x - (T n).eval x := by
  induction n with
  | zero => simp [T]
  | succ n ih =>
    obtain ⟨h₁,h₂⟩ := ih
    have hg : 1+(n+1:ℝ)^2*(x-1) ≤ (T (n+1)).eval x := by
      linarith only [h₁,h₂]
    rw [Nat.cast_succ,show n.succ+1=n+2 by omega,T_eval]
    refine ⟨hg,?_⟩
    have he : 1 ≤ (T (n+1)).eval x :=
      le_trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hx))) hg
    linarith only [h₂,mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr he)]

theorem cheb_small (n : ℕ) {x : ℝ} (hl : -1 ≤ x) (hu : x ≤ 1) :
    ((T n).eval x)^2 ≤ 1 := by
  have he := (T_cos (Real.arccos x) n).1
  rw [Real.cos_arccos hl hu] at he
  rw [he]
  nlinarith [Real.sin_sq_add_cos_sq ((n:ℝ)*Real.arccos x),sq_nonneg (Real.sin ((n:ℝ)*Real.arccos x))]

def ramp (a : ℕ) : ℝ[X] := C (1+2/((a:ℝ)-1)) - C (2/((a:ℝ)-1))*X

theorem ramp_degree (a : ℕ) : (ramp a).natDegree ≤ 1 := by
  unfold ramp
  apply le_trans (natDegree_sub_le ..)
  apply max_le
  · simp
  · apply le_trans natDegree_mul_le; simp

theorem ramp_interval {a k : ℕ} (ha : 2 ≤ a) (hk : 0 < k) (hk' : k ≤ a) :
    -1 ≤ (ramp a).eval (k:ℝ) ∧ (ramp a).eval (k:ℝ) ≤ 1 := by
  have hu : (1:ℝ) < a := by exact_mod_cast (show 1<a by omega)
  have hl : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hs : (k:ℝ) ≤ a := by exact_mod_cast hk'
  have he := sub_pos.mpr hu
  simp only [ramp,eval_sub,eval_mul,eval_C,eval_X]
  constructor <;> field_simp <;> linarith

theorem ramp_growth {a n : ℕ} (ha : 2 ≤ a) (hn : a ≤ 2*n^2+1) :
    2 ≤ (T n).eval ((ramp a).eval 0) := by
  have hu : (1:ℝ) < a := by exact_mod_cast (show 1<a by omega)
  have he := sub_pos.mpr hu
  have hq : (a:ℝ) ≤ 2*n^2+1 := by exact_mod_cast hn
  simp only [ramp,eval_sub,eval_mul,eval_C,eval_X,mul_zero,sub_zero]
  apply le_trans _ (cheb_growth n (x:=1+2/((a:ℝ)-1)) (by simp; positivity)).1
  field_simp
  linarith

theorem cheb_approx {a n : ℕ} (ha : 2 ≤ a) (hn : a ≤ 2*n^2+1) :
    ∃ f, approx a (2*n) (1/4) f := by
  let Q := (T n).comp (ramp a)
  have hg : 2 ≤ Q.eval 0 := by unfold Q; rw [eval_comp]; exact ramp_growth ha hn
  have hq : 0 < Q.eval 0 := by linarith
  let P := C ((Q.eval 0)^2)⁻¹ * Q^2
  have hd : P.natDegree ≤ 2*n := by
    apply le_trans (natDegree_mul_le ..)
    rw [natDegree_C,zero_add,natDegree_pow]
    unfold Q
    rw [natDegree_comp]
    exact Nat.mul_le_mul_left _ ((mul_le_of_le_one_right (Nat.zero_le _) (ramp_degree a)).trans (T_degree n).1)
  refine ⟨fun x => P.eval x,?_,?_,fun m hm => diff_zero P m (hd.trans_lt hm)⟩
  · simp [P,hq.ne']
  · intro k hk hk'
    obtain ⟨hl,hu⟩ := ramp_interval ha hk hk'
    have h₁ : (Q.eval (k:ℝ))^2 ≤ 1 := by unfold Q; rw [eval_comp]; exact cheb_small n hl hu
    simp only [P,eval_mul,eval_C,eval_pow]
    constructor
    · positivity
    · field_simp
      nlinarith

end GB18.Blend

