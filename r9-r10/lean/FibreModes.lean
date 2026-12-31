import FibreKernel

/-! Exact quadrature along a cyclic orbit with additional Fourier twists. -/
noncomputable section
namespace GB18.Mesh
open Finset Complex
open scoped ComplexConjugate
set_option maxHeartbeats 600000

def mode (p : ℕ) (W : ℕ → ℂ) (t : ℤ) : ℂ :=
  ∑ j ∈ range p, W j * e ((t:ℝ)*j/p)

def loc (p : ℕ) (v : ℤ) (x : ℝ) (j : ℕ) : ℝ :=
  (v:ℝ)*j/p + x

def freeAt (p M : ℕ) (W : ℕ → ℂ) (v t : ℤ) : Prop :=
  ∀ n < M, ∀ k < M, n ≠ k → mode p W (t+((n:ℤ)-k)*v) = 0

theorem mode_zero (p : ℕ) (W : ℕ → ℂ) :
    mode p W 0 = ∑ j ∈ range p, W j := by simp [mode,e_zero]

theorem mode_const {p : ℕ} (hp : 0 < p) (t : ℤ) :
    mode p (fun _ => 1) t = if (p:ℤ) ∣ t then p else 0 := by
  rw [← D_grid hp t,mode,D]
  apply sum_congr rfl
  intro j _
  rw [one_mul,show (t:ℝ)*j/p=(j:ℝ)*(t/p) by ring]

theorem mode_atom (p : ℕ) (W : ℕ → ℂ) (v t : ℤ) (x y : ℝ) (n k : ℕ) :
    (∑ j ∈ range p, W j * e (t*j/p) *
      (e (n * loc p v x j) * conj (e (k * loc p v y j)))) =
      mode p W (t+((n:ℤ)-k)*v) * e (n*x-k*y) := by
  rw [mode,sum_mul]
  apply sum_congr rfl
  intro j _
  rw [e_mul_conj,mul_assoc,← e_add,mul_assoc,← e_add]
  unfold loc
  push_cast
  ring_nf

theorem mode_D {p M : ℕ} {W : ℕ → ℂ} {v t : ℤ} (h : freeAt p M W v t) (x y : ℝ) :
    (∑ j ∈ range p, W j * e (t*j/p) *
      (D M (loc p v x j) * conj (D M (loc p v y j)))) =
      mode p W t * D M (x-y) := by
  conv_lhs =>
    simp only [D,map_sum,sum_mul]
    simp only [mul_sum]
    rw [sum_comm]
  rw [D,mul_sum]
  apply sum_congr rfl
  intro n hn
  rw [sum_comm,sum_eq_single_of_mem n hn]
  · rw [mode_atom]
    simp [mul_sub]
  · intro k hk hkn
    rw [mode_atom,h n (mem_range.mp hn) k (mem_range.mp hk) (Ne.symm hkn),zero_mul]

theorem re_product (x y : ℂ) : ((x * conj y).re:ℂ) = (x*conj y + y*conj x)/2 := by
  rw [Complex.re_eq_add_conj,map_mul,starRingEnd_self_apply,mul_comm (conj x)]

theorem mode_C {p M : ℕ} {W : ℕ → ℂ} {v t : ℤ} (h : freeAt p M W v t) (x y : ℝ) :
    (∑ j ∈ range p, W j * e (t*j/p) *
      (C M (loc p v x j) (loc p v y j):ℂ)) =
      mode p W t * (D M (x-y) + D M (y-x))/2 := by
  have sd (f : ℕ → ℂ) : (∑ j ∈ range p, f j / 2) = (∑ j ∈ range p, f j) / 2 := by
    simp only [div_eq_mul_inv,sum_mul]
  simp only [C,re_product,← mul_div_assoc,mul_add,sd,sum_add_distrib]
  rw [mode_D h,mode_D h]

theorem mode_diag {p M : ℕ} {W : ℕ → ℂ} {v t : ℤ} (h : freeAt p M W v t) (x : ℝ) :
    (∑ j ∈ range p, W j * e (t*j/p) *
      (C M (loc p v x j) (loc p v x j):ℂ)) =
      mode p W t * M := by
  rw [mode_C h,sub_self,show D M 0 = M by simpa using D_int M 0]
  ring

theorem mode_step {p M : ℕ} {W : ℕ → ℂ} {v t : ℤ} (h : freeAt p M W v t)
    (hm : 2 ≤ M) {x y : ℝ} (hd : x-y=1/M) :
    (∑ j ∈ range p, W j * e (t*j/p) *
      (C M (loc p v x j) (loc p v y j):ℂ)) = 0 := by
  have hn : ¬(M:ℤ) ∣ 1 := by
    intro he
    have hh := Int.le_of_dvd (show (0:ℤ)<1 by decide) he
    omega
  have hn' : ¬(M:ℤ) ∣ -1 := by simpa using hn
  have h₁ := D_grid (M:=M) (by omega) 1
  have h₂ := D_grid (M:=M) (by omega) (-1)
  simp only [Int.cast_one,Int.cast_neg,hn,hn',↓reduceIte,Nat.cast_zero] at h₁ h₂
  rw [mode_C h,hd,show y-x= -1/(M:ℝ) by rw [neg_div]; linarith,h₁,h₂]
  ring

end GB18.Mesh
