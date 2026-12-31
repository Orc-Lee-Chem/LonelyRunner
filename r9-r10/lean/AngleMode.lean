import FibreGrid
noncomputable section
namespace GB18.AngleGram
open Finset Mesh
open scoped Classical ComplexConjugate Real
set_option maxHeartbeats 1400000


open Complex
variable {p N M : ℕ}

def character (p : ℕ) (s : ℝ) (a : ℤ) (j : ℕ) := e ((a:ℝ)*((j+s)/p))

theorem character_sub (p : ℕ) (s : ℝ) (a b : ℤ) (j : ℕ) :
    character p s a j * conj (character p s b j) = character p s (a-b) j := by
  rw [character,character,e_mul_conj,character,Int.cast_sub,sub_mul]

theorem character_unit (p : ℕ) (s : ℝ) (a : ℤ) (j : ℕ) :
    character p s a j * conj (character p s a j) = 1 := by
  rw [character_sub,sub_self,character,Int.cast_zero,zero_mul,e_zero]

theorem char_zero {f : ℕ → ℝ} {a : ℤ} (s : ℝ)
    (h : mode p (fun j => (f j : ℂ)) a = 0) :
    ∑ j ∈ range p, f j * (character p s a j).re = 0 := by
  have hh : ∑ j ∈ range p, (f j:ℂ)*character p s a j = 0 := by
    rw [← zero_mul (e ((a:ℝ)*s/p)), ← h,mode,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_assoc,←e_add,character]
    congr 2
    ring
  simpa only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im, zero_mul,sub_zero,Complex.zero_re] using congrArg Complex.re hh

theorem quiet_constant (hp : 0 < p) (s : ℝ) {a : ℤ} (h : ¬(p:ℤ) ∣ a) :
    ∑ j ∈ range p, (character p s a j).re = 0 := by
  simpa using char_zero (f:=fun _ => 1) (a:=a) (p:=p) s (by simpa using constant_zero hp a h)

theorem quiet_char (hp : 0 < p) (hM : 2 ≤ M) (N : ℕ) (s : ℝ) (u : ℕ) (a : ℤ)
    (h : ∀ b : ℤ, |b| < M → ¬(p:ℤ) ∣ a + b*u) :
    ∑ j ∈ range p, upper M 40 N p s u j * (character p s a j).re = 0 := by
  apply char_zero s
  have he := (upper_mean hM 40 N p s u).silent (fun _ => 1) a
    (fun b hb => constant_zero hp _ (h b hb)) (by omega)
  simpa only [one_mul] using he

theorem mean_char (hp : 0 < p) (hM : 2 ≤ M) (N : ℕ) (s : ℝ) (u : ℕ)
    (h : ∀ b : ℤ, |b| < M → (p:ℤ) ∣ b*u → b=0) :
    ∑ j ∈ range p, upper M 40 N p s u j = (p:ℝ)*(41*M) := by
  have hi : freeAt p M (fun _ => 1) u 0 := by
    intro n hn k hk hkn
    apply constant_zero hp
    rw [zero_add]
    intro hd
    have := h ((n:ℤ)-k) (by rw [abs_lt]; constructor <;> omega) hd
    omega
  have he := upper_mean hM 40 N p s u _ _ hi
  rw [mode_zero,mode_zero] at he
  apply Complex.ofReal_injective
  norm_num [sum_const,card_range,nsmul_eq_mul,ofReal_sum] at he ⊢
  exact he


#check character
#print axioms character
#check character_sub
#print axioms character_sub
#check character_unit
#print axioms character_unit
#check char_zero
#print axioms char_zero
#check quiet_constant
#print axioms quiet_constant
#check quiet_char
#print axioms quiet_char
#check mean_char
#print axioms mean_char
end GB18.AngleGram
