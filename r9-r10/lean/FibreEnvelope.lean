import FibreKernel

/-! A two-sided finite Fourier envelope for a union of consecutive mesh cells.
The key inequality is convexity of the cotangent formula away from the pole. -/
noncomputable section
namespace GB18.Mesh
open Finset Complex
open scoped Real ComplexConjugate
set_option maxHeartbeats 350000

def amp (z : ℂ) : ℝ := z.re^2+z.im^2

theorem amp_nonneg (z : ℂ) : 0 ≤ amp z := by unfold amp; positivity

theorem inner_cot (z : ℂ) (u v : ℝ) :
    (z * (1+u*I) * conj (z * (1+v*I))).re = amp z * (1+u*v) := by
  simp only [amp, mul_re,mul_im,add_re,add_im,one_re,one_im,ofReal_re,ofReal_im,
    I_re,I_im,conj_re,conj_im]
  ring

theorem C_cot {M : ℕ} {x y : ℝ}
    (hx : 0 < x) (hx' : x < 1) (hy : 0 < y) (hy' : y < 1)
    (he : e (M*x) = e (M*y)) :
    C M x y = amp ((1-e (M*x))/2) *
      (Real.cos (π*x-π*y)/(Real.sin (π*x)*Real.sin (π*y))) := by
  have hs : 0 < Real.sin (π*x) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have ht : 0 < Real.sin (π*y) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  rw [C,D_cot hx hx',D_cot hy hy',← he,inner_cot,Real.cos_sub]
  apply congrArg (fun r : ℝ => amp ((1-e (M*x))/2)*r)
  field_simp [hs.ne',ht.ne']
  ring

theorem C_edge {M : ℕ} {x y : ℝ}
    (hx : 0 < x) (hx' : x < 1) (hy : 0 < y) (hy' : y < 1)
    (he : e (M*x) = e (M*y)) (hd : 0 ≤ x-y) (hd' : x-y ≤ 1/2) :
    0 ≤ C M x y := by
  have hs : 0 < Real.sin (π*x) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have ht : 0 < Real.sin (π*y) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  rw [C_cot hx hx' hy hy' he]
  exact mul_nonneg (amp_nonneg _) (div_nonneg
    (Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])) (mul_pos hs ht).le)

theorem trig_convex {u h : ℝ} (h1 : 0 < Real.sin (u+h)) (h2 : 0 < Real.sin u)
    (h3 : 0 < Real.sin (u-h)) :
    2 * (1/(Real.sin u*Real.sin u)) ≤
    Real.cos h/(Real.sin (u+h)*Real.sin u) + Real.cos h/(Real.sin u*Real.sin (u-h)) := by
  field_simp
  rw [Real.sin_add,Real.sin_sub]
  nlinarith only [sq_nonneg (Real.cos u * Real.sin h)]

theorem C_convex {M : ℕ} {x y z : ℝ}
    (hx : 0 < x) (hx' : x < 1) (hy : 0 < y) (hy' : y < 1)
    (hz : 0 < z) (hz' : z < 1)
    (he : e (M*x) = e (M*y)) (hf : e (M*y) = e (M*z)) (hd : x+z=2*y) :
    2*C M y y ≤ C M x y+C M y z := by
  have hs : 0 < Real.sin (π*x) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have ht : 0 < Real.sin (π*y) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hu : 0 < Real.sin (π*z) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have ax : π*y+(π*x-π*y)=π*x := by ring
  have az : π*y-(π*x-π*y)=π*z := by linear_combination -π*hd
  have hh := trig_convex (u:=π*y) (h:=π*x-π*y) (by rw [ax]; exact hs) ht (by rw [az]; exact hu)
  rw [ax,az] at hh
  rw [C_cot hx hx' hy hy' he,C_cot hy hy' hz hz' hf,C_cot hy hy' hy hy' rfl,
    sub_self,Real.cos_zero,he,show π*y-π*z=π*x-π*y by linarith only [az]]
  rw [mul_left_comm,← mul_add]
  exact mul_le_mul_of_nonneg_left hh (amp_nonneg _)

def node (M : ℕ) (x : ℝ) (j : ℕ) : ℝ := x - (j:ℝ)/M

def mass (M : ℕ) (x : ℝ) (j : ℕ) := C M (node M x j) (node M x j)

def edge (M : ℕ) (x : ℝ) (j : ℕ) := C M (node M x j) (node M x (j+1))

def major (M K : ℕ) (x : ℝ) :=
  mass M x K + ∑ j ∈ range K, (mass M x j-edge M x j)

theorem node_phase {M : ℕ} (hm : 0 < M) (x : ℝ) (j : ℕ) :
    e (M * node M x j) = e (M*x) := by
  rw [node,mul_sub,mul_div_cancel₀ _ (show (M:ℝ) ≠ 0 by positivity),sub_eq_add_neg,
    e_add, ← e_conj,e_nat,map_one,mul_one]

theorem major_succ (M K : ℕ) (x : ℝ) :
    major M (K+1) x = major M K x + mass M x (K+1) - edge M x K := by
  unfold major
  rw [sum_range_succ]
  ring

theorem major_positive (M K : ℕ) (x : ℝ) :
    mass M x 0 + mass M x K ≤ 2*major M K x := by
  induction K with
  | zero => simp [major]; linarith
  | succ k ih =>
    rw [major_succ]
    have h : 2*edge M x k ≤ mass M x k + mass M x (k+1) := C_upper _ _ _
    linarith only [ih,h]

theorem major_nonneg (M K : ℕ) (x : ℝ) : 0 ≤ major M K x := by
  have h := major_positive M K x
  have h₀ : 0 ≤ mass M x 0 := C_nonneg _ _
  have h₁ : 0 ≤ mass M x K := C_nonneg _ _
  linarith only [h,h₀,h₁]

theorem outside_edge {M K : ℕ} {x : ℝ} (hm : 2 ≤ M)
    (hp : (K:ℝ)/M < x) (hq : x < 1) {j : ℕ} (hj : j < K) :
    0 ≤ edge M x j := by
  have hn : (2:ℝ) ≤ M := by exact_mod_cast hm
  have hn' : (0:ℝ) < M := by linarith
  have hb (i : ℕ) (hi : i ≤ K) : 0 < node M x i ∧ node M x i < 1 := by
    unfold node
    have hu := div_le_div_of_nonneg_right (show (i:ℝ) ≤ K by exact_mod_cast hi) hn'.le
    have hl := div_nonneg (Nat.cast_nonneg i) hn'.le
    constructor <;> linarith
  have h₁ := hb j hj.le
  have h₂ := hb (j+1) hj
  apply C_edge h₁.1 h₁.2 h₂.1 h₂.2 (by rw [node_phase (by omega),node_phase (by omega)])
  all_goals unfold node; push_cast; field_simp; linarith

theorem outside_mid {M K : ℕ} {x : ℝ} (hm : 2 ≤ M)
    (hp : (K:ℝ)/M < x) (hq : x < 1) {j : ℕ} (hj : j+1 < K) :
    2*mass M x (j+1) ≤ edge M x j + edge M x (j+1) := by
  have hn' : (0:ℝ) < M := by positivity
  have hb (i : ℕ) (hi : i ≤ K) : 0 < node M x i ∧ node M x i < 1 := by
    unfold node
    have hu := div_le_div_of_nonneg_right (show (i:ℝ) ≤ K by exact_mod_cast hi) hn'.le
    have hl := div_nonneg (Nat.cast_nonneg i) hn'.le
    constructor <;> linarith
  have h₁ := hb j (by omega)
  have h₂ := hb (j+1) hj.le
  have h₃ := hb (j+1+1) hj
  exact C_convex h₁.1 h₁.2 h₂.1 h₂.2 h₃.1 h₃.2
    (by rw [node_phase (by omega),node_phase (by omega)])
    (by rw [node_phase (by omega),node_phase (by omega)])
    (by unfold node; push_cast; ring)

theorem major_outside {M K : ℕ} {x : ℝ} (hm : 2 ≤ M)
    (hp : (K:ℝ)/M < x) (hq : x < 1) :
    major M K x ≤ mass M x 0 + mass M x K := by
  have aux (k : ℕ) (hk : k < K) :
      2*major M (k+1) x + edge M x k ≤ 2*(mass M x 0+mass M x (k+1)) := by
    induction k with
    | zero =>
      rw [major_succ, show major M 0 x = mass M x 0 by simp [major]]
      linarith only [outside_edge hm hp hq hk]
    | succ k ih =>
      rw [major_succ]
      linarith only [ih (by omega),outside_mid hm hp hq hk]
  cases K with
  | zero => simpa [major] using (show 0 ≤ mass M x 0 from C_nonneg _ _)
  | succ k => linarith only [aux k (by omega), outside_edge hm hp hq (j:=k) (by omega)]

end GB18.Mesh
