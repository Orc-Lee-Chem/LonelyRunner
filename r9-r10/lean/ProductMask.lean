import FibreGrid

/-! Positive weights adapted to an arbitrary block, allowing internal resonances. -/
noncomputable section
namespace GB18.Mesh
open Finset Complex
open scoped Classical
set_option maxHeartbeats 600000

variable {N p M K : ℕ} {u : ℤ} {f g : ℕ → ℝ} {μ ν : ℝ}

theorem exactMean.sub (hf : exactMean p M u f μ) (hg : exactMean p M u g ν) :
    exactMean p M u (fun j => f j-g j) (μ-ν) := by
  intro W t ht
  have ha := hf W t ht
  have hb := hg W t ht
  unfold mode at *
  simp only [ofReal_sub,mul_sub,sub_mul,sum_sub_distrib]
  rw [ha,hb]

theorem exactMean.scale (hf : exactMean p M u f μ) (c : ℝ) :
    exactMean p M u (fun j => f j*c) (μ*c) := by
  intro W t ht
  have ha := hf W t ht
  unfold mode at *
  simp only [ofReal_mul,← mul_assoc]
  conv_lhs =>
    arg 2
    ext j
    rw [mul_right_comm]
  rw [← sum_mul,ha]

theorem exactMean.one (p M : ℕ) (u : ℤ) :
    exactMean p M u (fun _ => 1) 1 := by intro W t ht; simp

theorem exactMean.weighted (hf : exactMean p M u f μ) (W : ℕ → ℝ)
    (ht : freeAt p M (fun j => (W j:ℂ)) u 0) :
    ∑ j ∈ range p, W j*f j = (∑ j ∈ range p, W j)*μ := by
  have h := hf _ _ ht
  rw [mode_zero,mode_zero] at h
  apply Complex.ofReal_injective
  simpa only [ofReal_sum,ofReal_mul] using h

theorem exactMean.total (hf : exactMean p M u f μ)
    (ht : freeAt p M (fun _ => 1) u 0) :
    ∑ j ∈ range p, f j = p*μ := by
  simpa using hf.weighted (fun _ => 1) (by simpa using ht)

def mask (M K N p : ℕ) (s : ℝ) (u j : ℕ) :=
  1-(upper M K N p s u j-margin M K N p s u j*(1/2))*(1/(M:ℝ)^2)

def loss (M K N p : ℕ) (s : ℝ) (u j : ℕ) :=
  margin M K N p s u j * (1/(2*(M:ℝ)^2))

def cap (M K N p : ℕ) (s : ℝ) (u j : ℕ) := upper M K N p s u j * (1/(M:ℝ)^2)

theorem mask_mean (hm : 2 ≤ M) (K N p : ℕ) (s : ℝ) (u : ℕ) :
    exactMean p M u (mask M K N p s u) (1-(K:ℝ)/M) := by
  have hp : (0:ℝ)<M := by positivity
  have h := (exactMean.one p M u).sub
    (((upper_mean hm K N p s u).sub ((margin_mean M K N p s u).scale (1/2))).scale (1/(M:ℝ)^2))
  rw [show (((K:ℝ)+1)*M-2*M*(1/2))*(1/(M:ℝ)^2) = K/M by field_simp; ring] at h
  exact h

theorem loss_mean (hm : 2 ≤ M) (K N p : ℕ) (s : ℝ) (u : ℕ) :
    exactMean p M u (loss M K N p s u) (1/M) := by
  have hp : (0:ℝ)<M := by positivity
  have h := (margin_mean M K N p s u).scale (1/(2*(M:ℝ)^2))
  rw [show (2*(M:ℝ))*(1/(2*(M:ℝ)^2)) = 1/M by field_simp] at h
  exact h

theorem cap_mean (hm : 2 ≤ M) (K N p : ℕ) (s : ℝ) (u : ℕ) :
    exactMean p M u (cap M K N p s u) (((K:ℝ)+1)/M) := by
  have hp : (0:ℝ)<M := by positivity
  have h := (upper_mean hm K N p s u).scale (1/(M:ℝ)^2)
  rw [show (((K:ℝ)+1)*M)*(1/(M:ℝ)^2) = (K+1)/M by field_simp] at h
  exact h

theorem major_center (hm : 2 ≤ M) (hk : K ≤ M) (z : ℝ) :
    major M K z - (mass M z 0 + mass M z K)*(1/2) ≤ (M:ℝ)^2 := by
  have hpos : (0:ℝ)<M := by positivity
  have ht := major_add M K (M-K) z
  rw [Nat.add_sub_of_le hk,major_cycle hm z] at ht
  have he : mass M z M = mass M z 0 := by
    unfold mass C node
    rw [div_self hpos.ne',sub_eq_add_neg,show (-1:ℝ) = ((-1:ℤ):ℝ) by simp,D_period]
    simp
  rw [he] at ht
  have hh := major_positive M (M-K) (z-K/M)
  have aux (i : ℕ) : mass M (z-K/M) i = mass M z (K+i) := by rw [mass,mass,node_add]
  rw [aux,aux,Nat.add_zero,Nat.add_sub_of_le hk,he] at hh
  linarith only [ht,hh]

theorem mask_bounds (h : ArcMesh M K N) (p : ℕ) (s : ℝ) (u j : ℕ) :
    0 ≤ mask M K N p s u j ∧ mask M K N p s u j ≤ 1 := by
  have hm := h.hm
  have hp : (0:ℝ)<M := by positivity
  unfold mask upper margin
  constructor
  · have hh := major_center h.hm h.hkm.le (shift N p s u j)
    field_simp
    linarith only [hh]
  · have hh := major_positive M K (shift N p s u j)
    field_simp
    linarith only [hh]

theorem loss_nonneg (M K N p : ℕ) (s : ℝ) (u j : ℕ) : 0 ≤ loss M K N p s u j :=
  mul_nonneg (margin_nonneg ..) (by positivity)

theorem cap_nonneg (M K N p : ℕ) (s : ℝ) (u j : ℕ) : 0 ≤ cap M K N p s u j :=
  mul_nonneg (upper_nonneg ..) (by positivity)

theorem mask_hit (h : ArcMesh M K N) {s : ℝ} {u j : ℕ} (hj : j ∈ arc N p s u) :
    mask M K N p s u j ≤ loss M K N p s u j := by
  have hm := h.hm
  have hp : (0:ℝ)<M := by positivity
  unfold mask loss
  field_simp
  linarith only [arc_lower h hj]

theorem cap_hit (h : ArcMesh M K N) {s : ℝ} {u j : ℕ} (hj : j ∈ arc N p s u) :
    1 ≤ cap M K N p s u j := by
  have hm := h.hm
  have hp : (0:ℝ)<M := by positivity
  unfold cap
  field_simp
  exact arc_lower h hj

end GB18.Mesh
