import FibreEnvelope
import FibreModes

/-! Exact quadrature for the majorant and its endpoint correction. -/
noncomputable section
namespace GB18.Mesh
open Finset Complex
open scoped ComplexConjugate
set_option maxHeartbeats 600000

variable {p M : ℕ} {W : ℕ → ℂ} {v t : ℤ}

theorem loc_node (p M : ℕ) (v : ℤ) (x : ℝ) (i j : ℕ) :
    node M (loc p v x j) i = loc p v (node M x i) j := by unfold loc node; ring

theorem node_step (M : ℕ) (x : ℝ) (i : ℕ) :
    node M x i - node M x (i+1) = 1/M := by unfold node; push_cast; ring

theorem mode_mass (h : freeAt p M W v t) (x : ℝ) (i : ℕ) :
    (∑ j ∈ range p, W j * e (t*j/p) * (mass M (loc p v x j) i:ℂ)) =
      mode p W t * M := by
  simp only [mass,loc_node]
  exact mode_diag h _

theorem mode_edge (h : freeAt p M W v t) (hm : 2 ≤ M) (x : ℝ) (i : ℕ) :
    (∑ j ∈ range p, W j * e (t*j/p) * (edge M (loc p v x j) i:ℂ)) = 0 := by
  simp only [edge,loc_node]
  exact mode_step h hm (node_step _ _ _)

theorem mode_major (h : freeAt p M W v t) (hm : 2 ≤ M) (x : ℝ) (K : ℕ) :
    mode p (fun j => W j * (major M K (loc p v x j):ℂ)) t =
      mode p W t * ((K+1)*M) := by
  conv_lhs =>
    rw [mode]
    arg 2
    ext j
    rw [mul_right_comm]
  induction K with
  | zero =>
    simp only [major,range_zero,sum_empty,add_zero,Nat.cast_zero,zero_add,one_mul]
    exact mode_mass h x 0
  | succ k ih =>
    simp only [major_succ,ofReal_sub,ofReal_add,mul_sub,mul_add,sum_sub_distrib,
      sum_add_distrib] at *
    rw [ih,mode_mass h,mode_edge h hm]
    push_cast
    ring

theorem free_mesh (hm : 2 ≤ M) : freeAt M M (fun _ => 1) (-1) 0 := by
  intro n hn k hk hkn
  rw [mode_const (by omega)]
  split
  · rename_i hd
    have he := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
    omega
  · simp

theorem major_cycle (hm : 2 ≤ M) (x : ℝ) :
    major M M x = mass M x M + (M:ℝ)^2 := by
  have h := free_mesh hm
  have hu := mode_diag h x
  have hv := mode_step h hm (x:=x) (y:=x-1/M) (by ring)
  have he (j : ℕ) : loc M (-1) x j = node M x j := by
    unfold loc node
    push_cast
    ring
  have he' (j : ℕ) : loc M (-1) (x-1/M) j = node M x (j+1) := by
    unfold loc node
    push_cast
    ring
  simp only [Int.cast_zero,zero_mul,zero_div,e_zero,one_mul,he,he',mode_zero,sum_const,
    card_range,nsmul_eq_mul,mul_one] at hu hv
  have h₁ : ∑ j ∈ range M, mass M x j = (M:ℝ)^2 := by
    apply Complex.ofReal_injective
    simpa only [mass,ofReal_sum,ofReal_pow,ofReal_natCast,ofReal_mul,pow_two] using hu
  have h₂ : ∑ j ∈ range M, edge M x j = 0 := by
    apply Complex.ofReal_injective
    simpa only [edge,ofReal_sum,ofReal_zero] using hv
  rw [major,sum_sub_distrib,h₁,h₂,sub_zero]

theorem node_add (M K i : ℕ) (x : ℝ) :
    node M (x-K/M) i = node M x (K+i) := by unfold node; push_cast; ring

theorem major_add (M K L : ℕ) (x : ℝ) :
    major M K x + major M L (x-K/M) = major M (K+L) x + mass M x K := by
  unfold major mass edge
  simp only [sum_range_add,node_add,Nat.add_assoc]
  ring

theorem major_period (M K : ℕ) (x : ℝ) (k : ℤ) :
    major M K (x+k) = major M K x := by
  have he (i : ℕ) : node M (x+k) i = node M x i+k := by unfold node; ring
  simp only [major,mass,edge,C,he,D_period]

theorem mass_period (M i : ℕ) (x : ℝ) (k : ℤ) :
    mass M (x+k) i = mass M x i := by
  have he : node M (x+k) i = node M x i+k := by unfold node; ring
  simp only [mass,C,he,D_period]

theorem major_interior {K : ℕ} (hm : 2 ≤ M) (hk : K < M) {x : ℝ}
    (hx : 0 < x) (hx' : x < (K:ℝ)/M) : (M:ℝ)^2 ≤ major M K x := by
  have hn : (0:ℝ)<M := by positivity
  have hh := major_outside (K:=M-K) (x:=x-K/M+(1:ℤ)) hm
    (by rw [Nat.cast_sub hk.le,sub_div,div_self hn.ne',Int.cast_one]; linarith)
    (by rw [Int.cast_one]; linarith)
  rw [major_period,mass_period,mass_period] at hh
  have aux (i : ℕ) : mass M (x-K/M) i = mass M x (K+i) := by rw [mass,mass,node_add]
  rw [aux,aux,Nat.add_zero,Nat.add_sub_of_le hk.le] at hh
  have htot := major_add M K (M-K) x
  rw [Nat.add_sub_of_le hk.le,major_cycle hm] at htot
  linarith only [htot,hh]

theorem major_continuous (M K : ℕ) : Continuous (major M K) := by
  unfold major mass edge node C D e
  fun_prop

theorem major_inside {K : ℕ} (hm : 2 ≤ M) (hk : K < M) (hk' : 0 < K) {x : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ (K:ℝ)/M) : (M:ℝ)^2 ≤ major M K x := by
  have hs : IsClosed {u | (M:ℝ)^2 ≤ major M K u} :=
    isClosed_le continuous_const (major_continuous M K)
  have he : Set.Ioo 0 ((K:ℝ)/M) ⊆ {u | (M:ℝ)^2 ≤ major M K u} :=
    fun _ hu => major_interior hm hk hu.1 hu.2
  have hc := closure_minimal he hs
  rw [closure_Ioo (show (0:ℝ) < K/M by positivity).ne] at hc
  exact hc ⟨hx,hx'⟩

end GB18.Mesh
