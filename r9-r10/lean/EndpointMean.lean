import EndpointEnergy

/-! Exact mean of the corrected error term. -/
noncomputable section
namespace GB18.Mesh
open Finset Complex
open scoped Classical ComplexConjugate
set_option maxHeartbeats 850000

variable {N M K p : ℕ}

def endpointCross (M K N p : ℕ) (s : ℝ) (u j : ℕ) :=
  C M (node M (shift N p s u j) 0) (node M (shift N p s u j) K)

def corrected (M K N p : ℕ) (s : ℝ) (u j : ℕ) :=
  margin M K N p s u j - chord M K (shift N p s u j)*(1/K)

def below (M K N p : ℕ) (s : ℝ) (u j : ℕ) :=
  upper M K N p s u j - margin M K N p s u j

theorem corrected_nonneg (hk : 2 ≤ K) (N M p : ℕ) (s : ℝ) (u j : ℕ) :
    0 ≤ corrected M K N p s u j := by
  have hh := chord_cap hk M (shift N p s u j)
  have hk' : (0:ℝ)<K := by positivity
  unfold corrected margin
  field_simp
  linarith only [hh]

theorem corrected_below (hk : 0 < K) (N M p : ℕ) (s : ℝ) (u j : ℕ) :
    -(corrected M K N p s u j) ≤ 2*below M K N p s u j := by
  have hh := chord_lower M K (shift N p s u j)
  have hk' : (0:ℝ)<K := by positivity
  unfold corrected below margin upper
  field_simp
  linarith only [hh]

theorem cross_mean (h : ArcMesh M K N) (p : ℕ) (s : ℝ) (u : ℕ) :
    exactMean p M u (endpointCross M K N p s u) 0 := by
  intro W t ht
  let x := (u:ℝ)*s/p+1/N
  have hx : node M x 0-node M x K = K/M := by unfold node; push_cast; ring
  have hn : node M x K-node M x 0 = -(K:ℝ)/M := by unfold node; push_cast; ring
  have hm := h.hm
  have hk := h.hk
  have hkm := h.hkm
  have hd : ¬(M:ℤ) ∣ K := by
    intro he
    have := Int.le_of_dvd (show (0:ℤ)<K by omega) he
    omega
  have hd' : ¬(M:ℤ) ∣ -(K:ℤ) := by simpa using hd
  have hd₁ := D_grid (M:=M) (by omega) K
  have hd₂ := D_grid (M:=M) (by omega) (-(K:ℤ))
  simp only [Int.cast_natCast,hd,hd',↓reduceIte,Nat.cast_zero] at hd₁ hd₂
  rw [Int.cast_neg,Int.cast_natCast] at hd₂
  have hg := mode_C ht (node M x 0) (node M x K)
  rw [hx,hn,hd₁,hd₂,zero_add,mul_zero,zero_div] at hg
  rw [ofReal_zero,mul_zero,mode]
  conv_lhs =>
    arg 2
    ext j
    rw [mul_right_comm,endpointCross,shift,loc_node,loc_node]
  exact hg

theorem corrected_mean (h : ArcMesh M K N) (p : ℕ) (s : ℝ) (u : ℕ) :
    exactMean p M u (corrected M K N p s u) (2*M-2*M*(1/(K:ℝ))) := by
  have hh := (margin_mean M K N p s u).sub
    (((margin_mean M K N p s u).sub ((cross_mean h p s u).scale 2)).scale (1/(K:ℝ)))
  unfold corrected chord
  simp only [gap_expand]
  simpa only [zero_mul,sub_zero,margin,mass,endpointCross,mul_comm (C M _ _) 2] using hh

theorem below_mean (h : ArcMesh M K N) (p : ℕ) (s : ℝ) (u : ℕ) :
    exactMean p M u (below M K N p s u) (((K:ℝ)+1)*M-2*M) :=
  (upper_mean h.hm K N p s u).sub (margin_mean M K N p s u)

end GB18.Mesh

