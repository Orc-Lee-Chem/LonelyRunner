import ForestCount

/-! Pair floors and triple caps with different bandwidths. -/
noncomputable section
namespace GB18.ForestBands
open Finset GB18.Mesh GB18.Label GB18.Multi GB18.Forest Module
open scoped Classical
set_option maxHeartbeats 2200000

variable {N p q Q k : ℕ}

def numer (Q : ℕ) := (2*Q-1)^2*(4*Q^2-1)

theorem mesh (hN : 20 ≤ N) (hq : 0<q) : ArcMesh (q*N) (2*q) N := by
  have h := Nat.mul_le_mul_left q hN
  refine ⟨by omega,by omega,by omega,?_⟩
  push_cast
  field_simp
  ring

theorem edge_lower (hN : 20 ≤ N) (hq : 0<q) (hp : 0<p) (s : ℝ) {u v : ℕ}
    (h : free2 p (q*N) u v) :
    numer q*p ≤ 4*q^4*N^2*(arc N p s u ∩ arc N p s v).card := by
  have hh := corrected_pair_bound (mesh hN hq) (by omega) hp s u v h
  push_cast at hh
  have hh' := mul_le_mul_of_nonneg_left hh (sq_nonneg (2*(q:ℝ)))
  have hq' : (0:ℝ)<q := by positivity
  have he : (((2*(q:ℝ)-1)^2-(1-1/(2*q))^2))*(2*q)^2 =
      (2*(q:ℝ)-1)^2*(4*(q:ℝ)^2-1) := by field_simp; ring
  have hn : (numer q:ℝ)=(2*(q:ℝ)-1)^2*(4*(q:ℝ)^2-1) := by
    unfold numer
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub (by omega),
      Nat.cast_sub (show 1 ≤ 4*q^2 by nlinarith)]
    push_cast
    rfl
  have he' : (numer q:ℝ)*p ≤ 4*(q:ℝ)^4*N^2*(arc N p s u ∩ arc N p s v).card := by
    rw [hn,← he]
    linarith only [hh']
  exact_mod_cast he'

theorem wedge_upper (hN : 20 ≤ N) (hq : 0<q) (hp : 0<p) (s : ℝ) {u v w : ℕ}
    (h : free3 p (q*N) u v w) :
    q^3*N^3*(arc N p s u ∩ arc N p s v ∩ arc N p s w).card ≤ (2*q+1)^3*p := by
  rw [← mul_pow]
  exact_mod_cast grid_triple_bound (mesh hN hq) hp s u v w h

end GB18.ForestBands
