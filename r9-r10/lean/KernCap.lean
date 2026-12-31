import KernSum
noncomputable section
namespace GB18.Wide
open Finset GB18.Mesh
open scoped Classical Real ComplexConjugate
set_option maxHeartbeats 1900000
variable {N H p : ℕ}

open GB18.Harmonic

def bandwidth (N : ℕ) := (N+4)/5

theorem wide_factor (N H : ℝ) (hn : 0<N) (hl : N ≤ 5*H) (hu : 4*H ≤ N) :
    13/75*N^3 ≤ H*(N^2-(10/3)*H^2) := by
  have hh : 0≤H := by linarith
  have hb : 0≤N^2-(10/3)*(H^2+H*N/5+N^2/25) := by
    nlinarith [mul_le_mul_of_nonneg_right hu hh,mul_le_mul_of_nonneg_right hu hn.le]
  linarith only [mul_nonneg (show 0≤H-N/5 by linarith) hb]

theorem wide_lower {x : ℝ} (hn : 20≤N) (hx : |x| ≤ 1/(N:ℝ)) :
    13/75*(N:ℝ)*bandwidth N ≤ mass (bandwidth N) x 0 := by
  have hm : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hl : N≤5*bandwidth N := by unfold bandwidth;omega
  have hu : 4*bandwidth N≤N := by unfold bandwidth;omega
  have ht := wide_factor N (bandwidth N) hm (by exact_mod_cast hl) (by exact_mod_cast hu)
  have hs := wide_mass_lower (by omega : 0<N) hx (bandwidth N)
  apply le_of_mul_le_mul_left _ (show 0<(N:ℝ)^2 by positivity)
  linarith only [hs,mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (bandwidth N)),
    sq_nonneg (bandwidth N:ℝ)]

theorem wide_arc {s : ℝ} {w j : ℕ} (hN : 20≤N) (hj : j ∈ arc N p s w) :
    13/75*(N:ℝ)*bandwidth N ≤ low (bandwidth N) p s w j := by
  obtain ⟨_,k,hk⟩ := mem_filter.mp hj
  have he (n : ℕ) : low n p s w j=mass n ((w:ℝ)*((j+s)/p)-k) 0 := by
    unfold low
    rw [← mass_period _ _ _ (-k),Int.cast_neg]
    congr 2
    unfold loc
    push_cast
    ring
  rw [he]
  exact wide_lower hN hk

theorem wide_cap {u v w : ℕ} (hN : 20≤N) (hp : 0<p) (s : ℝ)
    (he : free2 p (20*N) u v)
    (hq : quiet p (19*N) (bandwidth N) u v w) :
    200*(N:ℝ)^3*(arc N p s u ∩ arc N p s v ∩ arc N p s w).card ≤ 5000*(p:ℝ) := by
  have hr : ArcMesh (19*N) 38 N := by
    refine ⟨by omega,by decide,by omega,?_⟩
    push_cast
    ring
  have he' : free2 p (19*N) u v := by
    intro a b ha hb
    exact he a b (by omega) (by omega)
  have ht := quiet_cap hr hp s u v w he' hq
    (show 0≤13/75*(N:ℝ)*bandwidth N by positivity) (fun _ hj => wide_arc hN hj)
  push_cast at ht
  have hh : 0<(bandwidth N:ℝ) := by exact_mod_cast (show 0<bandwidth N by unfold bandwidth;omega)
  apply le_of_mul_le_mul_left _ hh
  linarith only [ht,show 0≤(p:ℝ)*bandwidth N by positivity]

end GB18.Wide
