import ForestSparseR10

/-! A closed linear rank criterion, keeping the O(1) correction from
m=N-1-floor(2N/5). The exact polynomial may be used further down. -/
noncomputable section
namespace GB18.Forest
open Finset GB18.Mesh GB18.Label GB18.Multi Module
open scoped Classical
set_option maxHeartbeats 2400000

theorem rank_polynomial {N m k : ℤ} (hN : 20 ≤ N) (hm : 5*m ≤ 3*N-1)
    (hk : 11*N+75 ≤ 100*k) (hk' : 100*k ≤ 11*N+174) :
    5513680*(k-1)*(k-2)*(3*m-2*k)+7680000*N^2*m+9600*N*m <
      7296237*N*(k-1)*(2*m-k)+3840000*N^3 := by
  let u := N-20
  let y := 100*k-11*N-75
  have hu : 0 ≤ u := by unfold u; omega
  have hy : 0 ≤ y := by unfold y; omega
  have hy' : 0 ≤ 100-y := by unfold y; omega
  have h₁ : 0 ≤ N-4*(k-1) := by omega
  have h₂ : 0 ≤ (k-1)*(k-2) := mul_nonneg (by omega) (by omega)
  have h₃ : 0 ≤ 7680000*N^2+9600*N-14592474*N*(k-1)+16541040*(k-1)*(k-2) := by
    linarith only [hN,h₂,sq_nonneg N,mul_nonneg (show 0≤N by omega) h₁]
  have h₄ := mul_nonneg (sub_nonneg.mpr hm) h₃
  have h₅ :
      0 < 42843148050000+7019073861500*u+281057345400*u^2+1408282060*u^3+
        (20009265424000+2083343077800*u+53671881480*u^2)*y+
        (27659895600+1358183220*u)*y*(100-y)+11027360*y^3 := by positivity
  unfold u y at h₅
  linarith only [h₄,h₅]

theorem linear_budget {N : ℕ} (hN : 20 ≤ N) :
    budget N (N-1-2*N/5) ((11*N+174)/100) := by
  let m := N-1-2*N/5
  let k := (11*N+174)/100
  have hk : 11*N+75 ≤ 100*k := by unfold k; omega
  have hk' : 100*k ≤ 11*N+174 := by unfold k; omega
  have hm : 5*m+1 ≤ 3*N := by unfold m; omega
  have h₀ : k ≤ m := by unfold k m; omega
  change budget N m k
  unfold budget
  zify [show 1 ≤ k by omega, show 2 ≤ k by omega,show 2*k ≤ 3*m by omega,show k≤2*m by omega]
  exact rank_polynomial (by omega) (by omega) (by omega) (by omega)

variable {N p : ℕ} {v : Fin (N-1) → ℕ}

theorem sparse_linear (hN : 20 ≤ N) (hp : p.Prime) (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 2*N/5)
    (hd : 11*N+75 ≤ 100*sparseCorank p (20*N) 3 v) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1/(N:ℝ) ≤ min (Int.fract ((v i:ℝ)*t)) (1-Int.fract ((v i:ℝ)*t)) :=
  sparse_core hN hp hv hm (k:=(11*N+174)/100) (by omega) (by omega) (linear_budget hN)

end GB18.Forest
