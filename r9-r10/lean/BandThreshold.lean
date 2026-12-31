import BandBudget

/-! The first corank allowed by the public high-rank interval. -/
namespace GB18.ForestBands
set_option maxHeartbeats 2600000

theorem polynomial_3 {N m k : ℤ} (hN : 101 ≤ N) (hm : 5*m ≤ 3*N-1)
    (hk : N+1 ≤ 8*k) (hk' : 8*k ≤ N+8) :
    4*20^4*(2*3+1)^3*(k-1)*(k-2)*(3*m-2*k)+48*20^4*3^3*N^2*m+24*20^2*3^3*N*m <
      3*2432079*3^3*N*(k-1)*(2*m-k)+24*20^4*3^3*N^3 := by
  let u := N-101
  let y := 8*k-N-1
  have hu : 0 ≤ u := by unfold u; omega
  have hy : 0 ≤ y := by unfold y; omega
  have hy' : 0 ≤ 7-y := by unfold y; omega
  have h₁ : 0 ≤ N-8*(k-1) := by omega
  have h₂ : 0 ≤ (k-1)*(k-2) := mul_nonneg (by omega) (by omega)
  have h₃ : 0 ≤ 48*20^4*3^3*N^2+24*20^2*3^3*N-6*2432079*3^3*N*(k-1)+
      12*20^4*(2*3+1)^3*(k-1)*(k-2) := by
    linarith only [hN,h₂,sq_nonneg N,mul_nonneg (show 0≤N by omega) h₁]
  have h₄ := mul_nonneg (sub_nonneg.mpr hm) h₃
  have h₅ : 0 < 1694776964256+12325690190144*u+230325197544*u^2+1073049256*u^3+
        (372420908378264+7210594754760*u+34862233296*u^2)*y+
        (1767908091960+17099775960*u)*y*(7-y)+2195200000*y^3 := by positivity
  unfold u y at h₅
  linarith only [h₄,h₅]

theorem tail_3 {N : ℕ} (hN : 101 ≤ N) :
    budget N 20 3 (N-1-2*N/5) (N/8+1) := by
  let m := N-1-2*N/5
  let k := N/8+1
  have hk : N+1 ≤ 8*k := by unfold k; omega
  have hk' : 8*k ≤ N+8 := by unfold k; omega
  have hm : 5*m+1 ≤ 3*N := by unfold m; omega
  have h₀ : k ≤ m := by unfold k m; omega
  change budget N 20 3 m k
  unfold budget
  rw [show numer 20=2432079 by decide]
  zify [show 1 ≤ k by omega,show 2 ≤ k by omega,show 2*k ≤ 3*m by omega,show k≤2*m by omega]
  exact polynomial_3 (by omega) (by omega) (by omega) (by omega)

def tripleScale (N : ℕ) := if N=37 ∨ N=47 ∨ N=62 ∨ N=87 then 6 else 3

theorem initial : ∀ n : Fin 101, 20 ≤ n.val → n.val ≠ 22 →
    budget n.val 20 (tripleScale n.val) (n.val-1-2*n.val/5) (n.val/8+1) := by
  unfold budget tripleScale numer
  decide

theorem first_corank {N : ℕ} (hN : 20 ≤ N) (hne : N ≠ 22) :
    budget N 20 (tripleScale N) (N-1-2*N/5) (N/8+1) := by
  by_cases h : N<101
  · exact initial ⟨N,h⟩ hN hne
  rw [show tripleScale N=3 by unfold tripleScale; split <;> omega]
  exact tail_3 (by omega)

end GB18.ForestBands
