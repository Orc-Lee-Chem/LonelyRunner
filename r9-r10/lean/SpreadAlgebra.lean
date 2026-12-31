import FibreGrid
noncomputable section
namespace GB18.Incidence
set_option maxHeartbeats 2400000

def gain (N m : ℝ) :=
  6400*N^3-12800*m*N^2+4470*N*m^2-5336*N*m-900*m^3+2700*m^2-1800*m

theorem gain_positive {N m : ℝ} (hN : 20≤N) (hm : 3≤m) (hs : 5*m≤3*N) : 0 < gain N m := by
  let n := 3*N/5
  have hn : 0≤n := by unfold n; linarith
  have hmn : m≤n := by unfold n; linarith
  have hu : m+n≤2*N := by unfold n; linarith
  have hy : 0≤12800*N^2-4470*N*(m+n)+5336*N+900*(m^2+m*n+n^2)-2700*(m+n)+1800 := by
    nlinarith [mul_le_mul_of_nonneg_left hu (show 0≤N by linarith)]
  have h₁ : gain N n ≤ gain N m := by
    unfold gain
    linarith only [mul_nonneg (sub_nonneg.mpr hmn) hy]
  have h₂ : 0<674*N^2-11148*N-5400 := by nlinarith
  apply lt_of_lt_of_le _ h₁
  unfold gain n
  linarith only [mul_pos (show 0<N by linarith) h₂]

theorem scalar_escape {N m p x y z A D B : ℝ}
    (hN : 20≤N) (hm : 3≤m) (hs : 5*m≤3*N) (hp : 0<p) (hp' : 400*N^2≤p)
    (ha : 0≤A) (hc : 26*A+2*D+N*B≤4*m^2)
    (h₁ : N*x≤m*(2*p+N))
    (h₂ : 760*p*(m*(m-1)-A)≤200*N^2*y)
    (h₃ : 200*N^3*z≤p*(1800*m*(m-1)*(m-2)+850*N*D+425*N^2*B))
    (h : 14*y≤64*(x-p)+z) : False := by
  have hn : 0<N := by linarith
  have ht : 0<m := by linarith
  have h₀ := mul_pos (gain_positive hN hm hs) hp
  unfold gain at h₀
  have t₁ := mul_le_mul_of_nonneg_left h₁ (show 0≤12800*N^2 by positivity)
  have t₂ := mul_le_mul_of_nonneg_left h₂ (show 0≤14*N by positivity)
  have t₃ := mul_le_mul_of_nonneg_left h (show 0≤200*N^3 by positivity)
  have t₄ := mul_le_mul_of_nonneg_left hc (show 0≤425*N*p by positivity)
  have t₅ := mul_le_mul_of_nonneg_left hp' (show 0≤32*m*N by positivity)
  linarith only [h₀,t₁,t₂,h₃,t₃,t₄,t₅,show 0≤N*A*p by positivity]

end GB18.Incidence
