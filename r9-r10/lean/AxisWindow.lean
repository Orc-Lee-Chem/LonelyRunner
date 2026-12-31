import FibreGrid

/-! Localize to a controllable window in one residue coordinate.
The two arcs need not have the same widths or centers. -/
noncomputable section
namespace GB18.Axis
open Finset PrimeBlockTools GB18.Mesh
open scoped Classical
set_option maxHeartbeats 800000

variable {N p M K : ℕ}

theorem general_major (hm : 2 ≤ M) (hk : 0 < K) (hk' : K < M)
    {r : ℝ} (hw : (K:ℝ)/M = r+r) {u j : ℕ} {s : ℝ} (hj : j ∈ eligibleGrid u p r s) :
    (M:ℝ)^2 ≤ major M K (loc p u ((u:ℝ)*s/p+r) j) := by
  obtain ⟨_,k,hk₁⟩ := mem_filter.mp hj
  obtain ⟨hl,hu⟩ := abs_le.mp hk₁
  rw [← major_period M K _ (-k),Int.cast_neg,
    show loc p u ((u:ℝ)*s/p+r) j = (u:ℝ)*((j+s)/p)+r by unfold loc; push_cast; ring]
  exact major_inside hm hk' hk (by linarith) (by rw [hw]; linarith)

theorem window_upper (hN : 20 ≤ N) (hp : 0 < p) (hk : 0 < K) (hk' : K < 20*N)
    (u v : ℕ) (s z : ℝ) (he : free2 p (20*N) u v) :
    (400:ℝ)*N^2*(eligibleGrid u p (K/(40*N:ℝ)) z ∩ arc N p s v).card ≤
    41*(K+1:ℝ)*p := by
  let M := 20*N
  have hm : 2 ≤ M := by unfold M; omega
  have hmesh : ArcMesh M 40 N := by
    refine ⟨hm,by omega,by omega,?_⟩
    unfold M
    push_cast
    ring
  let r := K/(40*N:ℝ)
  let x := (u:ℝ)*z/p+r
  let S := eligibleGrid u p r z ∩ arc N p s v
  have hs : S ⊆ range p := fun _ hj => (mem_filter.mp (mem_inter.mp hj).2).1
  have hw : (K:ℝ)/M = r+r := by unfold M r; push_cast; ring
  have ht : ∀ j ∈ range p, (if j ∈ S then (M:ℝ)^4 else 0) ≤
      major M K (loc p u x j)*upper M 40 N p s v j := by
    intro j _
    split
    · rename_i hj
      obtain ⟨h₁,h₂⟩ := mem_inter.mp hj
      rw [show (M:ℝ)^4 = (M:ℝ)^2*M^2 by ring]
      exact mul_le_mul (general_major hm hk hk' hw h₁) (arc_lower hmesh h₂)
        (sq_nonneg _) (major_nonneg _ _ _)
    · exact mul_nonneg (major_nonneg _ _ _) (upper_nonneg ..)
  have hc := sum_le_sum ht
  change free2 p M u v at he
  rw [sum_inter S hs,product_two hp (by omega) he
    (major_mean hm u p K x) (upper_mean hm 40 N p s v)] at hc
  have hn : (0:ℝ)<N := by positivity
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<400*N^2 by positivity)
  unfold S M r at hc
  push_cast at hc
  linarith only [hc]

theorem choose_window {a b : ℕ} (hm : 5*(a+b) < 3*N)
    (ha : 3*N ≤ 20*a) (hb : a ≤ b) :
    ∃ K : ℕ, 0<K ∧ K≤12 ∧ (40+7*K)*a < 20*N ∧ 41*(K+1)*b < 20*K*N := by
  by_cases h₁ : 100*a ≤ 16*N
  · exact ⟨12,by decide,by decide,by omega,by omega⟩
  by_cases h₂ : 100*a ≤ 18*N
  · exact ⟨10,by decide,by decide,by omega,by omega⟩
  by_cases h₃ : 100*a ≤ 22*N
  · exact ⟨7,by decide,by decide,by omega,by omega⟩
  by_cases h₄ : 100*a ≤ 26*N
  · exact ⟨5,by decide,by decide,by omega,by omega⟩
  exact ⟨3,by decide,by decide,by omega,by omega⟩

theorem clear_budget {a : ℕ} (hN : 20 ≤ N) (hp : 400*N^2 < p)
    (ha : (40+7*K)*a < 20*N) :
    (a:ℝ)*(2*p*(1/(N:ℝ)+7*(K/(40*N:ℝ)))+1) < p := by
  have hn : (0:ℝ)<N := by positivity
  have ha' : a < N := by
    linarith only [ha,Nat.zero_le (K*a),Nat.zero_le N]
  have hu : (40+7*(K:ℝ))*a+1 ≤ 20*N := by exact_mod_cast ha
  have hv : 20*(N:ℝ)*a < p := by exact_mod_cast (show 20*N*a<p by nlinarith)
  have hh := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg p : (0:ℝ)≤p)
  field_simp
  linarith only [hh,hv]

theorem fill_budget {b : ℕ} (hN : 20 ≤ N) (hp : 400*N^2 < p)
    (hb : 41*(K+1)*b < 20*K*N) :
    (b:ℝ)*(41*(K+1:ℝ)*p) < 400*N^2*(2*p*(K/(40*N:ℝ))-1) := by
  have hn : (0:ℝ)<N := by positivity
  have hu : 41*(K+1:ℝ)*b+1 ≤ 20*K*N := by exact_mod_cast hb
  have hv : 400*(N:ℝ)^2 < p := by exact_mod_cast hp
  have hh := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg p : (0:ℝ)≤p)
  field_simp
  linarith only [hh,hv]

theorem transport {u v j j₀ : ℕ} {s r z : ℝ} {c n : ℤ}
    (hp : 0 < p) (hc : |c| ≤ 7) (he : (v:ℤ)=c*u+n*p)
    (hj : j ∈ eligibleGrid u p r (-(j₀:ℝ))) (hv : j ∈ eligibleGrid v p z s)
    (hj₀ : j₀ < p) :
    j₀ ∈ eligibleGrid v p (z+7*r) s := by
  obtain ⟨_,k,hk⟩ := mem_filter.mp hj
  obtain ⟨_,l,hl⟩ := mem_filter.mp hv
  have hcr : |(c:ℝ)| ≤ 7 := by exact_mod_cast hc
  have her : (v:ℝ)=(c:ℝ)*u+n*p := by exact_mod_cast he
  have hp' : (0:ℝ)<p := by positivity
  refine mem_filter.mpr ⟨mem_range.mpr hj₀,l-c*k-n*((j:ℤ)-j₀),?_⟩
  push_cast
  rw [show (v:ℝ)*((j₀+s)/p)-(l-c*k-(n:ℝ)*(j-j₀)) =
      (v:ℝ)*((j+s)/p)-l - c*((u:ℝ)*((j+ -(j₀:ℝ))/p)-k) by
        rw [her]
        field_simp
        ring]
  apply le_trans (abs_sub _ _)
  rw [abs_mul]
  exact add_le_add hl (mul_le_mul hcr hk (abs_nonneg _) (by norm_num))

end GB18.Axis
