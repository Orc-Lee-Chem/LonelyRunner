import EchoFactor
import EchoLow
import EndpointFloor
noncomputable section
namespace GB18.Harmonic
open Finset Module GB18.ForestField
open scoped Classical
set_option maxHeartbeats 1800000
variable {N p M H : ℕ} [Fact p.Prime]
variable {J : Type} 
variable {W : Submodule (ZMod p) (J → ZMod p)}
variable {X Y Z T : J → ZMod p}

open GB18.Mesh

theorem harmonic_mesh (hN : 20≤N) : ArcMesh (20*N) 40 N := by
  refine ⟨by omega,by decide,by omega,?_⟩
  push_cast
  ring

theorem pair_floor (hN : 20≤N) (hp : 0<p) (s : ℝ) {u v : ℕ}
    (h : free2 p (20*N) u v) :
    380*(p:ℝ) ≤ 100*(N:ℝ)^2*(arc N p s u ∩ arc N p s v).card := by
  have he := corrected_pair_bound (harmonic_mesh hN) (by decide) hp s u v h
  push_cast at he
  linarith only [he,show 0≤(p:ℝ) by positivity]

theorem low_limit {u v w : ℕ} (hN : 20≤N) (hp : 0<p) (s : ℝ)
    (he : free2 p (20*N) u v) (hq : quiet p (20*N) H u v w)
    (A R : ℝ) (ha : 0<A) (hA : ∀ j ∈ arc N p s w, A ≤ low H p s w j)
    (hc : (41:ℝ)^2*H ≤ 16*A*R) :
    100*(N:ℝ)^2*(arc N p s u ∩ arc N p s v ∩ arc N p s w).card ≤ 4*(p:ℝ)*R := by
  have ht := quiet_cap (harmonic_mesh hN) hp s u v w he hq ha.le hA
  push_cast at ht
  apply le_of_mul_le_mul_left _ ha
  linarith only [ht,mul_le_mul_of_nonneg_right hc (show 0≤(p:ℝ) by positivity)]

open scoped Real

theorem sharp_cos {x : ℝ} (hN : 20≤N) (hx : |x| ≤ 1/(N:ℝ)) : 189/200 ≤ (e x).re := by
  have hn : (20:ℝ) ≤ N := by exact_mod_cast hN
  have hy : |x| ≤ 1/20 := hx.trans (one_div_le_one_div_of_le (by norm_num) hn)
  have hb : |x*(2*π)| ≤ 8/25 := by
    rw [abs_mul,abs_of_pos (show 0 < 2*π by positivity)]
    have hle : 2*π ≤ 32/5 := by linarith [Real.pi_lt_d2]
    exact (mul_le_mul hy hle (by positivity) (by norm_num)).trans (by norm_num)
  have he : (e x).re = Real.cos (x*(2*π)) := by
    simp [e,Complex.exp_re]
  rw [he]
  apply le_trans _ (Real.one_sub_sq_div_two_le_cos (x:=x*(2*π)))
  obtain ⟨hl,hu⟩ := abs_le.mp hb
  nlinarith

theorem sharp_on_arc {s : ℝ} {w j : ℕ} (hN : 20≤N) (hj : j ∈ arc N p s w) :
    25/3 ≤ low 3 p s w j := by
  obtain ⟨_,k,hk⟩ := mem_filter.mp hj
  let x := (w:ℝ)*((j+s)/p)-k
  have hc : 189/200 ≤ (e x).re := sharp_cos hN hk
  have he (n : ℕ) : low n p s w j=mass n x 0 := by
    unfold low
    rw [← mass_period _ _ _ (-k),Int.cast_neg]
    congr 2
    unfold loc
    push_cast
    ring
  obtain ⟨h₁,h₂,h₃⟩ := low_values x
  rw [he 3,h₃]
  nlinarith

theorem score_cap {u v w : ℕ} (hN : 20≤N) (hp : 0<p) (hp' : (20*N)^2 ≤ p) (s : ℝ)
    (hxy : independent W X Y) (hyz : independent W Y Z)
    (hr : recognizes W (20*N) u v w X Y Z)
    (hu : free2 p (20*N) u v) (hv : free2 p (20*N) v w) (hw : free2 p (20*N) w u) :
    100*(N:ℝ)^2*(arc N p s u ∩ arc N p s v ∩ arc N p s w).card ≤
      4*(p:ℝ)*(38+23*((score W X Y Z:ℝ)+score W Y Z X+score W Z X Y)) := by
  let B := score W X Y Z + score W Y Z X + score W Z X Y
  have suff (H : ℕ) (hq : quiet p (20*N) H u v w ∨ quiet p (20*N) H v w u ∨ quiet p (20*N) H w u v)
      (A : ℝ) (ha : 0<A) (hA : ∀ t j, j ∈ arc N p s t → A ≤ low H p s t j)
      (k : ℕ) (hk : k ≤ B) (hc : (41:ℝ)^2*H ≤ 16*A*(38+23*k)) :
      100*(N:ℝ)^2*(arc N p s u ∩ arc N p s v ∩ arc N p s w).card ≤ 4*(p:ℝ)*(38+23*B) := by
    have hb := mul_le_mul_of_nonneg_left (show (k:ℝ) ≤ B by exact_mod_cast hk)
      (show 0≤16*A*23 by positivity)
    have ht : (41:ℝ)^2*H ≤ 16*A*(38+23*B) := by linarith only [hb,hc]
    rcases hq with h|h|h
    · exact low_limit hN hp s hu h A _ ha (hA w) ht
    · simpa only [inter_assoc,inter_comm,inter_left_comm] using low_limit hN hp s hv h A _ ha (hA u) ht
    · simpa only [inter_assoc,inter_comm,inter_left_comm] using low_limit hN hp s hw h A _ ha (hA v) ht
  rw [← Nat.cast_add,← Nat.cast_add]
  by_cases h₃ : quiet p (20*N) 3 u v w ∨ quiet p (20*N) 3 v w u ∨ quiet p (20*N) 3 w u v
  · exact suff 3 h₃ (25/3) (by norm_num)
      (fun t j hj => sharp_on_arc hN hj) 0 (Nat.zero_le _) (by norm_num)
  push Not at h₃
  have hb := (blocked_score (by omega) hp' hxy hyz hr (by decide : 3≤3) h₃.1 h₃.2.1 h₃.2.2).1
  by_cases h₂ : quiet p (20*N) 2 u v w ∨ quiet p (20*N) 2 v w u ∨ quiet p (20*N) 2 w u v
  · exact suff 2 h₂ (19/5) (by norm_num)
      (fun t j hj => (low_on_arc hN hj).2.1) 1 hb (by norm_num)
  push Not at h₂
  have hb' := (blocked_score (by omega) hp' hxy hyz hr (by decide : 2≤3) h₂.1 h₂.2.1 h₂.2.2).2 rfl
  have h₁ : quiet p (20*N) 1 u v w := by
    intro a b c _ _ hc _
    rw [abs_lt] at hc
    omega
  exact suff 1 (Or.inl h₁) 1 (by norm_num)
    (fun t j hj => (low_on_arc hN hj).1.ge) 3 hb' (by norm_num)

end GB18.Harmonic
