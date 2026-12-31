import EchoCount
import EchoPerm
noncomputable section
namespace GB18.Harmonic
open Finset GB18.Mesh
open scoped Classical
set_option maxHeartbeats 2100000
variable {I : Type} [DecidableEq I] {U : Finset I} {p : ℕ} 

variable {N : ℕ}

def scoreBudget (N m : ℕ) (S : ℝ) : Prop :=
  6400*(2*(m:ℝ)*N-(N:ℝ)^2)+16*m < 4*((m:ℝ)*(m-1)*(1330-38*(m-2))-69*S)

def threshold (N m : ℕ) : Prop := scoreBudget N m ((m:ℝ)*(m-1)*2)

theorem weighted_escape (N : ℕ) (hN : 20≤N) (hp : 0<p) (hp' : (20*N)^2≤p)
    (hm : 3≤U.card) {S : ℝ} (ht : scoreBudget N U.card S)
    (E : I → Finset ℕ) (hs : ∀ i ∈ U, E i ⊆ range p)
    (B : I → I → I → ℝ)
    (hb : triples U B ≤ S)
    (h₁ : ∀ i ∈ U, (N:ℝ)*(E i).card ≤ 2*p+N)
    (h₂ : ∀ i ∈ U, ∀ k ∈ U.erase i, 380*(p:ℝ) ≤ 100*(N:ℝ)^2*(E i ∩ E k).card)
    (h₃ : ∀ i ∈ U, ∀ k ∈ U.erase i, ∀ l ∈ (U.erase i).erase k,
      100*(N:ℝ)^2*(E i ∩ E k ∩ E l).card ≤
        4*(p:ℝ)*(38+23*(B i k l+B k l i+B l i k))) :
    ∃ j ∈ range p, ∀ i ∈ U, j ∉ E i := by
  by_contra! hc
  have h := ordered_moment hs hc
  have hh₁ := sum_le_sum h₁
  rw [← mul_sum,sum_const,nsmul_eq_mul] at hh₁
  have hh₂ := sum_le_sum (s:=U) (fun i hi => sum_le_sum (h₂ i hi))
  rw [pairs_const U hm] at hh₂
  simp only [← mul_sum] at hh₂
  have hh₃ := sum_le_sum (s:=U) (fun i hi =>
    sum_le_sum (s:=U.erase i) (fun k hk => sum_le_sum (h₃ i hi k hk)))
  simp only [← mul_sum] at hh₃
  have hB : triples U (fun i k l => 38+23*(B i k l+B k l i+B l i k)) ≤
      (U.card:ℝ)*(U.card-1)*(38*(U.card-2))+69*S := by
    rw [triples_score U hm]
    linarith only [hb]
  have hh₃' := mul_le_mul_of_nonneg_left hB
    (show 0 ≤ 4*(p:ℝ) by positivity)
  unfold triples at hh₃'
  have hpa : (20*(N:ℝ))^2 ≤ (p:ℝ) := by exact_mod_cast hp'
  unfold scoreBudget at ht
  have h₀ := mul_lt_mul_of_pos_right ht (show 0<(p:ℝ) by positivity)
  have hx := mul_le_mul_of_nonneg_left h (show 0≤100*(N:ℝ)^2 by positivity)
  have hy := mul_le_mul_of_nonneg_left hh₁ (show 0≤6400*(N:ℝ) by positivity)
  have hz := mul_le_mul_of_nonneg_left hpa (show 0≤16*(U.card:ℝ) by positivity)
  linarith only [h₀,hx,hy,hz,hh₂,hh₃,hh₃']

theorem near_threshold (h : N=20 ∨ N=21 ∨ N=23 ∨ N=25) :
    threshold N (N-1-2*N/5) := by
  rcases h with rfl|rfl|rfl|rfl <;> norm_num [threshold,scoreBudget]

theorem further_threshold :
    scoreBudget 22 13 20 ∧ scoreBudget 24 14 78 ∧ scoreBudget 26 15 131 ∧
    scoreBudget 28 16 177 ∧ scoreBudget 30 17 212 := by
  norm_num [scoreBudget]

end GB18.Harmonic
