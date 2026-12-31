import AngleMode
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.IntervalCases
noncomputable section
namespace GB18.AngleGram
open Finset Mesh
open scoped Classical ComplexConjugate Real
set_option maxHeartbeats 1400000


open PrimeBlockTools
variable {N p u : ℕ} {s : ℝ}

theorem arc_grid (hN : 20 ≤ N) : ArcMesh (20*N) 40 N := by
  refine ⟨by omega,by decide,by omega,?_⟩
  have hn : (0:ℝ)<N := by exact_mod_cast (by omega : 0<N)
  push_cast
  field_simp
  ring

theorem arc_cos (hN : 20 ≤ N) {j : ℕ} (hj : j ∈ arc N p s u) :
    19/20 ≤ (character p s u j).re := by
  obtain ⟨_,k,hk⟩ := mem_filter.mp hj
  let x := (u:ℝ)*((j+s)/p)-k
  have hh : e x = character p s u j := by
    have he : e (x+(k:ℝ)) = e ((u:ℝ)*((j+s)/p)) := by
      rw [show x+(k:ℝ) = (u:ℝ)*((j+s)/p) by unfold x; ring]
    rw [e_add,e_int,mul_one] at he
    simpa only [character,Int.cast_natCast] using he
  rw [← hh,show (e x).re = Real.cos (x*(2*π)) by simp [e,Complex.exp_re]]
  apply le_trans _ (Real.one_sub_sq_div_two_le_cos (x:=x*(2*π)))
  have hn : (20:ℝ) ≤ N := by exact_mod_cast hN
  have hx : |x| ≤ 1/20 := hk.trans (one_div_le_one_div_of_le (by norm_num) hn)
  have hcos : |x*(2*π)| ≤ 63/200 := by
    rw [abs_mul,abs_of_pos (by positivity : (0:ℝ)<2*π)]
    have hle : 2*π ≤ 63/10 := by linarith [Real.pi_lt_d2]
    exact (mul_le_mul hx hle (by positivity) (by norm_num)).trans (by norm_num)
  nlinarith [sq_abs (x*(2*π)),pow_le_pow_left₀ (abs_nonneg _) hcos 2]

theorem real_signed (p : ℕ) (s : ℝ) {a : ℤ} (ha : a=u ∨ a = -(u:ℤ)) (j : ℕ) :
    (character p s a j).re = (character p s u j).re := by
  rcases ha with rfl|rfl
  · rfl
  rw [character,Int.cast_neg,neg_mul,←e_conj,Complex.conj_re]
  rfl

theorem base_cos {a : ℤ} (p : ℕ) (s : ℝ) (j : ℕ) :
    0 ≤ 1 + (character p s a j).re := by
  have h := Real.neg_one_le_cos (((a:ℝ)*((j+s)/p))*(2*π))
  rw [character,show (e ((a:ℝ)*((j+s)/p))).re =
    Real.cos (((a:ℝ)*((j+s)/p))*(2*π)) by simp [e,Complex.exp_re]]
  linarith

theorem carrier (hN : 20 ≤ N) (hp : 0 < p) (hbig : (20*N)^2 ≤ p)
    (hu : u.Coprime p) (hu' : ∀ b : ℤ, |b| < (↑(20*N:ℕ):ℤ) → (p:ℤ) ∣ b*u → b=0)
    (s : ℝ) {a : ℤ} (ha : a=u ∨ a = -(u:ℤ)) :
    36.99*(p:ℝ)*(20*N) ≤
      ∑ j ∈ range p, upper (20*N) 40 N p s u j * (character p s a j).re := by
  have hn : (20:ℝ) ≤ N := by exact_mod_cast hN
  have hpos : 0 < (N:ℝ) := by linarith
  have hlen := (eligibleGrid_card_bounds u p hu hp (show 0 ≤ 1/(N:ℝ) by positivity)
    (by rw [div_lt_div_iff₀ hpos (by norm_num)]; linarith) s).1
  let A := arc N p s u
  let f := upper (20*N) 40 N p s u
  have hf : ∑ j ∈ range p, f j = (p:ℝ)*(41*(20*N)) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using mean_char hp (arc_grid hN).hm N s u hu'
  have hm : A ⊆ range p := filter_subset _ _
  have hbound :
      (∑ _j ∈ A, (20*(N:ℝ))^2*(39/20)) ≤
      ∑ j ∈ range p, (f j + f j * (character p s a j).re) := by
    apply (Finset.sum_le_sum (g:=fun j => f j + f j*(character p s a j).re) ?_).trans
    · apply Finset.sum_le_sum_of_subset_of_nonneg hm
      intro j _ _
      have hb := mul_nonneg (show 0 ≤ f j from upper_nonneg _ _ _ _ _ _ _) (base_cos (a:=a) p s j)
      linarith only [hb]
    intro j hj
    have he : (20*(N:ℝ))^2 ≤ f j := by
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using arc_lower (arc_grid hN) hj
    rw [real_signed p s ha,show f j + f j*(character p s u j).re =
      f j * (1+(character p s u j).re) by ring]
    exact mul_le_mul he (by linarith [arc_cos hN hj]) (by norm_num) ((sq_nonneg _).trans he)
  rw [Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib,hf] at hbound
  change 2*(p:ℝ)*(1/(N:ℝ))-1 ≤ (A.card:ℝ) at hlen
  have hs := mul_le_mul_of_nonneg_right hlen (show 0 ≤ (20*(N:ℝ))^2*(39/20) by positivity)
  rw [show (2*(p:ℝ)*(1/(N:ℝ))-1)*((20*N)^2*(39/20)) =
    (2*p-(N:ℝ))*780*N by field_simp; ring] at hs
  have hp' : (20*(N:ℝ))^2 ≤ p := by exact_mod_cast hbig
  have hh : 400*(N:ℝ)^2 ≤ p := by linarith only [hp']
  have hpp := mul_le_mul_of_nonneg_right hh hpos.le
  have hnn := mul_le_mul_of_nonneg_right hn (sq_nonneg (N:ℝ))
  change _ ≤ ∑ j ∈ range p, f j * _
  linarith only [hs,hbound,hpp,hnn,sq_nonneg (N:ℝ)]


#check arc_grid
#print axioms arc_grid
#check arc_cos
#print axioms arc_cos
#check real_signed
#print axioms real_signed
#check base_cos
#print axioms base_cos
#check carrier
#print axioms carrier
end GB18.AngleGram
