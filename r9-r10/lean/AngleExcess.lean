import AngleCarrier
import AngleGram
noncomputable section
namespace GB18.AngleGram
open Finset Mesh
open scoped Classical ComplexConjugate Real
set_option maxHeartbeats 1400000


variable {I : Type*} {N p : ℕ}

def clean (p M : ℕ) (U : Finset I) (v : I → ℕ) (a : ℤ) : Prop :=
  ∀ k ∈ U, ∀ b : ℤ, |b| < M → ¬(p:ℤ) ∣ a + b*v k

def excess (N p : ℕ) (U : Finset I) (v : I → ℕ) (s : ℝ) (j : ℕ) :=
  (∑ k ∈ U, upper (20*N) 40 N p s (v k) j) - (20*(N:ℝ))^2

theorem nonnegative (hN : 20 ≤ N) {U : Finset I} {v : I → ℕ} {s : ℝ} {j : ℕ}
    (h : ∃ i ∈ U, j ∈ arc N p s (v i)) :
    0 ≤ excess N p U v s j := by
  obtain ⟨i,hi,hj⟩ := h
  unfold excess
  apply sub_nonneg.mpr
  have hh := arc_lower (arc_grid hN) hj
  push_cast at hh
  exact hh.trans (Finset.single_le_sum (f:=fun k => upper (20*N) 40 N p s (v k) j)
    (fun _ _ => upper_nonneg _ _ _ _ _ _ _) hi)

theorem excess_sum (hN : 20 ≤ N) (hp : 0 < p) (U : Finset I) (v : I → ℕ)
    (s : ℝ) (h : ∀ k ∈ U, ∀ b : ℤ, |b| < (↑(20*N:ℕ):ℤ) → (p:ℤ) ∣ b*v k → b=0) :
    ∑ j ∈ range p, excess N p U v s j =
      (p:ℝ)*(20*N)*(41*U.card-20*N) := by
  unfold excess
  rw [sum_sub_distrib,sum_comm,sum_congr rfl (fun k hk =>
    mean_char hp (arc_grid hN).hm N s (v k) (h k hk))]
  simp only [sum_const,nsmul_eq_mul,card_range]
  push_cast
  ring

theorem excess_mode (U : Finset I) (v : I → ℕ) (s : ℝ) (N : ℕ) (hp : 0 < p)
    (a : ℤ) (ha : ¬(p:ℤ) ∣ a) :
    ∑ j ∈ range p, excess N p U v s j * (character p s a j).re =
      ∑ k ∈ U, ∑ j ∈ range p, upper (20*N) 40 N p s (v k) j * (character p s a j).re := by
  simp only [excess,sub_mul,Finset.sum_mul,sum_sub_distrib]
  rw [←Finset.mul_sum,quiet_constant hp s ha,mul_zero,sub_zero,sum_comm]

theorem excess_cross (hN : 20 ≤ N) (hp : 0 < p) (U : Finset I) (v : I → ℕ)
    (s : ℝ) (a b : ℤ) (hu : U.Nonempty) (h : clean p (20*N) U v (a-b)) :
    ∑ j ∈ range p, excess N p U v s j *
      (character p s a j * conj (character p s b j)).re = 0 := by
  obtain ⟨i,hi⟩ := hu
  have hz : ¬(p:ℤ) ∣ a-b := by simpa using h i hi 0 (by rw [abs_lt]; constructor <;> omega)
  simp_rw [character_sub]
  rw [excess_mode U v s N hp _ hz]
  exact Finset.sum_eq_zero fun k hk => quiet_char hp (arc_grid hN).hm N s _ _ (h k hk)

theorem excess_diagonal (hN : 20 ≤ N) (hp : 0 < p) (hbig : (20*N)^2 ≤ p)
    (U : Finset I) (v : I → ℕ) (s : ℝ) (a : ℤ) (i : I) (hi : i ∈ U)
    (ha : a = (v i:ℤ) ∨ a = -(v i:ℤ))
    (hc : (v i).Coprime p)
    (hb : ∀ b : ℤ, |b| < (↑(20*N:ℕ):ℤ) → (p:ℤ) ∣ b*v i → b=0)
    (hq : ∀ k ∈ U, k ≠ i → ∀ b : ℤ, |b| < (↑(20*N:ℕ):ℤ) →
      ¬(p:ℤ) ∣ a + b*v k) :
    36.99*(p:ℝ)*(20*N) ≤
      ∑ j ∈ range p, excess N p U v s j * (character p s a j).re := by
  have hz : ¬(p:ℤ) ∣ (v i:ℤ) := by
    intro he
    have := hb 1 (by rw [abs_lt]; constructor <;> omega) (by simpa using he)
    omega
  have hz' : ¬(p:ℤ) ∣ a := by rcases ha with h|h <;> simpa [h] using hz
  rw [excess_mode U v s N hp a hz',Finset.sum_eq_single_of_mem i hi]
  · exact carrier hN hp hbig hc hb s ha
  exact fun k hk hki => quiet_char hp (arc_grid hN).hm N s _ _ (hq k hk hki)


#check clean
#print axioms clean
#check excess
#print axioms excess
#check nonnegative
#print axioms nonnegative
#check excess_sum
#print axioms excess_sum
#check excess_mode
#print axioms excess_mode
#check excess_cross
#print axioms excess_cross
#check excess_diagonal
#print axioms excess_diagonal
end GB18.AngleGram
