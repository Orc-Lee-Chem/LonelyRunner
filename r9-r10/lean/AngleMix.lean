import AngleLow
import AngleExcess
noncomputable section
namespace GB18.AngleGram
open Finset Mesh
open scoped Classical ComplexConjugate Real
set_option maxHeartbeats 1400000


variable {I K : Type*} {p N : ℕ}

def collisions (p M : ℕ) (U : Finset I) (v : I → ℕ) (a : ℤ) : Finset I :=
  U.filter fun k => ∃ b : ℤ, |b|<M ∧ (p:ℤ) ∣ a+b*v k

def incidence (p M : ℕ) (U : Finset I) (v : I → ℕ)
    (a : K → ℤ) (i j : K) : ℕ :=
  if i=j then 0 else (collisions p M U v (a i-a j)).card

def loadCount (p M : ℕ) (U : Finset I) (v : I → ℕ)
    (J : Finset K) (a : K → ℤ) :=
  ∑ i ∈ J, ∑ j ∈ J, incidence p M U v a i j

def probes (p N : ℕ) (U : Finset I) (v : I → ℕ)
    (J : Finset K) (a : K → ℤ) : Prop :=
  (∀ i ∈ J, ∀ j ∈ J, i ≠ j → ¬(p:ℤ) ∣ a i-a j) ∧
    ∀ i ∈ J, ∃ k ∈ U, ∃ r : ℤ, r≠0 ∧ 10*|r|≤N ∧ a i=r*v k ∧
      ∀ l ∈ U, l≠k → ∀ b : ℤ, |b| < (↑(20*N:ℕ):ℤ) → ¬(p:ℤ) ∣ a i+b*v l

theorem individual_cap (hN : 20 ≤ N) (hp : 0 < p) (s : ℝ) (u : ℕ)
    (h : ∀ b : ℤ, |b| < (↑(20*N:ℕ):ℤ) → (p:ℤ) ∣ b*u → b=0) (x : ℤ) :
    (∑ j ∈ range p, upper (20*N) 40 N p s u j * (character p s x j).re)
      ≤ (p:ℝ)*(20*N)*41 := by
  have hh := mean_char hp (arc_grid hN).hm N s u h
  push_cast at hh
  apply le_trans (b:=∑ j ∈ range p, upper (20*N) 40 N p s u j)
  · apply Finset.sum_le_sum
    intro j _
    apply mul_le_of_le_one_right (upper_nonneg _ _ _ _ _ _ _)
    simpa [character,e,Complex.exp_re] using Real.cos_le_one (((x:ℝ)*((j+s)/p))*(2*π))
  linarith only [hh]

theorem mixed_upper (hN : 20 ≤ N) (hp : 0 < p) (U : Finset I) (v : I → ℕ)
    (s : ℝ) (h : ∀ k ∈ U, ∀ b : ℤ, |b| < (↑(20*N:ℕ):ℤ) → (p:ℤ) ∣ b*v k → b=0)
    (a : K → ℤ) {i j : K} (hij : i ≠ j) (ha : ¬(p:ℤ) ∣ a i-a j) :
    ∑ t ∈ range p, excess N p U v s t *
      (character p s (a i) t * conj (character p s (a j) t)).re ≤
      (p:ℝ)*(20*N)*41*incidence p (20*N) U v a i j := by
  simp_rw [character_sub]
  rw [excess_mode U v s N hp _ ha,incidence,if_neg hij]
  let S := collisions p (20*N) U v (a i-a j)
  have hs : S ⊆ U := filter_subset _ _
  rw [← Finset.sum_subset hs, mul_comm ((p:ℝ)*(20*N)*41), ← nsmul_eq_mul,← Finset.sum_const]
  · exact Finset.sum_le_sum (fun k hk => individual_cap hN hp s (v k) (h k (hs hk)) _)
  intro k hk hn
  apply quiet_char hp (arc_grid hN).hm
  intro b hb he
  exact hn (mem_filter.mpr ⟨hk,b,hb,he⟩)

theorem mixed_lower (hN : 20 ≤ N) (hp : 0 < p) (hbig : (20*N)^2 ≤ p)
    (U : Finset I) (v : I → ℕ) (s : ℝ)
    (hc : ∀ k ∈ U, (v k).Coprime p)
    (h : ∀ k ∈ U, ∀ b : ℤ, |b| < (↑(20*N:ℕ):ℤ) → (p:ℤ) ∣ b*v k → b=0)
    (J : Finset K) (a : K → ℤ) (hh : probes p N U v J a) {i : K} (hi : i ∈ J) :
    30.5*(p:ℝ)*(20*N) ≤
      ∑ t ∈ range p, excess N p U v s t * (character p s (a i) t).re := by
  obtain ⟨k,hk,r,hr,hr',he,hu⟩ := hh.2 i hi
  have hz : ¬(p:ℤ) ∣ a i := by
    rw [he]
    exact fun t => hr (h k hk r (by omega) t)
  rw [excess_mode U v s N hp _ hz,Finset.sum_eq_single_of_mem k hk]
  · rw [he]
    exact low_carrier hN hp hbig (hc k hk) (h k hk) s hr'
  exact fun l hl hlk => quiet_char hp (arc_grid hN).hm N s _ _ (hu l hl hlk)


#check collisions
#print axioms collisions
#check incidence
#print axioms incidence
#check loadCount
#print axioms loadCount
#check probes
#print axioms probes
#check individual_cap
#print axioms individual_cap
#check mixed_upper
#print axioms mixed_upper
#check mixed_lower
#print axioms mixed_lower
end GB18.AngleGram
