import OrbitGrid
import OrbitExceptions

/-! Transport the packed condition to a grid divisible by ten. -/
noncomputable section
open scoped Classical BigOperators
open PrimeBlockTools R9Corank Finset
namespace GB18.Orbit
set_option maxHeartbeats 2000000

variable {Q g m α i j : ℕ} {A : Finset ℕ}

theorem scale_error (hQ : 0<Q) (hm : Q<10*m) (hm' : 10*m≤Q+10)
    (hi : 1000000*i<Q) (hj : j<Q) :
    0 ≤ (i:ℝ)*(j/(Q:ℝ))-scaled m j i ∧
      (i:ℝ)*(j/(Q:ℝ))-scaled m j i < 0.00001 := by
  have hq : (0:ℝ)<Q := by exact_mod_cast hQ
  have hh : (Q:ℝ)<10*m := by exact_mod_cast hm
  have ht : 10*(m:ℝ)≤Q+10 := by exact_mod_cast hm'
  have h₁ : 1000000*(i:ℝ)<Q := by exact_mod_cast hi
  have h₂ : (j:ℝ)<Q := by exact_mod_cast hj
  have h₃ : (0:ℝ)<m := by linarith
  have hu : (j:ℝ)/Q-j/(10*(m:ℝ)) ≤ 10/Q := by
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg j : (0:ℝ) ≤ j),h₂,hh]
  unfold scaled
  rw [← mul_sub]
  refine ⟨mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hq hh.le)),?_⟩
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _))
  field_simp
  linarith

theorem position_error (hQ : 0<Q) (hm : Q<10*m) (hm' : 10*m≤Q+10)
    (hi : 1000000*i<Q) (g α : ℕ) :
    ∃ n : ℤ, 0 ≤ (i:ℝ)*g*((α:ℝ)/Q)-n-scaled m (orbitIndex Q g α) i ∧
      (i:ℝ)*g*((α:ℝ)/Q)-n-scaled m (orbitIndex Q g α) i < 0.00001 := by
  let j := orbitIndex Q g α
  let b := (g*α)/Q
  have hj : j<Q := Nat.mod_lt _ hQ
  have he : (j:ℝ)+Q*b=(g:ℝ)*α := by
    exact_mod_cast Nat.mod_add_div (g*α) Q
  have hq : (0:ℝ)<Q := by exact_mod_cast hQ
  have hm₀ : (i:ℝ)*g*((α:ℝ)/Q)-((i*b:ℕ):ℝ)=(i:ℝ)*(j/(Q:ℝ)) := by
    rw [Nat.cast_mul]
    field_simp
    nlinarith only [congrArg (fun x : ℝ => (i:ℝ)*x) he]
  refine ⟨((i*b:ℕ):ℤ),?_⟩
  rw [Int.cast_natCast,hm₀]
  exact scale_error hQ hm hm' hi hj

theorem gap_or_packed (hQ : 0<Q) (hm : Q<10*m) (hm' : 10*m≤Q+10)
    (ha : ∀ i∈A, 1000000*i<Q)
    (hc : ∀ i∈A, ∀ j∈A, CleanPair g Q α i j)
    (hp : ¬ Packed A (scaled m (orbitIndex Q g α))) :
    ∃ i∈A, ∀ j∈A, ∀ n : ℤ, 0.050505 ≤
      |((j:ℝ)-i)*g*((α:ℝ)/Q)-n-0.050505| := by
  by_contra! h
  apply hp
  intro i hi
  obtain ⟨j,hj,n,hn⟩ := h i hi
  rw [abs_lt] at hn
  have hh := hc i hi j hj n
  dsimp only at hh
  obtain ⟨h₁,h₂⟩ := hh (by linarith only [hn]) (by linarith only [hn])
  obtain ⟨u,hu,hu'⟩ := position_error hQ hm hm' (ha i hi) g α
  obtain ⟨v,hv,hv'⟩ := position_error hQ hm hm' (ha j hj) g α
  refine ⟨j,hj,n-v+u,?_⟩
  push_cast
  constructor <;> linarith only [h₁,h₂,hu,hu',hv,hv']

#check scale_error
#print axioms scale_error
#check position_error
#print axioms position_error
#check gap_or_packed
#print axioms gap_or_packed

end GB18.Orbit
