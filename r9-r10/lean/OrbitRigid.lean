import OrbitWalk

/-! The walk indices are uniquely determined by the residues of ten times
the phases relative to a common origin. -/
noncomputable section
open scoped Classical BigOperators
open PrimeBlockTools R9Corank Finset
namespace GB18.Orbit
set_option maxHeartbeats 2000000

variable {A : Finset ℕ} {f g : ℕ → ℝ} {a i j : ℕ}

theorem index_fixed (s : ℕ → ℕ) (hs : ∀ i<11, s i < 11)
    (ht : ∀ i<10, s i < s (i+1)) (hi : i<11) : s i = i := by
  have h (u v : ℕ) (hu : u≤v) (hv : v<11) : s u + v ≤ s v + u := by
    induction v with
    | zero =>
      rw [show u=0 by omega]
    | succ v ih =>
      by_cases h₀ : u=v+1
      · rw [h₀]
      · have h₁ := ih (by omega) (by omega)
        have h₂ := ht v (by omega)
        omega
  have h₀ := h 0 i (by omega) hi
  have h₁ := h i 10 (by omega) (by decide)
  have h₂ := hs 10 (by decide)
  omega

theorem debt_match (W : Walk A f a) (V : Walk A g a)
    (hc : A.card≤11) (hh : ∀ b∈A, ∃ z : ℤ, 10*(f b-g b)=z)
    (hi : i<11) (hj : j<11) (he : W.w i = V.w j) :
    debt W i = debt V j := by
  obtain ⟨u,hu⟩ := hh (W.w i) (W.mem i)
  obtain ⟨v,hv⟩ := hh a (by rw [← W.start]; exact W.mem 0)
  let z : ℤ := (i:ℤ)-j+10*(W.z i-V.z j)-u+v
  have hz : (z:ℝ) = debt W i - debt V j := by
    unfold debt lengthAt z
    rw [← he]
    push_cast
    linarith only [hu,hv]
  obtain ⟨h₁,h₂⟩ := debt_unit W hc hi
  obtain ⟨h₃,h₄⟩ := debt_unit V hc hj
  have hl : (-1:ℝ) < z := by linarith
  have hr : (z:ℝ)<1 := by linarith
  have hl' : (-1:ℤ) < z := by exact_mod_cast hl
  have hr' : z<1 := by exact_mod_cast hr
  rw [show z=0 by omega,Int.cast_zero] at hz
  linarith

theorem packed_rigid (ha : a∈A) (hc : A.card≤11) (hf : Packed A f) (hg : Packed A g)
    (hh : ∀ b∈A, ∃ z : ℤ, 10*(f b-g b)=z) :
    ∀ b∈A, ∃ z : ℤ, f b-g b-(f a-g a)=z := by
  obtain ⟨W⟩ := walk_exists ha hf
  obtain ⟨V⟩ := walk_exists ha hg
  have hx (i : ℕ) (_ : i<11) : ∃ j, j<11 ∧ W.w i = V.w j := by
    obtain ⟨j,hj,he⟩ := mem_image.mp (show W.w i ∈ (range 11).image V.w by
      rw [visits V hc]; exact W.mem i)
    exact ⟨j,mem_range.mp hj,he.symm⟩
  choose! s hs using hx
  have hm (i : ℕ) (hi : i<11) : debt W i = debt V (s i) :=
    debt_match W V hc hh hi (hs i hi).1 (hs i hi).2
  have ht (i : ℕ) (hi : i<10) : s i < s (i+1) := by
    have hu := debt_inc W (Nat.lt_succ_self i)
    rw [hm i (by omega),hm (i+1) (by omega)] at hu
    exact (debt_inc V).lt_iff_lt.mp hu
  intro b hb
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (show b∈(range 11).image W.w by rw [visits W hc]; exact hb)
  have hi' := mem_range.mp hi
  have hs' := index_fixed s (fun i hi => (hs i hi).1) ht hi'
  have he := (hs i hi').2
  have hd := hm i hi'
  rw [hs'] at he hd
  unfold debt lengthAt at hd
  rw [← he] at hd
  refine ⟨W.z i-V.z i,?_⟩
  push_cast
  linarith only [hd]

#check index_fixed
#print axioms index_fixed
#check debt_match
#print axioms debt_match
#check packed_rigid
#print axioms packed_rigid

end GB18.Orbit
