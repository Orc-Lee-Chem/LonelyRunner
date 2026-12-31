import R9Infinite

/- The R9 auxiliary-grid argument.  The integer drift q is retained throughout. -/
noncomputable section
open scoped BigOperators Classical
open PrimeBlockTools
namespace R9Corank

theorem hit_band (p w : ℕ) (s X Y : ℝ) (hp : 0 < p) (hw : w.Coprime p)
    (h : 1 < (p : ℝ)*(Y-X)) :
    ∃ j < p, ∃ k : ℤ,
      X < (w : ℝ)*(((j : ℝ)+s)/p)-k ∧ (w : ℝ)*(((j : ℝ)+s)/p)-k < Y := by
  obtain ⟨j,hj,k,hk⟩ := round_unit w p s ((X+Y)/2) hp hw
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h₀ : 1/(2*(p : ℝ)) < (Y-X)/2 := by
    rw [div_lt_div_iff₀ (by linarith : 0 < 2*(p : ℝ)) (by norm_num : (0 : ℝ) < 2)]
    linarith only [h]
  obtain ⟨hl,hr⟩ := abs_le.mp hk
  exact ⟨j,hj,k,by linarith only [hl,h₀],by linarith only [hr,h₀]⟩

theorem signed_orbit (p w b c j : ℕ) (q k : ℤ) (s r : ℝ) (hp : 0 < p)
    (hf : Fold p w b c q)
    (h : ∀ n : ℤ, r < |(c : ℝ)*((w : ℝ)*(((j : ℝ)+s)/p)-k)+(q : ℝ)*s-n|) :
    ∀ n : ℤ, r < |(b : ℝ)*(((j : ℝ)+s)/p)-n| := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h₀ (n : ℤ) : r < |((w : ℝ)*c+(p : ℝ)*q)*(((j : ℝ)+s)/p)-n| := by
    have hh := h (n - (c : ℤ)*k - q*j)
    push_cast at hh
    convert hh using 2
    field_simp
    ring
  intro n
  rcases hf with he|he
  · have hb : (b : ℝ) = (w : ℝ)*c+(p : ℝ)*q := by exact_mod_cast he
    rw [hb]
    exact h₀ n
  · have hb : -(b : ℝ) = (w : ℝ)*c+(p : ℝ)*q := by exact_mod_cast he
    have hh := h₀ (-n)
    rw [← hb,Int.cast_neg,neg_mul,neg_sub_neg,abs_sub_comm] at hh
    exact hh

/-- A unit grid and sufficiently wide simultaneous interval give an exact clock.
There is no inflation of individual radii in this statement. -/
theorem wide_unit {ι : Type} [Fintype ι] (N p w : ℕ) (v : ι → ℕ) (s X Y : ℝ)
    (hp : 0 < p) (hw : w.Coprime p) (hs : safePhase N p v s)
    (hwide : 1 < (p : ℝ)*(Y-X))
    (hf : ∀ b ∈ remaining p v, ∃ (c : ℕ) (q : ℤ),
      Fold p w b c q ∧ Band (1 / (N : ℝ)) c (q*s) X Y) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1 / (N : ℝ) < rho ((v i : ℝ)*t) := by
  obtain ⟨j,_,k,hx,hy⟩ := hit_band p w s X Y hp hw hwide
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  refine ⟨((j : ℝ)+s)/p,div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg j) hs.1) hp',?_⟩
  intro i
  apply strict_rho
  by_cases h : p ∣ v i
  · intro l
    let a := v i / p
    have ha : a ∈ divided p v := Finset.mem_image.mpr
      ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
    have h₀ := hs.2 _ ha (l - (a : ℤ) * j)
    rw [show v i = p*a from (Nat.mul_div_cancel' h).symm]
    push_cast at h₀ ⊢
    convert h₀ using 2
    field_simp
    ring
  · have hb : v i ∈ remaining p v := Finset.mem_image.mpr
      ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
    obtain ⟨c,q,h₁,h₂⟩ := hf _ hb
    exact signed_orbit p w (v i) c j q k s _ hp h₁ (h₂ _ hx hy)

/-- The folded representatives may be any doubling sequence covering the
nondivisible speeds, indexed from zero. The drifts are completely arbitrary. -/
theorem doubling_unit (N p w m : ℕ) (v : Fin (N-1) → ℕ) (c : ℕ → ℕ) (q : ℕ → ℤ)
    (hN : 20 ≤ N) (hp : 0 < p) (hw : w.Coprime p)
    (hv : ∀ i, 0 < v i)
    (hm : (Finset.univ.filter (fun i => p ∣ v i)).card = 2*N/5)
    (hc : ∀ i ≤ m, 0 < c i)
    (hd : ∀ i < m, 2*c i ≤ c (i+1))
    (hmax : 49*c m < 30*p)
    (hf : ∀ b ∈ remaining p v, ∃ i ≤ m, Fold p w b (c i) (q i)) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1 / (N : ℝ) < rho ((v i : ℝ)*t) := by
  obtain ⟨s,hs⟩ := safe_phase_for_block N p hN v hv hm
  let C (i : ℕ) := (c i : ℝ)
  let U (i : ℕ) := (q i : ℝ)*s
  have hc' (i : ℕ) (hi : i ≤ m) : 0 < C i := by unfold C; exact_mod_cast hc i hi
  have hd' (i : ℕ) (hi : i < m) : 2*C i ≤ C (i+1) := by unfold C; exact_mod_cast hd i hi
  obtain ⟨X₀,Y₀,_,hwidth,hfirst⟩ := first_band (C 0) (U 0) (hc' 0 (Nat.zero_le _)) 0
  obtain ⟨X,Y,_,_,hxy,hall⟩ := doubling_band C U X₀ Y₀ m hwidth hfirst hc' hd'
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp
  have hmax' : 49*C m < 30*p := by unfold C; exact_mod_cast hmax
  have hwide : 1 < (p : ℝ)*(Y-X) := by
    apply (mul_lt_mul_iff_right₀ (hc' m le_rfl)).mp
    linarith only [hmax',mul_le_mul_of_nonneg_left hxy hpos.le]
  apply wide_unit N p w v s X Y hp hw hs hwide
  intro b hb
  obtain ⟨i,hi,hb'⟩ := hf _ hb
  refine ⟨c i,q i,hb',?_⟩
  have hN' : (20 : ℝ) ≤ N := by exact_mod_cast hN
  have hr : 1/(N : ℝ) ≤ 5/49 := by
    rw [div_le_div_iff₀ (by linarith : (0 : ℝ) < N) (by norm_num : (0 : ℝ) < 49)]
    linarith
  exact fun t ht ht' n => hr.trans_lt (hall i hi t ht ht' n)

#print axioms hit_band
#print axioms signed_orbit
#print axioms wide_unit
#print axioms doubling_unit
end R9Corank
