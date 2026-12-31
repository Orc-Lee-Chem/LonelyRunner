import R9Height

/- The R9 auxiliary-grid argument.  The integer drift q is retained throughout. -/
noncomputable section
open scoped BigOperators Classical
open PrimeBlockTools
namespace R9Corank

/- Weighted rational samples. Repetitions and arbitrary integer weights are safe. -/
abbrev Samples := List (ℕ × ℕ)

def mass : Samples → ℕ
  | [] => 0
  | a :: L => a.2 + mass L

def charge (f : ℕ → Bool) : Samples → ℕ
  | [] => 0
  | a :: L => (if f a.1 then a.2 else 0) + charge f L

theorem cover_charge (B : Finset ℕ) (f : ℕ → ℕ → Bool) (L : Samples)
    (h : ∀ a ∈ L, ∃ b ∈ B, f b a.1 = true) :
    mass L ≤ ∑ b ∈ B, charge (f b) L := by
  induction L with
  | nil => simp [mass,charge]
  | cons a L ih =>
    obtain ⟨b,hb,hb'⟩ := h a (by simp)
    have h₀ : a.2 ≤ ∑ i ∈ B, (if f i a.1 then a.2 else 0) := by
      have hh := Finset.single_le_sum (f := fun i => if f i a.1 then a.2 else 0)
        (fun i _ => Nat.zero_le _) hb
      simpa only [hb',ite_true] using hh
    simp only [mass,charge,Finset.sum_add_distrib]
    exact Nat.add_le_add h₀ (ih (fun u hu => h u (List.mem_cons_of_mem _ hu)))

theorem weighted_escape (B : Finset ℕ) (f : ℕ → ℕ → Bool) (L : Samples)
    (K : ℕ) (hk : ∀ b ∈ B, charge (f b) L ≤ K)
    (hbudget : B.card * K < mass L) :
    ∃ a ∈ L, ∀ b ∈ B, f b a.1 ≠ true := by
  by_contra! h
  have hh := (cover_charge B f L h).trans (Finset.sum_le_sum hk)
  rw [Finset.sum_const,smul_eq_mul] at hh
  exact hbudget.not_ge hh

def hit (N P d D c e j : ℕ) : Bool :=
  let t := (c*j + e*D) % (d*D)
  decide (2*N*P*min t (d*D-t) ≤ d*D*(2*P+N*c))

def checked (N P d D H K : ℕ) (L : Samples) : Bool :=
  (List.range H).all fun i =>
    (List.range d).all fun e => decide (charge (hit N P d D (i+1) e) L ≤ K)

theorem certified (N P d D H K : ℕ) (L : Samples)
    (h : checked N P d D H K L = true) (c e : ℕ) (hc : 0 < c) (hH : c ≤ H)
    (he : e < d) : charge (hit N P d D c e) L ≤ K := by
  unfold checked at h
  rw [List.all_eq_true] at h
  have h₀ := h (c-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hc,List.all_eq_true] at h₀
  exact of_decide_eq_true (h₀ e (List.mem_range.mpr he))

/-- The arithmetic comparison made by hit forces a strict gap at any p ≥ P.
Only the integer e = q mod d is charged. -/
theorem clear_sample (N P d D p c j : ℕ) (q : ℤ)
    (hn : 0 < N) (hP : 0 < P) (hd : 0 < d) (hD : 0 < D) (hp : P ≤ p)
    (h : hit N P d D c (q % (d : ℤ)).toNat j ≠ true) :
    ∀ n : ℤ, inflated p c (1 / (N : ℝ)) <
      |(c : ℝ)*((j : ℝ) / ((d*D : ℕ) : ℝ)) + (q : ℝ)*(1/(d : ℝ)) - n| := by
  intro n
  let e := (q % (d : ℤ)).toNat
  let z := c*j + e*D
  let M := d*D
  have hM : 0 < M := Nat.mul_pos hd hD
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hN' : (0 : ℝ) < N := by exact_mod_cast hn
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hp' : (P : ℝ) ≤ p := by exact_mod_cast hp
  have ht : M*(2*P+N*c) < 2*N*P*min (z%M) (M-z%M) := by
    exact lt_of_not_ge (fun hh => h (decide_eq_true hh))
  have hz : ((min (z%M) (M-z%M) : ℕ) : ℤ) = depth M z := by
    unfold depth
    rw [Nat.cast_min,Int.natCast_sub (Nat.mod_lt z hM).le,Int.natCast_mod]
  have hi : (M : ℤ)*(2*P+(N : ℤ)*c) < 2*(N : ℤ)*P*depth M z := by
    rw [← hz]
    exact_mod_cast ht
  have hr : (M : ℝ)*(2*P+(N : ℝ)*c) < 2*(N : ℝ)*P*(depth M z : ℝ) := by
    exact_mod_cast hi
  have hlt : inflated P c (1 / (N : ℝ)) < (depth M z : ℝ) / M := by
    unfold inflated
    field_simp
    linarith only [hr]
  have hle : inflated p c (1 / (N : ℝ)) ≤ inflated P c (1 / (N : ℝ)) := by
    unfold inflated
    exact add_le_add_right
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith) (by linarith)) _
  have he : (e : ℤ) + (d : ℤ)*(q/(d : ℤ)) = q := by
    unfold e
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
    exact Int.emod_add_mul_ediv _ _
  have hq : (e : ℝ) + (d : ℝ)*((q/(d : ℤ) : ℤ) : ℝ) = q := by exact_mod_cast he
  have hh := depth_gap M z (n - q/(d : ℤ)) hM
  apply lt_of_lt_of_le (hle.trans_lt hlt)
  apply le_trans hh
  apply le_of_eq
  congr 1
  unfold z M
  rw [Int.cast_sub]
  push_cast
  field_simp
  linear_combination (D : ℝ)*hq

#print axioms cover_charge
#print axioms weighted_escape
#print axioms certified
#print axioms clear_sample
end R9Corank
