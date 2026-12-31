import R9Odd
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.Field.ZMod

/- The R9 auxiliary-grid argument.  The integer drift q is retained throughout. -/
noncomputable section
open scoped BigOperators Classical
open PrimeBlockTools
namespace R9Corank

open Matrix

/-- An arithmetic version of a common unit. D need only be invertible modulo p. -/
theorem line_to_vector {ι : Type} [Fintype ι] (p a : ℕ) (D : ℤ) (v : ι → ℕ)
    (hp : p.Prime) (ha : ¬ p ∣ a) (hD : ¬ (p : ℤ) ∣ D)
    : ∃ w : ℕ, w.Coprime p ∧ ∀ b ∈ remaining p v, ∀ z : ℤ,
      (p : ℤ) ∣ D*b - a*z → 0 < z.natAbs ∧
        ((p : ℤ) ∣ (b : ℤ) - w*z.natAbs ∨ (p : ℤ) ∣ -(b : ℤ) - w*z.natAbs) := by
  let : Fact p.Prime := ⟨hp⟩
  have ha' : (a : ZMod p) ≠ 0 := fun h => ha ((ZMod.natCast_eq_zero_iff a p).mp h)
  have hD' : (D : ZMod p) ≠ 0 :=
    fun h => hD ((ZMod.intCast_zmod_eq_zero_iff_dvd D p).mp h)
  let W := (a : ZMod p) / D
  have hw : W ≠ 0 := div_ne_zero ha' hD'
  have hw' : ¬ p ∣ W.val := by
    intro h
    apply hw
    rw [← ZMod.natCast_zmod_val W]
    exact (ZMod.natCast_eq_zero_iff W.val p).mpr h
  refine ⟨W.val,(hp.coprime_iff_not_dvd.mpr hw').symm,?_⟩
  intro b hb z h
  have h₀ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
  push_cast at h₀
  have he : (b : ZMod p) = (W.val : ZMod p)*z := by
    rw [ZMod.natCast_zmod_val]
    unfold W
    field_simp
    linear_combination h₀
  have hne : ¬ p ∣ b := by
    obtain ⟨i,hi,hi'⟩ := Finset.mem_image.mp hb
    rw [← hi']
    exact (Finset.mem_filter.mp hi).2
  have hn : z ≠ 0 := by
    intro hh
    apply hne
    rw [hh,Int.cast_zero,mul_zero] at he
    exact (ZMod.natCast_eq_zero_iff b p).mp he
  refine ⟨Int.natAbs_pos.mpr hn,?_⟩
  by_cases hsg : 0 ≤ z
  · left
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [Int.natCast_natAbs,abs_of_nonneg hsg]
    push_cast
    exact sub_eq_zero.mpr he
  · right
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [Int.natCast_natAbs,abs_of_neg (lt_of_not_ge hsg)]
    push_cast
    rw [he,mul_neg,sub_self]

theorem line_to_height {ι : Type} [Fintype ι] (p a H : ℕ) (D : ℤ) (v : ι → ℕ)
    (hp : p.Prime) (ha : ¬ p ∣ a) (hD : ¬ (p : ℤ) ∣ D)
    (hline : ∀ b ∈ remaining p v, ∃ z : ℤ,
      |z| ≤ H ∧ (p : ℤ) ∣ D*b - a*z) :
    ∃ w : ℕ, w.Coprime p ∧ HeightAt p w H v := by
  obtain ⟨w,hw,hv⟩ := line_to_vector p a D v hp ha hD
  refine ⟨w,hw,?_⟩
  intro b hb
  obtain ⟨z,hz,h⟩ := hline b hb
  obtain ⟨hn,hs⟩ := hv b hb z h
  rw [← Int.natCast_natAbs] at hz
  exact ⟨z.natAbs,hn,by exact_mod_cast hz,hs⟩

/-- Every independent square pivot minor gives an explicit integer line.
A column on the right-hand side encodes the distinguished speed. -/
theorem adjugate_line {κ : Type} [Fintype κ] [DecidableEq κ]
    (p a : ℕ) (A : Matrix κ κ ℤ) (z : κ → ℤ) (V : κ → ℕ)
    (h : ∀ i, (p : ℤ) ∣ (A *ᵥ fun j => (V j : ℤ)) i - a*z i) :
    ∀ i, (p : ℤ) ∣ A.det * V i - a*(A.adjugate *ᵥ z) i := by
  intro i
  let X := fun j => (V j : ℤ)
  let Y := A *ᵥ X - (a : ℤ) • z
  have hd : (p : ℤ) ∣ (A.adjugate *ᵥ Y) i := by
    change (p : ℤ) ∣ ∑ j, A.adjugate i j * Y j
    apply Finset.dvd_sum
    intro j _
    exact dvd_mul_of_dvd_right (h j) _
  unfold Y at hd
  rw [mulVec_sub,mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,mulVec_smul] at hd
  exact hd

/-- A common divisor g of all cofactors is divided out before bounding height. -/
theorem cofactor_height {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (p a H : ℕ) (v : ι → ℕ) (A : Matrix κ κ ℤ) (z : κ → ℤ) (V : κ → ℕ)
    (g : ℕ) (hp : p.Prime) (ha : ¬ p ∣ a) (hD : ¬ (p : ℤ) ∣ A.det)
    (h : ∀ i, (p : ℤ) ∣ (A *ᵥ fun j => (V j : ℤ)) i - a*z i)
    (hcover : ∀ b ∈ remaining p v, b = a ∨ ∃ i, V i = b)
    (hbase : ∃ t : ℤ, |t| ≤ H ∧ A.det = (g : ℤ)*t)
    (hcol : ∀ i, ∃ t : ℤ, |t| ≤ H ∧ (A.adjugate *ᵥ z) i = (g : ℤ)*t) :
    ∃ w : ℕ, w.Coprime p ∧ HeightAt p w H v := by
  obtain ⟨t,ht,ht'⟩ := hbase
  have hg : ¬ p ∣ g := by
    intro hd
    apply hD
    rw [ht']
    exact dvd_mul_of_dvd_left (by exact_mod_cast hd) _
  apply line_to_height p (a*g) H A.det v hp
    (fun h => (hp.dvd_mul.mp h).elim ha hg) hD
  intro b hb
  rcases hcover b hb with he | ⟨i,hi⟩
  · refine ⟨t,ht,?_⟩
    rw [he,ht',Nat.cast_mul]
    convert dvd_zero (p : ℤ) using 1
    ring
  · obtain ⟨r,hr,hr'⟩ := hcol i
    refine ⟨r,hr,?_⟩
    have hh := adjugate_line p a A z V h i
    rw [hi,hr',← mul_assoc,← Nat.cast_mul] at hh
    exact hh

#print axioms line_to_vector
#print axioms line_to_height
#print axioms adjugate_line
#print axioms cofactor_height
end R9Corank
