import R9Square
import R9Cofactor

/- The R9 auxiliary-grid argument.  The integer drift q is retained throughout. -/
noncomputable section
open scoped BigOperators Classical
open PrimeBlockTools
namespace R9Corank

open Matrix

/-- Recover signed coefficients and integer drifts from a pivot certificate.
The common divisor g can be the gcd or any smaller common divisor. -/
theorem cofactor_vector {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (p a : ℕ) (v : ι → ℕ) (A : Matrix κ κ ℤ) (z : κ → ℤ) (V : κ → ℕ)
    (g : ℕ) (C : ℕ → ℤ) (hp : p.Prime) (ha : ¬ p ∣ a) (hD : ¬ (p : ℤ) ∣ A.det)
    (h : ∀ i, (p : ℤ) ∣ (A *ᵥ fun j => (V j : ℤ)) i - a*z i)
    (hg : (g : ℤ) ∣ A.det)
    (hcover : ∀ b ∈ remaining p v,
      (b = a ∧ A.det = (g : ℤ)*C b) ∨ ∃ i, V i = b ∧ (A.adjugate *ᵥ z) i = (g : ℤ)*C b) :
    ∃ (w : ℕ) (q : ℕ → ℤ), w.Coprime p ∧
      (∀ b ∈ remaining p v, Fold p w b (C b).natAbs (q b)) ∧
      (∀ b ∈ remaining p v, 0 < (C b).natAbs) := by
  have hag : ¬ p ∣ a*g := by
    intro hd
    rcases hp.dvd_mul.mp hd with h₀|h₀
    · exact ha h₀
    · exact hD (dvd_trans (by exact_mod_cast h₀) hg)
  obtain ⟨w,hw,hv⟩ := line_to_vector p (a*g) A.det v hp hag hD
  have hline : ∀ b ∈ remaining p v, (p : ℤ) ∣ A.det * b - ((a*g : ℕ) : ℤ)*C b := by
    intro b hb
    rcases hcover b hb with ⟨he,hc⟩|⟨i,hi,hc⟩
    · rw [hc,Nat.cast_mul]
      convert dvd_zero (p : ℤ) using 1
      rw [he]
      ring
    · have h₀ := adjugate_line p a A z V h i
      rw [hi,hc,← mul_assoc,← Nat.cast_mul] at h₀
      exact h₀
  have hq : ∀ b : ℕ, ∃ t : ℤ, b ∈ remaining p v → Fold p w b (C b).natAbs t := by
    intro b
    by_cases hb : b ∈ remaining p v
    · rcases (hv b hb (C b) (hline b hb)).2 with ⟨t,ht⟩|⟨t,ht⟩
      · exact ⟨t,fun _ => Or.inl (by linarith)⟩
      · exact ⟨t,fun _ => Or.inr (by linarith)⟩
    · exact ⟨0,fun h => (hb h).elim⟩
  choose q hq using hq
  exact ⟨w,q,hw,hq,fun b hb => (hv b hb (C b) (hline b hb)).1⟩

/-- A direct original-family corank-one subcase. No assumed safe shift,
no postulated coverage estimate and no unproved common-unit witness. -/
theorem cofactor_twenty {κ : Type} [Fintype κ] [DecidableEq κ]
    (p a : ℕ) (v : Fin 19 → ℕ) (A : Matrix κ κ ℤ) (z : κ → ℤ) (V : κ → ℕ)
    (g : ℕ) (C : ℕ → ℤ) (hp : p.Prime) (hp₀ : 400 < p)
    (hm : (Finset.univ.filter (fun i => p ∣ v i)).card = 8)
    (hu : ∀ u ∈ divided p v, ¬ 2 ∣ u)
    (ha : ¬ p ∣ a) (hD : ¬ (p : ℤ) ∣ A.det)
    (h : ∀ i, (p : ℤ) ∣ (A *ᵥ fun j => (V j : ℤ)) i - a*z i)
    (hg : (g : ℤ) ∣ A.det)
    (hcover : ∀ b ∈ remaining p v,
      (b = a ∧ A.det = (g : ℤ)*C b) ∨ ∃ i, V i = b ∧ (A.adjugate *ᵥ z) i = (g : ℤ)*C b)
    (hsize :
      (∑ b ∈ remaining p v, (C b).natAbs^2) ≤ 1507 ∨
      (∀ b ∈ remaining p v, (C b).natAbs ≤ 22) ∨
      (701 ≤ p ∧ ∀ b ∈ remaining p v, (C b).natAbs ≤ 31) ∨
      (1601 ≤ p ∧ ∀ b ∈ remaining p v, (C b).natAbs ≤ 41) ∨
      (3203 ≤ p ∧ ∀ b ∈ remaining p v, (C b).natAbs ≤ 53) ∨
      (10007 ≤ p ∧ ∀ b ∈ remaining p v, (C b).natAbs ≤ 58)) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1 / 20 < rho ((v i : ℝ)*t) := by
  obtain ⟨w,q,hw,hf,hc⟩ := cofactor_vector p a v A z V g C hp ha hD h hg hcover
  have hh (H : ℕ) (hH : ∀ b ∈ remaining p v, (C b).natAbs ≤ H) : HeightAt p w H v := by
    intro b hb
    refine ⟨(C b).natAbs,hc b hb,hH b hb,?_⟩
    rcases hf b hb with h'|h'
    · exact Or.inl ⟨q b,by linarith⟩
    · exact Or.inr ⟨q b,by linarith⟩
  rcases hsize with hs|hs|hs
  · exact twenty_square p w v (fun b => (C b).natAbs) q hp₀ hw hu hm hf hc hs
  · exact twenty_height p w v hp₀ hw hm (Or.inl ⟨hu,hh 22 hs⟩)
  · apply twenty_odd p w v hw hu hm
    rcases hs with ⟨hp',hs⟩|⟨hp',hs⟩|⟨hp',hs⟩|⟨hp',hs⟩
    · exact Or.inl ⟨hp',hh 31 hs⟩
    · exact Or.inr (Or.inl ⟨hp',hh 41 hs⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hp',hh 53 hs⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hp',hh 58 hs⟩))

#print axioms cofactor_vector
#print axioms cofactor_twenty
end R9Corank
