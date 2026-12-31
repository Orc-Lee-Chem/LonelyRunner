import ScaledMedium
import ScaledUnit
import ScaledLarge

/-! Uniform three-arc estimate with no hypothesis on p beyond primality.
The radius is 1/N; for odd N we round the within-side bandwidth up. -/
namespace GB18.Multi.Scaled
open Finset GB18.Mesh GB18.Blend GB18.Label PrimeBlockTools GB18.GeneralArc
open scoped Classical
set_option maxHeartbeats 1800000
variable {N p u v w : ℕ}

theorem ordered_lower (hN : 20 ≤ N) (hp : p.Prime) (hp' : 400*N^2 ≤ p)
    (hu : u.Coprime p) (hv : v.Coprime p)
    (hf : free2 p (20*N) u w) (h₀ : free2 p ((N+1)/2) u v)
    {α β : ℤ} (_ha : |α| < (4*N:ℕ)) (hb : |β| < (4*N:ℕ)) (hle : |α| ≤ |β|)
    (he : (p:ℤ) ∣ α*u+β*v) (hn : ¬(α=0 ∧ β=0))
    (s : ℝ) :
    12*p < 25*N^2*((arc N p s u ∩ arc N p s v) \ arc N p s w).card := by
  have hNp : 4*N ≤ p := by nlinarith
  have ha' : α ≠ 0 := by
    intro e
    rw [e,zero_mul,zero_add] at he
    exact hn ⟨e,unit_coeff (M:=(4*N:ℕ)) (by omega) hv (by omega) he⟩
  obtain ⟨σ,hσ,hs⟩ := axis_signed he
  rw [← Int.natCast_natAbs,← Int.natCast_natAbs] at hle
  rw [← Int.natCast_natAbs] at hb
  obtain ⟨a,b,ha₀,hab,hb₀,hc,hd⟩ :=
    primitive_relation hp (A:=α.natAbs) (B:=β.natAbs) (by omega) (by omega) (by omega) hs
  have hmin : N ≤ 2*b := by
    by_contra! h
    have h₁ : |-(a:ℤ)| < ((N+1)/2:ℕ) := by rw [abs_lt]; omega
    have h₂ : |(b:ℤ)*σ| < ((N+1)/2:ℕ) := by
      rw [abs_mul,hσ,mul_one,abs_of_nonneg (Int.natCast_nonneg b)]
      omega
    have := (h₀ _ _ h₁ h₂ (by convert hd using 1; ring)).1
    omega
  exact medium_lower hN hp hp' hu hf hc hab hmin (by omega) hσ hd s

theorem pair_lower (hN : 20 ≤ N) (hp : p.Prime) (hp' : 400*N^2 ≤ p)
    (hu : u.Coprime p) (hv : v.Coprime p) (h₁ : free2 p (20*N) u w)
    (h₂ : free2 p (20*N) v w) (h₀ : free2 p ((N+1)/2) u v) (hn : ¬free2 p (4*N:ℕ) u v)
    (s : ℝ) :
    12*p < 25*N^2*((arc N p s u ∩ arc N p s v) \ arc N p s w).card := by
  unfold free2 at hn
  push Not at hn
  obtain ⟨α,β,ha,hb,he,hn⟩ := hn
  rcases le_total |α| |β| with h|h
  · exact ordered_lower hN hp hp' hu hv h₁ h₀ (α:=α) (β:=β) (by omega) (by omega) h he
      (by tauto) s
  · rw [inter_comm]
    have h₀' : free2 p ((N+1)/2) v u := by
      intro x y hx hy h
      exact (h₀ y x hy hx (by rwa [add_comm])).symm
    exact ordered_lower hN hp hp' hv hu h₂ h₀' (α:=β) (β:=α) (by omega) (by omega) h
      (by rwa [add_comm]) (by tauto) s

theorem triple (hN : 20 ≤ N) (hp : p.Prime) (h₁ : free2 p (20*N) u w)
    (h₂ : free2 p (20*N) v w) (h₀ : free2 p ((N+1)/2) u v) (s : ℝ) :
    12*p ≤ 25*N^2*((arc N p s u ∩ arc N p s v) \ arc N p s w).card := by
  by_cases h : free2 p (4*N) u v
  · rcases large_or_unit hN hp.pos h₁ h₂ h s with h|⟨a,b,ha,hb,he⟩
    · exact h
    have hu := unit_resonance hN hp.pos h₁ ha hb he s
    linarith only [hu, hp.pos]
  have hp' := square_pack hp.pos h₁
  rw [show (20*N)^2=400*N^2 by ring] at hp'
  have unit (x : ℕ) (hx : free2 p (20*N) x w) : x.Coprime p := by
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have hd' : (p:ℤ) ∣ x := by exact_mod_cast hd
    have := hx 1 0 (by rw [abs_one]; omega) (by rw [abs_zero]; omega) (by simpa using hd')
    omega
  exact (pair_lower hN hp hp' (unit u h₁) (unit v h₂) h₁ h₂ h₀ h s).le

end GB18.Multi.Scaled
