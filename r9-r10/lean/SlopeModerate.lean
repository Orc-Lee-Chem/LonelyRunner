import SlopeLabels
import SlopeTally

/-! Moderate denominators. The estimates are uniform, with no table. -/
namespace GB18.Multi
open Finset GB18.Mesh GB18.Blend GB18.Label PrimeBlockTools
open scoped Classical
set_option maxHeartbeats 850000
variable {p u v w a b : ℕ} {σ : ℤ}

theorem slope_size_interval {D O n k q d : ℕ} (hp : 160000 ≤ p)
    (hb : 10 ≤ b) (hb' : b ≤ 81) (hab : a ≤ b)
    (hn : n=b/10) (hk : k=(a+b)/10+1) (hq : q=p/(10*b)) (hd : d=p/4000+1)
    (hD : q*n ≤ D+k) (hO : D ≤ 2*O+k*d) : p < 500*O := by
  have hpq : p < (q+1)*(10*b) := by
    apply (Nat.div_lt_iff_lt_mul (by omega : 0<10*b)).mp
    omega
  have h (c m : ℕ) (hc : 10*b ≤ c*n) (hm : k ≤ m) :
      p < c*(2*O + m*d + m + n) := by
    apply lt_of_lt_of_le hpq
    calc
      _ ≤ (q+1)*(c*n) := Nat.mul_le_mul_left _ hc
      _ = c*(q*n+n) := by ring
      _ ≤ _ := by
        apply Nat.mul_le_mul_left
        have := Nat.mul_le_mul_right d hm
        omega
  by_cases h₁ : b < 20
  · have := h 190 4 (by omega) (by omega)
    omega
  by_cases h₂ : b < 40
  · have := h 145 8 (by omega) (by omega)
    omega
  by_cases h₃ : b < 60
  · have := h 123 12 (by omega) (by omega)
    omega
  have := h 115 17 (by omega) (by omega)
  omega

theorem slope_medium_lower (hp : p.Prime) (hp' : 160000 ≤ p) (hu : u.Coprime p)
    (hf : free2 p 400 u w) (hc : a.Coprime b) (hab : a ≤ b) (hb : 10 ≤ b)
    (hb' : b ≤ 81) (hσ : |σ|=1) (hs : (p:ℤ) ∣ (b:ℤ)*σ*v-a*u)
    (s : ℝ) :
    p < 500*((arc 20 p s u ∩ arc 20 p s v) \ arc 20 p s w).card := by
  have hbp : b.Coprime p :=
    (hp.coprime_iff_not_dvd.mpr (fun hd => by
      have := Nat.le_of_dvd (show 0<b by omega) hd
      omega)).symm
  have hD := slope_pair_tally hp.pos hu hc (by omega) hbp hσ hs s
  have hO := slope_difference hp.pos hu hc (by omega) (by omega) hσ hs hf s
  exact slope_size_interval hp' hb hb' hab rfl rfl rfl rfl hD hO

theorem slope_ordered_lower (hp : p.Prime) (hp' : 160000 ≤ p)
    (hu : u.Coprime p) (hv : v.Coprime p)
    (hf : free2 p 400 u w) (h₀ : free2 p 10 u v)
    {α β : ℤ} (ha : |α| < 82) (hb : |β| < 82) (hle : |α| ≤ |β|)
    (he : (p:ℤ) ∣ α*u+β*v) (hn : ¬(α=0 ∧ β=0))
    (s : ℝ) :
    p < 500*((arc 20 p s u ∩ arc 20 p s v) \ arc 20 p s w).card := by
  have ha' : α ≠ 0 := by
    intro e
    rw [e,zero_mul,zero_add] at he
    exact hn ⟨e,unit_coeff (M:=82) (by omega) hv (by omega) he⟩
  obtain ⟨σ,hσ,hs⟩ := axis_signed he
  rw [← Int.natCast_natAbs,← Int.natCast_natAbs] at hle
  rw [← Int.natCast_natAbs] at hb
  obtain ⟨a,b,ha₀,hab,hb₀,hc,hd⟩ :=
    primitive_relation hp (A:=α.natAbs) (B:=β.natAbs) (by omega) (by omega) (by omega) hs
  have hmin : 10 ≤ b := by
    by_contra! h
    have h₁ : |-(a:ℤ)| < (10:ℕ) := by rw [abs_lt]; omega
    have h₂ : |(b:ℤ)*σ| < (10:ℕ) := by
      rw [abs_mul,hσ,mul_one,abs_of_nonneg (Int.natCast_nonneg b)]
      omega
    have := (h₀ _ _ h₁ h₂ (by convert hd using 1; ring)).1
    omega
  exact slope_medium_lower hp hp' hu hf hc hab hmin (by omega) hσ hd s

theorem slope_pair_lower (hp : p.Prime) (hp' : 160000 ≤ p)
    (hu : u.Coprime p) (hv : v.Coprime p) (h₁ : free2 p 400 u w)
    (h₂ : free2 p 400 v w) (h₀ : free2 p 10 u v) (hn : ¬free2 p 82 u v)
    (s : ℝ) :
    p < 500*((arc 20 p s u ∩ arc 20 p s v) \ arc 20 p s w).card := by
  unfold free2 at hn
  push Not at hn
  obtain ⟨α,β,ha,hb,he,hn⟩ := hn
  rcases le_total |α| |β| with h|h
  · exact slope_ordered_lower hp hp' hu hv h₁ h₀ (α:=α) (β:=β) (by omega) (by omega) h he
      (by tauto) s
  · rw [inter_comm]
    have h₀' : free2 p 10 v u := by
      intro x y hx hy h
      exact (h₀ y x hy hx (by rwa [add_comm])).symm
    exact slope_ordered_lower hp hp' hv hu h₂ h₀' (α:=β) (β:=α) (by omega) (by omega) h
      (by rwa [add_comm]) (by tauto) s

theorem slope_short_edge (hp : p.Prime) (hp' : 160000 ≤ p)
    (hu : u.Coprime p) (hv : v.Coprime p) (h₁ : free2 p 400 u w)
    (h₂ : free2 p 400 v w) (h₀ : free2 p 10 u v) (hn : ¬free2 p 80 u v)
    (s : ℝ) :
    1014*p < 1000000*((arc 20 p s u ∩ arc 20 p s v) \ arc 20 p s w).card := by
  have h₈₂ : ¬free2 p 82 u v := fun h => hn (fun x y hx hy => h x y (by omega) (by omega))
  have := slope_pair_lower hp hp' hu hv h₁ h₂ h₀ h₈₂ s
  omega

#check slope_size_interval
#print axioms slope_size_interval
#check slope_medium_lower
#print axioms slope_medium_lower
#check slope_ordered_lower
#print axioms slope_ordered_lower
#check slope_pair_lower
#print axioms slope_pair_lower
#check slope_short_edge
#print axioms slope_short_edge

end GB18.Multi
