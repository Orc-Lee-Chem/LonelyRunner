import TenThird
import TenAverage

/-! Three selected frequencies occupy the same prescribed half-circle
in at most one fifth of the points of a sufficiently divisible grid. -/
noncomputable section
open scoped Classical BigOperators
open PrimeBlockTools R9Corank Finset
namespace GB18.Ten
set_option maxHeartbeats 2000000


variable {L g a b c : ℕ} {ε : ℝ}

def score3 (a b c : ℕ) (ε x : ℝ) : ℤ :=
  (1+tone a ε x)*(1+tone b ε x)*(1+tone c ε x)

theorem score_identity (L a b c : ℕ) (ε x : ℝ) :
    orbitSum L (score3 a b c ε) x =
    (L:ℤ) + orbitSum L (tone a ε) x + orbitSum L (tone b ε) x +
      orbitSum L (tone c ε) x +
      orbitSum L (fun y => tone a ε y*tone b ε y) x +
      orbitSum L (fun y => tone b ε y*tone c ε y) x +
      orbitSum L (fun y => tone a ε y*tone c ε y) x +
      orbitSum L (fun y => tone a ε y*tone b ε y*tone c ε y) x := by
  have he (y : ℝ) : score3 a b c ε y =
      1 + tone a ε y + tone b ε y + tone c ε y +
      tone a ε y*tone b ε y + tone b ε y*tone c ε y + tone a ε y*tone c ε y +
      tone a ε y*tone b ε y*tone c ε y := by unfold score3; ring
  unfold orbitSum
  simp only [he,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one]

theorem triple_grid (hL : 0<L) (hg : 0<g)
    (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hab : a≠b) (hbc : b≠c) (hac : a≠c) (hodd : (a+b+c)%2=1)
    (hA : 2*(g*a) ∣ L) (hB : 2*(g*b) ∣ L) (hC : 2*(g*c) ∣ L)
    (he : ∃ k : ℤ, 2*ε=k) (x : ℝ) :
    5*orbitSum L (score3 (g*a) (g*b) (g*c) ε) x ≤ 8*(L:ℤ) := by
  have h₁ := Nat.mul_pos hg ha
  have h₂ := Nat.mul_pos hg hb
  have h₃ := Nat.mul_pos hg hc
  have hG : 2*g ∣ L :=
    dvd_trans (show 2*g ∣ 2*(g*a) from ⟨a,by ring⟩) hA
  have hA' := dvd_trans (dvd_mul_left (g*a) 2) hA
  have hB' := dvd_trans (dvd_mul_left (g*b) 2) hB
  have hC' := dvd_trans (dvd_mul_left (g*c) 2) hC
  have hne {i j : ℕ} (hi : i≠j) : g*i≠g*j :=
    fun h => hi (Nat.eq_of_mul_eq_mul_left hg h)
  have h₄ := pair_fifth hL h₁ h₂ (hne hab) hA' hB' he x
  have h₅ := pair_fifth hL h₂ h₃ (hne hbc) hB' hC' he x
  have h₆ := pair_fifth hL h₁ h₃ (hne hac) hA' hC' he x
  rw [score_identity,tone_cancel hL h₁ hA,tone_cancel hL h₂ hB,tone_cancel hL h₃ hC,
    triple_cancel hL hg hG hodd]
  omega

theorem reject_triple {P : ℝ → Prop} (h : Frequent P) (hg : 0<g)
    (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hab : a≠b) (hbc : b≠c) (hac : a≠c) (hodd : (a+b+c)%2=1)
    (he : ∃ k : ℤ, 2*ε=k)
    (hσ : ∀ y, P y → tone (g*a) ε y=1 ∧ tone (g*b) ε y=1 ∧ tone (g*c) ε y=1) :
    False := by
  let L := 2*(g*a)*(g*b)*(g*c)
  have hL : 0<L := by unfold L; positivity
  have hA : 2*(g*a) ∣ L := ⟨(g*b)*(g*c),by unfold L; ring⟩
  have hB : 2*(g*b) ∣ L := ⟨(g*a)*(g*c),by unfold L; ring⟩
  have hC : 2*(g*c) ∣ L := ⟨(g*a)*(g*b),by unfold L; ring⟩
  apply reject_shifts h hL (fun j => j/(L:ℝ)) (fun j => by positivity)
  intro x
  have hh := triple_grid hL hg ha hb hc hab hbc hac hodd hA hB hC he x
  let F := (range L).filter (fun j : ℕ => P (x+j/(L:ℝ)))
  let c₃ (j : ℕ) := score3 (g*a) (g*b) (g*c) ε (x+j/(L:ℝ))
  have h₁ (j : ℕ) (hj : j∈F) : c₃ j=8 := by
    obtain ⟨h₄,h₅,h₆⟩ := hσ _ (mem_filter.mp hj).2
    unfold c₃ score3
    rw [h₄,h₅,h₆]
    norm_num
  have h₂ : (8:ℤ)*F.card ≤ orbitSum L (score3 (g*a) (g*b) (g*c) ε) x := by
    calc
      _ = ∑ _j∈F, (8:ℤ) := by simp [mul_comm]
      _ = ∑ j∈F, c₃ j := sum_congr rfl (fun j hj => (h₁ j hj).symm)
      _ ≤ ∑ j∈range L, c₃ j := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro j _ _
        have h₀ (z : ℝ) : 0 ≤ 1+sign z := by unfold sign; split <;> norm_num
        exact mul_nonneg (mul_nonneg (h₀ _) (h₀ _)) (h₀ _)
      _ = _ := rfl
  change 9*F.card ≤ 2*L
  omega

#check score3
#print axioms score3
#check score_identity
#print axioms score_identity
#check triple_grid
#print axioms triple_grid
#check reject_triple
#print axioms reject_triple

end GB18.Ten
