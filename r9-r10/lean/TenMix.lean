import TenTranslate

/-! Independent rotations of the two reduced frequencies.  Each
rotation preserves the orbit sum and fixes one of the two signs. -/
noncomputable section
open scoped Classical BigOperators
open PrimeBlockTools R9Corank Finset
namespace GB18.Ten
set_option maxHeartbeats 2000000


variable {L a b g : ℕ} {ε : ℝ}

theorem double_rotation {f : ℝ → ℤ} (hL : 0<L) (ha : 0<a) (hb : 0<b)
    (h₁ : g*a ∣ L) (h₂ : g*b ∣ L) (hg : 0<g) (hf : Periodic f) (x : ℝ) :
    (a:ℤ)*b*orbitSum L f x =
      orbitSum L (fun y => ∑ i∈range a, ∑ j∈range b,
        f (y+i/((g*a:ℕ):ℝ)+j/((g*b:ℕ):ℝ))) x := by
  have he (i j : ℕ) :
      orbitSum L f (x+i/((g*a:ℕ):ℝ)+j/((g*b:ℕ):ℝ)) = orbitSum L f x := by
    rw [rotate hL (Nat.mul_pos hg hb) h₂ hf,rotate hL (Nat.mul_pos hg ha) h₁ hf]
  have hs : (∑ i∈range a, ∑ j∈range b,
      orbitSum L f (x+i/((g*a:ℕ):ℝ)+j/((g*b:ℕ):ℝ))) =
      (a:ℤ)*b*orbitSum L f x := by
    simp_rw [he]
    simp [mul_assoc]
  rw [← hs]
  unfold orbitSum
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro j _
  congr 1
  ring

theorem mix_formula (hL : 0<L) (ha : 0<a) (hb : 0<b)
    (h₁ : g*a ∣ L) (h₂ : g*b ∣ L) (hg : 0<g) (ε x : ℝ) :
    (a:ℤ)*b*orbitSum L (fun y => tone (g*a) ε y*tone (g*b) ε y) x =
      orbitSum L (fun y =>
        signedCount a b (((g*a:ℕ):ℝ)*y+ε) * signedCount b a (((g*b:ℕ):ℝ)*y+ε)) x := by
  have hf : Periodic (fun y => tone (g*a) ε y*tone (g*b) ε y) := by
    intro y k
    simp only [tone_period _ _ y k]
  rw [double_rotation hL ha hb h₁ h₂ hg hf]
  have ha' : (0:ℝ)<a := by exact_mod_cast ha
  have hb' : (0:ℝ)<b := by exact_mod_cast hb
  have hg' : (0:ℝ)<g := by exact_mod_cast hg
  unfold orbitSum
  apply sum_congr rfl
  intro k _
  let y := x+k/(L:ℝ)
  have hm (i j : ℕ) :
      tone (g*a) ε (y+i/((g*a:ℕ):ℝ)+j/((g*b:ℕ):ℝ)) =
      sign (((g*a:ℕ):ℝ)*y+ε+(a:ℝ)*j/b) := by
    unfold tone
    conv_rhs => rw [← sign_int _ (i:ℤ)]
    congr 1
    push_cast
    field_simp
    ring
  have hn (i j : ℕ) :
      tone (g*b) ε (y+i/((g*a:ℕ):ℝ)+j/((g*b:ℕ):ℝ)) =
      sign (((g*b:ℕ):ℝ)*y+ε+(b:ℝ)*i/a) := by
    unfold tone
    conv_rhs => rw [← sign_int _ (j:ℤ)]
    congr 1
    push_cast
    field_simp
    ring
  unfold signedCount
  dsimp only
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_mul]
  apply sum_congr rfl
  intro j _
  exact congrArg₂ (· * ·) (hm i j) (hn i j)

theorem orbit_upper {f : ℝ → ℤ} (L : ℕ) (x : ℝ) {r : ℤ} (h : ∀ y : ℝ, f y ≤ r) :
    orbitSum L f x ≤ (L:ℤ)*r := by
  have h₁ := sum_le_sum (s:=range L) (fun j _ => h (x+j/(L:ℝ)))
  simpa only [orbitSum,sum_const,card_range,nsmul_eq_mul] using h₁

theorem pair_mixed (hL : 0<L) (ha : 0<a) (hb : 0<b)
    (h₁ : g*a ∣ L) (h₂ : g*b ∣ L) (hg : 0<g) (hc : a.Coprime b) (ε x : ℝ) :
    (a:ℤ)*b*orbitSum L (fun y => tone (g*a) ε y*tone (g*b) ε y) x ≤
      (L:ℤ)*((a%2:ℕ)*(b%2:ℕ):ℤ) := by
  rw [mix_formula hL ha hb h₁ h₂ hg]
  apply orbit_upper
  intro y
  apply (le_abs_self _).trans
  rw [abs_mul,mul_comm ((a%2:ℕ):ℤ)]
  exact mul_le_mul (signed_bound hb hc _) (signed_bound ha hc.symm _)
    (abs_nonneg _) (by positivity)

#check double_rotation
#print axioms double_rotation
#check mix_formula
#print axioms mix_formula
#check orbit_upper
#print axioms orbit_upper
#check pair_mixed
#print axioms pair_mixed

end GB18.Ten
