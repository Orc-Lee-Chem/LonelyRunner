import R9Doubling

/-! A failure on the original speeds supplies a successor of every lifted
endpoint.  All intervals here are in the reflected coordinate -w*t. -/
noncomputable section
open scoped Classical BigOperators
open PrimeBlockTools R9Corank Finset
namespace GB18.Ten
set_option maxHeartbeats 2000000


variable {p w b : ℕ} {D : ℤ} {s : ℝ} {v : Fin 19 → ℕ} {A : Finset ℤ}

def Covered (A : Finset ℤ) (b : ℕ) (D : ℤ) (s : ℝ) : Prop :=
  ∀ x : ℝ, (∃ a∈A, ∃ n : ℤ, 0 < a*s-x-n+1/20 ∧ a*s-x-n+1/20 < 0.100008) ∨
    (∃ n : ℤ, 0 < D*s-b*x-n+1/20 ∧ D*s-b*x-n+1/20 < 0.1+0.000008*b)

theorem forward_cover (hp : 160000 ≤ p) (hw : w.Coprime p) (hb : 0 < b)
    (hf : ∀ c∈remaining p v, (∃ i∈A, Fold p w c 1 i) ∨ Fold p w c b D)
    (hs : safePhase 20 p v s)
    (hfail : ¬ ∃ t : ℝ, 0 < t ∧ ∀ i, 1/20 < rho ((v i:ℝ)*t)) :
    Covered A b D s := by
  intro x
  by_contra! he
  apply hfail
  have hp' : (160000:ℝ)≤p := by exact_mod_cast hp
  have hb' : (0:ℝ)<b := by exact_mod_cast hb
  have hwid : 1 < (p:ℝ)*(-x-(-x-0.000008)) := by linarith
  have horbit : ∀ c∈remaining p v, ∃ a : ℕ, ∃ d : ℤ,
      Fold p w c a d ∧ Band (1/20) a (d*s) (-x-0.000008) (-x) := by
    intro c hc
    rcases hf c hc with ⟨j,hj,hc'⟩|hc'
    · refine ⟨1,j,hc',?_⟩
      intro t ht ht' n
      push_cast
      by_contra! hh
      rw [abs_le] at hh
      have hx := he.1 j hj n (by linarith only [ht',hh])
      linarith only [hx,hh,ht]
    refine ⟨b,D,hc',?_⟩
    intro t ht ht' n
    by_contra! hh
    rw [abs_le] at hh
    have h₁ := mul_lt_mul_of_pos_left ht hb'
    have h₂ := mul_lt_mul_of_pos_left ht' hb'
    have hx := he.2 n (by linarith only [h₂,hh])
    linarith only [hx,hh,h₁]
  have h₁ : (1:ℝ)/(↑(20:ℕ):ℝ) = 1/20 := by norm_num
  simp only [← h₁] at horbit ⊢
  exact wide_unit 20 p w v s _ _ (by omega) hw hs hwid horbit

def balance (b : ℕ) (D : ℤ) (s : ℝ) (a : ℤ) : ℝ :=
  10*((b:ℝ)*a-D)*s+((b:ℝ)-1)/2

/-- Direct steps and the two halves of a step passing one short arc. -/
structure Clear (A : Finset ℤ) (b : ℕ) (D : ℤ) (s : ℝ) : Prop where
  direct : ∀ a∈A, ∀ c∈A, ∀ n : ℤ,
    c*s-a*s-n < 0.100008 → c*s-a*s-n < 0.1
  enter : ∀ a∈A, ∀ n : ℤ, -10*(n:ℝ)-balance b D s a < 1+0.00008*b →
    -10*(n:ℝ)-balance b D s a < 1 ∨
      (-10*(n:ℝ)-balance b D s a = 1 ∧ b=19 ∧ (b:ℤ)*a=D)
  leave : ∀ a∈A, ∀ n : ℤ, balance b D s a-10*(n:ℝ) < b+0.00008*b →
    balance b D s a-10*(n:ℝ) < b ∨
      (balance b D s a-10*(n:ℝ) = b ∧ b=19 ∧ (b:ℤ)*a=D)

theorem after_short (hb : 2 ≤ b) (hb' : b ≤ 38) (hc : Covered A b D s)
    (n : ℤ) :
    ∃ c∈A, ∃ l : ℤ, 0 < balance b D s c-10*((b:ℝ)*l-n) ∧
      balance b D s c-10*((b:ℝ)*l-n) < b+0.00008*b := by
  have hbp : (0:ℝ)<b := by exact_mod_cast (show 0<b by omega)
  have hbu : (b:ℝ)≤38 := by exact_mod_cast hb'
  let x := ((D:ℝ)*s-n+1/20)/b
  have hx : (b:ℝ)*x=D*s-n+1/20 := by unfold x; field_simp
  rcases hc x with ⟨c,hc',l,h₁,h₂⟩|⟨m,h₁,h₂⟩
  · refine ⟨c,hc',l,?_⟩
    unfold balance
    have h₃ := mul_lt_mul_of_pos_left h₁ hbp
    have h₄ := mul_lt_mul_of_pos_left h₂ hbp
    constructor <;> linarith only [hx,h₃,h₄]
  · have hl : (m:ℝ)<n := by linarith
    have hu : (n:ℝ)<m+1 := by linarith
    have hl' : m<n := by exact_mod_cast hl
    have hu' : n<m+1 := by exact_mod_cast hu
    omega

#check Covered
#print axioms Covered
#check forward_cover
#print axioms forward_cover
#check balance
#print axioms balance
#check after_short
#print axioms after_short

end GB18.Ten
