import R9Doubling

noncomputable section
open scoped Classical BigOperators
open PrimeBlockTools R9Corank Finset
namespace GB18.Drift
set_option maxHeartbeats 2000000

/-- The pivot a determines the left endpoint of an empty short arc. -/
def Vacant (A : List ℕ) (r x : ℝ) : Prop :=
  ∃ a : ℕ, ∀ b ∈ A, ∀ n : ℤ, r ≤ |((b:ℝ)-a)*x-n-r|

def pass (M R l h a b : ℕ) : Bool :=
  if a=b then true else
  let e : ℤ := (b:ℤ)-a
  let n := min (e*l) (e*h) / M
  decide (n*M+R ≤ e*l ∧ e*l ≤ (n+1)*M ∧ n*M+R ≤ e*h ∧ e*h ≤ (n+1)*M)

theorem endpoints {M R l h a b : ℕ} {x : ℝ}
    (hm : 0 < M) (hr : R ≤ M)
    (hl : (l:ℝ) ≤ M*Int.fract x) (hh : (M:ℝ)*Int.fract x ≤ h)
    (hp : pass M R l h a b = true) :
    ∃ z : ℤ, (z:ℝ) + R/(M:ℝ) ≤ ((b:ℝ)-a)*x ∧
      ((b:ℝ)-a)*x ≤ (z:ℝ)+1 := by
  have hm' : (0:ℝ) < M := by exact_mod_cast hm
  by_cases he : a=b
  · have hr' : (R:ℝ)/M ≤ 1 := (div_le_one hm').mpr (by exact_mod_cast hr)
    subst b
    refine ⟨-1,?_⟩
    push_cast
    constructor <;> linarith only [hr']
  let e : ℤ := (b:ℤ)-a
  let n := min (e*l) (e*h) / M
  have ht : n*M+(R:ℤ) ≤ e*l ∧ e*l ≤ (n+1)*M ∧ n*M+R ≤ e*h ∧ e*h ≤ (n+1)*M := by
    unfold pass at hp
    rw [ite_eq_right he] at hp
    exact of_decide_eq_true hp
  have ht' : (n:ℝ)*M+R ≤ (e:ℝ)*l ∧ (e:ℝ)*l ≤ ((n:ℝ)+1)*M ∧
      (n:ℝ)*M+R ≤ (e:ℝ)*h ∧ (e:ℝ)*h ≤ ((n:ℝ)+1)*M := by exact_mod_cast ht
  have hint : (n:ℝ)*M+R ≤ (e:ℝ)*(M*Int.fract x) ∧
      (e:ℝ)*(M*Int.fract x) ≤ ((n:ℝ)+1)*M := by
    rcases le_total 0 (e:ℝ) with h|h
    · exact ⟨ht'.1.trans (mul_le_mul_of_nonneg_left hl h),
        (mul_le_mul_of_nonneg_left hh h).trans ht'.2.2.2⟩
    · exact ⟨ht'.2.2.1.trans (mul_le_mul_of_nonpos_left hh h),
        (mul_le_mul_of_nonpos_left hl h).trans ht'.2.1⟩
  have eq : (e:ℝ) = (b:ℝ)-a := by unfold e; push_cast; rfl
  refine ⟨n+e*⌊x⌋,?_⟩
  push_cast
  rw [← eq]
  rw [Int.fract] at hint
  constructor
  · rw [← le_sub_iff_add_le', div_le_iff₀ hm']
    linarith only [hint.1]
  · apply (mul_le_mul_iff_left₀ hm').mp
    linarith only [hint.2]

theorem pass_vacant {M R l h a : ℕ} {x : ℝ} {A : List ℕ}
    (hm : 0 < M) (hr : R ≤ M)
    (hl : (l:ℝ) ≤ M*Int.fract x) (hh : (M:ℝ)*Int.fract x ≤ h)
    (hp : A.all (pass M R l h a) = true) :
    Vacant A (R/(M:ℝ)/2) x := by
  refine ⟨a,?_⟩
  intro b hb n
  obtain ⟨z,h₁,h₂⟩ := endpoints hm hr hl hh ((List.all_eq_true.mp hp) b hb)
  rcases le_or_gt n z with hz|hz
  · have hz' : (n:ℝ) ≤ z := by exact_mod_cast hz
    apply le_trans _ (le_abs_self _)
    linarith only [hz',h₁]
  · have hz' : (z:ℝ)+1 ≤ n := by exact_mod_cast (show z+1 ≤ n by omega)
    apply le_trans _ (neg_le_abs _)
    linarith only [hz',h₂]

#check endpoints
#print axioms endpoints
#check pass_vacant
#print axioms pass_vacant

end GB18.Drift
