import TenCover

/-! Excluding one-sided endpoint strips.  Constant contacts survive only
for the exceptional coefficient 19 and its unique matching drift. -/
noncomputable section
open scoped Classical BigOperators
open PrimeBlockTools R9Corank Finset
namespace GB18.Ten
set_option maxHeartbeats 2000000


variable {A : Finset ℤ} {b : ℕ} {D a c : ℤ} {s : ℝ}

def Far (d : ℤ) (s r x : ℝ) : Prop :=
  d=0 ∨ ∀ n : ℤ, r < |d*s-n-x|

def crossCenter (b : ℕ) : ℝ := ((b:ℝ)+1)/20+0.000004*b

theorem cross_fixed (hb : 2≤b) (hu : b≤38) {n : ℤ}
    (hl : ((b:ℝ)+1)/20 ≤ n) (hr : (n:ℝ) < ((b:ℝ)+1)/20+0.000008*b) :
    b=19 ∧ n=1 := by
  have h₁ : (b:ℤ)+1≤20*n := by
    exact_mod_cast (show (b:ℝ)+1≤20*n by linarith)
  have h₂ : 20*n<(b:ℤ)+2 := by
    have hh : (b:ℝ)≤38 := by exact_mod_cast hu
    exact_mod_cast (show 20*(n:ℝ)<b+2 by linarith)
  omega

theorem clear_of_far (hb : 2≤b) (hu : b≤38)
    (h₁ : ∀ a∈A, ∀ c∈A, Far (c-a) s 0.000004 0.100004)
    (h₂ : ∀ a∈A, Far ((b:ℤ)*a-D) s (0.000004*b) (-crossCenter b))
    (h₃ : ∀ a∈A, Far ((b:ℤ)*a-D) s (0.000004*b) (crossCenter b)) :
    Clear A b D s := by
  have hz {a : ℤ} (he : (b:ℤ)*a-D=0) : balance b D s a=((b:ℝ)-1)/2 := by
    have h₀ : (b:ℝ)*a-D=0 := by exact_mod_cast he
    unfold balance
    simp [h₀]
  constructor
  · intro a ha c hc n h
    by_contra! h'
    rcases h₁ a ha c hc with he|hf
    · rw [sub_eq_zero.mp he] at h h'
      have hn : (n:ℝ)<0 := by linarith
      have hm : (-1:ℝ)<n := by linarith
      have hn' : n<0 := by exact_mod_cast hn
      have hm' : -1<n := by exact_mod_cast hm
      omega
    have hh := hf n
    push_cast at hh
    rcases lt_abs.mp hh with h₀|h₀ <;> linarith only [h,h',h₀]
  · intro a ha n h
    by_cases hl : -10*(n:ℝ)-balance b D s a < 1
    · exact Or.inl hl
    push Not at hl
    rcases h₂ a ha with he|hf
    · rw [hz he] at h hl ⊢
      obtain ⟨hb',hn⟩ := cross_fixed hb hu (n:=-n)
        (by push_cast; linarith only [hl]) (by push_cast; linarith only [h])
      refine Or.inr ⟨?_,hb',sub_eq_zero.mp he⟩
      rw [hb',show n= -1 by omega]
      norm_num
    have hh := hf (-n)
    unfold crossCenter at hh
    unfold balance at h hl
    push_cast at hh
    rcases lt_abs.mp hh with h₀|h₀ <;> linarith only [h,hl,h₀]
  · intro a ha n h
    by_cases hl : balance b D s a-10*(n:ℝ) < b
    · exact Or.inl hl
    push Not at hl
    rcases h₃ a ha with he|hf
    · rw [hz he] at h hl ⊢
      obtain ⟨hb',hn⟩ := cross_fixed hb hu (n:=-n)
        (by push_cast; linarith only [hl]) (by push_cast; linarith only [h])
      refine Or.inr ⟨?_,hb',sub_eq_zero.mp he⟩
      rw [hb',show n= -1 by omega]
      norm_num
    have hh := hf n
    unfold crossCenter at hh
    unfold balance at h hl
    push_cast at hh
    rcases lt_abs.mp hh with h₀|h₀ <;> linarith only [h,hl,h₀]

#check Far
#print axioms Far
#check crossCenter
#print axioms crossCenter
#check cross_fixed
#print axioms cross_fixed
#check clear_of_far
#print axioms clear_of_far

end GB18.Ten
