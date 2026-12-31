import TenTour

/-! The total available increase of the integer ceiling is at most one.
The end of the cycle can then make exactly one turn in ten steps. -/
noncomputable section
open scoped Classical BigOperators
open PrimeBlockTools R9Corank Finset
namespace GB18.Ten
set_option maxHeartbeats 2000000


variable {A : Finset ℤ} {b : ℕ} {s : ℝ} {D : ℤ}

theorem pay_total (T : Tour A b D s) : pay T T.N ≤ 1 := by
  unfold pay
  by_cases h : ∃ i∈range T.N, b=19 ∧ (b:ℤ)*(T.w i)=D
  · obtain ⟨i,hi,hb,hw⟩ := h
    rw [sum_eq_single_of_mem i hi]
    · unfold cost
      split <;> omega
    intro j hj hne
    refine ite_eq_right ?_
    intro hh
    have hh' := hh.2
    exact hne (T.inj hj hi (mul_left_cancel₀ (show (b:ℤ)≠0 by omega) (hh'.trans hw.symm)))
  push Not at h
  rw [sum_eq_zero]
  · omega
  intro i hi
  exact ite_eq_right (fun hh => h i hi hh.1 hh.2)

theorem adjusted_anti (T : Tour A b D s) :
    Antitone (fun i => ⌈height T i⌉ - pay T i) := by
  apply antitone_nat_of_succ_le
  intro i
  rw [pay_step]
  have := (height_step T i).1
  omega

theorem one_turn (T : Tour A b D s) (hc : A.card≤10) (hb : 2≤b) :
    T.N=10 ∧ T.z T.N= -1 ∧ (range T.N).image T.w = A := by
  have hsub : (range T.N).image T.w ⊆ A := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact T.mem _
  have hN := card_le_card hsub
  rw [card_image_iff.mpr T.inj,card_range] at hN
  have hw : T.w T.N=T.w 0 := T.repW 0
  have hl : StrictMono (fun i => (T.w i:ℝ)*s-T.z i) := by
    apply strictMono_nat_of_lt_succ
    intro i
    have h := (T.move i).1
    push_cast at h
    linarith only [h]
  have hh := hl T.pos
  dsimp only at hh
  rw [T.zero,hw,Int.cast_zero] at hh
  have hn : (T.z T.N:ℝ)<0 := by linarith only [hh]
  have hn' : T.z T.N<0 := by exact_mod_cast hn
  have h₁ := adjusted_anti T (Nat.zero_le T.N)
  have h₂ : pay T 0=0 := by simp [pay]
  have h₃ := pay_total T
  dsimp only at h₁
  have hle : ⌈height T T.N⌉ ≤ ⌈height T 0⌉+1 := by omega
  have hle' : (⌈height T T.N⌉:ℝ) ≤ ⌈height T 0⌉+1 := by exact_mod_cast hle
  have hlt : height T T.N-height T 0<2 := by
    linarith only [hle',Int.le_ceil (height T T.N),Int.ceil_lt_add_one (height T 0)]
  unfold height score offset at hlt
  rw [T.zero,hw] at hlt
  push_cast at hlt
  have hsmall : -10*T.z T.N≤(T.N:ℤ) := by
    by_contra! h
    have hlarge : (1:ℝ) ≤ -10*(T.z T.N:ℝ)-T.N := by
      exact_mod_cast (show (1:ℤ) ≤ -10*T.z T.N-T.N by omega)
    have hb₀ : (2:ℝ)≤b := by exact_mod_cast hb
    have hb₁ := mul_le_mul_of_nonneg_left hlarge (Nat.cast_nonneg b : (0:ℝ)≤b)
    linarith only [hb₀,hb₁,hlt]
  refine ⟨by omega,by omega,eq_of_subset_of_card_le hsub ?_⟩
  rw [card_image_iff.mpr T.inj,card_range]
  omega

theorem turn_repeat (T : Tour A b D s) (hc : A.card≤10) (hb : 2≤b) (i : ℕ) :
    height T (10+i)=height T i := by
  obtain ⟨hN,hz,_⟩ := one_turn T hc hb
  unfold height score offset
  rw [← hN,T.repW,T.repZ,hz,hN]
  push_cast
  ring

theorem height_spread (T : Tour A b D s) (hc : A.card≤10) (hb : 2≤b)
    {i j : ℕ} (hi : i<10) (hj : j<10) :
    |height T i-height T j| < 2 ∧
    (b≠19 → |height T i-height T j| < 1) := by
  have hN := (one_turn T hc hb).1
  have he : height T T.N=height T 0 := by rw [hN]; exact turn_repeat T hc hb 0
  have hz : pay T 0=0 := by simp [pay]
  have hh {i j : ℕ} (hi : i<10) (hj : j<10) :
      height T i-height T j < (pay T T.N:ℝ)+1 := by
    have hle : ⌈height T i⌉ ≤ ⌈height T j⌉+pay T T.N := by
      have h₁ := adjusted_anti T (Nat.zero_le i)
      have h₂ := adjusted_anti T (show j ≤ T.N by omega)
      dsimp only at h₁ h₂
      rw [he] at h₂
      rcases le_total j i with h|h
      · have h₃ := adjusted_anti T h
        dsimp only at h₃
        have h₄ := pay_mono T (Nat.zero_le j)
        have h₅ := pay_mono T (show i ≤ T.N by omega)
        omega
      · have h₃ := pay_mono T h
        omega
    have hle' : (⌈height T i⌉:ℝ) ≤ ⌈height T j⌉ + pay T T.N := by exact_mod_cast hle
    linarith only [hle',Int.le_ceil (height T i),Int.ceil_lt_add_one (height T j)]
  have hpaid : (pay T T.N:ℝ) ≤ 1 := by exact_mod_cast pay_total T
  constructor
  · rw [abs_lt]
    constructor <;> linarith only [hpaid,hh hi hj,hh hj hi]
  intro h
  have hp : pay T T.N=0 := by simp [pay,cost,h]
  have hp' : (pay T T.N:ℝ)=0 := by exact_mod_cast hp
  rw [abs_lt]
  constructor <;> linarith only [hp',hh hi hj,hh hj hi]

#check pay_total
#print axioms pay_total
#check adjusted_anti
#print axioms adjusted_anti
#check one_turn
#print axioms one_turn
#check turn_repeat
#print axioms turn_repeat
#check height_spread
#print axioms height_spread

end GB18.Ten
