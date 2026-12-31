import TenMiddle

/-! Without a fixed tangency the integer ceiling is constant. A
nondecreasing step identifies the residue of the ceiling. -/
noncomputable section
open scoped Classical BigOperators
open PrimeBlockTools R9Corank Finset
namespace GB18.Ten
set_option maxHeartbeats 2000000


variable {A : Finset ℤ} {b : ℕ} {D : ℤ} {s : ℝ}

theorem level (T : Tour A b D s) (hc : A.card≤10) (hb : 2≤b) (hne : b≠19) :
    ∃ K : ℤ, (∀ i≤10, (K:ℝ)-1 < height T i ∧ height T i < K) ∧
      (∀ i<10, height T i ≤ height T (i+1) → (10:ℤ) ∣ K+(b:ℤ)*i) ∧
      ∃ i<10, height T i ≤ height T (i+1) := by
  have he : height T 10=height T 0 := turn_repeat T hc hb 0
  let K := ⌈height T 0⌉
  have hp (i : ℕ) : pay T i=0 := by simp [pay,cost,hne]
  have hk (i : ℕ) (hi : i≤10) : ⌈height T i⌉=K := by
    have hh := adjusted_anti T (Nat.zero_le i)
    have hh' := adjusted_anti T hi
    simp only [hp,sub_zero,he] at hh hh'
    exact le_antisymm hh hh'
  have ht (i : ℕ) (hi : i<10) := (height_step T i).2 hne
  refine ⟨K,?_,?_,?_⟩
  · intro i hi
    have hu := Int.ceil_lt_add_one (height T i)
    rw [hk i hi] at hu
    refine ⟨by linarith only [hu],?_⟩
    cases i with
    | zero =>
      have hh := (ht 9 (by decide)).1
      rw [hk 9 (by decide)] at hh
      rw [← he]
      exact hh
    | succ i =>
      have hh := (ht i (by omega)).1
      rwa [hk i (by omega)] at hh
  · intro i hi h
    rw [← hk i hi.le]
    exact (ht i hi).2 h
  by_contra! h
  have h₁ (i : ℕ) (hi : i<10) : height T (i+1)<height T 0 := by
    induction i with
    | zero => exact h _ hi
    | succ i ih => exact (h _ hi).trans (ih (by omega))
  exact (h₁ 9 (by decide)).ne he

theorem ceiling_project (T : Tour A b D s) (hc : A.card≤10) (hb : 2≤b) (hne : b≠19)
    {a : ℤ} (ha : a∈A) :
    ∃ k i : ℤ, 10 ∣ k+(b:ℤ)*i ∧
      (k:ℝ)-1 < balance b D s a ∧ balance b D s a < k := by
  obtain ⟨hN,_,hv⟩ := one_turn T hc hb
  obtain ⟨j,hj,rfl⟩ := mem_image.mp (hv.symm ▸ ha : a∈(range T.N).image T.w)
  have hj' := mem_range.mp hj
  obtain ⟨K,hK,h₁,m,hm,h₂⟩ := level T hc hb hne
  obtain ⟨t,ht⟩ := h₁ m hm h₂
  let k := K+offset b (T.z j) j
  refine ⟨k,(m:ℤ)-j,⟨t+(b:ℤ)*(T.z j),?_⟩,?_⟩
  · unfold k offset
    linarith only [ht]
  obtain ⟨hh,hg⟩ := hK j (by omega)
  unfold height score at hh hg
  unfold k
  rw [Int.cast_add]
  constructor <;> linarith only [hh,hg]

theorem exclude_five (h : Dense A 5 D) (hc : A.card≤10) : False := by
  have he := dense_card h hc (by decide)
  obtain ⟨a,ha⟩ := card_pos.mp (show 0<A.card by omega)
  obtain ⟨c,hm,hne⟩ := exists_mem_ne (show 1<A.card by omega) a
  obtain ⟨a,ha,hd⟩ : ∃ a∈A, 5*a-D≠0 := by
    by_cases hz : 5*a-D=0
    · exact ⟨c,hm,by omega⟩
    · exact ⟨a,ha,hz⟩
  obtain ⟨s,⟨T⟩,hfar⟩ := frequent_avoids h (d:=2*(5*a-D)) (by omega) (-1/2)
  obtain ⟨k,i,⟨t,ht⟩,h₁,h₂⟩ := ceiling_project T hc (by decide) (by decide) ha
  have hk : (k:ℝ)+5*i=10*t := by exact_mod_cast ht
  have hh := hfar (2*t-i)
  unfold balance at h₁ h₂
  push_cast at h₁ h₂ hh
  rcases lt_abs.mp hh with hu|hu <;> linarith only [hk,h₁,h₂,hu]

def flip (b : ℕ) : ℝ := if b=2 ∨ b=6 then 1/2 else 0

theorem half_project (T : Tour A b D s) (hc : A.card≤10)
    (hb : b=2 ∨ b=4 ∨ b=6 ∨ b=8) {a : ℤ} (ha : a∈A) :
    ∃ n : ℤ, |5*((((b:ℤ)*a-D).natAbs):ℝ)*s+flip b-n| < 1/4 := by
  obtain ⟨k,i,⟨t,ht⟩,h₁,h₂⟩ := ceiling_project T hc (by omega) (by omega) ha
  let d := (b:ℤ)*a-D
  have ht' : (k:ℝ)+b*(i:ℝ)=10*(t:ℝ) := by exact_mod_cast ht
  obtain ⟨l,hl⟩ : ∃ l : ℤ, 2*(l:ℝ)=(k:ℝ)-(b:ℝ)/2+2*flip b := by
    rcases hb with rfl|rfl|rfl|rfl
    · refine ⟨5*t-i,?_⟩
      norm_num [flip] at ht' ⊢
      linarith only [ht']
    · refine ⟨5*t-2*i-1,?_⟩
      norm_num [flip] at ht' ⊢
      linarith only [ht']
    · refine ⟨5*t-3*i-1,?_⟩
      norm_num [flip] at ht' ⊢
      linarith only [ht']
    · refine ⟨5*t-4*i-2,?_⟩
      norm_num [flip] at ht' ⊢
      linarith only [ht']
  have hsign : |5*(d:ℝ)*s+flip b-l| < 1/4 := by
    unfold balance at h₁ h₂
    unfold d
    push_cast
    rw [abs_lt]
    constructor <;> linarith only [h₁,h₂,hl]
  obtain ⟨m,hm⟩ : ∃ m : ℤ, (m:ℝ)=2*flip b := by
    unfold flip
    split
    · exact ⟨1,by norm_num⟩
    · exact ⟨0,by norm_num⟩
  change ∃ n : ℤ, |5*(d.natAbs:ℝ)*s+flip b-n| < 1/4
  rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  rcases le_total 0 (d:ℝ) with h|h
  · rw [abs_of_nonneg h]
    exact ⟨l,hsign⟩
  refine ⟨m-l,?_⟩
  have hm' : ((m-l:ℤ):ℝ) = 2*flip b-l := by rw [Int.cast_sub,hm]
  rw [abs_of_nonpos h,hm',
    show 5*(-(d:ℝ))*s+flip b-(2*flip b-l) = -(5*(d:ℝ)*s+flip b-l) by ring,abs_neg]
  exact hsign

#check level
#print axioms level
#check ceiling_project
#print axioms ceiling_project
#check exclude_five
#print axioms exclude_five
#check flip
#print axioms flip
#check half_project
#print axioms half_project

end GB18.Ten
