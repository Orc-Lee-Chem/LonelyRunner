import TenBudget

/-! A uniform reserve for the eight divisible speeds.  Prime grids are
translated by arbitrary nonnegative shifts, without assuming the shifts
to be multiples of 1/Q. -/
noncomputable section
open scoped Classical BigOperators
open PrimeBlockTools R9Corank Finset
namespace GB18.Ten
set_option maxHeartbeats 2000000


variable {p Q : ℕ} {v : Fin 19 → ℕ} {T : Finset ℕ}

def Robust (p : ℕ) (v : Fin 19 → ℕ) (s : ℝ) : Prop :=
  0<s ∧ ∀ a∈divided p v, ∀ n : ℤ, 0.05001 < |a*s-n|

theorem robust_grid (hv : ∀ i, 0<v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 8) (M : ℕ) :
    ∃ Q : ℕ, ∃ T : Finset ℕ, Q.Prime ∧ 1000000≤Q ∧ M<Q ∧ T⊆range Q ∧
      233*Q≤1000*T.card ∧ (∀ a∈divided p v, 100000*a<Q) ∧
      ∀ i∈T, Robust p v ((i:ℝ)/Q) := by
  let U := divided p v
  have hc : U.card≤8 := card_image_le.trans hm.le
  obtain ⟨Q,S,hQ,hmin,hmax,hS,hsize,hs⟩ :=
    GB18.Phase.many_safe hv hm (M+∑ a∈U, 100000*a)
  have hd (a : ℕ) (ha : a∈U) : 100000*a<Q := by
    have hh := single_le_sum (f:=fun x : ℕ => 100000*x) (fun _ _ => Nat.zero_le _) ha
    omega
  have strip (t : ℝ) := collect_strips (U:=U) (Q:=Q) (k:=20)
    (fun a α => Far a ((α:ℝ)/Q+0) 0.00001 t)
    (fun a ha => shifted_strip hQ (by
      rw [Int.natAbs_natCast]
      have := hd a ha
      omega) (by norm_num) (by norm_num) (by norm_num) 0 t)
  obtain ⟨F,hF,hf⟩ := strip (1/20)
  obtain ⟨G,hG,hg⟩ := strip (-1/20)
  refine ⟨Q,S \ (F∪G),hQ,hmin,by omega,sdiff_subset.trans hS,?_,hd,?_⟩
  · have h₁ := hF.trans (Nat.mul_le_mul_right _ hc)
    have h₂ := hG.trans (Nat.mul_le_mul_right _ hc)
    have h₃ := card_union_le F G
    have h₄ := le_card_sdiff (F∪G) S
    omega
  intro i hi
  obtain ⟨hi',hout⟩ := mem_sdiff.mp hi
  rw [mem_union,not_or] at hout
  obtain ⟨hp,hgood⟩ := hs i hi'
  refine ⟨hp,?_⟩
  intro a ha n
  have hn := hgood a ha n
  norm_num at hn
  have hne : (a:ℤ)≠0 := by
    intro he
    have h₀ := hgood a ha 0
    rw [show a=0 by omega] at h₀
    norm_num at h₀
  have h₁ := ((hf i (hS hi') hout.1 a ha).resolve_left hne) n
  have h₂ := ((hg i (hS hi') hout.2 a ha).resolve_left hne) n
  simp only [add_zero,Int.cast_natCast] at h₁ h₂
  rcases lt_abs.mp hn with h|h
  · apply lt_of_lt_of_le _ (le_abs_self _)
    rcases lt_abs.mp h₁ with h'|h' <;> linarith only [h,h']
  · apply lt_of_lt_of_le _ (neg_le_abs _)
    rcases lt_abs.mp h₂ with h'|h' <;> linarith only [h,h']

theorem translated_robust (hQ : 0<Q) (hT : T⊆range Q)
    (hd : ∀ a∈divided p v, 100000*a<Q)
    (ht : ∀ i∈T, Robust p v ((i:ℝ)/Q)) (u : ℝ) (hu : 0≤u) :
    ∃ S : Finset ℕ, S⊆range Q ∧ T.card≤S.card ∧
      ∀ i∈S, safePhase 20 p v ((i:ℝ)/Q+u) := by
  have hq : (0:ℝ)<Q := by exact_mod_cast hQ
  let q := ⌊(Q:ℝ)*u⌋₊
  let f (i : ℕ) := (i+q)%Q
  let S := (range Q).filter (fun i => f i∈T)
  have hi : Set.InjOn f (range Q) := by
    intro i hi j hj he
    have hh : Nat.ModEq Q (i+q) (j+q) := he
    exact (Nat.ModEq.add_right_cancel' q hh).eq_of_lt_of_lt (mem_range.mp hi) (mem_range.mp hj)
  have hall : (range Q).image f=range Q := by
    apply eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (Nat.mod_lt _ hQ)
    · rw [card_image_iff.mpr hi]
  have hsub : T⊆S.image f := by
    intro i hi
    have hh : i∈(range Q).image f := hall.symm ▸ hT hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hh
    exact mem_image_of_mem f (mem_filter.mpr ⟨hj,hi⟩)
  refine ⟨S,filter_subset _ _,(card_le_card hsub).trans card_image_le,?_⟩
  intro i hi
  have hfi := (mem_filter.mp hi).2
  obtain ⟨hpos,hs⟩ := ht _ hfi
  let j := (i+q)/Q
  let E := ((Q:ℝ)*u-q)/Q
  have hE : 0≤E := div_nonneg
    (sub_nonneg.mpr (Nat.floor_le (mul_nonneg hq.le hu))) hq.le
  have hE' : E<1/Q := by
    apply (div_lt_div_iff_of_pos_right hq).mpr
    have hh : (Q:ℝ)*u < q+1 := Nat.lt_floor_add_one _
    linarith only [hh]
  have he : (f i:ℝ)+Q*j=(i:ℝ)+q := by exact_mod_cast Nat.mod_add_div (i+q) Q
  have hrep : (i:ℝ)/Q+u=(f i:ℝ)/Q+j+E := by
    unfold E
    field_simp
    linarith only [he]
  rw [hrep]
  refine ⟨by linarith only [hpos,hE,Nat.cast_nonneg j (α:=ℝ)],?_⟩
  intro a ha n
  have hd₀ : 100000*(a:ℝ)<Q := by exact_mod_cast hd a ha
  have h₁ : 0≤(a:ℝ)*E := mul_nonneg (Nat.cast_nonneg _) hE
  have h₂ : (a:ℝ)*E<0.00001 := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hE'.le (Nat.cast_nonneg _))
    field_simp
    linarith only [hd₀]
  have h₃ := hs a ha (n-(a:ℤ)*j)
  push_cast at h₃ ⊢
  rcases lt_abs.mp h₃ with h|h
  · apply lt_of_lt_of_le _ (le_abs_self _)
    linarith only [h,h₁]
  · apply lt_of_lt_of_le _ (neg_le_abs _)
    linarith only [h,h₂]

#check Robust
#print axioms Robust
#check robust_grid
#print axioms robust_grid
#check translated_robust
#print axioms translated_robust

end GB18.Ten
