import R9Doubling

/-! Remove only the two thin intervals in which a directed gap could
change status when rounded to the grid with denominator 10m. -/
noncomputable section
open scoped Classical BigOperators
open PrimeBlockTools R9Corank Finset
namespace GB18.Orbit
set_option maxHeartbeats 2000000

variable {Q d i j g : ℕ} {r y : ℝ}

theorem translate_grid (hd : 0<d) (hcop : d.Coprime Q) (hQ : 0<Q)
    (hr : 0≤r) (hr' : r<1/2) (t : ℝ) :
    ∃ F : Finset ℕ, (F.card:ℝ) ≤ 2*(Q:ℝ)*r+1 ∧
      ∀ α∈range Q, α∉F → ∀ n : ℤ, r < |d*((α:ℝ)/Q)-n-t| := by
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  have hQ' : (0:ℝ)<Q := by exact_mod_cast hQ
  let Z := -t*Q/d
  refine ⟨eligibleGrid d Q r Z,(eligibleGrid_card_bounds d Q hcop hQ hr hr' Z).2,?_⟩
  intro α hα hout n
  by_contra! hh
  apply hout
  refine mem_filter.mpr ⟨hα,n,?_⟩
  convert hh using 2
  unfold Z
  field_simp <;> ring

theorem directed_grid (hd : 0<d) (hcop : d.Coprime Q) (hQ : 0<Q)
    (hy : y=d ∨ y=-(d:ℝ)) (hr : 0≤r) (hr' : r<1/2) (t : ℝ) :
    ∃ F : Finset ℕ, (F.card:ℝ) ≤ 2*(Q:ℝ)*r+1 ∧
      ∀ α∈range Q, α∉F → ∀ n : ℤ, r < |y*((α:ℝ)/Q)-n-t| := by
  rcases hy with rfl|rfl
  · exact translate_grid hd hcop hQ hr hr' t
  · obtain ⟨F,hF,h⟩ := translate_grid hd hcop hQ hr hr' (-t)
    refine ⟨F,hF,?_⟩
    intro α ha hf n
    rw [← abs_neg]
    have hh := h α ha hf (-n)
    push_cast at hh
    convert hh using 2
    ring

def CleanPair (g Q α i j : ℕ) : Prop :=
  ∀ n : ℤ, let u := ((j:ℝ)-i)*g*((α:ℝ)/Q)-n;
    0<u → u<0.10101 → 0.00001<u ∧ u<0.09999

theorem pair_exception (hQ : Q.Prime) (hg : 0<g) (hi : i*g<Q) (hj : j*g<Q) :
    ∃ F : Finset ℕ, 100000*F.card ≤ 104*Q+200000 ∧
      ∀ α∈range Q, α∉F → CleanPair g Q α i j := by
  by_cases he : i=j
  · refine ⟨∅,by simp,?_⟩
    intro α _ _ n
    dsimp only
    rw [he,sub_self,zero_mul,zero_mul,zero_sub]
    intro ha hb
    have h₁ : (n:ℝ)<0 := by linarith
    have h₂ : (-1:ℝ)<n := by linarith
    have h₁' : n<0 := by exact_mod_cast h₁
    have h₂' : -1<n := by exact_mod_cast h₂
    omega
  obtain ⟨d,hd,hq,hy⟩ : ∃ d : ℕ, 0<d ∧ d<Q ∧
      (((j:ℝ)-i)*g=d ∨ ((j:ℝ)-i)*g=-(d:ℝ)) := by
    rcases lt_or_gt_of_ne he with h|h
    · refine ⟨(j-i)*g,Nat.mul_pos (Nat.sub_pos_of_lt h) hg,
        lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) hj,Or.inl ?_⟩
      rw [Nat.cast_mul,Nat.cast_sub h.le]
    · refine ⟨(i-j)*g,Nat.mul_pos (Nat.sub_pos_of_lt h) hg,
        lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) hi,Or.inr ?_⟩
      rw [Nat.cast_mul,Nat.cast_sub h.le]
      ring
  have hcop := (hQ.coprime_iff_not_dvd.mpr (fun h => hq.not_ge (Nat.le_of_dvd hd h))).symm
  obtain ⟨F,hF,hf⟩ := directed_grid hd hcop hQ.pos hy (r:=0.00001)
    (by norm_num) (by norm_num) 0
  obtain ⟨G,hG,hh⟩ := directed_grid hd hcop hQ.pos hy (r:=0.00051)
    (by norm_num) (by norm_num) 0.10050
  refine ⟨F∪G,?_,?_⟩
  · have hu : (100000:ℝ)*(F.card+G.card) ≤ 104*Q+200000 := by linarith only [hF,hG]
    exact (Nat.mul_le_mul_left _ (card_union_le F G)).trans (by exact_mod_cast hu)
  intro α ha hout n
  rw [mem_union,not_or] at hout
  have h₁ := hf α ha hout.1 n
  have h₂ := hh α ha hout.2 n
  dsimp only
  intro hu hv
  rw [sub_zero,abs_of_pos hu] at h₁
  refine ⟨h₁,?_⟩
  rcases lt_abs.mp h₂ with h|h <;> linarith only [hv,h]

#check translate_grid
#print axioms translate_grid
#check directed_grid
#print axioms directed_grid
#check CleanPair
#print axioms CleanPair
#check pair_exception
#print axioms pair_exception

end GB18.Orbit
