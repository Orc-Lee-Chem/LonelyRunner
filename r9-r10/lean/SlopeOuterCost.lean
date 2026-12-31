import SlopeMark
import SlopeModerate

/-! Counting the two strips by depth indices and determinant labels. -/
namespace GB18.Multi
open Finset GB18.Mesh GB18.Blend GB18.Label PrimeBlockTools
open scoped Classical
set_option maxHeartbeats 850000
variable {p u v w a b : ℕ} {e σ : ℤ}

theorem slope_outer_count (hp : 0<p) (hu : u.Coprime p) (hc : a.Coprime b) (hb : 0<b)
    (he : |e|=1) (hσ : |σ|=1) (hs : (p:ℤ) ∣ (b:ℤ)*σ*v-a*u) (s : ℝ) :
    (outerSide p s u v e).card ≤ ((a+10*b)/100+1)*(p/(100*b)+1) := by
  let S := outerSide p s u v e
  obtain ⟨X,Y,R,L,h⟩ := slope_mark_all hp hu hb he hσ hs s
  have hR : (S.image R).card ≤ (a+10*b)/100+1 := by
    by_cases hh : (S.image R).Nonempty
    · let l := (S.image R).min' hh
      let t := (S.image R).max' hh
      have hl : l ∈ S.image R := min'_mem _ hh
      have ht : t ∈ S.image R := max'_mem _ hh
      have hl' : l≤t := le_max' _ _ hl
      have hI : S.image R ⊆ Icc l t := fun i hi => mem_Icc.mpr ⟨min'_le _ _ hi,le_max' _ _ hi⟩
      have hspan : 100*|t-l| ≤ (a:ℤ)+10*b := by
        obtain ⟨i,hi,hi'⟩ := mem_image.mp ht
        obtain ⟨j,hj,hj'⟩ := mem_image.mp hl
        rw [← hi',← hj']
        exact SlopeMark.span hp (h i hi) (h j hj)
      rw [abs_of_nonneg (sub_nonneg.mpr hl')] at hspan
      have hc' := card_le_card hI
      have := Int.card_Icc_of_le l t (by omega)
      omega
    · simp [not_nonempty_iff_eq_empty.mp hh]
  have hcard : S.card ≤ (S.image R ×ˢ range (p/(100*b)+1)).card := by
    apply card_le_card_of_injOn (fun i => (R i,L i))
    · intro i hi
      have := (Nat.le_div_iff_mul_le (by positivity : 0<100*b)).mpr
        (show L i * (100*b) ≤ p by rw [mul_comm]; exact (h i hi).bound)
      exact mem_product.mpr ⟨mem_image_of_mem _ hi,mem_range.mpr (Nat.lt_succ_of_le this)⟩
    · intro i hi j hj hij
      exact (h i hi).identify hc (h j hj) (congrArg Prod.fst hij) (congrArg Prod.snd hij)
  rw [card_product,card_range] at hcard
  exact hcard.trans (Nat.mul_le_mul_right _ hR)

theorem slope_outer_medium (hp : p.Prime) (hp' : 160000 ≤ p) (hu : u.Coprime p)
    (hf : free2 p 400 u w) (hc : a.Coprime b) (hab : a ≤ b) (hb : 10 ≤ b)
    (hb' : b ≤ 81) (hσ : |σ|=1) (hs : (p:ℤ) ∣ (b:ℤ)*σ*v-a*u)
    (s : ℝ) :
    1000000*(outer p s u ∩ arc 20 p s v).card ≤
      1000000*((arc 20 p s u ∩ arc 20 p s v) \ arc 20 p s w).card + 1350*p := by
  let k := p/(100*b)
  let m := (a+10*b)/100+1
  have h : (outer p s u ∩ arc 20 p s v).card ≤ 2*(m*(k+1)) := by
    rw [two_mul]
    exact (slope_outer_split hp.pos s u v).trans (Nat.add_le_add
      (slope_outer_count hp.pos hu hc (by omega) (by norm_num) hσ hs s)
      (slope_outer_count hp.pos hu hc (by omega) (by norm_num) hσ hs s))
  have hk : k*(100*b) ≤ p := Nat.div_mul_le_self _ _
  by_cases hb₁ : b<19
  · have hbp : b.Coprime p :=
      (hp.coprime_iff_not_dvd.mpr (fun hd => by
        have := Nat.le_of_dvd (show 0<b by omega) hd
        omega)).symm
    have hD := slope_pair_tally hp.pos hu hc (by omega) hbp hσ hs s
    rw [show b/10=1 by omega,mul_one] at hD
    have hO := slope_difference hp.pos hu hc (by omega) (by omega) hσ hs hf s
    have hm := Nat.mul_le_mul_right (k+1) (show m ≤ 2 by unfold m; omega)
    have hq : 10*k ≤ p/(10*b) :=
      (Nat.le_div_iff_mul_le (by omega : 0 < 10*b)).mpr (by linarith only [hk])
    have hK := Nat.mul_le_mul_right (p/4000+1) (show (a+b)/10+1 ≤ 4 by omega)
    omega
  · have hO := slope_medium_lower hp hp' hu hf hc hab hb hb' hσ hs s
    have hm₁ : m ≤ 9 := by unfold m; omega
    have hm₂ : 25*m ≤ 4*b := by unfold m; by_cases h : b=19 <;> omega
    have hk₁ : 625*(m*k) ≤ p := by linarith only [Nat.mul_le_mul_right k hm₂,hk]
    rw [mul_add,mul_one] at h
    omega

#check slope_outer_count
#print axioms slope_outer_count
#check slope_outer_medium
#print axioms slope_outer_medium

end GB18.Multi
