import SlopeOuter
import AxisWindow

/-! Two strips next to the anchor arc. The inner endpoints are excluded and
the outer endpoints included. Their combined width is 1/50. -/
namespace GB18.Anchor
open Finset GB18.Mesh GB18.Multi PrimeBlockTools
open scoped Classical
set_option maxHeartbeats 800000
variable {p u w j : ℕ} {s : ℝ}

/-- Distinct integer witnesses cannot place the same point in both the
closed central arc and either of the outer strips. -/
theorem shell_miss (hj : j ∈ outer p s u) : j ∉ arc 20 p s u := by
  obtain ⟨_,k,h₁,h₂⟩ := mem_filter.mp hj
  intro he
  obtain ⟨_,l,hl⟩ := mem_filter.mp he
  have hl' : |(u:ℝ)*((j+s)/p)-l| ≤ 1/20 := by simpa using hl
  have h : |((k-l:ℤ):ℝ)| < 1 := by
    rw [Int.cast_sub,abs_lt]
    constructor <;> linarith only [(abs_le.mp hl').1,(abs_le.mp hl').2,
      (abs_le.mp h₂).1,(abs_le.mp h₂).2]
  have he' : |k-l| < 1 := by exact_mod_cast h
  have : k=l := by rw [abs_lt] at he'; omega
  exact h₁.not_ge (this.symm ▸ hl')

theorem shell_size (hp : 0 < p) (hu : u.Coprime p) (s : ℝ) :
    p ≤ 50*(outer p s u).card + 100 := by
  have hsub : eligibleGrid u p (3/50) s ⊆ arc 20 p s u ∪ outer p s u := by
    intro j hj
    obtain ⟨hj,k,hk⟩ := mem_filter.mp hj
    by_cases ht : |(u:ℝ)*((j+s)/p)-k| ≤ 1/20
    · exact mem_union_left _ (mem_filter.mpr ⟨hj,k,by simpa using ht⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hj,k,lt_of_not_ge ht,hk⟩)
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  have hc' : ((eligibleGrid u p (3/50) s).card:ℝ) ≤
      (arc 20 p s u).card + ((outer p s u).card:ℝ) := by exact_mod_cast hc
  have hu' := (eligibleGrid_card_bounds u p hu hp (r:=1/20) (by norm_num) (by norm_num) s).2
  have hl := (eligibleGrid_card_bounds u p hu hp (r:=3/50) (by norm_num) (by norm_num) s).1
  unfold arc at hc'
  norm_num only [Nat.cast_ofNat] at hc'
  have he : (p:ℝ) ≤ 50*(outer p s u).card+100 := by linarith only [hc',hl,hu']
  exact_mod_cast he

theorem thin_window (hp : 0 < p) (h : free2 p 400 u w) (s t : ℝ) :
    160000*(eligibleGrid u p (1/200) t ∩ arc 20 p s w).card ≤ 205*p := by
  have he := GB18.Axis.window_upper (N:=20) (K:=4) (by decide) hp
    (by decide) (by decide) u w s t h
  norm_num at he
  exact_mod_cast he

theorem shell_blocked (hp : 0 < p) (hu : 0 < u) (h : free2 p 400 u w) (s : ℝ) :
    160000*(outer p s u ∩ arc 20 p s w).card ≤ 410*p := by
  let t := 11*(p:ℝ)/(200*u)
  have hp' : (0:ℝ)<p := by positivity
  have hu' : (0:ℝ)<u := by positivity
  have hsub : outer p s u ∩ arc 20 p s w ⊆
      (eligibleGrid u p (1/200) (s-t) ∩ arc 20 p s w) ∪
      (eligibleGrid u p (1/200) (s+t) ∩ arc 20 p s w) := by
    intro j hj
    obtain ⟨hj,hw⟩ := mem_inter.mp hj
    obtain ⟨hj,k,h₁,h₂⟩ := mem_filter.mp hj
    rcases le_total 0 ((u:ℝ)*((j+s)/p)-k) with hh | hh
    · rw [abs_of_nonneg hh] at h₁ h₂
      have he : (u:ℝ)*((j+(s-t))/p) = (u:ℝ)*((j+s)/p)-11/200 := by
        unfold t
        field_simp
        ring
      refine mem_union_left _ (mem_inter.mpr ⟨mem_filter.mpr ⟨hj,k,?_⟩,hw⟩)
      rw [he,abs_le]
      constructor <;> linarith only [h₁,h₂]
    · rw [abs_of_nonpos hh] at h₁ h₂
      have he : (u:ℝ)*((j+(s+t))/p) = (u:ℝ)*((j+s)/p)+11/200 := by
        unfold t
        field_simp
        ring
      refine mem_union_right _ (mem_inter.mpr ⟨mem_filter.mpr ⟨hj,k,?_⟩,hw⟩)
      rw [he,abs_le]
      constructor <;> linarith only [h₁,h₂]
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  have hleft := thin_window hp h s (s-t)
  have hright := thin_window hp h s (s+t)
  omega

theorem shell_lower (hp : 160000 ≤ p) (hu : 0 < u) (hc : u.Coprime p)
    (hf : free2 p 400 u w) (s : ℝ) :
    2788*p ≤ 160000*(outer p s u \ arc 20 p s w).card := by
  have hl := shell_size (by omega : 0 < p) hc s
  have ht := shell_blocked (by omega : 0 < p) hu hf s
  have he := card_sdiff_add_card_inter (outer p s u) (arc 20 p s w)
  omega

#check shell_miss
#print axioms shell_miss
#check shell_size
#print axioms shell_size
#check thin_window
#print axioms thin_window
#check shell_blocked
#print axioms shell_blocked
#check shell_lower
#print axioms shell_lower

end GB18.Anchor
