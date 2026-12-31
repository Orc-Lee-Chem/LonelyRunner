import CcrTransfer
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace GB18.ChenR10
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000

def marks (a z d : ℤ) : Finset ℕ :=
  (range 19).filter fun j => near (19*d) (a*(19*z+j*d))

theorem center {a z d : ℤ} : 0 ∈ marks a z d ↔ near d (a*z) := by
  simp only [marks,mem_filter,mem_range,show (0:ℕ)<19 by decide,true_and,
    Nat.cast_zero,zero_mul,add_zero]
  rw [show a*(19*z) = 19*(a*z) by ring, near_scale (by decide : (0:ℤ)<19)]

theorem mark_step {a z d : ℤ} {j : ℕ} (h : j ∈ marks a z d) :
    j<19 ∧ ∃ k : ℤ, -d<19*a*z-(19*k-a*j)*d ∧ 19*a*z-(19*k-a*j)*d<d := by
  obtain ⟨hj,k,l,u⟩ := mem_filter.mp h
  refine ⟨mem_range.mp hj,k,?_,?_⟩ <;> nlinarith

theorem mark_fixed {a z d : ℤ} {j : ℕ} (ha : 19 ∣ a) (h : j ∈ marks a z d) :
    near d (a*z) := by
  obtain ⟨_,k,l,u⟩ := mark_step h
  obtain ⟨r,hr⟩ := ha
  subst a
  refine ⟨k-r*j,?_,?_⟩ <;> nlinarith

theorem tag_injective {a k l : ℤ} {i j : ℕ} (ha : ¬19 ∣ a)
    (hi : i<19) (hj : j<19) (h : 19*k-a*i = 19*l-a*j) : i=j := by
  have ht : (19 : ℤ) ∣ a*((i:ℤ)-j) := ⟨k-l,by nlinarith⟩
  obtain ⟨s,hs⟩ := (prime_nineteen.dvd_or_dvd ht).resolve_left ha
  omega

theorem tag_diff {u v b d : ℤ} (hd : 0<d) (hu : -d<b-u*d) (hv : b-v*d<d) :
    u≤v+1 := by
  by_contra! hn
  have hh := mul_le_mul_of_nonneg_right (show v+2≤u by omega) hd.le
  nlinarith

theorem marks_bound {a z d : ℤ} (ha : ¬19 ∣ a) (hd : 0<d) :
    (marks a z d).card≤2 := by
  by_contra! hn
  obtain ⟨i,j,t,hi,hj,ht,hij,hit,hjt⟩ := two_lt_card_iff.mp hn
  obtain ⟨ib,k,il,iu⟩ := mark_step hi
  obtain ⟨jb,l,jl,ju⟩ := mark_step hj
  obtain ⟨tb,m,tl,tu⟩ := mark_step ht
  have h1 := mt (tag_injective (k:=k) (l:=l) ha ib jb) hij
  have h2 := mt (tag_injective (k:=k) (l:=m) ha ib tb) hit
  have h3 := mt (tag_injective (k:=l) (l:=m) ha jb tb) hjt
  have d1 := tag_diff hd il ju
  have d2 := tag_diff hd jl iu
  have d3 := tag_diff hd il tu
  have d4 := tag_diff hd tl iu
  have d5 := tag_diff hd jl tu
  have d6 := tag_diff hd tl ju
  omega

theorem marks_exact {a z d : ℤ} (ha : ¬19 ∣ a) (hd : 0<d) (hz : d ∣ a*z) :
    (marks a z d).erase 0 = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨hne,hi⟩ := mem_erase.mp hi
  obtain ⟨ib,k,l,u⟩ := mark_step hi
  obtain ⟨r,hr⟩ := hz
  have he : 19*k-a*i=19*r := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with h|h
    · have hh := mul_le_mul_of_nonneg_right (show 19*k-a*i+1≤19*r by omega) hd.le
      nlinarith
    · have hh := mul_le_mul_of_nonneg_right (show 19*r+1≤19*k-a*i by omega) hd.le
      nlinarith
  exact hne (tag_injective (k:=k) (l:=r) ha ib (show 0<19 by decide) (by simpa using he))

theorem marks_cost {a z d : ℤ} (ha : ¬19 ∣ a) (hd : 0<d) :
    ((marks a z d).erase 0).card + (if near d (a*z) then 1 else 0) +
      (if d ∣ a*z then 1 else 0) ≤ 2 := by
  have hc := marks_bound (z:=z) ha hd
  by_cases h : d ∣ a*z
  · simp [h, near_zero hd h, marks_exact ha hd h]
  by_cases hh : near d (a*z)
  · rw [ite_eq_right h,ite_eq_left hh,card_erase_of_mem (center.mpr hh)]
    omega
  · rw [ite_eq_right h,ite_eq_right hh,erase_eq_of_notMem (mt center.mp hh)]
    omega

def good (U : Finset ℤ) : Prop := ∃ z d : ℤ, 0<d ∧ ∀ a ∈ U, ¬near d (a*z)

theorem count_marks {U W : Finset ℤ} {z d : ℤ} (hn : ¬good U)
    (hd : 0<d) (hw : ∀ a ∈ W, ¬19 ∣ a)
    (hs : ∀ a ∈ U, a ∉ W → 19 ∣ a ∧ ¬near d (a*z)) :
    18+(W.filter (fun a => near d (a*z))).card+
      (W.filter (fun a => d ∣ a*z)).card ≤ 2*W.card := by
  have sub : (range 19).erase 0 ⊆ W.biUnion (fun a => (marks a z d).erase 0) := by
    intro j hj
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    have he : ∃ a ∈ U, near (19*d) (a*(19*z+j*d)) := by
      by_contra! hh
      exact hn ⟨19*z+j*d,19*d,by omega,hh⟩
    obtain ⟨a,ha,hm⟩ := he
    have hi : j ∈ marks a z d := mem_filter.mpr ⟨hj,hm⟩
    have inw : a ∈ W := by
      by_contra h
      exact (hs a ha h).2 (mark_fixed (hs a ha h).1 hi)
    exact mem_biUnion.mpr ⟨a,inw,mem_erase.mpr ⟨hne,hi⟩⟩
  have h0 : 18 ≤ ∑ a ∈ W, ((marks a z d).erase 0).card := by
    have he := (card_le_card sub).trans card_biUnion_le
    simpa only [card_erase_of_mem (mem_range.mpr (by decide : (0:ℕ)<19)),card_range] using he
  have hcost := sum_le_sum (s:=W) (fun a ha => marks_cost (z:=z) (hw a ha) hd)
  rw [sum_add_distrib,sum_add_distrib,sum_boole,sum_boole,sum_const] at hcost
  simp only [Nat.cast_id,smul_eq_mul] at hcost
  omega

theorem count_center {U W : Finset ℤ} {z d : ℤ} (hn : ¬good U)
    (hd : 0<d) (hw : ∀ a ∈ W, ¬19 ∣ a)
    (hs : ∀ a ∈ U, a ∉ W → 19 ∣ a ∧ ¬near d (a*z)) :
    10≤W.card := by
  have h := count_marks hn hd hw hs
  have hex : ∃ a ∈ U, near d (a*z) := by
    by_contra! ht
    exact hn ⟨_,_,hd,ht⟩
  obtain ⟨a,ha,hm⟩ := hex
  have hna : a ∈ W := by
    by_contra h
    exact (hs a ha h).2 hm
  have he : 0<(W.filter (fun x => near d (x*z))).card :=
    card_pos.mpr ⟨a,mem_filter.mpr ⟨hna,hm⟩⟩
  omega

end
end GB18.ChenR10
