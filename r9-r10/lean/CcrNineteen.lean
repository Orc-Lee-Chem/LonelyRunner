import CcrGrid
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp

namespace GB18.ChenR10
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

theorem isolate_unique {U W : Finset ℤ} {v : ℤ} (hn : ¬good U) (hv : 0<v)
    (hm : 19 ∣ v) (hw : ∀ a ∈ W, ¬19 ∣ a) (hsize : W.card=10)
    (hpos : ∀ a ∈ W, 0<a) (hs : ∀ a ∈ U, a ∉ W → a=v) : False := by
  have hn0 : ¬near (19*v) (v*1) := by
    rintro ⟨k,l,u⟩
    rcases le_or_gt k 0 with h|h
    · nlinarith
    · have hp := mul_le_mul_of_nonneg_right (show 1≤k by omega) hv.le
      nlinarith
  have hm0 := count_marks (z:=1) (d:=19*v) hn (by omega) hw (by
    intro a ha h
    rw [hs a ha h]
    exact ⟨hm,hn0⟩)
  let L := W.filter (fun x => v<x)
  have small : W.filter (fun x => ¬v<x) ⊆ W.filter (fun x => near (19*v) (x*1)) := by
    intro b hb
    obtain ⟨hb,ht⟩ := mem_filter.mp hb
    have hp := hpos b hb
    have he : b≠v := fun h => hw b hb (h.symm ▸ hm)
    refine mem_filter.mpr ⟨hb,0,?_,?_⟩ <;> omega
  have hl : 8≤L.card := by
    have h := card_filter_add_card_filter_not (s:=W) (fun x => v<x)
    have he := card_le_card small
    dsimp [L]
    omega
  have hlp : L.Nonempty := card_pos.mp (by omega)
  let a := L.max' hlp
  have ha : a ∈ L := max'_mem L hlp
  obtain ⟨hawm,hva⟩ := mem_filter.mp ha
  have hap := hpos a hawm
  have pair : ∀ b ∈ L.erase a, v+b=a := by
    intro b hb
    obtain ⟨hne,hb⟩ := mem_erase.mp hb
    obtain ⟨hbw,hvb⟩ := mem_filter.mp hb
    have hba : b<a := lt_of_le_of_ne (le_max' L b hb) hne
    apply transfer hv hvb hba hm (hw a hawm)
    intro t ht
    by_contra hnt
    have hc := count_marks (z:=t) (d:=a) hn hap hw (by
      intro e he h
      rw [hs e he h]
      exact ⟨hm,hnt⟩)
    have hent : a ∈ W.filter (fun e => near a (e*t)) :=
      mem_filter.mpr ⟨hawm,near_zero hap (dvd_mul_right a t)⟩
    have htwo : 1<(W.filter (fun e => near a (e*t))).card :=
      one_lt_card_iff.mpr ⟨b,a,mem_filter.mpr ⟨hbw,ht⟩,hent,hne⟩
    have hone : 0<(W.filter (fun e => a ∣ e*t)).card :=
      card_pos.mpr ⟨a,mem_filter.mpr ⟨hawm,dvd_mul_right a t⟩⟩
    omega
  obtain ⟨b,c,hb,hc,hne⟩ := one_lt_card_iff.mp
    (show 1<(L.erase a).card by rw [card_erase_of_mem ha]; omega)
  have h1 := pair b hb
  have h2 := pair c hc
  omega

theorem empty_good : good ∅ := by
  exact ⟨0,1,by decide,by simp⟩

theorem bounded_good (N : ℕ) (U : Finset ℤ) (hu : U.card≤11)
    (hp : ∀ x ∈ U, 0<x ∧ x+U.card≤(N:ℤ)) : good U := by
  induction N generalizing U with
  | zero =>
    by_cases he : U.Nonempty
    · obtain ⟨x,hx⟩ := he
      have h := hp x hx
      omega
    rw [not_nonempty_iff_eq_empty.mp he]
    exact empty_good
  | succ N ih =>
    let D := U.filter (fun x => 19 ∣ x)
    let W := U.filter (fun x => ¬19 ∣ x)
    have hw : ∀ x ∈ W, ¬19 ∣ x := fun x hx => (mem_filter.mp hx).2
    have hd : ∀ x ∈ U, x ∉ W → x ∈ D := by
      intro x hx h
      exact mem_filter.mpr ⟨hx,Classical.byContradiction fun h' => h (mem_filter.mpr ⟨hx,h'⟩)⟩
    have hc : D.card+W.card=U.card := card_filter_add_card_filter_not ..
    by_cases he : W.Nonempty
    · have hpos := card_pos.mpr he
      have hD : good D := by
        apply ih _ (by omega)
        intro a ha
        have ht := hp a (mem_filter.mp ha).1
        omega
      by_contra hn
      obtain ⟨z,d,hp',hs⟩ := hD
      have hl := count_center (z:=z) hn hp' hw (by
        intro a ha h
        exact ⟨(mem_filter.mp (hd a ha h)).2, hs a (hd a ha h)⟩)
      by_cases hem : D.Nonempty
      · have hdc : D.card=1 := by have := card_pos.mpr hem; omega
        obtain ⟨v,hdv⟩ := card_eq_one.mp hdc
        have hv : v ∈ D := hdv.symm ▸ mem_singleton_self v
        refine isolate_unique hn (hp v (mem_filter.mp hv).1).1
          (mem_filter.mp hv).2 hw (by omega) (fun a ha => (hp a (mem_filter.mp ha).1).1) ?_
        intro a ha hw'
        have htt := hd a ha hw'
        rw [hdv] at htt
        exact mem_singleton.mp htt
      have hx := count_marks (z:=0) (d:=1) hn (by decide) hw (by
        intro a ha h
        exact (hem ⟨a,hd a ha h⟩).elim)
      have nz : ∀ a : ℤ, near 1 (a*0) := fun a => near_zero (by decide) (one_dvd _)
      simp only [nz,one_dvd,filter_true] at hx
      omega
    have hdv : ∀ a ∈ U, a=19*(a/19) := by
      intro a ha
      have h := (mem_filter.mp (hd a ha (fun h => he ⟨a,h⟩))).2
      omega
    let V := U.image (fun a => a/19)
    have hv : V.card≤U.card := card_image_le
    have hV : good V := by
      apply ih _ (by omega)
      intro v hv'
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hv'
      have hx := hp a ha
      have he := hdv a ha
      omega
    obtain ⟨z,d,hp',hs⟩ := hV
    refine ⟨z,19*d,by omega,?_⟩
    intro a ha hm
    apply hs (a/19) (mem_image_of_mem _ ha)
    rw [hdv a ha,mul_assoc] at hm
    exact (near_scale (by decide : (0:ℤ)<19)).mp hm

theorem eleven_rat {U : Finset ℤ} (hu : U.card≤11) (hp : ∀ a ∈ U, 0<a) :
    ∃ z d : ℤ, 0<z ∧ 0<d ∧ ∀ a ∈ U, ¬near d (a*z) := by
  let V := insert (0:ℤ) U
  have hV : V.Nonempty := ⟨0,mem_insert_self ..⟩
  let b := V.max' hV
  have hg : good U := by
    apply bounded_good (b.toNat+U.card) _ hu
    intro a ha
    have hb : a≤b := le_max' V a (mem_insert_of_mem ha)
    exact ⟨hp a ha,by omega⟩
  obtain ⟨z,d,hd,hs⟩ := hg
  have hz : 0<z+d*(1+|z|) := by
    have h := mul_nonneg (show 0≤d-1 by omega) (abs_nonneg z)
    nlinarith [neg_le_abs z]
  refine ⟨_,_,hz,hd,?_⟩
  intro a ha hm
  obtain ⟨k,l,u⟩ := hm
  apply hs a ha
  refine ⟨k-a*(1+|z|),?_,?_⟩ <;> nlinarith

theorem real_gap {a z d : ℤ} (hd : 0<d) (h : ¬ near d (a*z)) (j : ℤ) :
    (1:ℝ)/19≤|(a:ℝ)*((z:ℝ)/d)-j| := by
  have hb : d≤19*|a*z-j*d| := by
    by_contra! hh
    apply h
    have hl := neg_le_abs (a*z-j*d)
    have hu := le_abs_self (a*z-j*d)
    exact ⟨j,by omega,by omega⟩
  have hd' : 0<(d:ℝ) := by exact_mod_cast hd
  rw [← mul_div_assoc,show (a:ℝ)*z/d-j=(a*z-j*d)/d by field_simp,
      abs_div,abs_of_pos hd']
  apply (div_le_div_iff₀ (by norm_num : (0:ℝ)<19) hd').mpr
  rw [one_mul,mul_comm _ (19:ℝ)]
  exact_mod_cast hb

theorem eleven_gap {U : Finset ℤ} (hu : U.card≤11) (hp : ∀ a ∈ U, 0<a) :
    ∃ t : ℝ, 0<t ∧ ∀ a ∈ U, ∀ k : ℤ, (1:ℝ)/19≤|(a:ℝ)*t-k| := by
  obtain ⟨z,d,hz,hd,hgap⟩ := eleven_rat hu hp
  exact ⟨(z:ℝ)/d,div_pos (by exact_mod_cast hz) (by exact_mod_cast hd),
    fun a ha k => real_gap hd (hgap a ha) k⟩

theorem circle_gap {x : ℝ} (h : ∀ k : ℤ, (1:ℝ)/19≤|x-k|) :
    1/19≤min (Int.fract x) (1-Int.fract x) := by
  apply le_min
  · have h0 := h ⌊x⌋
    rwa [Int.self_sub_floor,abs_of_nonneg (Int.fract_nonneg x)] at h0
  · have h1 := h (⌊x⌋+1)
    have he : x-((⌊x⌋+1:ℤ):ℝ)= -(1-Int.fract x) := by
      rw [← Int.self_sub_floor]
      push_cast
      ring
    rwa [he,abs_neg,abs_of_pos (sub_pos.mpr (Int.fract_lt_one x))] at h1

theorem eleven_speeds {I : Type} [Fintype I] (hs : Fintype.card I ≤ 11)
    (v : I → ℕ) (hv : ∀ i, 0<v i) :
    ∃ t : ℝ, 0<t ∧ ∀ i, 1/19≤min (Int.fract ((v i:ℝ)*t)) (1-Int.fract ((v i:ℝ)*t)) := by
  let U := univ.image (fun i => (v i : ℤ))
  have hu : U.card≤11 := card_image_le.trans (by rw [card_univ]; exact hs)
  have hp : ∀ a ∈ U, 0<a := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact_mod_cast hv i
  obtain ⟨t,ht,h⟩ := eleven_gap hu hp
  refine ⟨t,ht,?_⟩
  intro i
  apply circle_gap
  have he : (v i:ℤ) ∈ U := mem_image_of_mem _ (mem_univ i)
  simpa only [Int.cast_natCast] using h _ he

end
end GB18.ChenR10

#check GB18.ChenR10.near
#print axioms GB18.ChenR10.near
#check GB18.ChenR10.prime_nineteen
#print axioms GB18.ChenR10.prime_nineteen
#check GB18.ChenR10.near_zero
#print axioms GB18.ChenR10.near_zero
#check GB18.ChenR10.near_scale
#print axioms GB18.ChenR10.near_scale
#check GB18.ChenR10.stretch
#print axioms GB18.ChenR10.stretch
#check GB18.ChenR10.all_near
#print axioms GB18.ChenR10.all_near
#check GB18.ChenR10.unit_transfer
#print axioms GB18.ChenR10.unit_transfer
#check GB18.ChenR10.transfer
#print axioms GB18.ChenR10.transfer
#check GB18.ChenR10.marks
#print axioms GB18.ChenR10.marks
#check GB18.ChenR10.center
#print axioms GB18.ChenR10.center
#check GB18.ChenR10.mark_step
#print axioms GB18.ChenR10.mark_step
#check GB18.ChenR10.mark_fixed
#print axioms GB18.ChenR10.mark_fixed
#check GB18.ChenR10.tag_injective
#print axioms GB18.ChenR10.tag_injective
#check GB18.ChenR10.tag_diff
#print axioms GB18.ChenR10.tag_diff
#check GB18.ChenR10.marks_bound
#print axioms GB18.ChenR10.marks_bound
#check GB18.ChenR10.marks_exact
#print axioms GB18.ChenR10.marks_exact
#check GB18.ChenR10.marks_cost
#print axioms GB18.ChenR10.marks_cost
#check GB18.ChenR10.good
#print axioms GB18.ChenR10.good
#check GB18.ChenR10.count_marks
#print axioms GB18.ChenR10.count_marks
#check GB18.ChenR10.count_center
#print axioms GB18.ChenR10.count_center
#check GB18.ChenR10.isolate_unique
#print axioms GB18.ChenR10.isolate_unique
#check GB18.ChenR10.empty_good
#print axioms GB18.ChenR10.empty_good
#check GB18.ChenR10.bounded_good
#print axioms GB18.ChenR10.bounded_good
#check GB18.ChenR10.eleven_rat
#print axioms GB18.ChenR10.eleven_rat
#check GB18.ChenR10.real_gap
#print axioms GB18.ChenR10.real_gap
#check GB18.ChenR10.eleven_gap
#print axioms GB18.ChenR10.eleven_gap
#check GB18.ChenR10.circle_gap
#print axioms GB18.ChenR10.circle_gap
#check GB18.ChenR10.eleven_speeds
#print axioms GB18.ChenR10.eleven_speeds
