import FarCount
import TwoSpecial
import FibreCriterion

/-! Upper and lower moment estimates for eleven pairwise separated units. -/
namespace GB18.Multi
open Finset GB18.Mesh GB18.Band
open scoped Classical
set_option maxHeartbeats 850000

variable {ι : Type} [DecidableEq ι] {p : ℕ} {S : Finset ι} {v : ι → ℕ}

theorem far_pair_lower (hp : 0 < p) (h : far p v S) (hc : S.card = 11) (s : ℝ) :
    2090*p ≤ 2000*pairs S (grid 20 p v s) := by
  have hh : ∀ i ∈ S, ∀ k ∈ S.erase i, 19*p ≤
      2000*(grid 20 p v s i ∩ grid 20 p v s k).card := by
    intro i hi k hk
    exact pair_floor (N:=20) (by decide) hp s _ _
      (h i hi k (mem_erase.mp hk).2 (Ne.symm (mem_erase.mp hk).1))
  have he := sum_le_sum (s:=S) (fun i hi => sum_le_sum (hh i hi))
  simp only [← mul_sum] at he
  have hx : (∑ i ∈ S, ∑ _k ∈ S.erase i, p) = 110*p := by
    calc
      _ = ∑ _i ∈ S, 10*p := by
        apply sum_congr rfl
        intro i hi
        rw [sum_const,card_erase_of_mem hi,hc]
        simp
      _ = _ := by simp [hc]; ring
  rw [hx] at he
  unfold pairs
  linarith only [he]

theorem far_third_line (hp : 0 < p) (h : far p v S) (hc : S.card = 11) (s : ℝ)
    {i k : ι} (hi : i ∈ S) (hk : k ∈ S.erase i) :
    let E := grid 20 p v s
    160000*(∑ l ∈ (S.erase i).erase k, (E i ∩ E k ∩ E l).card) ≤ 12770*p := by
  let R := (S.erase i).erase k
  let E := grid 20 p v s
  have hr : R.card = 9 := by
    unfold R
    rw [card_erase_of_mem hk,card_erase_of_mem hi,hc]
  have hsub : R ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  have he := h i hi k (mem_erase.mp hk).2 (Ne.symm (mem_erase.mp hk).1)
  have hh : ∀ l ∈ R, 160000*(E i ∩ E k ∩ E l).card ≤
      1344*p+337*p*(if special p (v i) (v k) (v l) then 1 else 0 : ℕ) := by
    intro l hl
    split
    · have hq : (E i ∩ E k ∩ E l).card ≤ (E i ∩ E k).card :=
        card_le_card inter_subset_left
      have hw : 160000*(E i ∩ E k).card ≤ 1681*p := pair_cap hp he s
      linarith only [hq,hw]
    · rename_i hn
      have hil := h i hi l (hsub hl) (Ne.symm (mem_erase.mp (mem_erase.mp hl).2).1)
      have hkl := h k (mem_erase.mp hk).2 l (hsub hl) (Ne.symm (mem_erase.mp hl).1)
      have he' : 10000*(E i ∩ E k ∩ E l).card ≤ 84*p :=
        le_of_not_gt (fun hg => hn (triple_special hp he hil hkl s hg))
      linarith only [he']
  have hs : far p v R := fun x hx y hy => h x (hsub hx) y (hsub hy)
  have hu := sum_le_sum hh
  rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum,← card_filter,sum_const,nsmul_eq_mul,Nat.cast_id,hr] at hu
  exact hu.trans (by linarith only [Nat.mul_le_mul_left (337*p) (special_card hs (v i) (v k))])

theorem far_triple_upper (hp : 0 < p) (h : far p v S) (hc : S.card=11) (s : ℝ) :
    let E := grid 20 p v s
    160000*mixedTriples S S E ≤ 1404700*p + 320000*pairs S E := by
  let E := grid 20 p v s
  have hh : ∀ i ∈ S, ∀ k ∈ S.erase i,
      160000*(∑ l ∈ S, (E i ∩ E k ∩ E l).card) ≤
        12770*p+320000*(E i ∩ E k).card := by
    intro i hi k hk
    rw [triple_split E hi hk]
    linarith only [far_third_line hp h hc s hi hk]
  have ht := sum_le_sum (s:=S) (fun i hi => sum_le_sum (hh i hi))
  simp only [sum_add_distrib,← mul_sum] at ht
  have he : (∑ i ∈ S, ∑ _k ∈ S.erase i, 12770*p) = 1404700*p := by
    calc
      _ = ∑ _i ∈ S, 10*(12770*p) := by
        apply sum_congr rfl
        intro i hi
        rw [sum_const,card_erase_of_mem hi,hc]
        simp
      _ = _ := by simp [hc]; ring
  simp only [← mul_sum] at he
  rw [he] at ht
  exact ht

end GB18.Multi

