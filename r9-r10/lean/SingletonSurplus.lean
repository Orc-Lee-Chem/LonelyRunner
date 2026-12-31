import FibreCriterion
import UniformCore

/-! Outside one separated unit, the other ten indices have tiny excess multiplicity. -/
namespace GB18.Multi
open Finset GB18.Mesh PrimeBlockTools
open scoped Classical
set_option maxHeartbeats 850000

variable {ι : Type} {p : ℕ} {A : Finset ι} {i k l : ι}

theorem outside_excess (E : ι → Finset ℕ) (hs : ∀ i, E i ⊆ range p)
    (hi : i ∈ A) (hk : k ∈ A) (hne : i ≠ k)
    (hc : ∀ j < p, 1 ≤ hits A E j + hits {l} E j) :
    p + (∑ j ∈ range p, hits A E j * hits {l} E j) + ((E i ∩ E k) \ E l).card ≤
      ∑ j ∈ range p, (hits A E j + hits {l} E j) := by
  let T := (E i ∩ E k) \ E l
  have hsub : T ⊆ range p := fun _ hj => hs i (mem_inter.mp (mem_sdiff.mp hj).1).1
  have ht (j) (hj : j ∈ range p) :
      1+hits A E j * hits {l} E j+(if j ∈ T then 1 else 0) ≤
        hits A E j + hits {l} E j := by
    by_cases hl : j ∈ E l
    · have hy : hits {l} E j = 1 := by rw [hits,card_filter,sum_singleton,ite_eq_left hl]
      simp [T,hl,hy,add_comm]
    · have hy : hits {l} E j = 0 := by rw [hits,card_filter,sum_singleton,ite_eq_right hl]
      rw [hy,mul_zero,add_zero,add_zero]
      split
      · rename_i ht
        obtain ⟨hi',hk'⟩ := mem_inter.mp (mem_sdiff.mp ht).1
        have he : 1 < hits A E j := one_lt_card.mpr
          ⟨i,mem_filter.mpr ⟨hi,hi'⟩,k,mem_filter.mpr ⟨hk,hk'⟩,hne⟩
        exact he
      · have := hc j (mem_range.mp hj)
        omega
  have hh := sum_le_sum ht
  have he : (range p).filter (fun j => j ∈ T) = T := by
    ext j
    rw [mem_filter]
    exact and_iff_right_of_imp (fun h => hsub h)
  rw [sum_add_distrib,sum_add_distrib,← card_filter,he,sum_const,card_range,
    nsmul_eq_mul,Nat.cast_id,mul_one] at hh
  exact hh

variable {v : Fin 19 → ℕ} {s : ℝ} {B : Finset (Fin 19)} {a b z : Fin 19}

theorem outside_limit (hp : p.Prime) (hm : (univ.filter (fun i => p ∣ v i)).card = 8)
    (hs : B ∪ {z} = units (N:=20) p v) (hd : Disjoint B {z})
    (hf : separated (N:=20) p v B {z})
    (hz : safePhase 20 p v s) (hl : ¬ lonely 20 v)
    (ha : a ∈ B) (hb : b ∈ B) (hne : a ≠ b) :
    200*((arc 20 p s (v a) ∩ arc 20 p s (v b)) \ arc 20 p s (v z)).card ≤ p+2200 := by
  let E := grid 20 p v s
  have hg := outside_excess (l:=z) E (grid_sub 20 p v s) ha hb hne
    (shift_cover hp.pos hz hs hl)
  obtain ⟨hc,ht⟩ := unit_cut_totals (N:=20) (by decide) hp hm hs hd s
  have hx := grid_cross (hf.floor hp (by decide) s)
  rw [card_singleton] at hc ht hx
  rw [show B.card=10 by omega] at ht hx
  change 200*((E a ∩ E b) \ E z).card ≤ p+2200
  unfold E at *
  omega

end GB18.Multi
