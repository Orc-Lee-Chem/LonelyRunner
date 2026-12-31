import MixedTriple

/-! A Bonferroni correction for the pin set, with a separate neighbourhood
for each outside vertex. All counts include the endpoints of the arcs. -/
noncomputable section
namespace GB18.Forest
open Finset GB18.Multi
open scoped Classical
set_option maxHeartbeats 1350000

variable {ι : Type} [DecidableEq ι] {N p M k : ℕ} {U A B S : Finset ι} {v : ι → ℕ}


variable {E : ι → Finset ℕ} {R : ι → Finset ι}

def edges (A : Finset ι) (R : ι → Finset ι) (E : ι → Finset ℕ) (j : ℕ) :=
  ∑ y ∈ A, hits (R y) E j * hits {y} E j

def wedges (A : Finset ι) (R : ι → Finset ι) (E : ι → Finset ℕ) (j : ℕ) :=
  ∑ y ∈ A, hits (R y) E j * (hits (R y) E j-1) * hits {y} E j

theorem first_charge (hR : ∀ y ∈ A, R y=A.erase y) (j : ℕ) (f : ℕ → ℕ) :
    (∑ y ∈ A, f (hits (R y) E j) * hits {y} E j) = f (hits A E j-1)*hits A E j := by
  conv_rhs => rhs; rw [hits,card_filter]
  rw [mul_sum]
  apply sum_congr rfl
  intro y hy
  rw [hR y hy]
  by_cases hj : j ∈ E y
  · have hm : y ∈ A.filter (fun k => j ∈ E k) := mem_filter.mpr ⟨hy,hj⟩
    simp only [hits,filter_erase,card_erase_of_mem hm]
    simp [hj,card_filter,-sum_boole]
  · simp [hj,hits]

theorem first_bound {x : ℕ} (h : 1 ≤ x) :
    3*((x-1)*x)+6 ≤ 6*x + (x-1)*(x-1-1)*x := by
  by_cases hz : x ≤ 3
  · obtain rfl | rfl | rfl : x=1 ∨ x=2 ∨ x=3 := by omega
    all_goals decide
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le (show 4≤x by omega)
  rw [hn,show 4+n-1=3+n by omega,show 3+n-1=2+n by omega]
  nlinarith [Nat.zero_le (n^3)]

theorem next_charge (B : Finset ι) (R : ι → Finset ι) (E : ι → Finset ℕ) (j : ℕ) :
    2*edges B R E j ≤ 2*hits B E j + wedges B R E j := by
  unfold edges wedges
  conv_rhs => lhs; rhs; rw [hits,card_filter]
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro y _
  let t := hits (R y) E j
  have h : 2*t ≤ 2+t*(t-1) := by
    by_cases ht : t ≤ 1
    · omega
    · nlinarith [show t-1+1=t by omega, show t≥2 by omega]
  by_cases hy : j ∈ E y
  · simpa [hits,card_filter,-sum_boole,hy,t] using h
  · simp [hits,card_filter,-sum_boole,hy]

theorem charge (hs : ∀ y ∈ B, R y ⊆ A) (hR : ∀ y ∈ A, R y=A.erase y) (j : ℕ)
    (hh : 1 ≤ hits A E j+hits B E j) :
    3*edges A R E j+6*edges B R E j+6 ≤
      6*(hits A E j+hits B E j)+wedges A R E j+3*wedges B R E j := by
  have hn := next_charge B R E j
  by_cases hx : 1 ≤ hits A E j
  · have he : edges A R E j = (hits A E j-1)*hits A E j :=
      first_charge hR j (fun x => x)
    have hw : wedges A R E j = (hits A E j-1)*(hits A E j-1-1)*hits A E j :=
      first_charge hR j (fun x => x*(x-1))
    rw [he,hw]
    linarith only [first_bound hx,hn]
  have hz : hits A E j=0 := by omega
  have h₁ : edges A R E j=0 := by
    unfold edges
    rw [show (∑ y ∈ A, hits (R y) E j * hits {y} E j) = _ from
      first_charge (E:=E) hR j (fun x => x),hz,mul_zero]
  have h₂ : edges B R E j=0 := by
    unfold edges
    apply sum_eq_zero
    intro y hy
    have hy' := card_le_card (show (R y).filter (fun x => j ∈ E x) ⊆
        A.filter (fun x => j ∈ E x) from filter_subset_filter _ (hs y hy))
    exact mul_eq_zero_of_left (Nat.eq_zero_of_le_zero (hy'.trans hz.le)) _
  omega

end GB18.Forest
