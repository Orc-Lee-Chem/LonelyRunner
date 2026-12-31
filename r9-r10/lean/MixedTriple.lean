import SixGrid

/-! A one-sided third moment criterion. No within-side pair estimate is assumed.
The order of the indices matters in mixedTriples. -/
namespace GB18.Multi
open Finset PrimeBlockTools
open scoped Classical
set_option maxHeartbeats 1500000

theorem triple_point {x y : ℕ} (h : 1 ≤ x+y) :
    2*(x*y)+2 ≤ 2*(x+y)+x*(x-1)*y := by
  cases x with
  | zero => simp; omega
  | succ x =>
    simp only [Nat.succ_sub_one]
    cases x with
    | zero => simp; omega
    | succ x =>
      nlinarith only [Nat.zero_le x, Nat.zero_le (x*y), Nat.zero_le (x*x*y)]

def third (p : ℕ) (X Y : ℕ → ℕ) :=
  ∑ j ∈ range p, X j * (X j - 1) * Y j

theorem triple_lower {N p a b : ℕ} {X Y : ℕ → ℕ}
    (hc : ∀ j < p, 1 ≤ X j + Y j)
    (hs : N * (∑ j ∈ range p, (X j + Y j)) ≤ (a+b)*(2*p+N))
    (ht : 19*a*b*p ≤ 5*N^2*(∑ j ∈ range p, X j * Y j)) :
    38*a*b*p+10*N^2*p ≤ 10*N*(a+b)*(2*p+N)+5*N^2*third p X Y := by
  have hh := sum_le_sum (s:=range p) (fun j hj => triple_point (hc j (mem_range.mp hj)))
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    sum_const, card_range, nsmul_eq_mul, Nat.cast_id] at hh
  unfold third
  linarith only [ht,Nat.mul_le_mul_left (10*N) hs, Nat.mul_le_mul_left (5*N^2) hh]

/-- Endpoints 3/20 and 3/10 are chosen for the explicit nonnegative factorization. -/
theorem triple_polynomial {N a : ℤ} (_hN : 0 ≤ N) (ha : 3*N ≤ 20*a) (hb : 10*a ≤ 3*N) :
    800*N^3+19*N^3+27200*N*a^2 ≤ 20000*a^3+9120*N^2*a := by
  have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb))
    (show 0 ≤ 91*N-100*a by omega)
  linarith only [h, mul_nonneg (sq_nonneg N) (show 0 ≤ a by omega)]

theorem triple_arithmetic {N p a b T : ℕ}
    (hp : 400*N < p) (hN : 0 < N)
    (hm : 5*(a+b) ≤ 3*N) (ha : 3*N ≤ 20*a) (hb : 10*a ≤ 3*N)
    (hu : 38*a*b*p+10*N^2*p ≤ 10*N*(a+b)*(2*p+N)+5*N^2*T) :
    10*a^2*b*p < N^3*T := by
  by_contra! h
  have hpoly : 800*N^3+19*N^3+27200*N*a^2 ≤ 20000*a^3+9120*N^2*a := by
    exact_mod_cast triple_polynomial (a:=(a:ℤ)) (Int.natCast_nonneg N)
      (by exact_mod_cast ha) (by exact_mod_cast hb)
  have hc : 38*N*a ≤ 20*N^2+50*a^2 := by
    linarith only [Nat.mul_le_mul_left N hb, Nat.zero_le (N^2), Nat.zero_le (a^2)]
  have he : 38*N*a*(3*N)+(20*N^2+50*a^2)*(5*(a+b)) ≤
      38*N*a*(5*(a+b))+(20*N^2+50*a^2)*(3*N) := by nlinarith only [hc,hm]
  linarith only [Nat.mul_le_mul_left N hu,h,Nat.mul_le_mul_right p hpoly,
    Nat.mul_le_mul_right p he,Nat.mul_le_mul_left (N^3) hm,
    Nat.mul_lt_mul_of_pos_left hp (show 0<N^3 by positivity), Nat.zero_le (N^4)]

variable {ι : Type} [DecidableEq ι]

def mixedTriples (A B : Finset ι) (E : ι → Finset ℕ) :=
  ∑ i ∈ A, ∑ k ∈ A.erase i, ∑ l ∈ B, (E i ∩ E k ∩ E l).card

theorem ordered_hits (A : Finset ι) (E : ι → Finset ℕ) (j : ℕ) :
    hits A E j * (hits A E j-1) =
      ∑ i ∈ A, (if j ∈ E i then 1 else 0)*hits (A.erase i) E j := by
  conv_lhs => lhs; rw [hits, card_filter]
  rw [sum_mul]
  apply sum_congr rfl
  intro i hi
  by_cases hj : j ∈ E i
  · have hm : i ∈ A.filter (fun k => j ∈ E k) := mem_filter.mpr ⟨hi,hj⟩
    simp only [hits, filter_erase, card_erase_of_mem hm]
  · simp [hj]

theorem mixed_count {p : ℕ} (A B : Finset ι) (E : ι → Finset ℕ)
    (hs : ∀ i, E i ⊆ range p) :
    third p (hits A E) (hits B E) = mixedTriples A B E := by
  unfold third mixedTriples
  simp only [ordered_hits, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp only [hits, card_filter, mul_sum]
  simp only [sum_mul]
  rw [sum_comm, sum_comm (s:=A.erase i)]
  apply sum_congr rfl
  intro l _
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  have aux : (range p).filter (fun j => j ∈ E i ∧ j ∈ E k ∧ j ∈ E l) = E i ∩ E k ∩ E l := by
    ext j
    simp only [mem_filter,mem_inter,and_assoc]
    exact and_iff_right_of_imp (fun h => hs i h.1)
  rw [← aux, card_filter]
  apply sum_congr rfl
  intro j _
  by_cases h : j ∈ E i <;> by_cases h' : j ∈ E k <;> simp [h,h']

theorem triple_exception {N p : ℕ} {A B : Finset ι} {E : ι → Finset ℕ}
    (h : 10*A.card^2*B.card*p < N^3*mixedTriples A B E) :
    ∃ i ∈ A, ∃ k ∈ A.erase i, ∃ l ∈ B, 10*p < N^3*(E i ∩ E k ∩ E l).card := by
  by_contra! ht
  apply not_le_of_gt h
  unfold mixedTriples
  rw [mul_sum]
  calc
    _ ≤ ∑ _i ∈ A, A.card * (B.card * (10*p)) := by
      apply sum_le_sum
      intro i hi
      rw [mul_sum]
      calc
        _ ≤ ∑ _k ∈ A.erase i, B.card*(10*p) := by
          apply sum_le_sum
          intro k hk
          rw [mul_sum]
          simpa using sum_le_sum (s:=B) (ht i hi k hk)
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul, Nat.cast_id]
          exact Nat.mul_le_mul_right _ (card_le_card (erase_subset _ _))
    _ = _ := by simp; ring

variable {N p : ℕ} {v : Fin (N-1) → ℕ} {s : ℝ} {A B : Finset (Fin (N-1))}

/-- If all shifts fail, at least one triple has more than 10p/N³ common bad shifts.
This also works for some cuts below N/5. -/
theorem vertical_triple (hN : 20 ≤ N) (hp : p.Prime) (hp' : 400*N^2 < p)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 2*N/5)
    (hU : A ∪ B = units p v) (hd : Disjoint A B)
    (ha : 3*N ≤ 20*A.card) (hb : A.card ≤ B.card)
    (hz : safePhase N p v s) (h : CrossFloor N p v s A B) (hf : ¬ lonely N v) :
    let E := grid N p v s
    10*A.card^2*B.card*p < N^3*mixedTriples A B E ∧
    ∃ i ∈ A, ∃ k ∈ A.erase i, ∃ l ∈ B, 10*p < N^3*(E i ∩ E k ∩ E l).card := by
  obtain ⟨hsize,ht⟩ := unit_cut_totals hN hp hm hU hd s
  have hc := shift_cover hp.pos hz hU hf
  have H := triple_arithmetic (show 400*N < p by nlinarith) (show 0<N by omega)
    (by omega) ha (by omega) (triple_lower hc ht (grid_cross h))
  rw [mixed_count A B _ (grid_sub N p v s)] at H
  exact ⟨H,triple_exception H⟩

end GB18.Multi
