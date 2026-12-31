import SparseTriples

/-! Any counterexample would require many distinct short triples. -/
namespace GB18.Multi
open Finset GB18.Mesh
open scoped Classical
set_option maxHeartbeats 850000

theorem cubic_min {N a : ℤ} (hN : 0 ≤ N) (ha : 3*N ≤ 20*a) (hb : 10*a ≤ 3*N) :
    81*N^3+8000*a^3 ≤ 4800*a^2*N := by
  have hh : 0 ≤ 27*N^2+180*N*a-400*a^2 := by
    have hu := mul_le_mul_of_nonneg_right hb (show 0 ≤ a by omega)
    linarith only [hu,sq_nonneg N,mul_nonneg hN (show 0 ≤ a by omega)]
  linarith only [mul_nonneg (sub_nonneg.mpr ha) hh]

theorem cubic_nat {N a b : ℕ} (hm : 3*N ≤ 5*(a+b+1))
    (ha : 3*N ≤ 20*a) (hb : 10*a ≤ 3*N) :
    81*N^3 ≤ 8000*a^2*(b+1) := by
  have hu : 81*N^3+8000*a^3 ≤ 4800*a^2*N := by
    exact_mod_cast cubic_min (N:=(N:ℤ)) (a:=(a:ℤ)) (by omega) (by omega) (by omega)
  linarith only [hu,Nat.mul_le_mul_left (1600*a^2) hm]

theorem short_lower {N a b R : ℕ} (hN : 20 ≤ N)
    (hm : a+b = N-1-2*N/5)
    (ha : 3*N ≤ 20*a) (hb : a ≤ b)
    (h : 11079*a^2*b+68921*a*b < (33620*N-68921)*R) :
    N^2 < 300*R := by
  have hu := cubic_nat (N:=N) (a:=a) (b:=b) (by omega) ha (by omega)
  have he := Nat.mul_le_mul_right R (show 33620*N-68921 ≤ 33620*N by omega)
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le N)
  linarith only [h,he,hu,Nat.mul_le_mul_left a hb,Nat.zero_le (a*b),Nat.zero_le (N^3)]

variable {N p : ℕ} {v : Fin (N-1) → ℕ} {A B : Finset (Fin (N-1))}

theorem exceptional_count (hN : 20 ≤ N) (hp : p.Prime) (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 2*N/5)
    (hU : A ∪ B = units p v) (hd : Disjoint A B)
    (ha : 3*N ≤ 20*A.card) (hb : A.card ≤ B.card)
    (h : separated p v A B) (hf : ¬ lonely N v) :
    N^2 < 300*shortTriples p v A B :=
  short_lower hN (unit_cut_totals hN hp hm hU hd 0).1 ha hb
    (many_short hN hp hv hm hU hd ha hb h hf)

theorem support_bound {S T : Finset (Fin (N-1))}
    (hs : ∀ i ∈ A, ∀ k ∈ A.erase i, ∀ l ∈ B,
      ¬ free3 p (20*N) (v i) (v k) (v l) → i ∈ S ∧ k ∈ S ∧ l ∈ T) :
    shortTriples p v A B ≤ S.card^2 * T.card := by
  let c := fun (U : Finset (Fin (N-1))) (i : Fin (N-1)) => if i ∈ U then 1 else 0
  have he (P U : Finset (Fin (N-1))) : ∑ i ∈ P, c U i ≤ U.card := by
    unfold c
    rw [← card_filter]
    exact card_le_card (fun _ hi => (mem_filter.mp hi).2)
  unfold shortTriples
  have h₁ : ∀ i ∈ A, ∀ k ∈ A.erase i, ∀ l ∈ B,
      (if free3 p (20*N) (v i) (v k) (v l) then 0 else 1 : ℕ) ≤ c S i*(c S k*c T l) := by
    intro i hi k hk l hl
    split
    · exact Nat.zero_le _
    · rename_i h
      obtain ⟨h₁,h₂,h₃⟩ := hs i hi k hk l hl h
      simp [c,h₁,h₂,h₃]
  calc
    _ ≤ ∑ i ∈ A, c S i * (S.card*T.card) := by
      apply sum_le_sum
      intro i hi
      have hh := Nat.mul_le_mul_right T.card (he (A.erase i) S)
      apply le_trans _ (Nat.mul_le_mul_left (c S i) hh)
      rw [sum_mul,mul_sum]
      apply sum_le_sum
      intro k hk
      apply le_trans (sum_le_sum (h₁ i hi k hk))
      rw [← mul_sum,← mul_sum]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (he B T))
    _ ≤ _ := by
      rw [← sum_mul,pow_two,mul_assoc]
      exact Nat.mul_le_mul_right _ (he A S)

theorem support_core (hN : 20 ≤ N) (hp : p.Prime) (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 2*N/5)
    (hU : A ∪ B = units p v) (hd : Disjoint A B)
    (ha : 3*N ≤ 20*A.card) (hb : A.card ≤ B.card)
    (h : separated p v A B) {S T : Finset (Fin (N-1))}
    (hs : ∀ i ∈ A, ∀ k ∈ A.erase i, ∀ l ∈ B,
      ¬ free3 p (20*N) (v i) (v k) (v l) → i ∈ S ∧ k ∈ S ∧ l ∈ T)
    (hc : 300*(S.card^2*T.card) ≤ N^2) : lonely N v := by
  by_contra hf
  exact not_lt_of_ge ((Nat.mul_le_mul_left 300 (support_bound hs)).trans hc)
    (exceptional_count hN hp hv hm hU hd ha hb h hf)

end GB18.Multi
