import SpreadBounds
import SpreadAlgebra
import EchoCount
noncomputable section
namespace GB18.Incidence
open Finset GB18.Mesh GB18.Multi GB18.Harmonic
open scoped Classical
set_option maxHeartbeats 2200000
variable {I : Type} [DecidableEq I] {U : Finset I} {N p : ℕ} {v : I → ℕ}


theorem pair_total (hN : 20≤N) (hm : 3≤U.card) (hp : 0<p) (s : ℝ) (v : I → ℕ) :
    760*(p:ℝ)*((U.card:ℝ)*(U.card-1)-pairCount N p v U) ≤
      200*(N:ℝ)^2*(∑ i ∈ U, ∑ k ∈ U.erase i, ((arc N p s (v i) ∩ arc N p s (v k)).card:ℝ)) := by
  have h := sum_le_sum (s:=U) (fun i _ =>
    sum_le_sum (s:=U.erase i) (fun k _ => pair_min hN hp s (v i) (v k)))
  simp only [← mul_sum,sum_sub_distrib] at h
  rw [pairs_const U hm,mul_one] at h
  exact h

theorem triple_total (hN : 20≤N) (hm : 3≤U.card) (hp : p.Prime)
    (hp' : (20*N)^2≤p) (hu : ∀i ∈ U, ¬p ∣ v i) (s : ℝ) :
    200*(N:ℝ)^3*triples U (fun i k l =>
      ((arc N p s (v i) ∩ arc N p s (v k) ∩ arc N p s (v l)).card:ℝ)) ≤
      (p:ℝ)*(1800*(U.card:ℝ)*(U.card-1)*(U.card-2)+
        850*N*tripleCount N p v U+425*(N:ℝ)^2*cliqueCount N p v U) := by
  have h := sum_le_sum (s:=U) (fun i hi =>
    sum_le_sum (s:=U.erase i) (fun k _ =>
      sum_le_sum (s:=(U.erase i).erase k) (fun l _ =>
        triple_max hN hp hp' (hu i hi) s (v k) (v l))))
  simp only [← mul_sum,sum_add_distrib] at h
  have ht := triples_const U hm 1800
  unfold triples at ht
  rw [ht] at h
  unfold tripleCount cliqueCount triples
  linarith only [h]

theorem sparse_escape (hN : 20≤N) (hm : 3≤U.card) (hs : 5*U.card ≤ 3*N)
    (hp : p.Prime) (hu : ∀i ∈ U, ¬p ∣ v i)
    (hb : meetsBudget N p v U) (s : ℝ) :
    ∃ j ∈ range p, ∀ i ∈ U, j ∉ arc N p s (v i) := by
  let E := fun i => arc N p s (v i)
  by_contra! hc
  have hsub : ∀ i ∈ U, E i ⊆ range p := fun _ _ => filter_subset _ _
  have h := ordered_moment hsub hc
  have hp' := budget_prime hm hp.pos hb
  have hp'' : 400*(N:ℝ)^2 ≤ p := by
    rw [show (20*N)^2 = 400*N^2 by ring] at hp'
    exact_mod_cast hp'
  have hx := sum_le_sum (s:=U) (fun i hi => single_limit hN hp (hu i hi) s)
  rw [← mul_sum,sum_const,nsmul_eq_mul] at hx
  exact scalar_escape (by exact_mod_cast hN) (by exact_mod_cast hm)
    (by exact_mod_cast hs) (by exact_mod_cast hp.pos) hp''
    (pair_nonneg _ _ _ _) hb hx (pair_total hN hm hp.pos s v)
    (triple_total hN hm hp hp' hu s) h

end GB18.Incidence
