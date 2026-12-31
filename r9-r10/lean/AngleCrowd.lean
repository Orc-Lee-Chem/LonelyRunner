import AngleMix
import AngleCount
import AngleGate
import UniformCore
noncomputable section
namespace GB18.AngleGram
open Finset Mesh
open scoped Classical ComplexConjugate Real
set_option maxHeartbeats 1400000


open PrimeBlockTools Multi
variable {I K : Type*} {N p : ℕ}

theorem mix_escape (hN : 20 ≤ N) (hp : 0 < p) (hbig : (20*N)^2 ≤ p)
    (U : Finset I) (v : I → ℕ) (J : Finset K) (a : K → ℤ)
    (hc : ∀ k ∈ U, (v k).Coprime p) (ht : probes p N U v J a)
    (hk : (41*(U.card:ℝ)-20*N)*(J.card*(41*(U.card:ℝ)-20*N)
      +41*loadCount p (20*N) U v J a) < ((J.card:ℝ)*30.5)^2)
    (s : ℝ) : ∃ j ∈ range p, ∀ i ∈ U, j ∉ arc N p s (v i) := by
  by_contra! h
  have hm : 20*N ≤ p := (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) (20*N)).trans hbig
  have hb : ∀ k ∈ U, ∀ b : ℤ, |b| < (↑(20*N:ℕ):ℤ) → (p:ℤ) ∣ b*v k → b=0 :=
    fun k hku _ => GB18.Label.unit_coeff hm (hc k hku)
  have hn : 0 < N := by omega
  let z := fun i => character p s (a i)
  let F := excess N p U v s
  have hf : ∀ t ∈ range p, 0 ≤ F t := fun t ht => nonnegative hN (h t ht)
  let w := fun i j => (p:ℝ)*(20*N)*41*incidence p (20*N) U v a i j
  have hu := norm_incidence J F z w (p:=p)
    (fun i hi j hj hij => mixed_upper hN hp U v s hb a hij (ht.1 i hi j hj hij))
    (by intro i _; simp [w,incidence])
    (fun _ _ => character_unit _ _ _)
  have hx := weighted_bound J F z hf (B:=30.5*(p:ℝ)*(20*N)) (by positivity)
    (fun i hi => mixed_lower hN hp hbig U v s hc hb J a ht hi)
  have hy := hx.trans (mul_le_mul_of_nonneg_left hu (Finset.sum_nonneg hf))
  have hw : ∑ i ∈ J, ∑ j ∈ J, w i j = (p:ℝ)*(20*N)*41*loadCount p (20*N) U v J a := by
    simp only [w,loadCount,Nat.cast_sum,Finset.mul_sum]
  rw [hw,show ∑ t ∈ range p, F t = _ from excess_sum hN hp U v s hb] at hy
  have hh := mul_lt_mul_of_pos_left hk (show 0 < ((p:ℝ)*(20*N))^2 by positivity)
  linarith only [hh,hy]

theorem multi_gate (hN : 20 ≤ N) (hp : p.Prime) (hbig : (20*N)^2 ≤ p)
    (v : Fin (N-1) → ℕ) (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 2*N/5)
    (J : Finset K) (a : K → ℤ)
    (ht : probes p N (units p v) v J a)
    (hd : 2*(units p v).card*N ≤ 29*J.card)
    (hf : 4*(units p v).card*loadCount p (20*N) (units p v) v J a ≤ 5*J.card^2) :
    lonely N v := by
  have hm' := units_card hN hm
  have hlow : 20*N≤41*(units p v).card := by omega
  have hh : 5*(units p v).card≤3*N := by omega
  have hpos : 0 < (units p v).card := by omega
  have hn : 0 < N := by omega
  have hjp : 0 < J.card := by
    have : 0 < 2*(units p v).card*N := by positivity
    omega
  have hk := count_budget (m:=((units p v).card:ℝ)) (q:=(J.card:ℝ))
    (N:=N) (C:=loadCount p (20*N) (units p v) v J a)
    (sub_nonneg.mpr (by exact_mod_cast hlow)) (by positivity) (by positivity)
    (by exact_mod_cast hh) (by positivity) (by exact_mod_cast hd) (by exact_mod_cast hf)
  by_contra hfail
  obtain ⟨s,hs⟩ := safe_phase_for_block N p hN v hv hm
  obtain ⟨j,hj,hj'⟩ := mix_escape hN hp.pos hbig (units p v) v J a
    (fun i hi => (hp.coprime_iff_not_dvd.mpr (mem_filter.mp hi).2).symm) ht hk s
  have he := shift_cover hp.pos hs (A:=units p v) (B:=∅) (union_empty _) hfail j (mem_range.mp hj)
  have hx : 0 < ((units p v).filter (fun i => j ∈ grid N p v s i)).card := by
    simpa only [hits,filter_empty,card_empty,add_zero,Nat.one_le_iff_ne_zero,
      Nat.pos_iff_ne_zero] using he
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hx
  exact hj' i (mem_filter.mp hi).1 (mem_filter.mp hi).2


#check mix_escape
#print axioms mix_escape
#check multi_gate
#print axioms multi_gate
end GB18.AngleGram
