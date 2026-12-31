import TenSpread
import OrbitExceptions
import PhaseSafe

/-! Uniform counting on a prime grid with two fixed integral drifts. -/
noncomputable section
open scoped Classical BigOperators
open PrimeBlockTools R9Corank Finset
namespace GB18.Ten
set_option maxHeartbeats 2000000


theorem signed_grid {Q : ℕ} {d : ℤ} {r : ℝ} (hQ : Q.Prime)
    (hd : d≠0) (hm : d.natAbs<Q) (hr : 0≤r) (hr' : r<1/2) (t : ℝ) :
    ∃ F : Finset ℕ, (F.card:ℝ) ≤ 2*(Q:ℝ)*r+1 ∧
      ∀ α∈range Q, α∉F → ∀ n : ℤ, r < |d*((α:ℝ)/Q)-n-t| := by
  have hp := Int.natAbs_pos.mpr hd
  have hc := (hQ.coprime_iff_not_dvd.mpr (fun h => hm.not_ge (Nat.le_of_dvd hp h))).symm
  refine Orbit.directed_grid hp hc hQ.pos ?_ hr hr' t
  have he : (d.natAbs:ℝ)=|(d:ℝ)| := by rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  rw [he]
  rcases le_total 0 (d:ℝ) with h|h
  · exact Or.inl (abs_of_nonneg h).symm
  · exact Or.inr (by rw [abs_of_nonpos h,neg_neg])

theorem pair_budget {Q : ℕ} {d : ℤ} (hQ : Q.Prime)
    (hd : d≠0) (hm : d.natAbs<Q) :
    ∃ F : Finset ℕ, 10000*F.card ≤ 2322*Q+90000 ∧
      ∀ α∈range Q, α∉F → ∀ k∈range 9, ∀ n : ℤ,
        0.0129 < |(d:ℝ)*((α:ℝ)/Q)-n-((k+1:ℝ)*0.10258-0.0129)| := by
  have hh (k : ℕ) := signed_grid hQ hd hm (r:=0.0129) (by norm_num)
    (by norm_num) ((k+1:ℝ)*0.10258-0.0129)
  choose F hF using hh
  refine ⟨(range 9).biUnion F,?_,?_⟩
  · apply (Nat.mul_le_mul_left 10000 (card_biUnion_le (s:=range 9) (t:=F))).trans
    rw [mul_sum]
    have hv (k : ℕ) : 10000*(F k).card ≤ 258*Q+10000 := by
      have h₁ : (10000:ℝ)*(F k).card ≤ 258*Q+10000 := by linarith only [(hF k).1]
      exact_mod_cast h₁
    have hs := sum_le_sum (s:=range 9) (fun k _ => hv k)
    rw [sum_const,smul_eq_mul,card_range] at hs
    exact hs.trans_eq (by ring)
  intro α ha hout k hk
  exact (hF k).2 _ ha (fun h => hout (mem_biUnion.mpr ⟨_,hk,h⟩))

theorem gap_phase {p : ℕ} {v : Fin 19 → ℕ} {A : Finset ℤ}
    (hv : ∀ i, 0<v i) (hm : (univ.filter (fun i => p ∣ v i)).card = 8)
    (hn : A.Nonempty) (hc : A.card≤10) :
    ∃ s : ℝ, safePhase 20 p v s ∧
      ∃ i∈A, ∀ j∈A, ∀ n : ℤ, 0.05129 ≤ |(j:ℝ)*s-i*s-n-0.05129| := by
  obtain ⟨a,ha⟩ := hn
  by_contra! hall
  have hh (s : ℝ) (hs : safePhase 20 p v s) : Close A (fun i => (i:ℝ)*s) := by
    intro i hi
    obtain ⟨j,hj,n,h⟩ := hall s hs i hi
    rw [abs_lt] at h
    exact ⟨j,hj,n,by linarith,by linarith⟩
  obtain ⟨Q₀,S₀,_,hq,_,_,h₀,h₁⟩ := GB18.Phase.many_safe hv hm 0
  obtain ⟨α,hα⟩ := card_pos.mp (show 0<S₀.card by omega)
  have he := (ten_spread ha hc (hh _ (h₁ α hα))).1
  obtain ⟨b,hb,hn⟩ := exists_mem_ne (show 1<A.card by omega) a
  obtain ⟨Q,S,hQ,hmin,hmax,hS,hsize,hs⟩ := GB18.Phase.many_safe hv hm (b-a).natAbs
  obtain ⟨F,hF,hgood⟩ := pair_budget hQ (sub_ne_zero.mpr hn) hmax
  obtain ⟨β,hβ,hout⟩ := exists_mem_notMem_of_card_lt_card (show F.card<S.card by omega)
  obtain ⟨k,hk,n,hbad⟩ := (ten_spread ha hc (hh _ (hs β hβ))).2 b hb hn.symm
  have hclear := hgood β (hS hβ) hout k hk n
  rw [Int.cast_sub,sub_mul] at hclear
  exact hbad.not_ge hclear.le

#check signed_grid
#print axioms signed_grid
#check pair_budget
#print axioms pair_budget
#check gap_phase
#print axioms gap_phase

end GB18.Ten
