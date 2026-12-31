import OrbitApprox
import PhaseSafe

/-! Compare the ten-translate and endpoint losses with actual safe phases. -/
noncomputable section
open scoped Classical BigOperators
open PrimeBlockTools R9Corank Finset
namespace GB18.Orbit
set_option maxHeartbeats 2000000

variable {p Q g : ℕ} {A : Finset ℕ} {v : Fin 19 → ℕ}

theorem pair_budget (hQ : Q.Prime) (hg : 0<g) (hc : A.card≤11)
    (ha : ∀ i∈A, i*g<Q) :
    ∃ F : Finset ℕ, 100000*F.card ≤ 121*(104*Q+200000) ∧
      ∀ α∈range Q, α∉F → ∀ i∈A, ∀ j∈A, CleanPair g Q α i j := by
  let U := A ×ˢ A
  have hcost (x : ℕ × ℕ) (hx : x∈U) :
      ∃ F : Finset ℕ, 100000*F.card ≤ 104*Q+200000 ∧
        ∀ α∈range Q, α∉F → CleanPair g Q α x.1 x.2 :=
    pair_exception hQ hg (ha _ (mem_product.mp hx).1) (ha _ (mem_product.mp hx).2)
  choose! F hF using hcost
  refine ⟨U.biUnion F,?_,?_⟩
  · have hh : U.card ≤ 121 := by
      rw [show U=A ×ˢ A from rfl,card_product]
      exact Nat.mul_le_mul hc hc
    apply (Nat.mul_le_mul_left 100000 (card_biUnion_le (s:=U) (t:=F))).trans
    rw [mul_sum]
    have hs := sum_le_sum (s:=U) (fun x hx => (hF x hx).1)
    rw [sum_const,smul_eq_mul] at hs
    exact hs.trans (Nat.mul_le_mul_right _ hh)
  intro α hα hout i hi j hj
  have hm : (i,j)∈U := mem_product.mpr ⟨hi,hj⟩
  exact (hF _ hm).2 _ hα (fun h => hout (mem_biUnion.mpr ⟨_,hm,h⟩))

theorem orbit_phase (hg : 0<g) (hz : 0∈A) (hc : A.card≤11) (hu : A.gcd id=1)
    (hv : ∀ i, 0<v i) (hm : (univ.filter (fun i => p ∣ v i)).card = 8) :
    ∃ s : ℝ, safePhase 20 p v s ∧
      ∃ i∈A, ∀ j∈A, ∀ n : ℤ, 0.050505 ≤ |((j:ℝ)-i)*g*s-n-0.050505| := by
  let f (i : ℕ) := i*g+1000000*i
  obtain ⟨Q,S,hQ,hQ',hb,hS,hsize,hs⟩ := GB18.Phase.many_safe hv hm (g+∑ i∈A, f i)
  have hg' : g<Q := by omega
  have hcop := (hQ.coprime_iff_not_dvd.mpr (fun h => hg'.not_ge (Nat.le_of_dvd hg h))).symm
  have ha (i : ℕ) (hi : i∈A) : i*g<Q ∧ 1000000*i<Q := by
    have hh := single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) hi
    unfold f at hh hb
    omega
  let m := Q/10+1
  have hm₁ : Q<10*m := by unfold m; omega
  have hm₂ : 10*m≤Q+10 := by unfold m; omega
  obtain ⟨F,hF,hgood⟩ := pair_budget hQ hg hc (fun i hi => (ha i hi).1)
  have hcnt := packed_count hz hc hu hQ.pos hm₁ hcop
  have hsmall : (F∪packedSet A Q g m).card < S.card := by
    have := card_union_le F (packedSet A Q g m)
    omega
  obtain ⟨α,hα,hout⟩ := exists_mem_notMem_of_card_lt_card hsmall
  rw [mem_union,not_or] at hout
  have hp : ¬Packed A (scaled m (orbitIndex Q g α)) :=
    fun h => hout.2 (mem_filter.mpr ⟨hS hα,h⟩)
  exact ⟨(α:ℝ)/Q,hs _ hα,gap_or_packed hQ.pos hm₁ hm₂
    (fun i hi => (ha i hi).2) (hgood α (hS hα) hout.1) hp⟩

#check pair_budget
#print axioms pair_budget
#check orbit_phase
#print axioms orbit_phase

end GB18.Orbit
