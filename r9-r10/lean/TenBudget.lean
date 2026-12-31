import TenCounting
import TenClear

/-! All costs in this module are in parts per million, with an explicit
one-grid-point correction per strip. -/
noncomputable section
open scoped Classical BigOperators
open PrimeBlockTools R9Corank Finset
namespace GB18.Ten
set_option maxHeartbeats 2000000


variable {A : Finset ℤ} {b Q : ℕ} {D d : ℤ} {r t u : ℝ}

theorem shifted_strip {k : ℕ} (hQ : Q.Prime) (hd : d.natAbs<Q)
    (hr : 0≤r) (hr' : r<1/2) (hk : 2000000*r≤k) (u t : ℝ) :
    ∃ F : Finset ℕ, 1000000*F.card ≤ k*Q+1000000 ∧
      ∀ α∈range Q, α∉F → Far d ((α:ℝ)/Q+u) r t := by
  by_cases h : d=0
  · exact ⟨∅,by simp,fun _ _ _ => Or.inl h⟩
  obtain ⟨F,hF,hm⟩ := signed_grid hQ h hd hr hr' (t-d*u)
  refine ⟨F,?_,?_⟩
  · have h₁ : (1000000:ℝ)*F.card ≤ (k:ℝ)*Q+1000000 := by
      linarith only [hF,mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg Q : (0:ℝ)≤Q)]
    exact_mod_cast h₁
  intro α ha hout
  refine Or.inr (fun n => ?_)
  convert hm _ ha hout n using 2
  ring

theorem collect_strips {ι : Type} {k : ℕ} {U : Finset ι} (P : ι → ℕ → Prop)
    (ht : ∀ i∈U, ∃ F : Finset ℕ, 1000000*F.card ≤ k*Q+1000000 ∧
      ∀ α∈range Q, α∉F → P i α) :
    ∃ F : Finset ℕ, 1000000*F.card ≤ U.card*(k*Q+1000000) ∧
      ∀ α∈range Q, α∉F → ∀ i∈U, P i α := by
  choose! F hF using ht
  refine ⟨U.biUnion F,?_,?_⟩
  · apply (Nat.mul_le_mul_left 1000000 (card_biUnion_le (s:=U) (t:=F))).trans
    rw [mul_sum]
    have hs := sum_le_sum (s:=U) (fun i hi => (hF i hi).1)
    rw [sum_const,smul_eq_mul] at hs
    exact hs
  intro α hα hout i hi
  exact (hF i hi).2 _ hα (fun h => hout (mem_biUnion.mpr ⟨_,hi,h⟩))

def cap (A : Finset ℤ) (b : ℕ) (D : ℤ) : ℕ :=
  (∑ x∈A ×ˢ A, (x.2-x.1).natAbs) + ∑ a∈A, ((b:ℤ)*a-D).natAbs

theorem clean_budget (hQ : Q.Prime) (hc : A.card≤10) (hb : 2≤b) (hu : b≤38)
    (hcap : cap A b D<Q) (u : ℝ) :
    ∃ F : Finset ℕ, 1000000*F.card ≤ 6880*Q+120000000 ∧
      ∀ α∈range Q, α∉F → Clear A b D ((α:ℝ)/Q+u) := by
  let U := A ×ˢ A
  have hm (x : ℤ × ℤ) (hx : x∈U) : (x.2-x.1).natAbs<Q := by
    have hh := single_le_sum (s:=U) (f:=fun y => (y.2-y.1).natAbs)
      (fun _ _ => Nat.zero_le _) hx
    unfold cap at hcap
    unfold U at hh
    omega
  have hn (a : ℤ) (ha : a∈A) : ((b:ℤ)*a-D).natAbs<Q := by
    have hh := single_le_sum (f:=fun y => ((b:ℤ)*y-D).natAbs)
      (fun _ _ => Nat.zero_le _) ha
    unfold cap at hcap
    omega
  have hbr : (b:ℝ)≤38 := by exact_mod_cast hu
  have hr : 0≤0.000004*(b:ℝ) := by positivity
  have hr' : 0.000004*(b:ℝ)<1/2 := by linarith
  have hk : 2000000*(0.000004*(b:ℝ))≤(↑(304:ℕ):ℝ) := by push_cast; linarith
  obtain ⟨F,hF,hf⟩ := collect_strips (U:=U) (Q:=Q) (k:=8)
    (fun x α => Far (x.2-x.1) ((α:ℝ)/Q+u) 0.000004 0.100004)
    (fun x hx => shifted_strip hQ (hm x hx) (by norm_num) (by norm_num)
      (by norm_num) u _)
  have cross (t : ℝ) := collect_strips (U:=A) (Q:=Q) (k:=304)
    (fun a α => Far ((b:ℤ)*a-D) ((α:ℝ)/Q+u) (0.000004*b) t)
    (fun a ha => shifted_strip hQ (hn a ha) hr hr' hk u t)
  obtain ⟨G,hG,hg⟩ := cross (-crossCenter b)
  obtain ⟨H,hH,hh⟩ := cross (crossCenter b)
  refine ⟨F∪G∪H,?_,?_⟩
  · have hu₀ : U.card≤100 := by
      unfold U
      rw [card_product]
      exact Nat.mul_le_mul hc hc
    have h₁ := hF.trans (Nat.mul_le_mul_right _ hu₀)
    have h₂ := hG.trans (Nat.mul_le_mul_right _ hc)
    have h₃ := hH.trans (Nat.mul_le_mul_right _ hc)
    have := card_union_le F G
    have := card_union_le (F∪G) H
    omega
  intro α ha hout
  simp only [mem_union,not_or] at hout
  exact clear_of_far hb hu (fun a h₁ c h₂ =>
    hf α ha hout.1.1 (a,c) (mem_product.mpr ⟨h₁,h₂⟩)) (hg α ha hout.1.2) (hh α ha hout.2)

#check shifted_strip
#print axioms shifted_strip
#check collect_strips
#print axioms collect_strips
#check cap
#print axioms cap
#check clean_budget
#print axioms clean_budget

end GB18.Ten
