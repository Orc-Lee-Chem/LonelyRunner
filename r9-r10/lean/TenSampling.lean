import TenSafe
import TenTour

/-! The same arbitrarily large prime grid supplies many clean tours
after every nonnegative translation, if the original clock fails. -/
noncomputable section
open scoped Classical BigOperators
open PrimeBlockTools R9Corank Finset
namespace GB18.Ten
set_option maxHeartbeats 2000000


variable {A : Finset ℤ} {p w b : ℕ} {D : ℤ} {v : Fin 19 → ℕ}

def Frequent (P : ℝ → Prop) : Prop :=
  ∀ M : ℕ, ∃ Q : ℕ, Q.Prime ∧ 1000000 ≤ Q ∧ M<Q ∧ ∀ u : ℝ, 0≤u →
    ∃ S : Finset ℕ, S⊆range Q ∧ 225*Q ≤ 1000*S.card ∧
      ∀ α∈S, P ((α:ℝ)/Q+u)

def Dense (A : Finset ℤ) (b : ℕ) (D : ℤ) : Prop :=
  Frequent (fun s => Nonempty (Tour A b D s))

theorem frequent_tours (hp : 160000 ≤ p) (hw : w.Coprime p)
    (hv : ∀ i, 0<v i) (hm : (univ.filter (fun i => p ∣ v i)).card = 8)
    (hb : 2≤b) (hu : b≤38) (hn : A.Nonempty) (hc : A.card≤10)
    (hf : ∀ c∈remaining p v, (∃ i∈A, Fold p w c 1 i) ∨ Fold p w c b D)
    (hfail : ¬ ∃ t : ℝ, 0<t ∧ ∀ i, 1/20 < rho ((v i:ℝ)*t)) :
    Dense A b D := by
  intro M
  obtain ⟨Q,T,hQ,hmin,hmax,hT,hsize,hd,ht⟩ := robust_grid hv hm (M+cap A b D)
  refine ⟨Q,hQ,hmin,by omega,?_⟩
  intro u hu'
  obtain ⟨S,hS,hs,hsafe⟩ := translated_robust hQ.pos hT hd ht u hu'
  obtain ⟨F,hF,hclear⟩ := clean_budget (D:=D) hQ hc hb hu (by omega) u
  refine ⟨S \ F,sdiff_subset.trans hS,?_,?_⟩
  · have := le_card_sdiff F S
    omega
  intro α hα
  obtain ⟨ha,hout⟩ := mem_sdiff.mp hα
  exact tour_exists hn hc hb hu
    (forward_cover hp hw (by omega) hf (hsafe _ ha) hfail)
    (hclear α (hS ha) hout)

theorem frequent_witness {P : ℝ → Prop} (h : Frequent P) : ∃ s, P s := by
  obtain ⟨Q,_,hmin,_,hs⟩ := h 0
  obtain ⟨S,_,hsize,hgood⟩ := hs 0 le_rfl
  obtain ⟨α,ha⟩ := card_pos.mp (show 0<S.card by omega)
  exact ⟨_,hgood α ha⟩

theorem frequent_avoids {P : ℝ → Prop} (h : Frequent P)
    {d : ℤ} (hd : d≠0) (t : ℝ) :
    ∃ s : ℝ, P s ∧ ∀ n : ℤ, 0.112 < |d*s-n-t| := by
  obtain ⟨Q,hQ,hmin,hmax,hs⟩ := h d.natAbs
  obtain ⟨S,hS,hsize,hgood⟩ := hs 0 le_rfl
  obtain ⟨F,hF,hout⟩ := shifted_strip (k:=224000) (d:=d) (r:=0.112)
    hQ hmax (by norm_num) (by norm_num) (by norm_num) 0 t
  obtain ⟨α,ha,hne⟩ := exists_mem_notMem_of_card_lt_card (show F.card<S.card by omega)
  exact ⟨_,hgood α ha,(hout α (hS ha) hne).resolve_left hd⟩

#check Frequent
#print axioms Frequent
#check Dense
#print axioms Dense
#check frequent_tours
#print axioms frequent_tours
#check frequent_witness
#print axioms frequent_witness
#check frequent_avoids
#print axioms frequent_avoids

end GB18.Ten
