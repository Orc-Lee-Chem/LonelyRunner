import TenSpare
import TenCounting
import TenModel

/-! Ten common residues and one exceptional centred coefficient ≥39. -/
noncomputable section
open scoped Classical BigOperators
open PrimeBlockTools R9Corank Finset
namespace GB18.Ten
set_option maxHeartbeats 2000000


variable {p w b : ℕ} {D : ℤ} {v : Fin 19 → ℕ}

theorem large_case {A : Finset ℤ} (hp : 160000 ≤ p) (hw : w.Coprime p)
    (hv : ∀ i, 0<v i) (hm : (univ.filter (fun i => p ∣ v i)).card = 8)
    (hb : 39≤b) (hbp : 2*b≤p) (hn : A.Nonempty) (hc : A.card≤10)
    (hf : ∀ c∈remaining p v, (∃ i∈A, Fold p w c 1 i) ∨ Fold p w c b D) :
    ∃ t : ℝ, 0<t ∧ ∀ i, 1/20 < rho ((v i:ℝ)*t) := by
  obtain ⟨s,hs,hgap⟩ := gap_phase hv hm hn hc
  exact lift_gap hp hw hb hbp hf hs hgap

theorem large_coefficient {e : Fin 19} (hp : 160000 ≤ p) (hw : w.Coprime p)
    (hv : ∀ i, 0<v i) (hm : (univ.filter (fun i => p ∣ v i)).card = 8)
    (he : ¬p ∣ v e) (hf : ∀ i, i≠e → ¬p ∣ v i → ∃ d : ℤ, Fold p w (v i) 1 d)
    (hb : 39≤b) (hbp : 2*b≤p) (hx : Fold p w (v e) b D) :
    ∃ t : ℝ, 0<t ∧ ∀ i, 1/20 < rho ((v i:ℝ)*t) := by
  obtain ⟨A,hn,hc,ha⟩ := drift_list hm he hf hx
  exact large_case hp hw hv hm hb hbp hn hc ha

#check large_case
#print axioms large_case
#check large_coefficient
#print axioms large_coefficient

end GB18.Ten
