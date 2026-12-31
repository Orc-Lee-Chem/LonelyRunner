import CellPlan
import PhaseSafe

noncomputable section
open scoped Classical BigOperators
open PrimeBlockTools R9Corank Finset
namespace GB18.Drift
set_option maxHeartbeats 2000000

def Certified (M R : ℕ) (A : List ℕ) (xs : Cells) : Prop :=
  0 < M ∧ R ≤ M ∧ checkCells A M R 0 xs = true ∧
    1000*loss A 0 xs < 233*M ∧ xs.length ≤ 1000

theorem viable_phase {p D M R : ℕ} {v : Fin 19 → ℕ} {A : List ℕ} {xs : Cells}
    (h : Certified M R A xs) (hd : 0 < D)
    (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 8) :
    ∃ s : ℝ, safePhase 20 p v s ∧ Vacant A (R/(M:ℝ)/2) (D*s) := by
  obtain ⟨hM,hr,ht,hbudget,hlen⟩ := h
  obtain ⟨Q,S,hQ,hQ',hq,hS,hsize,hs⟩ := GB18.Phase.many_safe hv hm D
  have hcop := (hQ.coprime_iff_not_dvd.mpr (fun h => hq.not_ge (Nat.le_of_dvd hd h))).symm
  obtain ⟨F,hF,hgood⟩ := plan_cost hM hr hd hQ.pos hcop xs 0 ht
  have hsmall : F.card < S.card := by
    have hR : (1000:ℝ)*(loss A 0 xs) < 233*M := by exact_mod_cast hbudget
    have hQ₁ : (0:ℝ) < Q := by exact_mod_cast hQ.pos
    have hlen' : (1000:ℝ)*xs.length ≤ Q := by exact_mod_cast (show 1000*xs.length ≤ Q by omega)
    have hsize' : (234:ℝ)*Q ≤ 1000*S.card := by exact_mod_cast hsize
    have hM' : (0:ℝ)<M := by exact_mod_cast hM
    have hlt : (F.card:ℝ) < S.card := by
      apply (mul_lt_mul_iff_left₀ hM').mp
      linarith only [hF,mul_lt_mul_of_pos_left hR hQ₁,mul_le_mul_of_nonneg_right hlen' hM'.le,
        mul_le_mul_of_nonneg_right hsize' hM'.le]
    exact_mod_cast hlt
  obtain ⟨α,hα,hout⟩ := exists_mem_notMem_of_card_lt_card hsmall
  exact ⟨_,hs _ hα,hgood _ (hS hα) hout
    (by rw [Nat.cast_zero]; exact mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _))⟩

theorem plan_twenty {p w D M R : ℕ} {d₀ : ℤ} {v : Fin 19 → ℕ} {A : List ℕ} {xs : Cells}
    (h : Certified M R A xs) (hp : 0 < p) (hwide : M*(p+10) < 10*R*p)
    (hw : w.Coprime p) (hD : 0 < D) (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 8)
    (hf : ∀ b ∈ remaining p v, ∃ i ∈ A, Fold p w b 1 (d₀+i*(D:ℤ))) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1/20 < rho ((v i:ℝ)*t) := by
  obtain ⟨s,hs,a,hgap⟩ := viable_phase h hD hv hm
  let r := R/(M:ℝ)/2
  let C := -r - ((d₀:ℝ)+a*(D:ℝ))*s
  let X := C-(r-1/20)
  let Y := C+(r-1/20)
  have hrad : 1 < (p:ℝ)*(Y-X) := by
    have hM : (0:ℝ)<M := by exact_mod_cast h.1
    have hh : (M:ℝ)*(p+10)<10*R*p := by exact_mod_cast hwide
    have he : Y-X=R/(M:ℝ)-1/10 := by unfold Y X r; ring
    rw [he]
    field_simp
    linarith only [hh]
  have horbit : ∀ b ∈ remaining p v, ∃ c : ℕ, ∃ q : ℤ,
      Fold p w b c q ∧ Band (1/20) c (q*s) X Y := by
    intro b hb
    obtain ⟨i,hi,hfold⟩ := hf b hb
    refine ⟨1,d₀+i*(D:ℤ),hfold,?_⟩
    intro t ht ht' n
    push_cast
    unfold X C r at ht
    unfold Y C r at ht'
    rcases le_abs.mp (hgap i hi n) with h|h
    · apply lt_of_lt_of_le _ (le_abs_self _)
      linarith only [ht,h]
    · apply lt_of_lt_of_le _ (neg_le_abs _)
      linarith only [ht',h]
  have h₁ : (1:ℝ)/(↑(20:ℕ):ℝ) = 1/20 := by norm_num
  simp only [← h₁] at horbit ⊢
  exact wide_unit 20 p w v s X Y hp hw hs hrad horbit

#check viable_phase
#print axioms viable_phase
#check plan_twenty
#print axioms plan_twenty

end GB18.Drift
