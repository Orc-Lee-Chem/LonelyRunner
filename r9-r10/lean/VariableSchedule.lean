import VariableChain

noncomputable section
open scoped BigOperators Classical
open PrimeBlockTools R9Corank
namespace GB18.Ratio
set_option maxHeartbeats 1800000

/-- A lower bound on retained phase length for all prefixes with up to
M paired transitions, including a possible first single transition. -/
def Schedule (q r L : ℝ) (M : ℕ) : Prop :=
  ∃ W : ℕ → ℝ, W 0 = 1-2*r ∧ (∀ i, 0 < W i) ∧ (∀ i, L ≤ W i) ∧
    (∀ i, i < M → Step q r (W i) (W (i+1)))

theorem band_of_schedule {q r L : ℝ} {M : ℕ} (h : Schedule q r L M)
    (c u : ℕ → ℝ) (m : ℕ) (hm : m ≤ 2*M)
    (hc : ∀ i ≤ m, 0 < c i) (hd : ∀ i < m, q*c i ≤ c (i+1)) (n : ℤ) :
    ∃ X₀ Y₀ X Y : ℝ, c 0*X₀ + u 0 = n+r ∧ c 0*(Y₀-X₀) = 1-2*r ∧
      X₀ ≤ X ∧ Y ≤ Y₀ ∧ L ≤ c m*(Y-X) ∧ ∀ i ≤ m, Band r (c i) (u i) X Y := by
  obtain ⟨W,hw₀,hW,hl,hs⟩ := h
  obtain ⟨X₀,Y₀,hx,hy,hfirst⟩ := initial_band (c 0) (u 0) r (hc 0 (by omega)) n
  obtain ⟨X,Y,hX,hY,he,hb⟩ := variable_chain W c u X₀ Y₀ m hw₀ hW
    (fun i hi => hs i (by omega)) (hy.trans hw₀.symm) hfirst hc hd
  exact ⟨X₀,Y₀,X,Y,hx,hy,hX,hY,(hl _).trans he,hb⟩

theorem clock_of_schedule {q r L : ℝ} {M : ℕ} (h : Schedule q r L M)
    (N p w m : ℕ) (v : Fin (N-1) → ℕ) (c : ℕ → ℕ) (d : ℕ → ℤ)
    (hN : 20 ≤ N) (hp : 0 < p) (hw : w.Coprime p)
    (hv : ∀ i, 0 < v i)
    (hm : (Finset.univ.filter (fun i => p ∣ v i)).card = 2*N/5)
    (hr : 1/(N : ℝ) ≤ r) (hsize : m ≤ 2*M)
    (hc : ∀ i ≤ m, 0 < c i)
    (hd : ∀ i < m, q*(c i : ℝ) ≤ c (i+1))
    (hmax : (c m : ℝ) < L*p)
    (hf : ∀ b ∈ remaining p v, ∃ i ≤ m, Fold p w b (c i) (d i)) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1 / (N : ℝ) < rho ((v i : ℝ)*t) := by
  obtain ⟨s,hs⟩ := safe_phase_for_block N p hN v hv hm
  let C (i : ℕ) := (c i : ℝ)
  let U (i : ℕ) := (d i : ℝ)*s
  have hc' (i : ℕ) (hi : i ≤ m) : 0 < C i := by unfold C; exact_mod_cast hc i hi
  obtain ⟨_,_,X,Y,_,_,_,_,hxy,hall⟩ := band_of_schedule h C U m hsize hc' hd 0
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp
  have hwide : 1 < (p : ℝ)*(Y-X) := by
    apply (mul_lt_mul_iff_right₀ (hc' m le_rfl)).mp
    change C m < L*p at hmax
    linarith only [hmax,mul_le_mul_of_nonneg_left hxy hpos.le]
  apply wide_unit N p w v s X Y hp hw hs hwide
  intro b hb
  obtain ⟨i,hi,hb'⟩ := hf _ hb
  exact ⟨c i,d i,hb',fun t ht ht' n => hr.trans_lt (hall i hi t ht ht' n)⟩

theorem five_steps {q r A B C D E : ℝ}
    (h₀ : Step q r (1-2*r) A) (h₁ : Step q r A B) (h₂ : Step q r B C)
    (h₃ : Step q r C D) (h₄ : Step q r D E)
    (h : E ≤ 1-2*r ∧ E ≤ A ∧ E ≤ B ∧ E ≤ C ∧ E ≤ D) :
    Schedule q r E 5 := by
  let W (i : ℕ) := if i = 0 then 1-2*r else if i = 1 then A else
    if i = 2 then B else if i = 3 then C else if i = 4 then D else E
  have hmin (i : ℕ) : E ≤ W i := by
    unfold W
    split_ifs <;> first | exact h.1 | exact h.2.1 | exact h.2.2.1 | exact h.2.2.2.1 | exact h.2.2.2.2 | exact le_rfl
  refine ⟨W,by simp [W],fun i => h₄.hl.trans_le (hmin i),hmin,?_⟩
  intro i hi
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega) with rfl|rfl|rfl|rfl|rfl
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄

#check band_of_schedule
#print axioms band_of_schedule
#check clock_of_schedule
#print axioms clock_of_schedule
#check five_steps
#print axioms five_steps

end GB18.Ratio
