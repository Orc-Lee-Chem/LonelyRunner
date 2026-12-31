import R9Chain
import Mathlib.Topology.Instances.Real.Lemmas

/- The R9 auxiliary-grid argument.  The integer drift q is retained throughout. -/
noncomputable section
open scoped BigOperators Classical
open PrimeBlockTools
namespace R9Corank

/-- Infinitely many arbitrary shifted positive real frequencies. The time
can be taken above any prescribed lower bound. -/
theorem doubling_infinite (c u : ℕ → ℝ) (hc : ∀ i, 0 < c i)
    (hd : ∀ i, 2*c i ≤ c (i+1)) (A : ℝ) :
    ∃ t : ℝ, A < t ∧ ∀ i, (5/49 : ℝ) ≤ rho (c i*t+u i) := by
  obtain ⟨n,hn⟩ := exists_int_gt (c 0*A+u 0)
  obtain ⟨X₀,Y₀,hx,hwidth,hfirst⟩ := first_band (c 0) (u 0) (hc 0) n
  have ha : A < X₀ := by
    apply (mul_lt_mul_iff_right₀ (hc 0)).mp
    linarith
  let G (i : ℕ) (k : ℤ) := {t : ℝ | (5/49 : ℝ) ≤ |c i*t+u i-k|}
  let S (m : ℕ) := Set.Icc X₀ Y₀ ∩ ⋂ i : ℕ, ⋂ _h : i ≤ m, ⋂ k : ℤ, G i k
  have hg (i : ℕ) (k : ℤ) : IsClosed (G i k) := by
    apply isClosed_le continuous_const
    exact (((continuous_const.mul continuous_id).add continuous_const).sub continuous_const).abs
  have hs (m : ℕ) : IsClosed (S m) :=
    isClosed_Icc.inter (isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_iInter fun k => hg i k)
  have hk : IsCompact (S 0) := isCompact_Icc.of_isClosed_subset (hs 0) Set.inter_subset_left
  have hmem (t : ℝ) (m : ℕ) : t ∈ S m ↔ t ∈ Set.Icc X₀ Y₀ ∧
      ∀ i ≤ m, ∀ k : ℤ, (5/49 : ℝ) ≤ |c i*t+u i-k| := by
    simp only [S,G,Set.mem_inter_iff,Set.mem_iInter,Set.mem_ofPred_eq]
  have hne (m : ℕ) : (S m).Nonempty := by
    obtain ⟨X,Y,hX,hY,hXY,hb⟩ := doubling_band c u X₀ Y₀ m hwidth hfirst
      (fun i _ => hc i) (fun i _ => hd i)
    have hlt : X < Y := by
      apply (mul_lt_mul_iff_right₀ (hc m)).mp
      linarith
    refine ⟨(X+Y)/2,(hmem _ _).mpr ⟨⟨by linarith, by linarith⟩,?_⟩⟩
    intro i hi k
    exact (hb i hi _ (by linarith) (by linarith) k).le
  have hdown (m : ℕ) : S (m+1) ⊆ S m := by
    intro t ht
    obtain ⟨h₀,h₁⟩ := (hmem _ _).mp ht
    exact (hmem _ _).mpr ⟨h₀,fun i hi => h₁ i (by omega)⟩
  obtain ⟨t,ht⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    S hdown hne hk hs
  have h (i : ℕ) := (hmem t i).mp (Set.mem_iInter.mp ht i)
  exact ⟨t,ha.trans_le (h 0).1.1,fun i => rho_of_all_integers ((h i).2 i le_rfl)⟩

#print axioms doubling_infinite
end R9Corank
