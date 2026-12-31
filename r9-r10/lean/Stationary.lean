import VariableSchedule

/- The compactness argument follows R9Corank.Ratio.ratio_infinite.
Only a common first band and arbitrarily long schedules are needed. -/
noncomputable section
open scoped BigOperators Classical
open PrimeBlockTools R9Corank
namespace GB18.Ratio
set_option maxHeartbeats 1800000

variable {q r L : ℝ}

theorem stationary_schedule (s : Step q r L L) (m : ℕ) : Schedule q r L m := by
  have hl : L ≤ 1-2*r := by linarith only [s.hshort]
  have hu := mul_le_mul_of_nonneg_left hl s.hq.le
  have hf : Step q r (1-2*r) L := by
    exact ⟨s.hq,s.hr,s.hl,s.hshort,s.htake,
      s.hwing.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hu _) s.hq.le),
      s.hlower.trans (mul_le_mul_of_nonneg_left hu s.hq.le),s.hgap.trans hu,s.hupper⟩
  let W (i : ℕ) := if i=0 then 1-2*r else L
  have hm (i : ℕ) : L ≤ W i := by unfold W; split <;> first | exact hl | exact le_rfl
  refine ⟨W,by simp [W],fun i => s.hl.trans_le (hm i),hm,?_⟩
  intro i _
  cases i with
  | zero => exact hf
  | succ i => exact s

theorem infinite_of_schedules (h : ∀ m, Schedule q r L m)
    (c u : ℕ → ℝ) (hc : ∀ i, 0 < c i)
    (hd : ∀ i, q*c i ≤ c (i+1)) (A : ℝ) :
    ∃ t : ℝ, A < t ∧ ∀ i, r ≤ rho (c i*t+u i) := by
  obtain ⟨n,hn⟩ := exists_int_gt (c 0*A+u 0-r)
  obtain ⟨X₀,Y₀,hx,hy,hfirst⟩ := initial_band (c 0) (u 0) r (hc 0) n
  have ha : A < X₀ := by
    apply (mul_lt_mul_iff_right₀ (hc 0)).mp
    linarith
  let G (i : ℕ) (k : ℤ) := {t : ℝ | r ≤ |c i*t+u i-k|}
  let S (m : ℕ) := Set.Icc X₀ Y₀ ∩ ⋂ i : ℕ, ⋂ _h : i ≤ m, ⋂ k : ℤ, G i k
  have hg (i : ℕ) (k : ℤ) : IsClosed (G i k) := by
    apply isClosed_le continuous_const
    exact (((continuous_const.mul continuous_id).add continuous_const).sub continuous_const).abs
  have hs (m : ℕ) : IsClosed (S m) :=
    isClosed_Icc.inter (isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_iInter fun k => hg i k)
  have hk : IsCompact (S 0) := isCompact_Icc.of_isClosed_subset (hs 0) Set.inter_subset_left
  have hmem (t : ℝ) (m : ℕ) : t ∈ S m ↔ t ∈ Set.Icc X₀ Y₀ ∧
      ∀ i ≤ m, ∀ k : ℤ, r ≤ |c i*t+u i-k| := by
    simp only [S,G,Set.mem_inter_iff,Set.mem_iInter,Set.mem_ofPred_eq]
  have hne (m : ℕ) : (S m).Nonempty := by
    obtain ⟨W,h₀,hW,_,hw⟩ := h m
    obtain ⟨X,Y,hX,hY,hXY,hb⟩ := variable_chain W c u X₀ Y₀ m h₀ hW
      (fun i hi => hw i (by omega)) (hy.trans h₀.symm) hfirst
      (fun i _ => hc i) (fun i _ => hd i)
    have hlt : X < Y := by
      apply (mul_lt_mul_iff_right₀ (hc m)).mp
      linarith only [hW ((m+1)/2),hXY]
    refine ⟨(X+Y)/2,(hmem _ _).mpr ⟨⟨by linarith,by linarith⟩,?_⟩⟩
    intro i hi k
    exact (hb i hi _ (by linarith) (by linarith) k).le
  have hdown (m : ℕ) : S (m+1) ⊆ S m := by
    intro t ht
    obtain ⟨h₀,h₁⟩ := (hmem _ _).mp ht
    exact (hmem _ _).mpr ⟨h₀,fun i hi => h₁ i (by omega)⟩
  obtain ⟨t,ht⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    S hdown hne hk hs
  have hh (i : ℕ) := (hmem t i).mp (Set.mem_iInter.mp ht i)
  exact ⟨t,ha.trans_le (hh 0).1.1,fun i => rho_of_all_integers ((hh i).2 i le_rfl)⟩

theorem constant051 : Step 1.8479957109397 0.051000000000001
    0.77875007421192 0.77875007421192 := by
  constructor <;> norm_num

theorem constant050 : Step 1.8462832692787 0.05000000000001
    0.78082747117538 0.78082747117538 := by
  constructor <;> norm_num

theorem infinite051 (c u : ℕ → ℝ) (hc : ∀ i, 0<c i)
    (hd : ∀ i, 1.8479957109397*c i ≤ c (i+1)) (A : ℝ) :
    ∃ t : ℝ, A<t ∧ ∀ i, 51/1000 < rho (c i*t+u i) := by
  obtain ⟨t,ht,hh⟩ := infinite_of_schedules (stationary_schedule constant051) c u hc hd A
  exact ⟨t,ht,fun i => lt_of_lt_of_le (by norm_num) (hh i)⟩

theorem infinite050 (c u : ℕ → ℝ) (hc : ∀ i, 0<c i)
    (hd : ∀ i, 1.8462832692787*c i ≤ c (i+1)) (A : ℝ) :
    ∃ t : ℝ, A<t ∧ ∀ i, 1/20 < rho (c i*t+u i) := by
  obtain ⟨t,ht,hh⟩ := infinite_of_schedules (stationary_schedule constant050) c u hc hd A
  exact ⟨t,ht,fun i => lt_of_lt_of_le (by norm_num) (hh i)⟩

#check stationary_schedule
#print axioms stationary_schedule
#check infinite_of_schedules
#print axioms infinite_of_schedules
#check constant051
#print axioms constant051
#check constant050
#print axioms constant050
#check infinite051
#print axioms infinite051
#check infinite050
#print axioms infinite050

end GB18.Ratio
