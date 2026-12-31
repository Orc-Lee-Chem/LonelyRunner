import R9Doubling

/- Shifted lacunary bands at ratio 37/20. Drifts remain arbitrary.
   Adapted from the R9 Band, Two, Chain, Infinite and Doubling modules. -/
noncomputable section
open scoped BigOperators Classical
open PrimeBlockTools
namespace R9Corank.Ratio
open R9Corank
set_option maxHeartbeats 1800000

theorem ratio_slice (c d u v X Y r a : ℝ)
    (hr : r = 51/1000) (ha : a = 898/1000)
    (hc : 0 < c) (hd : 37/20*c ≤ d) (hwide : 1441/1000 ≤ c*(Y-X)) :
    ∃ A B : ℝ, X ≤ A ∧ B ≤ Y ∧ d*(B-A) = 779/1000 ∧
      Band r c u A B ∧ Band r d v A B := by
  have hnr : 0 ≤ r := by linarith
  have heq : 830/1000-r = 779/1000 := by linarith
  have hd' : 0 < d := by linarith
  by_cases h : Slice r c u X Y a
  · obtain ⟨U,V,hU,hV,hUV,hb⟩ := h
    have hpos : 0 ≤ V-U := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ c*(V-U)) hc
    have hwd : 2*(830/1000) ≤ d*(V-U) := by
      linarith only [ha,hUV,mul_le_mul_of_nonneg_right hd hpos]
    obtain ⟨A,B,hA,hB,he,hb'⟩ := half_slice r d v U V (830/1000) hd' hwd
      (by linarith) hnr (by norm_num)
    exact ⟨A,B,hU.trans hA,hB.trans hV,he.trans heq,band_inside hb hA hB,hb'⟩
  obtain ⟨n,h₀,h₁⟩ := pinned r c u X Y a hc (by linarith) (by linarith) h
  let P := ((n : ℝ)-r-u)/c
  let Q := ((n : ℝ)+r-u)/c
  have hP : c*P = (n : ℝ)-r-u := by unfold P; field_simp
  have hQ : c*Q = (n : ℝ)+r-u := by unfold Q; field_simp
  have hPX : 441/1000 < c*(P-X) := by linarith only [hP,h₀,hwide,ha,hr]
  have hYQ : 441/1000 < c*(Y-Q) := by linarith only [hQ,h₁,hwide,ha,hr]
  have hXP : X < P := by
    apply (mul_lt_mul_iff_right₀ hc).mp
    linarith
  have hQY : Q < Y := by
    apply (mul_lt_mul_iff_right₀ hc).mp
    linarith
  have hPQ : P ≤ Q := by
    apply (mul_le_mul_iff_right₀ hc).mp
    linarith
  have hb₀ : Band r c u X P := by
    apply gap_band _ _ _ _ _ (n-1) hc <;> push_cast <;> linarith
  have hb₁ : Band r c u Q Y := by
    apply gap_band _ _ _ _ _ n hc <;> linarith
  by_cases hL : Slice r d v X P (779/1000)
  · obtain ⟨A,B,hA,hB,he,hb⟩ := hL
    exact ⟨A,B,hA,hB.trans (hPQ.trans hQY.le),he,band_inside hb₀ hA hB,hb⟩
  by_cases hR : Slice r d v Q Y (779/1000)
  · obtain ⟨A,B,hA,hB,he,hb⟩ := hR
    exact ⟨A,B,(hXP.le.trans hPQ).trans hA,hB,he,band_inside hb₁ hA hB,hb⟩
  have hwl : 779/1000 ≤ d*(P-X) := by
    linarith only [ha,hr,hPX,mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hXP.le)]
  have hwr : 779/1000 ≤ d*(Y-Q) := by
    linarith only [ha,hr,hYQ,mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hQY.le)]
  obtain ⟨l,hl₀,hl₁⟩ := pinned r d v X P (779/1000) hd' hwl (by linarith) hL
  obtain ⟨k,hk₀,hk₁⟩ := pinned r d v Q Y (779/1000) hd' hwr (by linarith) hR
  have hlow : (1 : ℝ) < (k : ℝ)-l := by
    have hxy := (hXP.le.trans hPQ).trans hQY.le
    linarith only [hl₁,hk₀,ha,hr,hwide,mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hxy)]
  have hratio : 13*(Q-P) ≤ (P-X)+(Y-Q) := by
    apply (mul_le_mul_iff_right₀ hc).mp
    linarith only [hP,hQ,hwide,hr]
  have hupp : (k : ℝ)-l < 2 := by
    linarith only [hl₀,hl₁,hk₀,hk₁,ha,hr,mul_le_mul_of_nonneg_left hratio hd'.le]
  have hlI : (1 : ℤ) < k-l := by exact_mod_cast hlow
  have huI : k-l < (2 : ℤ) := by exact_mod_cast hupp
  omega

theorem initial_interval (c u : ℝ) (hc : 0 < c) (n : ℤ) :
    ∃ X Y : ℝ, c*X + u = n + 51/1000 ∧ c*(Y-X) = 898/1000 ∧ Band (51/1000) c u X Y := by
  let X := ((n : ℝ)+51/1000-u)/c
  let Y := ((n : ℝ)+949/1000-u)/c
  have hx : c*X = (n : ℝ)+51/1000-u := by unfold X; field_simp
  have hy : c*Y = (n : ℝ)+949/1000-u := by unfold Y; field_simp
  refine ⟨X,Y,by linarith only [hx],by linarith only [hx,hy],
    gap_band _ _ _ _ _ n hc ?_ ?_⟩ <;> linarith

/-- Finite shifted lacunary interval theorem. The bound is independent of m.
The index m is the last index, hence the number of frequencies is m+1. -/
theorem ratio_band (c u : ℕ → ℝ) (X₀ Y₀ : ℝ) (m : ℕ)
    (hwidth : c 0 * (Y₀-X₀) = 898/1000)
    (hfirst : Band (51/1000) (c 0) (u 0) X₀ Y₀)
    (hc : ∀ i ≤ m, 0 < c i)
    (hd : ∀ i < m, 37/20*c i ≤ c (i+1)) :
    ∃ X Y : ℝ, X₀ ≤ X ∧ Y ≤ Y₀ ∧ 779/1000 ≤ c m*(Y-X) ∧
      ∀ i ≤ m, Band (51/1000) (c i) (u i) X Y := by
  induction m using Nat.twoStepInduction with
  | zero =>
    refine ⟨X₀,Y₀,le_rfl,le_rfl,by linarith,?_⟩
    intro i hi
    have : i = 0 := by omega
    rw [this]
    exact hfirst
  | one =>
    have hpos : 0 ≤ Y₀-X₀ := nonneg_of_mul_nonneg_right
      (by linarith : 0 ≤ c 0*(Y₀-X₀)) (hc 0 (by omega))
    have hwd : 2*(830/1000) ≤ c 1*(Y₀-X₀) := by
      linarith only [hwidth,mul_le_mul_of_nonneg_right (hd 0 (by omega)) hpos]
    obtain ⟨A,B,hA,hB,hAB,hb'⟩ := half_slice (51/1000) (c 1) (u 1) X₀ Y₀ (830/1000)
      (hc 1 le_rfl) hwd (by norm_num) (by norm_num) (by norm_num)
    refine ⟨A,B,hA,hB,by linarith only [hAB],?_⟩
    intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · exact band_inside hfirst hA hB
    · exact hb'
  | more m ih _ =>
    obtain ⟨X,Y,hX,hY,he,hb⟩ := ih (fun i hi => hc i (by omega)) (fun i hi => hd i (by omega))
    have hpos : 0 ≤ Y-X := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ c m*(Y-X))
      (hc m (by omega))
    have hwd : 1441/1000 ≤ c (m+1)*(Y-X) := by
      linarith only [he,mul_le_mul_of_nonneg_right (hd m (by omega)) hpos]
    obtain ⟨A,B,hA,hB,hAB,hb₁,hb₂⟩ := ratio_slice (c (m+1)) (c (m+2))
      (u (m+1)) (u (m+2)) X Y (51/1000) (898/1000) rfl rfl
      (hc (m+1) (by omega)) (hd (m+1) (by omega)) hwd
    refine ⟨A,B,hX.trans hA,hB.trans hY,hAB.ge,?_⟩
    intro i hi
    rcases (show i ≤ m ∨ i = m+1 ∨ i = m+2 by omega) with hi|rfl|rfl
    · exact band_inside (hb i hi) hA hB
    · exact hb₁
    · exact hb₂

theorem ratio_infinite (c u : ℕ → ℝ) (hc : ∀ i, 0 < c i)
    (hd : ∀ i, 37/20*c i ≤ c (i+1)) (A : ℝ) :
    ∃ t : ℝ, A < t ∧ ∀ i, (51/1000 : ℝ) ≤ rho (c i*t+u i) := by
  obtain ⟨n,hn⟩ := exists_int_gt (c 0*A+u 0)
  obtain ⟨X₀,Y₀,hx,hwidth,hfirst⟩ := initial_interval (c 0) (u 0) (hc 0) n
  have ha : A < X₀ := by
    apply (mul_lt_mul_iff_right₀ (hc 0)).mp
    linarith
  let G (i : ℕ) (k : ℤ) := {t : ℝ | (51/1000 : ℝ) ≤ |c i*t+u i-k|}
  let S (m : ℕ) := Set.Icc X₀ Y₀ ∩ ⋂ i : ℕ, ⋂ _h : i ≤ m, ⋂ k : ℤ, G i k
  have hg (i : ℕ) (k : ℤ) : IsClosed (G i k) := by
    apply isClosed_le continuous_const
    exact (((continuous_const.mul continuous_id).add continuous_const).sub continuous_const).abs
  have hs (m : ℕ) : IsClosed (S m) :=
    isClosed_Icc.inter (isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_iInter fun k => hg i k)
  have hk : IsCompact (S 0) := isCompact_Icc.of_isClosed_subset (hs 0) Set.inter_subset_left
  have hmem (t : ℝ) (m : ℕ) : t ∈ S m ↔ t ∈ Set.Icc X₀ Y₀ ∧
      ∀ i ≤ m, ∀ k : ℤ, (51/1000 : ℝ) ≤ |c i*t+u i-k| := by
    simp only [S,G,Set.mem_inter_iff,Set.mem_iInter,Set.mem_ofPred_eq]
  have hne (m : ℕ) : (S m).Nonempty := by
    obtain ⟨X,Y,hX,hY,hXY,hb⟩ := ratio_band c u X₀ Y₀ m hwidth hfirst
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

theorem ratio_unit (N p w m : ℕ) (v : Fin (N-1) → ℕ) (c : ℕ → ℕ) (q : ℕ → ℤ)
    (hN : 20 ≤ N) (hp : 0 < p) (hw : w.Coprime p)
    (hv : ∀ i, 0 < v i)
    (hm : (Finset.univ.filter (fun i => p ∣ v i)).card = 2*N/5)
    (hc : ∀ i ≤ m, 0 < c i)
    (hd : ∀ i < m, 37*c i ≤ 20*c (i+1))
    (hmax : 1000*c m < 779*p)
    (hf : ∀ b ∈ remaining p v, ∃ i ≤ m, Fold p w b (c i) (q i)) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1 / (N : ℝ) < rho ((v i : ℝ)*t) := by
  obtain ⟨s,hs⟩ := safe_phase_for_block N p hN v hv hm
  let C (i : ℕ) := (c i : ℝ)
  let U (i : ℕ) := (q i : ℝ)*s
  have hc' (i : ℕ) (hi : i ≤ m) : 0 < C i := by unfold C; exact_mod_cast hc i hi
  have hd' (i : ℕ) (hi : i < m) : 37/20*C i ≤ C (i+1) := by
    have he : 37*C i ≤ 20*C (i+1) := by unfold C; exact_mod_cast hd i hi
    linarith only [he]
  obtain ⟨X₀,Y₀,_,hwidth,hfirst⟩ := initial_interval (C 0) (U 0) (hc' 0 (Nat.zero_le _)) 0
  obtain ⟨X,Y,_,_,hxy,hall⟩ := ratio_band C U X₀ Y₀ m hwidth hfirst hc' hd'
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp
  have hmax' : 1000*C m < 779*p := by unfold C; exact_mod_cast hmax
  have hwide : 1 < (p : ℝ)*(Y-X) := by
    apply (mul_lt_mul_iff_right₀ (hc' m le_rfl)).mp
    linarith only [hmax',mul_le_mul_of_nonneg_left hxy hpos.le]
  apply wide_unit N p w v s X Y hp hw hs hwide
  intro b hb
  obtain ⟨i,hi,hb'⟩ := hf _ hb
  refine ⟨c i,q i,hb',?_⟩
  have hN' : (20 : ℝ) ≤ N := by exact_mod_cast hN
  have hr : 1/(N : ℝ) ≤ 51/1000 := by
    rw [div_le_div_iff₀ (by linarith : (0 : ℝ) < N) (by norm_num : (0 : ℝ) < 1000)]
    linarith
  exact fun t ht ht' n => hr.trans_lt (hall i hi t ht ht' n)

#check ratio_slice
#print axioms ratio_slice
#check initial_interval
#print axioms initial_interval
#check ratio_band
#print axioms ratio_band
#check ratio_infinite
#print axioms ratio_infinite
#check ratio_unit
#print axioms ratio_unit
end R9Corank.Ratio
