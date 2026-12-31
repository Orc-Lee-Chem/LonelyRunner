import JointProgression

/-! A discrete triple-intersection bound. Using full progressions removes
the discretisation error from replacing pair areas by integrals. -/
namespace GB18.Multi
open Finset GB18.Mesh GB18.Blend GB18.Label PrimeBlockTools
open scoped Classical
set_option maxHeartbeats 850000
variable {p : ℕ}


variable {u v w a b M : ℕ} {T V r : ℤ} {s : ℝ}

theorem labels_card {R : Finset ℤ}
    (h : ∀ r ∈ R, ∀ r' ∈ R, 10*|r-r'| ≤ (a:ℤ)+b) :
    R.card ≤ (a+b)/10+1 := by
  by_cases hr : R.Nonempty
  · let l := R.min' hr
    let t := R.max' hr
    have hs : R ⊆ Icc l t := fun i hi => mem_Icc.mpr ⟨min'_le _ _ hi,le_max' _ _ hi⟩
    have hl : l ∈ R := min'_mem _ hr
    have ht : t ∈ R := max'_mem _ hr
    have hc := card_le_card hs
    have he := Int.card_Icc_of_le l t (show l ≤ t+1 by have := (mem_Icc.mp (hs hl)).2; omega)
    have hd := h t ht l hl
    rw [abs_of_nonneg (sub_nonneg.mpr (mem_Icc.mp (hs ht)).1)] at hd
    omega
  · simp [not_nonempty_iff_eq_empty.mp hr]

theorem branch_total (hp : 0<p) (hu : u.Coprime p) (hc : a.Coprime b) (hb : 0<b)
    (he : (p:ℤ) ∣ (b:ℤ)*V-a*u) (ht : (p:ℤ) ∣ (u:ℤ)*T-b*w)
    (hm : 2 ≤ M) (hf : freeRect p M 400 1 T) {S : Finset ℕ}
    (hmem : ∀ j, j ∈ S ↔ inBranch p u a b s V r j) :
    ((S ∩ arc 20 p s w).card:ℝ) ≤ (41/400:ℝ)*(S.card+2*p/M) := by
  by_cases h : S.Nonempty
  · obtain ⟨m,q,hq,hc,heq⟩ := branch_interval hp hu hc hb he h hmem
    let f := fun j : ℕ => gridResidue u p (m+(b:ℤ)*j)
    let F := (range (q+1)).filter fun j => f j ∈ arc 20 p s w
    have hs : S ∩ arc 20 p s w ⊆ F.image f := by
      intro j hj
      obtain ⟨hj,hj'⟩ := mem_inter.mp hj
      rw [heq] at hj
      obtain ⟨l,hl,rfl⟩ := mem_image.mp hj
      exact mem_image.mpr ⟨l,mem_filter.mpr ⟨hl,hj'⟩,rfl⟩
    have hle : ((S ∩ arc 20 p s w).card:ℝ) ≤ F.card := by
      exact_mod_cast (card_le_card hs).trans card_image_le
    apply le_trans hle
    apply le_trans (branch_count hp hu ht hm hf hq (m:=m) (s:=s)
      (show F ⊆ range (q+1) from filter_subset ..) (fun _ hj => (mem_filter.mp hj).2))
    rw [hc]
    push_cast
    linarith
  · rw [not_nonempty_iff_eq_empty.mp h]
    simp only [empty_inter,card_empty,Nat.cast_zero,zero_add]
    positivity

theorem total_by_labels {D Z : Finset ℕ} {R : Finset ℤ} {B : ℤ → Finset ℕ} {K : ℕ}
    (hD : D=R.biUnion B) (hd : Set.PairwiseDisjoint (R: Set ℤ) B)
    (hk : R.card ≤ K) (h : ∀ r ∈ R, ((B r ∩ Z).card:ℝ) ≤ (41/400:ℝ)*((B r).card+2*p/M)) :
    ((D ∩ Z).card:ℝ) ≤ (41/400:ℝ)*(D.card+K*(2*p/M)) := by
  have hs : D ∩ Z ⊆ R.biUnion (fun r => B r ∩ Z) := by
    intro j hj
    obtain ⟨hj,hj'⟩ := mem_inter.mp hj
    rw [hD] at hj
    obtain ⟨r,hr,hb⟩ := mem_biUnion.mp hj
    exact mem_biUnion.mpr ⟨r,hr,mem_inter.mpr ⟨hb,hj'⟩⟩
  have he : (D.card:ℝ)=∑ r ∈ R, ((B r).card:ℝ) := by
    rw [hD,card_biUnion hd,Nat.cast_sum]
  have ht : ((D ∩ Z).card:ℝ) ≤ ∑ r ∈ R, ((B r ∩ Z).card:ℝ) := by
    exact_mod_cast (card_le_card hs).trans card_biUnion_le
  apply le_trans (ht.trans (sum_le_sum h))
  rw [← mul_sum,sum_add_distrib,← he,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity)) _) (by norm_num)

theorem joint_upper (hp : 0<p) (hu : u.Coprime p) (hc : a.Coprime b) (hb : 0<b)
    {σ : ℤ} (hσ : |σ|=1) (hs : (p:ℤ) ∣ (b:ℤ)*σ*v-a*u)
    (ht : (p:ℤ) ∣ (u:ℤ)*T-b*w) (hm : 2 ≤ M) (hf : freeRect p M 400 1 T)
    (s : ℝ) :
    (((arc 20 p s u ∩ arc 20 p s v) ∩ arc 20 p s w).card:ℝ) ≤
      (41/400:ℝ)*((arc 20 p s u ∩ arc 20 p s v).card+(((a+b)/10+1:ℕ):ℝ)*(2*p/M)) := by
  let V := σ*v
  let D := arc 20 p s u ∩ arc 20 p s v
  let B := fun r : ℤ => (range p).filter (inBranch p u a b s V r)
  have he : (p:ℤ) ∣ (b:ℤ)*V-a*u := by simpa [V,mul_assoc] using hs
  have hmem (r : ℤ) (j : ℕ) : j ∈ B r ↔ inBranch p u a b s V r j := by
    constructor
    · exact fun h => (mem_filter.mp h).2
    · rintro h
      obtain ⟨x,y,hx,hy,hr⟩ := h
      exact mem_filter.mpr ⟨mem_range.mpr hx.1,x,y,hx,hy,hr⟩
  have hex (j) (hj : j ∈ D) : ∃ r, j ∈ B r := by
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hj
    obtain ⟨x,hx⟩ := (bad_point_iff hp).mp h₁
    obtain ⟨y,hy⟩ := (signed_bad_iff hp hσ).mp h₂
    obtain ⟨r,hr⟩ := pair_label he hx hy
    exact ⟨r,(hmem _ _).mpr ⟨x,y,hx,hy,hr⟩⟩
  let f := fun j => if h : j ∈ D then (hex j h).choose else 0
  let R := D.image f
  have hr (r) (h : r ∈ R) : (B r).Nonempty := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact ⟨j,by simpa only [f,dite_eq_left hj] using (hex j hj).choose_spec⟩
  have heq : D=R.biUnion B := by
    ext j
    constructor
    · intro hj
      exact mem_biUnion.mpr ⟨f j,mem_image_of_mem _ hj,by
        simpa only [f,dite_eq_left hj] using (hex j hj).choose_spec⟩
    · intro hj
      obtain ⟨r,_,hb⟩ := mem_biUnion.mp hj
      obtain ⟨x,y,hx,hy,_⟩ := (hmem _ _).mp hb
      exact mem_inter.mpr ⟨(bad_point_iff hp).mpr ⟨x,hx⟩,(signed_bad_iff hp hσ).mpr ⟨y,hy⟩⟩
  apply total_by_labels heq
  · intro r _ r' _ hne
    apply disjoint_left.mpr
    intro j hj hj'
    obtain ⟨x,y,hx,hy,h⟩ := (hmem _ _).mp hj
    obtain ⟨x',y',hx',hy',h'⟩ := (hmem _ _).mp hj'
    rw [bad_unique hx' hx,bad_unique hy' hy,h] at h'
    exact hne (mul_left_cancel₀ (show (p:ℤ)≠0 by omega) h')
  · apply labels_card
    intro r hr₁ t ht₁
    obtain ⟨j,hj⟩ := hr _ hr₁
    obtain ⟨k,hk⟩ := hr _ ht₁
    obtain ⟨x,y,hx,hy,h⟩ := (hmem _ _).mp hj
    obtain ⟨x',y',hx',hy',h'⟩ := (hmem _ _).mp hk
    exact label_span hp hx hy hx' hy' h h'
  · exact fun r _ => branch_total hp hu hc hb he ht hm hf (hmem r)

theorem rank_two_joint {v : Fin 19 → ℕ}
    (hp : p.Prime) (hp' : 400 ≤ p) (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 8)
    (hd : 2 ≤ sparseCorank (N:=20) p 400 3 v) (hl : ¬ lonely 20 v) :
    sparseCorank (N:=20) p 400 3 v = 2 ∧
      ∃ z, loneColumn p v z ∧ 160000 ≤ p ∧ ∃ o ∈ (units (N:=20) p v).erase z,
        ∃ e : Fin 19, ∀ i ∈ ((units (N:=20) p v).erase z).erase o,
          ∃ (a b : ℕ) (σ d : ℤ), 0<a ∧ a ≤ b ∧ b ≤ 49 ∧ (i ≠ e → b ≤ 29) ∧
            a.Coprime b ∧ |σ|=1 ∧ (b:ℤ)*σ*v i=(a:ℤ)*v o+p*d ∧
            ∀ s : ℝ, (((arc 20 p s (v o) ∩ arc 20 p s (v i)) ∩ arc 20 p s (v z)).card:ℝ) ≤
              (41/400:ℝ)*((arc 20 p s (v o) ∩ arc 20 p s (v i)).card+
                (((a+b)/10+1:ℕ):ℝ)*(2*p/branchWidth a b)) := by
  obtain ⟨he,z,hz,hp₀,o,ho,e,hs⟩ := rank_two_slopes hp hp' hv hm hd hl
  have hu := (hp.coprime_iff_not_dvd.mpr (mem_filter.mp (mem_erase.mp ho).2).2).symm
  refine ⟨he,z,hz,hp₀,o,ho,e,?_⟩
  intro i hi
  obtain ⟨a,b,σ,d,T,ha,hab,hb,he',hc,hσ,hv',ht,hf⟩ := hs i hi
  have hbw := branch_bounds (a:=a) (b:=b) (by omega) (by omega)
  exact ⟨a,b,σ,d,ha,hab,hb,he',hc,hσ,hv',
    joint_upper hp.pos hu hc (by omega) hσ ⟨d,by omega⟩ ht (by omega) hf⟩

end GB18.Multi
