import JointBound

/-! Adapted from R9 Increment10's MixedRectangle, BranchCount and JointBound.
The second bandwidth here is 20. Separation is deduced from a crossing pair,
so no three-term hypothesis about the opposite side is needed. -/
namespace GB18.DoubleStar
open Finset GB18.Mesh GB18.Multi GB18.Blend GB18.Label PrimeBlockTools
open scoped Classical
set_option maxHeartbeats 850000
variable {p M : ℕ}

section
variable {v : ℤ}
theorem rect_bound_twenty (hp : 0 < p) (hm : 2 ≤ M)
    (h : freeRect p M 20 1 v) {K : ℕ} (hk : 0 < K) (hk' : K < M)
    (x y : ℝ) {S : Finset ℕ} (hs : S ⊆ range p)
    (h₁ : ∀ j ∈ S, ∃ k : ℤ, 0 ≤ loc p 1 x j-k ∧ loc p 1 x j-k ≤ (K:ℝ)/M)
    (h₂ : ∀ j ∈ S, ∃ k : ℤ, 0 ≤ loc p v y j-k ∧ loc p v y j-k ≤ (2:ℝ)/20) :
    (S.card:ℝ) ≤ p*(3/20:ℝ)*((K+1:ℝ)/M) := by
  have ht (j) (_hj : j ∈ range p) : (if j ∈ S then (M:ℝ)^2*20^2 else 0) ≤
      major M K (loc p 1 x j)*major 20 2 (loc p v y j) := by
    split
    · rename_i he
      obtain ⟨r,hr₁,hr₂⟩ := h₁ j he
      obtain ⟨s,hs₁,hs₂⟩ := h₂ j he
      rw [← major_period M K _ (-r),← major_period 20 2 _ (-s),Int.cast_neg,Int.cast_neg]
      have h₃ : (20:ℝ)^2 ≤ major 20 2 (loc p v y j + -(s:ℝ)) := by
        have := major_inside (M:=20) (K:=2) (by decide) (by decide) (by decide)
          (x:=loc p v y j + -(s:ℝ)) (by linarith) (by push_cast; linarith)
        simpa using this
      exact mul_le_mul (major_inside hm hk' hk (by linarith) (by linarith))
        h₃ (sq_nonneg _) (major_nonneg _ _ _)
    · exact mul_nonneg (major_nonneg ..) (major_nonneg ..)
  have hc := sum_le_sum ht
  rw [sum_inter S hs,rect_two hp (by omega) (by decide) h
    (major_mean hm 1 p K x) (major_mean (by decide) v p 2 y)] at hc
  have hm₀ : (0:ℝ)<M := by positivity
  rw [← mul_div_assoc,le_div_iff₀ hm₀]
  apply le_of_mul_le_mul_left _ hm₀
  push_cast at hc
  linarith only [hc]

theorem rect_real_twenty (hp : 0 < p) (hm : 2 ≤ M) (h : freeRect p M 20 1 v)
    {L : ℝ} (hl : 0 ≤ L) (hl' : L ≤ 1/10)
    (x y : ℝ) {S : Finset ℕ} (hs : S ⊆ range p)
    (h₁ : ∀ j ∈ S, ∃ k : ℤ, 0 ≤ loc p 1 x j-k ∧ loc p 1 x j-k ≤ L)
    (h₂ : ∀ j ∈ S, ∃ k : ℤ, 0 ≤ loc p v y j-k ∧ loc p v y j-k ≤ (2:ℝ)/20) :
    (S.card:ℝ) ≤ p*(3/20:ℝ)*(L+2/M) := by
  let K := ⌊M*L⌋₊+1
  have hm₀ : (0:ℝ)<M := by positivity
  have hm' : (2:ℝ) ≤ M := by exact_mod_cast hm
  have hlow : L ≤ (K:ℝ)/M := by
    rw [le_div_iff₀ hm₀]
    unfold K
    push_cast
    linarith only [Nat.lt_floor_add_one (M*L)]
  have hup : (K:ℝ) ≤ M*L+1 := by
    unfold K
    push_cast
    linarith only [Nat.floor_le (mul_nonneg hm₀.le hl)]
  have hkm : K < M := by
    have : (K:ℝ) < M := by
      linarith only [hup,hm',mul_le_mul_of_nonneg_left hl' hm₀.le]
    exact_mod_cast this
  apply le_trans (rect_bound_twenty hp hm h (show 0<K by unfold K; omega) hkm x y hs
    (fun j hj => by obtain ⟨k,hk,hk'⟩ := h₁ j hj; exact ⟨k,hk,hk'.trans hlow⟩) h₂)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [div_le_iff₀ hm₀]
  field_simp
  linarith only [hup]

end

variable {u v w a b q : ℕ} {T m V r : ℤ} {s : ℝ}

theorem branch_count_twenty (hp : 0<p) (hu : u.Coprime p) (ht : (p:ℤ) ∣ (u:ℤ)*T-b*w)
    (hm : 2 ≤ M) (hf : freeRect p M 20 1 T) (hq : 10*q ≤ p)
    {S : Finset ℕ} (hs : S ⊆ range (q+1))
    (hh : ∀ j ∈ S, gridResidue u p (m+(b:ℤ)*j) ∈ arc 20 p s w) :
    (S.card:ℝ) ≤ (3/20:ℝ)*(q+2*p/M) := by
  have hp₀ : (0:ℝ)<p := by positivity
  have hl : (q:ℝ)/p ≤ 1/10 := by
    rw [div_le_div_iff₀ hp₀ (by norm_num)]
    have h : 10*(q:ℝ) ≤ p := by exact_mod_cast hq
    linarith
  have hs' : S ⊆ range p := fun i hi => mem_range.mpr
    (by have := mem_range.mp (hs hi); omega)
  have hc := rect_real_twenty hp hm hf (by positivity) hl 0
    (w*((gridResidue u p m+s)/p)+1/20) hs'
    (fun i hi => by
      have he : (i:ℝ) ≤ q := by exact_mod_cast (Nat.le_of_lt_succ (mem_range.mp (hs hi)))
      refine ⟨0,?_⟩
      simp only [loc,Int.cast_one,Int.cast_zero,one_mul,add_zero,sub_zero]
      exact ⟨by positivity,div_le_div_of_nonneg_right he hp₀.le⟩)
    (fun i hi => by
      rw [show (2:ℝ)/20 = 40/400 by norm_num]
      exact branch_hit hp hu ht i (hh i hi))
  convert hc using 1
  field_simp

theorem branch_total_twenty (hp : 0<p) (hu : u.Coprime p) (hc : a.Coprime b) (hb : 0<b)
    (he : (p:ℤ) ∣ (b:ℤ)*V-a*u) (ht : (p:ℤ) ∣ (u:ℤ)*T-b*w)
    (hm : 2 ≤ M) (hf : freeRect p M 20 1 T) {S : Finset ℕ}
    (hmem : ∀ j, j ∈ S ↔ inBranch p u a b s V r j) :
    ((S ∩ arc 20 p s w).card:ℝ) ≤ (3/20:ℝ)*(S.card+2*p/M) := by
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
    apply le_trans (branch_count_twenty hp hu ht hm hf hq (m:=m) (s:=s)
      (show F ⊆ range (q+1) from filter_subset ..) (fun _ hj => (mem_filter.mp hj).2))
    rw [hc]
    push_cast
    linarith
  · rw [not_nonempty_iff_eq_empty.mp h]
    simp only [empty_inter,card_empty,Nat.cast_zero,zero_add]
    positivity

theorem total_by_labels_twenty {D Z : Finset ℕ} {R : Finset ℤ} {B : ℤ → Finset ℕ} {K : ℕ}
    (hD : D=R.biUnion B) (hd : Set.PairwiseDisjoint (R: Set ℤ) B)
    (hk : R.card ≤ K) (h : ∀ r ∈ R, ((B r ∩ Z).card:ℝ) ≤ (3/20:ℝ)*((B r).card+2*p/M)) :
    ((D ∩ Z).card:ℝ) ≤ (3/20:ℝ)*(D.card+K*(2*p/M)) := by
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

theorem joint_upper_twenty (hp : 0<p) (hu : u.Coprime p) (hc : a.Coprime b) (hb : 0<b)
    {σ : ℤ} (hσ : |σ|=1) (hs : (p:ℤ) ∣ (b:ℤ)*σ*v-a*u)
    (ht : (p:ℤ) ∣ (u:ℤ)*T-b*w) (hm : 2 ≤ M) (hf : freeRect p M 20 1 T)
    (s : ℝ) :
    (((arc 20 p s u ∩ arc 20 p s v) ∩ arc 20 p s w).card:ℝ) ≤
      (3/20:ℝ)*((arc 20 p s u ∩ arc 20 p s v).card+(((a+b)/10+1:ℕ):ℝ)*(2*p/M)) := by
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
  apply total_by_labels_twenty heq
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
  · exact fun r _ => branch_total_twenty hp hu hc hb he ht hm hf (hmem r)


#check rect_bound_twenty
#print axioms rect_bound_twenty
#check rect_real_twenty
#print axioms rect_real_twenty
#check branch_count_twenty
#print axioms branch_count_twenty
#check branch_total_twenty
#print axioms branch_total_twenty
#check total_by_labels_twenty
#print axioms total_by_labels_twenty
#check joint_upper_twenty
#print axioms joint_upper_twenty

end GB18.DoubleStar
