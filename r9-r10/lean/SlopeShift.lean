import JointBound

/-! Small shift forbidding simultaneous hits on each determinant fibre. -/
namespace GB18.Multi
open Finset GB18.Mesh GB18.Blend GB18.Label PrimeBlockTools
open scoped Classical
set_option maxHeartbeats 850000

variable {p u w b : ℕ} {s : ℝ} {m : ℤ}

theorem slope_missing_shift (hp : 0 < p) (hu : u.Coprime p)
    (hf : free2 p 400 u w) (hb : 0 < b) (hb' : b < 400) :
    ∃ h : ℕ, h ≤ p/4000+1 ∧
      ∀ x : ℤ, 10*|x| ≤ p → ¬ (p:ℤ) ∣ x*u-(b:ℤ)*w*h := by
  by_contra! hn
  let q := p/4000+1
  have he (i : ℕ) (hi : i ≤ q) :
      ∃ x : ℤ, 10*|x| ≤ p ∧ (p:ℤ) ∣ x*u-(b:ℤ)*w*i := hn i hi
  let y := fun i => if h : i ≤ q then (he i h).choose else 0
  have hy (i : ℕ) (hi : i ≤ q) : 10*|y i| ≤ p ∧
      (p:ℤ) ∣ y i*u-(b:ℤ)*w*i := by
    simpa only [y,dite_eq_left hi] using (he i hi).choose_spec
  have hq : 1 ≤ q := by unfold q; omega
  obtain ⟨h₁,h₁'⟩ := hy 1 hq
  have hr : 400 ≤ |y 1| := by
    by_contra! h
    have := (hf (y 1) (-(b:ℤ)) (by omega) (by rw [abs_lt]; omega)
      (by simpa [sub_eq_add_neg] using h₁')).2
    omega
  have hadd (i : ℕ) (hi : i+1 ≤ q) : y (i+1)-y i-y 1=0 := by
    obtain ⟨h₂,h₂'⟩ := hy i (by omega)
    obtain ⟨h₃,h₃'⟩ := hy (i+1) hi
    apply unit_coeff (M:=p) le_rfl hu
    · apply (abs_sub _ _).trans_lt
      have := abs_sub (y (i+1)) (y i)
      omega
    · convert dvd_sub (dvd_sub h₃' h₂') h₁' using 1
      push_cast
      ring
  have heq (i : ℕ) (hi : i ≤ q) : y i=(i:ℤ)*y 1 := by
    induction i with
    | zero =>
      obtain ⟨h₀,h₀'⟩ := hy 0 (Nat.zero_le q)
      rw [Nat.cast_zero,zero_mul]
      exact unit_coeff (M:=p) le_rfl hu (by omega) (by simpa using h₀')
    | succ i ih =>
      push_cast
      linear_combination hadd i hi + ih (by omega)
  have h := (hy q le_rfl).1
  rw [heq q le_rfl,abs_mul,abs_of_nonneg (Int.natCast_nonneg q)] at h
  have hmul := mul_le_mul_of_nonneg_left hr (Int.natCast_nonneg q)
  unfold q at *
  omega

theorem slope_crowding {h q : ℕ} {S : Finset ℕ}
    (hs : S ⊆ range q) (hn : ∀ i ∈ S, i+h ∉ S) : 2*S.card ≤ q+h := by
  let T := S.image (fun i => i+h)
  have hd : Disjoint T S := by
    apply disjoint_left.mpr
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact hn j hj
  have hc : T.card = S.card := card_image_of_injective _ (fun _ _ e => Nat.add_right_cancel e)
  have hl : T ∪ S ⊆ range (q+h) := by
    intro i hi
    apply mem_range.mpr
    rcases mem_union.mp hi with ht|ht
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
      exact Nat.add_lt_add_right (mem_range.mp (hs hj)) _
    · have := mem_range.mp (hs ht)
      omega
  have := card_le_card hl
  rw [card_union_of_disjoint hd,hc,card_range] at this
  omega

theorem slope_no_repeat (hp : 0<p) (hu : u.Coprime p)
    {h : ℕ} (hn : ∀ x : ℤ, 10*|x| ≤ p → ¬ (p:ℤ) ∣ x*u-(b:ℤ)*w*h)
    (i : ℕ) (hi : gridResidue u p (m+(b:ℤ)*i) ∈ arc 20 p s w) :
    gridResidue u p (m+(b:ℤ)*(i+h:ℕ)) ∉ arc 20 p s w := by
  intro hj
  obtain ⟨x,hx⟩ := (bad_point_iff hp).mp hi
  obtain ⟨y,hy⟩ := (bad_point_iff hp).mp hj
  apply hn (y-x) (bad_diameter hy hx)
  obtain ⟨d,hd⟩ := hx.2.1
  obtain ⟨e,he⟩ := hy.2.1
  obtain ⟨d',hd'⟩ := gridResidue_solution u p hu hp (m+(b:ℤ)*i)
  obtain ⟨e',he'⟩ := gridResidue_solution u p hu hp (m+(b:ℤ)*(i+h:ℕ))
  refine ⟨(w:ℤ)*(e'-d')+u*(d-e),?_⟩
  push_cast at he he'
  linear_combination (w:ℤ)*(he'-hd')+(u:ℤ)*(hd-he)

theorem slope_branch_bound {a : ℕ} {V r : ℤ}
    (hp : 0<p) (hu : u.Coprime p) (hc : a.Coprime b) (hb : 0<b)
    (he : (p:ℤ) ∣ (b:ℤ)*V-a*u) (hf : free2 p 400 u w) (hb' : b < 400)
    {S : Finset ℕ} (hmem : ∀ j, j ∈ S ↔ inBranch p u a b s V r j) :
    2*(S ∩ arc 20 p s w).card ≤ S.card+(p/4000+1) := by
  by_cases h : S.Nonempty
  · obtain ⟨m,q,_,hS,heq⟩ := branch_interval hp hu hc hb he h hmem
    obtain ⟨h,hh,hn⟩ := slope_missing_shift hp hu hf hb hb'
    let f := fun j : ℕ => gridResidue u p (m+(b:ℤ)*j)
    let F := (range (q+1)).filter fun j => f j ∈ arc 20 p s w
    have hs : S ∩ arc 20 p s w ⊆ F.image f := by
      intro j hj
      obtain ⟨hj,hj'⟩ := mem_inter.mp hj
      rw [heq] at hj
      obtain ⟨l,hl,rfl⟩ := mem_image.mp hj
      exact mem_image.mpr ⟨l,mem_filter.mpr ⟨hl,hj'⟩,rfl⟩
    have hle := (card_le_card hs).trans card_image_le
    have ht : 2*F.card ≤ q+1+h := by
      apply slope_crowding (filter_subset ..)
      intro i hi hj
      exact slope_no_repeat hp hu hn (m:=m) (s:=s) i (mem_filter.mp hi).2 (mem_filter.mp hj).2
    omega
  · simp only [not_nonempty_iff_eq_empty.mp h,empty_inter,card_empty]
    omega

#check slope_missing_shift
#print axioms slope_missing_shift
#check slope_crowding
#print axioms slope_crowding
#check slope_no_repeat
#print axioms slope_no_repeat
#check slope_branch_bound
#print axioms slope_branch_bound

end GB18.Multi
