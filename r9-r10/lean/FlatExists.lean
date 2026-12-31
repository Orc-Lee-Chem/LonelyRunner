import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-! A dimension bound guaranteeing a flat of intermediate cardinality. -/
noncomputable section
namespace GB18.Label
open Finset Module
open scoped Classical
set_option maxHeartbeats 800000

variable {ι : Type} {U A : Finset ι} {V : Submodule ℚ (ι → ℚ)}

def zeroOn (A : Finset ι) (f : ι → ℚ) : Prop := ∀ i ∈ A, f i = 0

def hull (U : Finset ι) (V : Submodule ℚ (ι → ℚ)) (A : Finset ι) :=
  U.filter (fun i => ∀ f ∈ V, zeroOn A f → f i = 0)

def flat (U : Finset ι) (V : Submodule ℚ (ι → ℚ)) (A : Finset ι) : Prop :=
  A ⊆ U ∧ ∀ i ∈ U, i ∉ A → ∃ f ∈ V, zeroOn A f ∧ f i ≠ 0

theorem mem_hull {x : ι} :
    x ∈ hull U V A ↔ x ∈ U ∧ ∀ f ∈ V, zeroOn A f → f x = 0 := by
  simp only [hull,mem_filter]

theorem hull_flat (U : Finset ι) (V : Submodule ℚ (ι → ℚ)) (A : Finset ι) :
    flat U V (hull U V A) := by
  refine ⟨filter_subset _ _,?_⟩
  intro i hi hn
  have ht : ¬ ∀ f ∈ V, zeroOn A f → f i = 0 := fun h => hn (mem_hull.mpr ⟨hi,h⟩)
  push Not at ht
  obtain ⟨f,hf,hz,hi'⟩ := ht
  exact ⟨f,hf,fun _ hj => (mem_hull.mp hj).2 _ hf hz,hi'⟩

variable [Fintype ι]

theorem nonzero_zeroOn (h : A.card < finrank ℚ V) :
    ∃ f ∈ V, zeroOn A f ∧ f ≠ 0 := by
  let L : V →ₗ[ℚ] (A → ℚ) :=
    { toFun := fun f x => f.val x.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hn : ¬Function.Injective L := by
    intro hi
    have hu := LinearMap.finrank_le_finrank_of_injective hi
    rw [finrank_pi,Fintype.card_coe] at hu
    exact h.not_ge hu
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨f,g,he,hn⟩ := hn
  refine ⟨f.val-g.val,V.sub_mem f.property g.property,?_,?_⟩
  · intro i hi
    exact sub_eq_zero.mpr (congrFun he ⟨i,hi⟩)
  · intro he'
    exact hn (Subtype.ext (sub_eq_zero.mp he'))

theorem supported_dimension (hu : ∀ f ∈ V, ∀ i, i ∉ U → f i = 0) :
    finrank ℚ V ≤ (U \ hull U V ∅).card := by
  by_contra! h
  obtain ⟨f,hf,hz,hn⟩ := nonzero_zeroOn h
  apply hn
  funext i
  by_cases hi : i ∈ U
  · by_cases hx : i ∈ hull U V ∅
    · exact (mem_hull.mp hx).2 f hf (fun _ hm => by simp at hm)
    · exact hz i (mem_sdiff.mpr ⟨hi,hx⟩)
  · exact hu f hf i hi

omit [Fintype ι] in
theorem exchange_zero {i j l : ι} (h : flat U V A)
    (hi : l ∈ hull U V (insert i A)) (hj : l ∈ hull U V (insert j A)) (hl : l ∉ A)
    {f : ι → ℚ} (hf : f ∈ V) (hz : zeroOn (insert i A) f) : f j = 0 := by
  obtain ⟨g,hg,hzg,hne⟩ := h.2 l (mem_hull.mp hi).1 hl
  have hfl := (mem_hull.mp hi).2 f hf hz
  have hq : zeroOn (insert j A) (f j • g - g j • f) := by
    intro x hx
    rcases mem_insert.mp hx with hx | hx
    · simp [hx,mul_comm]
    · simp [hzg x hx,hz x (mem_insert_of_mem hx)]
  have he := (mem_hull.mp hj).2 _ (V.sub_mem (V.smul_mem _ hg) (V.smul_mem _ hf)) hq
  simpa [hfl,hne] using he

theorem pins_exist (A : Finset ι) (hu : ∀ f ∈ V, ∀ i, i ∉ U → f i = 0) :
    ∃ T ⊆ U, finrank ℚ V ≤ A.card + T.card ∧
      ∀ i ∈ T, ∃ f ∈ V, zeroOn A f ∧ zeroOn (T.erase i) f ∧ f i ≠ 0 := by
  let pins := fun T : Finset ι => ∀ f ∈ V, zeroOn A f → zeroOn T f → f = 0
  let G := U.powerset.filter pins
  have hn : G.Nonempty := by
    refine ⟨U,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),?_⟩⟩
    intro f hf _ hz
    exact funext fun i => if hi : i ∈ U then hz i hi else hu _ hf i hi
  obtain ⟨T,ht,hmin⟩ := exists_min_image G card hn
  obtain ⟨ht',hp⟩ := mem_filter.mp ht
  have htu := mem_powerset.mp ht'
  refine ⟨T,htu,?_,?_⟩
  · apply le_trans _ (card_union_le A T)
    by_contra! hlt
    obtain ⟨f,hf,hz,hn'⟩ := nonzero_zeroOn hlt
    exact hn' (hp f hf (fun _ hi => hz _ (mem_union_left _ hi))
      (fun _ hi => hz _ (mem_union_right _ hi)))
  · intro i hi
    have hh : ¬pins (T.erase i) := by
      intro he
      have := hmin _ (mem_filter.mpr
        ⟨mem_powerset.mpr ((erase_subset i T).trans htu),he⟩)
      exact (card_erase_lt_of_mem hi).not_ge this
    unfold pins at hh
    push Not at hh
    obtain ⟨f,hf,ha,hz,hf'⟩ := hh
    refine ⟨f,hf,ha,hz,?_⟩
    intro he
    apply hf' (hp f hf ha _)
    intro x hx
    by_cases hxi : x=i
    · exact hxi.symm ▸ he
    · exact hz x (mem_erase.mpr ⟨hxi,hx⟩)

theorem flat_exists {k : ℕ} (hk : 0 < k)
    (hm : k ≤ (U.card+2-2*k)*(finrank ℚ V-k))
    (hu : ∀ f ∈ V, ∀ i, i ∉ U → f i = 0) (hd : k < finrank ℚ V) :
    ∃ A, flat U V A ∧ k ≤ A.card ∧ A.card+k ≤ U.card := by
  by_contra! h
  have large : ∀ A, flat U V A → k ≤ A.card → U.card < A.card+k := by
    intro A hf hka
    exact h A hf hka
  let F := U.powerset.filter fun A => flat U V A ∧ A.card < k
  have h₀ : (hull U V ∅).card < k := by
    have hl := supported_dimension hu
    rw [card_sdiff_of_subset (hull_flat U V ∅).1] at hl
    by_contra! hh
    have := large _ (hull_flat U V ∅) hh
    omega
  have hn : F.Nonempty := ⟨_,mem_filter.mpr
    ⟨mem_powerset.mpr (hull_flat U V ∅).1,hull_flat U V ∅,h₀⟩⟩
  obtain ⟨A,hA,hmax⟩ := exists_max_image F card hn
  obtain ⟨ha,hk'⟩ := (mem_filter.mp hA).2
  have grow : ∀ i ∈ U, i ∉ A → U.card < (hull U V (insert i A)).card+k := by
    intro i hi hi'
    have hsub : insert i A ⊆ hull U V (insert i A) := by
      intro x hx
      exact mem_hull.mpr ⟨insert_subset hi ha.1 hx,fun _ _ hz => hz _ hx⟩
    have hl := card_le_card hsub
    rw [card_insert_of_notMem hi'] at hl
    apply large _ (hull_flat U V _)
    by_contra! hlt
    have := hmax _ (mem_filter.mpr ⟨mem_powerset.mpr (hull_flat U V _).1,hull_flat U V _,hlt⟩)
    omega
  obtain ⟨T,htu,ht,hpin⟩ := pins_exist A hu
  let X := fun i : ι => hull U V (insert i A) \ A
  have hdis : (T : Set ι).PairwiseDisjoint X := by
    intro i hi j hj hne
    obtain ⟨f,hf,hz,hz',hf'⟩ := hpin j hj
    have hzi : zeroOn (insert i A) f := by
      intro l hl
      rcases mem_insert.mp hl with rfl | hl
      · exact hz' _ (mem_erase.mpr ⟨hne,hi⟩)
      · exact hz l hl
    apply disjoint_left.mpr
    intro l hx hy
    exact hf' (exchange_zero ha (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1
      (mem_sdiff.mp hx).2 hf hzi)
  have he : T.biUnion X ⊆ U \ A := by
    intro l hl
    obtain ⟨i,_,hx⟩ := mem_biUnion.mp hl
    exact mem_sdiff.mpr ⟨(mem_hull.mp (mem_sdiff.mp hx).1).1,(mem_sdiff.mp hx).2⟩
  have hlow : ∀ i ∈ T, U.card+1-k-A.card ≤ (X i).card := by
    intro i hi
    obtain ⟨f,_,hz,_,hf'⟩ := hpin i hi
    have := grow i (htu hi) (fun hi' => hf' (hz i hi'))
    have hsub : A ⊆ hull U V (insert i A) := by
      intro l hl
      exact mem_hull.mpr ⟨ha.1 hl,fun _ _ hz => hz _ (mem_insert_of_mem hl)⟩
    unfold X
    rw [card_sdiff_of_subset hsub]
    omega
  have hbound := le_trans (sum_le_sum hlow) ((card_biUnion hdis).ge.trans (card_le_card he))
  rw [card_sdiff_of_subset ha.1,sum_const,smul_eq_mul] at hbound
  have hdim : finrank ℚ V-k+1 ≤ T.card := by omega
  have hgap : U.card+2-2*k ≤ U.card+1-k-A.card := by omega
  have := Nat.mul_le_mul_right (U.card+1-k-A.card) hdim
  have hg := Nat.mul_le_mul_right (finrank ℚ V-k) hgap
  rw [Nat.add_mul,one_mul,mul_comm (finrank ℚ V-k)] at this
  omega

end GB18.Label

