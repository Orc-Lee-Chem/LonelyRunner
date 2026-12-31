import ShortSupports
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Pi

/-! A rank obstruction for the A,A,B short relations over ℚ. -/
noncomputable section
namespace GB18.Multi
open Finset Module Submodule GB18.Mesh
open scoped Classical
set_option maxHeartbeats 850000

theorem support_from_rank {ι : Type} [Fintype ι] (A : Finset ι) (V : Set (ι → ℚ))
    (d : ℕ) (h : ∀ f ∈ V, (A.filter (fun i => f i ≠ 0)).card ≤ d) :
    ∃ S : Finset ι, S.card ≤ d * finrank ℚ (span ℚ V) ∧
      ∀ f ∈ V, ∀ i ∈ A, f i ≠ 0 → i ∈ S := by
  obtain ⟨R,hr,he,hi⟩ := exists_linearIndependent ℚ V
  have := hi.finite
  let _ : Fintype R := Fintype.ofFinite _
  have hn : finrank ℚ (span ℚ V) = R.toFinset.card := by
    rw [← he]
    exact finrank_span_set_eq_card (s:=R) hi
  let supp := fun f : ι → ℚ => A.filter (fun i => f i ≠ 0)
  refine ⟨R.toFinset.biUnion supp,?_,?_⟩
  · rw [hn]
    apply le_trans card_biUnion_le
    calc
      _ ≤ ∑ _f ∈ R.toFinset, d := sum_le_sum (fun f hf => h f (hr (Set.mem_toFinset.mp hf)))
      _ = _ := by simp [mul_comm]
  · intro f hf i ha hne
    by_contra hb
    have hh : ∀ g ∈ R, g i = 0 := by
      intro g hg
      by_contra hn'
      exact hb (mem_biUnion.mpr ⟨g,Set.mem_toFinset.mpr hg,mem_filter.mpr ⟨ha,hn'⟩⟩)
    have hmem : f ∈ span ℚ R := by rw [he]; exact subset_span hf
    exact hne (span_induction (p:=fun g _ => g i = 0) hh rfl
      (fun x y _ _ hx hy => by simp [hx,hy]) (fun a x _ hx => by simp [hx]) hmem)

variable {N p : ℕ} {v : Fin (N-1) → ℕ} {A B : Finset (Fin (N-1))}

def shortRows (p : ℕ) (v : Fin (N-1) → ℕ) (A B : Finset (Fin (N-1))) :
    Set (Fin (N-1) → ℚ) :=
  {f | ∃ i ∈ A, ∃ k ∈ A.erase i, ∃ l ∈ B, ∃ a b c : ℤ,
    |a| < 20*(N:ℤ) ∧ |b| < 20*(N:ℤ) ∧ |c| < 20*(N:ℤ) ∧
    (p:ℤ) ∣ a*v i+b*v k+c*v l ∧
    ∀ x, f x = (if x=i then a else 0 : ℚ) + (if x=k then b else 0 : ℚ) +
      (if x=l then c else 0 : ℚ)}

def shortRank (p : ℕ) (v : Fin (N-1) → ℕ) (A B : Finset (Fin (N-1))) :=
  finrank ℚ (span ℚ (shortRows p v A B))

theorem row_sparsity (hd : Disjoint A B) {f : Fin (N-1) → ℚ}
    (hf : f ∈ shortRows p v A B) :
    (A.filter (fun i => f i ≠ 0)).card ≤ 2 ∧ (B.filter (fun i => f i ≠ 0)).card ≤ 1 := by
  obtain ⟨i,hi,k,hk,l,hl,a,b,c,_,_,_,_,he⟩ := hf
  have hki := (mem_erase.mp hk).1
  have hka := (mem_erase.mp hk).2
  constructor
  · have hu : A.filter (fun i => f i ≠ 0) ⊆ {i,k} := by
      intro x hx
      obtain ⟨hxa,hx⟩ := mem_filter.mp hx
      have hxl : x ≠ l := fun e => disjoint_left.mp hd hxa (e.symm ▸ hl)
      by_contra hm
      simp only [mem_insert,mem_singleton,not_or] at hm
      exact hx (by simp [he,hm.1,hm.2,hxl])
    have := card_le_card hu
    simpa [Ne.symm hki] using this
  · have hu : B.filter (fun i => f i ≠ 0) ⊆ {l} := by
      intro x hx
      obtain ⟨hxb,hx⟩ := mem_filter.mp hx
      have hxi : x ≠ i := fun e => disjoint_left.mp hd hi (e ▸ hxb)
      have hxk : x ≠ k := fun e => disjoint_left.mp hd hka (e ▸ hxb)
      by_contra hm
      exact hx (by simp [he,hxi,hxk,show x ≠ l by simpa using hm])
    simpa using card_le_card hu

theorem row_witness (hd : Disjoint A B) (h : separated p v A B)
    {i k l : Fin (N-1)} (hi : i ∈ A) (hk : k ∈ A.erase i) (hl : l ∈ B)
    (ht : ¬free3 p (20*N) (v i) (v k) (v l)) :
    ∃ f ∈ shortRows p v A B, f i ≠ 0 ∧ f k ≠ 0 ∧
      (free2 p (20*N) (v i) (v k) → f l ≠ 0) := by
  unfold free3 at ht
  push Not at ht
  obtain ⟨a,b,c,ha,hb,hc,he,hn⟩ := ht
  have hki := (mem_erase.mp hk).1
  have hka := (mem_erase.mp hk).2
  have hil : i ≠ l := fun e => disjoint_left.mp hd hi (e.symm ▸ hl)
  have hkl : k ≠ l := fun e => disjoint_left.mp hd hka (e.symm ▸ hl)
  have hz : ¬(a=0 ∧ b=0 ∧ c=0) := by tauto
  have h₁ : a ≠ 0 := by
    intro he'
    obtain ⟨hu,hv⟩ := h k hka l hl b c hb hc (by simpa [he'] using he)
    exact hz ⟨he',hu,hv⟩
  have h₂ : b ≠ 0 := by
    intro he'
    obtain ⟨hu,hv⟩ := h i hi l hl a c ha hc (by simpa [he'] using he)
    exact hz ⟨hu,he',hv⟩
  have h₃ : free2 p (20*N) (v i) (v k) → c ≠ 0 := by
    intro hq he'
    exact h₁ (hq a b ha hb (by simpa [he'] using he)).1
  let f := fun x => (if x=i then a else 0 : ℚ) + (if x=k then b else 0 : ℚ) +
      (if x=l then c else 0 : ℚ)
  refine ⟨f,⟨i,hi,k,hk,l,hl,a,b,c,by simpa using ha,by simpa using hb,
    by simpa using hc,he,fun _ => rfl⟩,?_,?_,?_⟩
  · simp [f,Ne.symm hki,hil,h₁]
  · simp [f,hki,hkl,h₂]
  · intro hq
    simp [f,Ne.symm hil,Ne.symm hkl,h₃ hq]

theorem triples_rank (hd : Disjoint A B) (h : separated p v A B) :
    shortTriples p v A B ≤ 4*shortRank p v A B^2*B.card ∧
    ((∀ i ∈ A, ∀ k ∈ A.erase i, free2 p (20*N) (v i) (v k)) →
      shortTriples p v A B ≤ 4*shortRank p v A B^3) := by
  obtain ⟨S,hS,hs⟩ := support_from_rank A (shortRows p v A B) 2
    (fun _ hf => (row_sparsity hd hf).1)
  obtain ⟨T,hT,ht⟩ := support_from_rank B (shortRows p v A B) 1
    (fun _ hf => (row_sparsity hd hf).2)
  change S.card ≤ 2*shortRank p v A B at hS
  change T.card ≤ 1*shortRank p v A B at hT
  have hh : S.card^2 ≤ 4*shortRank p v A B^2 := by
    simpa [mul_pow] using Nat.pow_le_pow_left hS 2
  constructor
  · apply le_trans _ (Nat.mul_le_mul_right B.card hh)
    apply support_bound
    intro i hi k hk l hl hne
    obtain ⟨f,hf,h₁,h₂,_⟩ := row_witness hd h hi hk hl hne
    exact ⟨hs f hf _ hi h₁,hs f hf _ (mem_erase.mp hk).2 h₂,hl⟩
  · intro hi'
    apply le_trans (b:=S.card^2*T.card)
    · apply support_bound
      intro i hi k hk l hl hne
      obtain ⟨f,hf,h₁,h₂,h₃⟩ := row_witness hd h hi hk hl hne
      exact ⟨hs f hf _ hi h₁,hs f hf _ (mem_erase.mp hk).2 h₂,ht f hf _ hl (h₃ (hi' i hi k hk))⟩
    · exact le_trans (Nat.mul_le_mul hh hT) (by ring_nf; exact le_rfl)

theorem low_rank_core (hN : 20 ≤ N) (hp : p.Prime) (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 2*N/5)
    (hU : A ∪ B = units p v) (hd : Disjoint A B)
    (ha : 3*N ≤ 20*A.card) (hb : A.card ≤ B.card)
    (h : separated p v A B)
    (hr : 1200*shortRank p v A B^2*B.card ≤ N^2 ∨
      (1200*shortRank p v A B^3 ≤ N^2 ∧
        ∀ i ∈ A, ∀ k ∈ A.erase i, free2 p (20*N) (v i) (v k))) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1/(N:ℝ) ≤ min (Int.fract ((v i:ℝ)*t)) (1-Int.fract ((v i:ℝ)*t)) := by
  change lonely N v
  by_contra hf
  have ht := exceptional_count hN hp hv hm hU hd ha hb h hf
  obtain ⟨h₁,h₂⟩ := triples_rank hd h
  rcases hr with hr | ⟨hr,h₃⟩
  · linarith only [ht,h₁,hr]
  · linarith only [ht,h₂ h₃,hr]

end GB18.Multi
