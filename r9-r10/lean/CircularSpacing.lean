import PrimeBlockTools

/-! A covering by short forward intervals controls both directions of every displacement.
The proof counts distinct starting points. No choice of a cyclic sort is needed. -/
namespace GB18.Multi
open Finset
open scoped Classical
set_option maxHeartbeats 650000

def tight (S : Finset ℝ) :=
  ∀ y : ℝ, 0 < y → y ≤ 1 → ∃ c ∈ S, c < y ∧ y ≤ c+181/1800

theorem span_count {S : Finset ℝ} (ht : tight S) {a : ℝ} (ha : a ∈ S)
    (ha₀ : 0 ≤ a) (n : ℕ) (y : ℝ) (hy : a ≤ y) (hy' : y ≤ 1)
    (hn : (S.filter fun c => a ≤ c ∧ c < y).card ≤ n) :
    y-a ≤ n*(181/1800:ℝ) := by
  induction n generalizing y with
  | zero =>
    by_contra! he
    have hy₀ : a < y := by push_cast at he; linarith
    have hh := card_pos.mpr (show (S.filter fun c => a ≤ c ∧ c < y).Nonempty from
      ⟨a,mem_filter.mpr ⟨ha,le_rfl,hy₀⟩⟩)
    omega
  | succ n ih =>
    by_cases h : a < y
    · obtain ⟨c,hc,hcy,hg⟩ := ht y (ha₀.trans_lt h) hy'
      push_cast
      by_cases hca : a ≤ c
      · have hlt : (S.filter fun t => a ≤ t ∧ t < c).card <
            (S.filter fun t => a ≤ t ∧ t < y).card := by
          apply card_lt_card
          constructor
          · intro x hx
            obtain ⟨hx,ha',hx'⟩ := mem_filter.mp hx
            exact mem_filter.mpr ⟨hx,ha',hx'.trans hcy⟩
          · intro hs
            exact (lt_irrefl c) (mem_filter.mp (hs (mem_filter.mpr ⟨hc,hca,hcy⟩))).2.2
        have he := ih c hca (hcy.le.trans hy') (by omega)
        linarith only [he,hg]
      · linarith [Nat.cast_nonneg n (α:=ℝ)]
    · have he : y=a := le_antisymm (le_of_not_gt h) hy
      rw [he,sub_self]
      positivity

theorem spacing_count {S : Finset ℝ} (ht : tight S) (hz : 0 ∈ S) :
    10 ≤ S.card := by
  have h := span_count ht hz le_rfl S.card 1 (by norm_num) le_rfl (card_filter_le ..)
  by_contra! hn
  have he : (S.card:ℝ) ≤ 9 := by exact_mod_cast (show S.card ≤ 9 by omega)
  linarith

theorem spacing_pin {S : Finset ℝ} (ht : tight S) (hz : 0 ∈ S) (hc : S.card ≤ 10)
    {d : ℝ} (hd : d ∈ S) (hl : 0 ≤ d) (hu : d ≤ 1) :
    ∃ k : ℤ, |10*d-k| ≤ 1/20 := by
  let n := (S.filter (fun c => c < d)).card
  let m := (S.filter (fun c => ¬ c < d)).card
  have hh : n+m ≤ 10 := (card_filter_add_card_filter_not (fun c => c < d)).le.trans hc
  have h₁ := span_count ht hz le_rfl n d hl hu (card_le_card (by
    intro c hc
    exact mem_filter.mpr ⟨(mem_filter.mp hc).1,(mem_filter.mp hc).2.2⟩))
  have h₂ := span_count ht hd hl m 1 hu le_rfl (card_le_card (by
    intro c hc
    exact mem_filter.mpr ⟨(mem_filter.mp hc).1,not_lt.mpr (mem_filter.mp hc).2.1⟩))
  have hs : (n:ℝ)+m ≤ 10 := by exact_mod_cast hh
  by_cases h : d=0
  · exact ⟨0,by simp [h]⟩
  have hn : 0 < n := card_pos.mpr ⟨0,mem_filter.mpr ⟨hz,lt_of_le_of_ne hl (Ne.symm h)⟩⟩
  have hm : 0 < m := card_pos.mpr ⟨d,mem_filter.mpr ⟨hd,lt_irrefl _⟩⟩
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn)
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from hm)
  refine ⟨n,?_⟩
  push_cast
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,hs,hn',hm']

end GB18.Multi
