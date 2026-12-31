import ShellGeometry
import AnchorChoice

/-! The lower estimate uses a single safe phase. The upper estimate may
be averaged over a shared set of phases, with uncapped per-slope costs. -/
namespace GB18.Anchor
open Finset GB18.Mesh GB18.Multi GB18.DoubleStar PrimeBlockTools
open scoped Classical
set_option maxHeartbeats 800000
variable {p Q : ℕ} {s : ℝ} {S : Finset ℕ}
variable {v : Fin 19 → ℕ} {A : Finset (Fin 19)} {o z : Fin 19}

theorem shell_cover (hp : p.Prime)
    (hU : A ∪ {z} = units (N:=20) p v)
    (hs : safePhase 20 p v s) (hl : ¬ lonely 20 v) :
    (outer p s (v o) \ arc 20 p s (v z)).card ≤
      ∑ i ∈ A.erase o, (outer p s (v o) ∩ arc 20 p s (v i)).card := by
  apply le_trans _ card_biUnion_le
  apply card_le_card
  intro j hj
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hj
  have hj' := mem_range.mp (mem_filter.mp h₁).1
  have hc := shift_cover hp.pos hs hU hl j hj'
  have hz : hits {z} (grid 20 p v s) j = 0 := by
    rw [hits,card_filter,sum_singleton]
    exact ite_eq_right h₂
  rw [hz,add_zero] at hc
  obtain ⟨i,hi⟩ := card_pos.mp hc
  obtain ⟨hi,hv⟩ := mem_filter.mp hi
  have hne : i ≠ o := by
    intro he
    subst i
    exact shell_miss h₁ hv
  exact mem_biUnion.mpr ⟨i,mem_erase.mpr ⟨hne,hi⟩,mem_inter.mpr ⟨h₁,hv⟩⟩

/-- At least 1977/160000 of excess must be supplied by the nine remaining
members, pointwise in the safe phase. -/
theorem nine_lower (hp : p.Prime) (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 8)
    (hU : A ∪ {z} = units (N:=20) p v) (hd : Disjoint A {z})
    (h : separated (N:=20) p v A {z}) (ho : o ∈ A)
    (hs : safePhase 20 p v s) (hl : ¬ lonely 20 v) :
    1977*p + 160000*(∑ i ∈ A.erase o, ((arc 20 p s (v o) ∩ arc 20 p s (v i)) \
      arc 20 p s (v z)).card) ≤
    160000*(∑ i ∈ A.erase o, (outer p s (v o) ∩ arc 20 p s (v i)).card) := by
  have hp' : 160000 ≤ p := (h.large hp ⟨o,ho⟩ (singleton_nonempty z)).le
  have hz : z ∈ ({z} : Finset (Fin 19)) := mem_singleton_self _
  have hco := (hp.coprime_iff_not_dvd.mpr (nondiv_left hU ho)).symm
  have h₁ := shell_lower hp' (hv o) hco (h o ho z hz) s
  have h₂ := shell_cover (o:=o) hp hU hs hl
  have h₃ := star_bound hp hm hU hd h hs hl ho hz
  dsimp only [charges] at h₃
  have h₄ : 160000*(∑ i ∈ A.erase o, ((arc 20 p s (v o) ∩ arc 20 p s (v i)) \
      arc 20 p s (v z)).card) ≤ 811*p :=
    (Nat.mul_le_mul_left 160000 (Nat.le_add_right _ _)).trans h₃
  omega


theorem aggregate_impossible {ι : Type} {I : Finset ι} {c : ℕ}
    {L R : ι → ℕ → ℕ} (hp : 0 < p) (hS : S.Nonempty) (hI : I.card = 9) (hc : c ≤ 1372)
    (h₁ : ∀ α ∈ S, 1977*p + 160000*(∑ i ∈ I, L i α) ≤ 160000*(∑ i ∈ I, R i α))
    (h₂ : ∀ i ∈ I, 1000000*(∑ α ∈ S, R i α) ≤
      1000000*(∑ α ∈ S, L i α) + c*p*S.card) : False := by
  have hl := sum_le_sum h₁
  have hr := sum_le_sum h₂
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,← mul_sum,← mul_sum,
    sum_comm (s:=S) (t:=I) (f:=fun α i => L i α),
    sum_comm (s:=S) (t:=I) (f:=fun α i => R i α)] at hl
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,hI,← mul_sum,← mul_sum] at hr
  have ht : 0 < p*S.card := Nat.mul_pos hp (card_pos.mpr hS)
  have hx := Nat.mul_le_mul_right (p*S.card) hc
  linarith only [hl,hr,ht,hx]

def SlopeFee (p Q u v w c : ℕ) (S : Finset ℕ) :=
  1000000*(∑ α ∈ S, (outer p (α/(Q:ℝ)) u ∩ arc 20 p (α/(Q:ℝ)) v).card) ≤
  1000000*(∑ α ∈ S, ((arc 20 p (α/(Q:ℝ)) u ∩ arc 20 p (α/(Q:ℝ)) v) \
    arc 20 p (α/(Q:ℝ)) w).card) + c*p*S.card

theorem singleton_at_phases (hp : p.Prime) (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 8)
    (hU : A ∪ {z} = units (N:=20) p v) (hd : Disjoint A {z})
    (h : separated (N:=20) p v A {z}) (ho : o ∈ A)
    (hS : S.Nonempty) (hs : ∀ α ∈ S, safePhase 20 p v ((α:ℝ)/Q))
    {c : ℕ} (hc : c ≤ 1372)
    (ht : ∀ i ∈ A.erase o, SlopeFee p Q (v o) (v i) (v z) c S) : lonely 20 v := by
  by_contra hl
  have hA : A.card+({z} : Finset (Fin 19)).card=11 :=
    (unit_cut_totals (N:=20) (by decide) hp hm hU hd 0).1
  rw [card_singleton] at hA
  have hI : (A.erase o).card=9 := by rw [card_erase_of_mem ho]; omega
  exact aggregate_impossible
    (L:=fun i α => ((arc 20 p (α/(Q:ℝ)) (v o) ∩ arc 20 p (α/(Q:ℝ)) (v i)) \
      arc 20 p (α/(Q:ℝ)) (v z)).card)
    (R:=fun i α => (outer p (α/(Q:ℝ)) (v o) ∩ arc 20 p (α/(Q:ℝ)) (v i)).card)
    hp.pos hS hI hc (fun α hα => nine_lower hp hv hm hU hd h ho (hs α hα) hl) ht

#check shell_cover
#print axioms shell_cover
#check nine_lower
#print axioms nine_lower
#check aggregate_impossible
#print axioms aggregate_impossible
#check singleton_at_phases
#print axioms singleton_at_phases

end GB18.Anchor
