import R9Window

/- A directed choice of either two earlier strips or no discount per strip. -/
noncomputable section
open scoped BigOperators Classical
open PrimeBlockTools
namespace R9Corank

def PairTest (p L a b c K : ℕ) : Prop :=
  ∃ M t r s : ℕ, 0 < M ∧ M ≤ L ∧ t ≤ M ∧ K ≤ L / M * t ∧ (p : ℤ) ∣ (a : ℤ) - r*c ∧ (p : ℤ) ∣ (b : ℤ) - s*c ∧
    wedgeTest p L M r s t = true

theorem window_discount (p L M a b c K : ℕ) (x y z : ℤ)
    (hp : 0 < p) (hM : 0 < M) (hML : M ≤ L) (hle : L ≤ p)
    (ha : a.Coprime p) (hb : b.Coprime p) (hc : c.Coprime p)
    (ht : ∃ r s : ℕ, (p : ℤ) ∣ (a : ℤ) - r*c ∧ (p : ℤ) ∣ (b : ℤ) - s*c ∧
      wedgeTest p L M r s K = true) :
    (strip p M c x \ (strip p L a y ∪ strip p L b z)).card ≤ M-K := by
  obtain ⟨r,s,hr,hs,h⟩ := ht
  obtain ⟨d,hd,h₁⟩ := strip_predecessor p L M a c r x y hp hM hML hle ha hc hr
  obtain ⟨e,he,h₂⟩ := strip_predecessor p L M b c s x z hp hM hML hle hb hc hs
  let D := (Finset.range M).filter fun i => marked p L r d i || marked p L s e i
  let f (i : ℕ) := gridResidue c p (x+i)
  have hsub : strip p M c x \ (strip p L a y ∪ strip p L b z) ⊆
      (Finset.range M \ D).image f := by
    intro j hj
    obtain ⟨hj₁,hj₂⟩ := Finset.mem_sdiff.mp hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj₁
    refine Finset.mem_image.mpr ⟨i,Finset.mem_sdiff.mpr ⟨hi,?_⟩,rfl⟩
    intro hm
    apply hj₂
    apply Finset.mem_union.mpr
    rcases Bool.or_eq_true_iff.mp (Finset.mem_filter.mp hm).2 with h|h
    · exact Or.inl (h₁ i ⟨Finset.mem_range.mp hi,h⟩)
    · exact Or.inr (h₂ i ⟨Finset.mem_range.mp hi,h⟩)
  apply (Finset.card_le_card hsub).trans
  apply Finset.card_image_le.trans
  rw [Finset.card_sdiff_of_subset (show D ⊆ Finset.range M from Finset.filter_subset _ _),
    Finset.card_range]
  exact Nat.sub_le_sub_left (wedge_count p L M r s K h d e hd he) M

theorem split_strip (p m n c : ℕ) (x : ℤ) (T : Finset ℕ) :
    (strip p (m+n) c x \ T).card ≤
      (strip p m c x \ T).card + (strip p n c (x+m) \ T).card := by
  apply le_trans _ (Finset.card_union_le _ _)
  apply Finset.card_le_card
  intro j hj
  obtain ⟨hm,ht⟩ := Finset.mem_sdiff.mp hj
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hm
  have hh := Finset.mem_range.mp hi
  apply Finset.mem_union.mpr
  by_cases h : i < m
  · exact Or.inl (Finset.mem_sdiff.mpr
      ⟨Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr h,rfl⟩,ht⟩)
  · refine Or.inr (Finset.mem_sdiff.mpr
      ⟨Finset.mem_image.mpr ⟨i-m,Finset.mem_range.mpr (by omega),?_⟩,ht⟩)
    congr 1
    omega

theorem strip_discount (p L a b c K : ℕ) (x y z : ℤ)
    (hp : 0 < p) (hle : L ≤ p)
    (ha : a.Coprime p) (hb : b.Coprime p) (hc : c.Coprime p)
    (ht : PairTest p L a b c K) :
    (strip p L c x \ (strip p L a y ∪ strip p L b z)).card ≤ L-K := by
  obtain ⟨M,t,r,s,hM,hML,htM,hK,hr,hs,h⟩ := ht
  let T := strip p L a y ∪ strip p L b z
  have hw (u : ℤ) : (strip p M c u \ T).card ≤ M-t :=
    window_discount p L M a b c t u y z hp hM hML hle ha hb hc ⟨r,s,hr,hs,h⟩
  have hi (n : ℕ) : (strip p (n*M) c x \ T).card ≤ n*(M-t) := by
    induction n with
    | zero => simp [strip]
    | succ n ih =>
      rw [Nat.succ_mul,Nat.succ_mul]
      exact (split_strip p (n*M) M c x T).trans (Nat.add_le_add ih (hw _))
  let n := L/M
  have hn : n*M ≤ L := Nat.div_mul_le_self L M
  have h₀ := split_strip p (n*M) (L-n*M) c x T
  rw [Nat.add_sub_of_le hn] at h₀
  apply h₀.trans
  have h₁ : (strip p (L-n*M) c (x+↑(n*M)) \ T).card ≤ L-n*M := by
    apply (Finset.card_le_card (Finset.sdiff_subset)).trans
    exact Finset.card_image_le.trans (Finset.card_range _).le
  apply (Nat.add_le_add (hi n) h₁).trans
  rw [Nat.mul_sub_left_distrib]
  have h₂ : n*t ≤ n*M := Nat.mul_le_mul_left n htM
  change K ≤ n*t at hK
  omega

/-- A finite sufficient condition using only residues and the strip length.
The order may have ties. Parents always have strictly smaller labels. -/
def DiscountPlan (p L : ℕ) (B : Finset ℕ) (order K : ℕ → ℕ) : Prop :=
  ∀ c ∈ B, K c = 0 ∨ ∃ a ∈ B, ∃ b ∈ B,
    order a < order c ∧ order b < order c ∧ PairTest p L a b c (K c)

theorem wedge_escape (p L : ℕ) (B : Finset ℕ) (x : ℕ → ℤ) (order K : ℕ → ℕ)
    (hp : 0 < p) (hle : L ≤ p)
    (hc : ∀ c ∈ B, c.Coprime p)
    (ht : DiscountPlan p L B order K)
    (hcost : ∑ c ∈ B, (L-K c) < p) :
    ∃ j < p, ∀ c ∈ B, j ∉ strip p L c (x c) := by
  let S (c : ℕ) := strip p L c (x c)
  let D (c : ℕ) := (B.filter fun a => order a < order c).biUnion S
  let F (c : ℕ) := S c \ D c
  have hf : ∀ c ∈ B, (F c).card ≤ L-K c := by
    intro c h
    rcases ht c h with hk|⟨a,ha,b,hb,ha',hb',hh⟩
    · rw [hk,Nat.sub_zero]
      apply (Finset.card_le_card (show F c ⊆ S c from Finset.sdiff_subset)).trans
      exact Finset.card_image_le.trans (Finset.card_range L).le
    have h₀ : S a ∪ S b ⊆ D c := by
      intro j hj
      apply Finset.mem_biUnion.mpr
      rcases Finset.mem_union.mp hj with hx|hx
      · exact ⟨a,Finset.mem_filter.mpr ⟨ha,ha'⟩,hx⟩
      · exact ⟨b,Finset.mem_filter.mpr ⟨hb,hb'⟩,hx⟩
    have h₁ : F c ⊆ S c \ (S a ∪ S b) := by
      intro j hj
      obtain ⟨h₂,h₃⟩ := Finset.mem_sdiff.mp hj
      exact Finset.mem_sdiff.mpr ⟨h₂,fun ht => h₃ (h₀ ht)⟩
    exact (Finset.card_le_card h₁).trans
      (strip_discount p L a b c _ _ _ _ hp hle (hc a ha) (hc b hb) (hc c h) hh)
  have hu : (B.biUnion F).card < (Finset.range p).card := by
    rw [Finset.card_range]
    exact Finset.card_biUnion_le.trans_lt ((Finset.sum_le_sum hf).trans_lt hcost)
  obtain ⟨j,hj,hout⟩ := Finset.exists_mem_notMem_of_card_lt_card hu
  refine ⟨j,Finset.mem_range.mp hj,?_⟩
  intro c h he
  let T := B.filter fun a => j ∈ S a
  obtain ⟨b,hb,hmin⟩ := Finset.exists_min_image T order ⟨c,Finset.mem_filter.mpr ⟨h,he⟩⟩
  obtain ⟨hb₁,hb₂⟩ := Finset.mem_filter.mp hb
  apply hout
  refine Finset.mem_biUnion.mpr ⟨b,hb₁,Finset.mem_sdiff.mpr ⟨hb₂,?_⟩⟩
  intro hd
  obtain ⟨a,ha,ha'⟩ := Finset.mem_biUnion.mp hd
  obtain ⟨ha₁,ha₂⟩ := Finset.mem_filter.mp ha
  exact ha₂.not_ge (hmin a (Finset.mem_filter.mpr ⟨ha₁,ha'⟩))

#print axioms window_discount
#print axioms split_strip
#print axioms strip_discount
#print axioms wedge_escape
end R9Corank
