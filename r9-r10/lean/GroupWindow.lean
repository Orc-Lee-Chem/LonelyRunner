import R9Slotted

noncomputable section
open scoped Classical BigOperators
open PrimeBlockTools R9Corank Finset
namespace GB18.Group
set_option maxHeartbeats 1500000

def marks (p L M r d : ℕ) := (range M).filter (fun i => marked p L r d i = true)

/-- All predecessors may be chosen independently. -/
def Test (p L M c K : ℕ) (A : Finset ℕ) : Prop :=
  ∃ r : ℕ → ℕ, (∀ a ∈ A, (p:ℤ) ∣ (a:ℤ) - r a*c) ∧
    ∀ d : ℕ → ℕ, (∀ a ∈ A, d a < M) →
      K ≤ (A.biUnion fun a => marks p L M (r a) (d a)).card

def Cost (p L c : ℕ) (A : Finset ℕ) (M u : ℕ) : Prop :=
  ∀ (x : ℤ) (y : ℕ → ℤ),
    (strip p M c x \ (A.biUnion fun a => strip p L a (y a))).card ≤ u

theorem test_cost {p L M c K : ℕ} {A : Finset ℕ}
    (hp : 0 < p) (hM : 0 < M) (hML : M ≤ L) (hle : L ≤ p)
    (hc : c.Coprime p) (ha : ∀ a ∈ A, a.Coprime p)
    (ht : Test p L M c K A) : Cost p L c A M (M-K) := by
  intro x y
  obtain ⟨r,hr,ht⟩ := ht
  have hpre (a : ℕ) : ∃ d : ℕ, d < M ∧ (a ∈ A →
      ∀ i ∈ marks p L M (r a) d, gridResidue c p (x+i) ∈ strip p L a (y a)) := by
    by_cases h : a ∈ A
    · obtain ⟨d,hd,hw⟩ := strip_predecessor p L M a c (r a) x (y a) hp hM hML hle
        (ha a h) hc (hr a h)
      refine ⟨d,hd,fun _ i hi => ?_⟩
      exact hw i ⟨mem_range.mp (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
    · exact ⟨0,hM,fun he => (h he).elim⟩
  choose d hd hw using hpre
  let D := A.biUnion fun a => marks p L M (r a) (d a)
  let f (i : ℕ) := gridResidue c p (x+i)
  have hs : D ⊆ range M := by
    intro i hi
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp hi
    exact (mem_filter.mp ha).1
  have sub : (strip p M c x \ (A.biUnion fun a => strip p L a (y a))) ⊆
      (range M \ D).image f := by
    intro j hj
    obtain ⟨hj₁,hj₂⟩ := mem_sdiff.mp hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj₁
    refine mem_image.mpr ⟨i,mem_sdiff.mpr ⟨hi,?_⟩,rfl⟩
    intro hm
    obtain ⟨a,h₁,h₂⟩ := mem_biUnion.mp hm
    exact hj₂ (mem_biUnion.mpr ⟨a,h₁,hw a h₁ i h₂⟩)
  apply (card_le_card sub).trans
  apply card_image_le.trans
  rw [card_sdiff_of_subset hs,card_range]
  exact Nat.sub_le_sub_left (ht d (fun a _ => hd a)) M

variable {p L c M N u w : ℕ} {A B : Finset ℕ}

theorem raw_cost (M : ℕ) : Cost p L c A M M := by
  intro x y
  apply (card_le_card sdiff_subset).trans
  exact card_image_le.trans (card_range M).le

theorem join_cost (h : Cost p L c A M u) (h' : Cost p L c A N w) :
    Cost p L c A (M+N) (u+w) :=
  fun x y => (split_strip p M N c x _).trans (Nat.add_le_add (h _ y) (h' _ y))

theorem repeat_cost (h : Cost p L c A M u) (n : ℕ) : Cost p L c A (n*M) (n*u) := by
  induction n with
  | zero =>
    rw [Nat.zero_mul,Nat.zero_mul]
    exact raw_cost 0
  | succ n ih =>
    rw [Nat.succ_mul,Nat.succ_mul]
    exact join_cost ih h

theorem adjust_cost (h : Cost p L c A M u) (hN : N ≤ M) (hw : u ≤ w) (hab : A ⊆ B) :
    Cost p L c B N w := by
  intro x y
  refine (card_le_card ?_).trans ((h x y).trans hw)
  intro j hj
  obtain ⟨hj₁,hj₂⟩ := mem_sdiff.mp hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj₁
  refine mem_sdiff.mpr ⟨mem_image.mpr ⟨i,mem_range.mpr ((mem_range.mp hi).trans_le hN),rfl⟩,?_⟩
  intro hg
  obtain ⟨a,haa,ha⟩ := mem_biUnion.mp hg
  exact hj₂ (mem_biUnion.mpr ⟨a,hab haa,ha⟩)

#check test_cost
#print axioms test_cost
#check raw_cost
#print axioms raw_cost
#check join_cost
#print axioms join_cost
#check repeat_cost
#print axioms repeat_cost
#check adjust_cost
#print axioms adjust_cost

end GB18.Group
