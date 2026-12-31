import R9Steps

noncomputable section
open scoped BigOperators Classical
open PrimeBlockTools
namespace R9Corank

def Slots (p a b c : ℕ) : Prop :=
  ∃ r s i j x y : ℕ, (p : ℤ) ∣ (a : ℤ) - r*c ∧ (p : ℤ) ∣ (b : ℤ) - s*c ∧
    nearSlot p r i ∧ nearSlot p s j ∧
    0 < x ∧ x < 21 ∧ 0 < y ∧ y < 21 ∧ x ≠ y ∧ x+y ≠ 21 ∧
    i*x%21 = 1 ∧ j*y%21 = 1

theorem slot_discount (p L a b c : ℕ) (hL : 21 ≤ L) (hp : L ≤ p)
    (hr : p < 10 * L) (h : Slots p a b c) :
    PairTest p L a b c (L/21*3) := by
  obtain ⟨r,s,i,j,x,y,ha,hb,h₁,h₂,hx,hx',hy,hy',h₃,h₄,h₅,h₆⟩ := h
  exact ⟨21,3,r,s,by decide,hL,by decide,le_rfl,ha,hb,
    slot_test p L r s i j (hL.trans hp) hr h₁ h₂
      (three_marks i j x y hx hx' hy hy' h₃ h₄ h₅ h₆)⟩

theorem slot_budget (p : ℕ) (hp : 1036 < p) (hc : p.Prime) :
    2*(p/10+1)+9*(p/10+1 - (p/10+1)/21*3) < p := by
  have he : p ≠ 1240 := by
    rintro rfl
    have hh := (Nat.dvd_prime hc).mp (show 2 ∣ 1240 by decide)
    omega
  omega

/-- A residue-only specialization for all large primes. -/
theorem slotted_twenty (p a b : ℕ) (v : Fin 19 → ℕ)
    (hp : p.Prime) (hlarge : 1036 < p) (hv : ∀ i, 0 < v i)
    (hm : (Finset.univ.filter fun i => p ∣ v i).card = 8)
    (ha : a ∈ remaining p v) (hb : b ∈ remaining p v) (hab : a ≠ b)
    (ht : ∀ c ∈ remaining p v, c ≠ a → c ≠ b → Slots p a b c) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1 / 20 < rho ((v i : ℝ)*t) := by
  refine pair_twenty p (p/10+1) ((p/10+1)/21*3) a b v hp hv hm
    (by omega) (by omega) ha hb hab ?_ (slot_budget p hlarge hp)
  intro c hc hca hcb
  exact slot_discount _ _ _ _ _ (by omega) (by omega) (by omega) (ht c hc hca hcb)

#print axioms slot_discount
#print axioms slot_budget
#print axioms slotted_twenty
end R9Corank
