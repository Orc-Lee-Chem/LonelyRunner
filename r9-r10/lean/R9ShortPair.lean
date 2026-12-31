import R9Multiple

noncomputable section
open scoped BigOperators Classical
open PrimeBlockTools
namespace R9Corank

theorem step_cancel (i x : ℕ) (h : i*x%21 = 1)
    (z : ℤ) (hd : (21 : ℤ) ∣ (x : ℤ)*z) : (21 : ℤ) ∣ z := by
  have hx : ((i : ℤ)*x)%21 = 1 := by exact_mod_cast h
  have he := Int.emod_add_mul_ediv ((i : ℤ)*x) 21
  rw [hx] at he
  obtain ⟨k,hk⟩ := hd
  refine ⟨(i : ℤ)*k-(((i : ℤ)*x)/21)*z,?_⟩
  linear_combination (i : ℤ)*hk+z*he

def ShortPair (p a b c : ℕ) : Prop :=
  ∃ d e : ℕ, d.Coprime 21 ∧ e.Coprime 21 ∧ 200*d ≤ p ∧ 200*e ≤ p ∧
    ¬ (21 : ℤ) ∣ (d : ℤ)-e ∧ ¬ (21 : ℤ) ∣ (d : ℤ)+e ∧
    (p : ℤ) ∣ (d : ℤ)*c-21*a ∧ (p : ℤ) ∣ (e : ℤ)*c-21*b

theorem short_pair_slots (p a b c : ℕ) (hp : p.Prime) (hlarge : 21 < p)
    (h : ShortPair p a b c) : Slots p a b c := by
  obtain ⟨d,e,hd,he,h₀,h₁,h₂,h₃,h₄,h₅⟩ := h
  obtain ⟨r,i,x,ha,hr,hx,hx',hi,k,hk⟩ := multiple_slot p a c d hp hlarge hd h₀ h₄
  obtain ⟨s,j,y,hb,hs,hy,hy',hj,l,hl⟩ := multiple_slot p b c e hp hlarge he h₁ h₅
  refine ⟨r,s,i,j,x,y,ha,hb,hr,hs,hx,hx',hy,hy',?_,?_,hi,hj⟩
  · intro hxy
    subst y
    apply h₂
    apply step_cancel i x hi
    exact ⟨k-l,by linear_combination hk-hl⟩
  · intro hxy
    have hsum : (x : ℤ)+y = 21 := by omega
    apply h₃
    apply step_cancel i x hi
    exact ⟨k-l+e,by linear_combination hk-hl+(e : ℤ)*hsum⟩

/-- Two short modular multiples per non-anchor speed. The divided speeds
may have arbitrary quotients. No bound is imposed on a simultaneous lift. -/
theorem short_pair_twenty (p a b : ℕ) (v : Fin 19 → ℕ)
    (hp : p.Prime) (hlarge : 1036 < p) (hv : ∀ i, 0 < v i)
    (hm : (Finset.univ.filter fun i => p ∣ v i).card = 8)
    (ha : a ∈ remaining p v) (hb : b ∈ remaining p v) (hab : a ≠ b)
    (ht : ∀ c ∈ remaining p v, c ≠ a → c ≠ b → ShortPair p a b c) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1 / 20 < rho ((v i : ℝ)*t) := by
  refine slotted_twenty p a b v hp hlarge hv hm ha hb hab ?_
  intro c hc hca hcb
  exact short_pair_slots _ _ _ _ hp (by omega) (ht c hc hca hcb)

#print axioms step_cancel
#print axioms short_pair_slots
#print axioms short_pair_twenty
end R9Corank
