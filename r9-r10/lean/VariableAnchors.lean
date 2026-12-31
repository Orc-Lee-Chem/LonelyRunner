import FixedGroup
import GroupPair

noncomputable section
open scoped Classical BigOperators
open PrimeBlockTools R9Corank Finset
namespace GB18.Group
set_option maxHeartbeats 1500000

def PairGrid (p L M a b c : ℕ) : Prop :=
  ∃ r s i j x y : ℕ, (p : ℤ) ∣ (a : ℤ) - r*c ∧ (p : ℤ) ∣ (b : ℤ) - s*c ∧
    Margin p L M 2 r i ∧ Margin p L M 2 s j ∧
    0 < x ∧ x < M ∧ 0 < y ∧ y < M ∧ x ≠ y ∧ x+y ≠ M ∧
    i*x%M = 1 ∧ j*y%M = 1

def pairCost (L M : ℕ) := min (L-L/M*3) ((L/M+1)*(M-3))

theorem grid_cost {p L M a b c : ℕ}
    (hp : 0 < p) (h₁ : 3 ≤ M) (h₂ : M ≤ L) (hle : L < p)
    (ha : a.Coprime p) (hb : b.Coprime p) (hc : c.Coprime p)
    (ht : PairGrid p L M a b c) : Cost p L c {a,b} L (pairCost L M) := by
  obtain ⟨r,s,i,j,x,y,hr,hs,hu,hv,hx,hx',hy,hy',hxy,hadd,hi,hj⟩ := ht
  apply tiled_cost (by omega : 0 < M) h₁
  intro z w
  rw [biUnion_insert,singleton_biUnion]
  exact window_discount p L M a b c 3 z (w a) (w b) hp (by omega) h₂ hle.le ha hb hc
    ⟨r,s,hr,hs,pair_scaled (h₂.trans hle.le) hle hu hv
      (three_steps M i j x y h₁ hx hx' hy hy' hxy hadd hi hj)⟩

/-- Different children can choose different denominators. -/
theorem grid_twenty {p L k a b : ℕ} {v : Fin 19 → ℕ}
    (hp : p.Prime) (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 8)
    (hL : 2*p < 20*L) (hle : L < p)
    (ha : a ∈ remaining p v) (hb : b ∈ remaining p v) (hab : a ≠ b)
    (ht : ∀ c ∈ remaining p v, c ≠ a → c ≠ b →
      ∃ M : ℕ, 3 ≤ M ∧ M ≤ L ∧ pairCost L M ≤ k ∧ PairGrid p L M a b c)
    (hcost : 2*L + 9*k < p) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1 / 20 < rho ((v i : ℝ)*t) := by
  have hunit (c : ℕ) (h : c ∈ remaining p v) : c.Coprime p := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact (hp.coprime_iff_not_dvd.mpr (mem_filter.mp hi).2).symm
  apply fixed_group (A:={a,b}) (k:=k) hp hv hm hL hle.le (by intro d h; simp only [mem_insert,mem_singleton] at h; rcases h with rfl|rfl; exact ha; exact hb) _
    (by simpa [hab] using hcost)
  intro c hc hout
  simp only [mem_insert,mem_singleton,not_or] at hout
  obtain ⟨M,h₁,h₂,h₃,he⟩ := ht c hc hout.1 hout.2
  exact adjust_cost (grid_cost hp.pos h₁ h₂ hle (hunit _ ha) (hunit _ hb) (hunit _ hc) he)
    le_rfl h₃ (Finset.Subset.refl _)

theorem slots1014 {p a b : ℕ} {v : Fin 19 → ℕ}
    (hp : p.Prime) (hlarge : 1014 < p) (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 8)
    (ha : a ∈ remaining p v) (hb : b ∈ remaining p v) (hab : a ≠ b)
    (ht : ∀ c ∈ remaining p v, c ≠ a → c ≠ b → Slots p a b c) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1 / 20 < rho ((v i : ℝ)*t) := by
  let L := p/10+1
  have hmar (r i : ℕ) (h : nearSlot p r i) : Margin p L 21 2 r i := by
    unfold nearSlot at h
    unfold Margin L
    norm_num
    omega
  apply grid_twenty (L:=L) (k:=pairCost L 21) hp hv hm (by unfold L; omega)
    (by unfold L; omega) ha hb hab
  · intro c hc hca hcb
    obtain ⟨r,s,i,j,x,y,hr,hs,hu,hv,hrest⟩ := ht c hc hca hcb
    exact ⟨21,by decide,by unfold L; omega,le_rfl,r,s,i,j,x,y,hr,hs,hmar _ _ hu,hmar _ _ hv,hrest⟩
  · unfold pairCost L
    omega

#check grid_cost
#print axioms grid_cost
#check grid_twenty
#print axioms grid_twenty
#check slots1014
#print axioms slots1014

end GB18.Group
