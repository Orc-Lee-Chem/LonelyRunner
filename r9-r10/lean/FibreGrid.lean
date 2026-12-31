import PrimeBlockTools
import FibreProducts

/-! Explicit bounds on intersections of the original closed bad sets. -/
noncomputable section
namespace GB18.Mesh
open Finset PrimeBlockTools
open scoped Classical
set_option maxHeartbeats 800000

variable {N p M K : ℕ}

def arc (N p : ℕ) (s : ℝ) (u : ℕ) := eligibleGrid u p (1 / (N:ℝ)) s

def shift (N p : ℕ) (s : ℝ) (u : ℕ) (j : ℕ) :=
  loc p u ((u:ℝ)*s/p+1/N) j

def upper (M K N p : ℕ) (s : ℝ) (u j : ℕ) := major M K (shift N p s u j)

def margin (M K N p : ℕ) (s : ℝ) (u j : ℕ) :=
  mass M (shift N p s u j) 0 + mass M (shift N p s u j) K

theorem upper_mean (hm : 2 ≤ M) (K N p : ℕ) (s : ℝ) (u : ℕ) :
    exactMean p M u (upper M K N p s u) (((K:ℝ)+1)*M) :=
  major_mean hm _ _ _ _

theorem margin_mean (M K N p : ℕ) (s : ℝ) (u : ℕ) :
    exactMean p M u (margin M K N p s u) (2*M) := endpoint_mean _ _ _ _ _

theorem upper_nonneg (M K N p : ℕ) (s : ℝ) (u j : ℕ) :
    0 ≤ upper M K N p s u j := major_nonneg _ _ _

theorem margin_nonneg (M K N p : ℕ) (s : ℝ) (u j : ℕ) :
    0 ≤ margin M K N p s u j := add_nonneg (C_nonneg _ _) (C_nonneg _ _)

structure ArcMesh (M K N : ℕ) : Prop where
  hm : 2 ≤ M
  hk : 0 < K
  hkm : K < M
  width : (K:ℝ)/M = 1/N + 1/N

theorem shift_eq (N p : ℕ) (s : ℝ) (u j : ℕ) :
    shift N p s u j = (u:ℝ)*((j+s)/p)+1/N := by
  unfold shift loc
  push_cast
  ring

theorem arc_lower (h : ArcMesh M K N) {s : ℝ} {u j : ℕ} (hj : j ∈ arc N p s u) :
    (M:ℝ)^2 ≤ upper M K N p s u j := by
  obtain ⟨_,k,hk⟩ := mem_filter.mp hj
  obtain ⟨hl,hu⟩ := abs_le.mp hk
  unfold upper
  rw [← major_period M K _ (-k),Int.cast_neg,shift_eq]
  exact major_inside h.hm h.hkm h.hk (by linarith) (by rw [h.width]; linarith)

theorem arc_off (h : ArcMesh M K N) {s : ℝ} {u j : ℕ} (hj : j ∈ range p)
    (ho : j ∉ arc N p s u) :
    upper M K N p s u j ≤ margin M K N p s u j := by
  let z := shift N p s u j
  have hw : (K:ℝ)/M < Int.fract z := by
    by_contra! h'
    have h₀ := Int.fract_nonneg z
    rw [Int.fract,h.width] at h'
    rw [Int.fract] at h₀
    have hz : z = (u:ℝ)*((j+s)/p)+1/N := shift_eq _ _ _ _ _
    apply ho
    exact mem_filter.mpr ⟨hj,⌊z⌋,abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have he := major_outside h.hm hw (Int.fract_lt_one z)
  rw [Int.fract,sub_eq_add_neg,← Int.cast_neg,major_period,mass_period,mass_period] at he
  exact he

theorem arc_error (h : ArcMesh M K N) (s : ℝ) (u j : ℕ) :
    upper M K N p s u j - margin M K N p s u j ≤ (M:ℝ)^2 := by
  let z := shift N p s u j
  have hpos : (0:ℝ)<M := by exact_mod_cast (show 0 < M from lt_of_lt_of_le (by decide) h.hm)
  have ht := major_add M K (M-K) z
  rw [Nat.add_sub_of_le h.hkm.le,major_cycle h.hm z] at ht
  have he : mass M z M = mass M z 0 := by
    unfold mass C node
    rw [div_self hpos.ne',sub_eq_add_neg,show (-1:ℝ) = ((-1:ℤ):ℝ) by simp,D_period]
    simp
  rw [he] at ht
  change major M K z - (mass M z 0 + mass M z K) ≤ _
  linarith only [ht,major_nonneg M (M-K) (z-K/M)]

/-- Retaining three quarters of the boundary product is sharp for this
pointwise argument. Each centered factor lies between minus half its
boundary correction and the indicator times M². -/
theorem signed_product {a b d e x y : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : -d ≤ 2*a) (hb : -e ≤ 2*b)
    (hu : a ≤ x) (hv : b ≤ y) : 4*a*b - d*e ≤ 4*x*y := by
  rcases le_total 0 a with ha'|ha' <;> rcases le_total 0 b with hb'|hb'
  · linarith only [mul_le_mul hu hv hb' hx,mul_nonneg hd he]
  · linarith only [mul_nonpos_of_nonneg_of_nonpos ha' hb',mul_nonneg hd he,mul_nonneg hx hy]
  · linarith only [mul_nonpos_of_nonpos_of_nonneg ha' hb',mul_nonneg hd he,mul_nonneg hx hy]
  · linarith only [mul_le_mul (show -2*a ≤ d by linarith) (show -2*b ≤ e by linarith)
      (show 0 ≤ -2*b by linarith) hd,mul_nonneg hx hy]

theorem lower_two_point (h : ArcMesh M K N) (s : ℝ) (u v j : ℕ) (hj : j ∈ range p) :
    let F := upper M K N p s
    let B := margin M K N p s
    4*(F u j * F v j) - 4*(B u j * F v j) - 4*(F u j * B v j) + 3*(B u j * B v j) ≤
      if j ∈ arc N p s u ∩ arc N p s v then 4*(M:ℝ)^4 else 0 := by
  let F := upper M K N p s
  let B := margin M K N p s
  let I := fun a => if j ∈ arc N p s a then (M:ℝ)^2 else 0
  have hh (a) : F a j-B a j ≤ I a := by
    unfold I
    split
    · exact arc_error h s a j
    · exact sub_nonpos.mpr (arc_off h hj ‹_›)
  have hl (a) : -(B a j) ≤ 2*(F a j-B a j) := by
    have hu : B a j ≤ 2*F a j := major_positive _ _ _
    linarith
  have hi (a) : 0 ≤ I a := by unfold I; split <;> positivity
  have he := signed_product (margin_nonneg M K N p s u j) (margin_nonneg M K N p s v j)
    (hi u) (hi v) (hl u) (hl v) (hh u) (hh v)
  have hx : (if j ∈ arc N p s u ∩ arc N p s v then 4*(M:ℝ)^4 else 0) = 4*I u*I v := by
    by_cases h₁ : j ∈ arc N p s u <;> by_cases h₂ : j ∈ arc N p s v <;>
      simp [I,h₁,h₂]
    ring
  dsimp only
  rw [hx]
  unfold F B at he
  linarith only [he]

theorem sum_inter (S : Finset ℕ) (hs : S ⊆ range p) (x : ℝ) :
    ∑ j ∈ range p, (if j ∈ S then x else 0) = S.card * x := by
  have hh : (range p).filter (fun j => j ∈ S) = S := by
    ext j
    simp only [mem_filter]
    exact and_iff_right_of_imp (fun h => hs h)
  rw [← sum_filter,hh,sum_const,nsmul_eq_mul]

theorem grid_pair_bound (h : ArcMesh M K N) (hp : 0 < p) (s : ℝ) (u v : ℕ)
    (he : free2 p M u v) :
    (K:ℝ)*(K-2:ℝ)*p ≤ (M:ℝ)^2*(arc N p s u ∩ arc N p s v).card := by
  have ht := sum_le_sum (s:=range p) (fun j hj => lower_two_point h s u v j hj)
  have hm : 0 < M := lt_of_lt_of_le (by decide) h.hm
  have hh : arc N p s u ∩ arc N p s v ⊆ range p :=
    fun _ hj => (mem_filter.mp (mem_inter.mp hj).1).1
  rw [sum_inter _ hh,sum_add_distrib,sum_sub_distrib,sum_sub_distrib,
    ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum,
    product_two hp hm he (margin_mean M K N p s u) (margin_mean M K N p s v),
    product_two hp hm he (upper_mean h.hm K N p s u) (upper_mean h.hm K N p s v),
    product_two hp hm he (margin_mean M K N p s u) (upper_mean h.hm K N p s v),
    product_two hp hm he (upper_mean h.hm K N p s u) (margin_mean M K N p s v)] at ht
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<M^2 by positivity)
  linarith only [ht]

theorem grid_triple_bound (h : ArcMesh M K N) (hp : 0 < p) (s : ℝ) (u v w : ℕ)
    (he : free3 p M u v w) :
    (M:ℝ)^3*(arc N p s u ∩ arc N p s v ∩ arc N p s w).card ≤ ((K:ℝ)+1)^3*p := by
  let F := upper M K N p s
  let S := arc N p s u ∩ arc N p s v ∩ arc N p s w
  have hs : S ⊆ range p := fun _ hj => (mem_filter.mp (mem_inter.mp hj).2).1
  have ht : ∀ j ∈ range p, (if j ∈ S then (M:ℝ)^6 else 0) ≤ F u j * F v j * F w j := by
    intro j _
    split
    · rename_i hj
      obtain ⟨h₁,h₂⟩ := mem_inter.mp hj
      obtain ⟨h₃,h₄⟩ := mem_inter.mp h₁
      rw [show (M:ℝ)^6 = (M:ℝ)^2*M^2*M^2 by ring]
      exact mul_le_mul
        (mul_le_mul (arc_lower h h₃) (arc_lower h h₄) (sq_nonneg _) (upper_nonneg ..))
        (arc_lower h h₂) (sq_nonneg _) (mul_nonneg (upper_nonneg ..) (upper_nonneg ..))
    · exact mul_nonneg (mul_nonneg (upper_nonneg ..) (upper_nonneg ..)) (upper_nonneg ..)
  have hc := sum_le_sum ht
  have hm : 0 < M := lt_of_lt_of_le (by decide) h.hm
  unfold F at hc
  rw [sum_inter S hs,product_three hp hm he (upper_mean h.hm K N p s u)
    (upper_mean h.hm K N p s v) (upper_mean h.hm K N p s w)] at hc
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<M^3 by positivity)
  unfold S at hc
  linarith only [hc]

end GB18.Mesh
