import TwoPins
import FibreCriterion

/-! Along the u-grid a separated residue w cannot remain in one bad arc
for more than floor(p/2000)+1 consecutive positions. -/
namespace GB18.Multi
open Finset GB18.Mesh GB18.Blend GB18.Label PrimeBlockTools
open scoped Classical
set_option maxHeartbeats 850000
variable {p : ℕ}


variable {u w : ℕ} {s : ℝ} {m : ℤ}

theorem step_nonzero (hf : free2 p 200 u w) {r : ℤ}
    (hr : (p:ℤ) ∣ r*u - w) : 200 ≤ |r| := by
  by_contra! hn
  have := (hf r (-1) (by omega) (by norm_num) (by simpa [sub_eq_add_neg] using hr)).2
  omega

theorem progression_escape (hp : 0 < p) (hu : u.Coprime p)
    (hf : free2 p 200 u w) (y : ℕ → ℤ) (q : ℕ) (hq : p < 2000*q)
    (hd : ∀ i ≤ q, (p:ℤ) ∣ y i*u - w*(m+i))
    (hb : ∀ i ≤ q, |(y i:ℝ)+(w:ℝ)*s| ≤ (p:ℝ)/20) : False := by
  have hq' : 1 ≤ q := by omega
  have hs (i : ℕ) (hi : i < q) : (p:ℤ) ∣ (y (i+1)-y i)*u - w := by
    convert dvd_sub (hd (i+1) hi) (hd i hi.le) using 1
    push_cast
    ring
  let r := y 1-y 0
  have hr : (p:ℤ) ∣ r*u - w := hs 0 hq'
  have h₀ := abs_le.mp (hb 0 (Nat.zero_le q))
  have h₁ := abs_le.mp (hb 1 hq')
  have hp' : (0:ℝ) < p := by positivity
  have he (i : ℕ) (hi : i < q) : y (i+1)-y i = r := by
    apply sub_eq_zero.mp
    apply unit_coeff (M:=p) le_rfl hu
    · have h₂ := abs_le.mp (hb i hi.le)
      have h₃ := abs_le.mp (hb (i+1) hi)
      have ht : |((y (i+1)-y i-r:ℤ):ℝ)| < (p:ℝ) := by
        unfold r
        push_cast
        rw [abs_lt]
        constructor <;> linarith only [h₀.1,h₀.2,h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,hp']
      exact_mod_cast ht
    · convert dvd_sub (hs i hi) hr using 1
      ring
  have hy (i : ℕ) (hi : i ≤ q) : y i-y 0=(i:ℤ)*r := by
    induction i with
    | zero => simp
    | succ i ih =>
      push_cast
      linear_combination he i hi + ih (by omega)
  have h₂ := abs_le.mp (hb q le_rfl)
  have h₃ : |((y q-y 0:ℤ):ℝ)| ≤ (p:ℝ)/10 := by
    push_cast
    rw [abs_le]
    constructor <;> linarith only [h₀.1,h₀.2,h₂.1,h₂.2]
  rw [hy q le_rfl,Int.cast_mul,abs_mul,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)] at h₃
  have hl : (200:ℝ) ≤ |(r:ℝ)| := by exact_mod_cast step_nonzero hf hr
  have hq₀ : (p:ℝ) < 2000*q := by exact_mod_cast hq
  linarith only [h₃,hq₀,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg q)]

theorem consecutive_escape (hp : 0 < p) (hu : u.Coprime p)
    (hf : free2 p 200 u w) (s : ℝ) (m : ℤ) :
    ∃ i : ℕ, i ≤ p/2000+1 ∧ gridResidue u p (m+i) ∉ arc 20 p s w := by
  let q := p/2000+1
  let j := fun i : ℕ => gridResidue u p (m+i)
  by_contra! hh
  have hk (i : ℕ) (hi : i ≤ q) :
      ∃ k : ℤ, |(w:ℝ)*((j i+s)/p)-k| ≤ 1/20 := by
    obtain ⟨_,k,hk⟩ := mem_filter.mp (hh i hi)
    exact ⟨k,by simpa [j] using hk⟩
  let k := fun i => if hi : i ≤ q then (hk i hi).choose else 0
  let y := fun i => (w:ℤ)*j i-p*k i
  apply progression_escape (s:=s) (m:=m) hp hu hf y q (by unfold q; omega)
  · intro i hi
    obtain ⟨l,hl⟩ := gridResidue_solution u p hu hp (m+i)
    refine ⟨w*l-u*k i,?_⟩
    unfold y j
    linear_combination (w:ℤ)*hl
  · intro i hi
    have he : |(w:ℝ)*((j i+s)/p)-k i| ≤ 1/20 := by
      simpa only [k,dite_eq_left hi] using (hk i hi).choose_spec
    have he' := (grid_witness_iff w p (j i) hp (1/20) s (k i)).mp
      (by simpa only [mul_div_assoc] using he)
    unfold y
    rw [abs_le]
    constructor <;> linarith only [he'.1,he'.2]

end GB18.Multi
