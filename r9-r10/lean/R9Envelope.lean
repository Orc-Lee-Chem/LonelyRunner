import R9Assembled

/- The R9 auxiliary-grid argument.  The integer drift q is retained throughout. -/
noncomputable section
open scoped BigOperators Classical
open PrimeBlockTools
namespace R9Corank

/- Length L+1 progressions of actual clock positions. The sign of z is explicit. -/
def orbitPoint (p k j : ℕ) (s : ℝ) (i : ℕ) : ℝ :=
  ((j : ℝ) + s + (i : ℝ)*k) / p

def envRadius (N p L : ℕ) (z : ℤ) : ℝ :=
  1/(N : ℝ) + (L : ℝ)* |(z : ℝ)| / (2*p)

def envStart (s : ℝ) (b L : ℕ) (z : ℤ) : ℝ :=
  s + (L : ℝ)*z/(2*b)

def envCost (N p L : ℕ) (z : ℤ) : ℕ :=
  2*p + N + N*L*z.natAbs

theorem env_cover (N p k j i L b : ℕ) (s : ℝ) (z : ℤ)
    (hp : 0 < p) (hb : 0 < b) (hi : i ≤ L) (hj : j < p)
    (hz : (p : ℤ) ∣ (b : ℤ)*k-z)
    (hbad : ∃ n : ℤ, |(b : ℝ)*orbitPoint p k j s i - n| ≤ 1/(N : ℝ)) :
    j ∈ eligibleGrid b p (envRadius N p L z) (envStart s b L z) := by
  obtain ⟨q,hq⟩ := hz
  obtain ⟨n,hn⟩ := hbad
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hi' : (i : ℝ) ≤ L := by exact_mod_cast hi
  have hq' : (b : ℝ)*k-z = (p : ℝ)*q := by exact_mod_cast hq
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, n - (i : ℤ)*q,?_⟩
  push_cast
  have he : (b : ℝ)*(((j : ℝ)+envStart s b L z) / p) - ((n : ℝ)-(i : ℝ)*q) =
      ((b : ℝ)*orbitPoint p k j s i - n) + ((L : ℝ)-2*i)*z / (2*(p : ℝ)) := by
    unfold envStart orbitPoint
    field_simp
    linear_combination -2*(i : ℝ)*hq'
  rw [he]
  apply le_trans (abs_add_le _ _)
  apply add_le_add hn
  rw [abs_div,abs_mul,abs_of_pos (show (0 : ℝ) < 2 * p by linarith)]
  apply div_le_div_of_nonneg_right _ (by linarith)
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i]

theorem env_cost (N p b L : ℕ) (s : ℝ) (z : ℤ)
    (hn : 0 < N) (hp : 0 < p) (hc : b.Coprime p) :
    N*(eligibleGrid b p (envRadius N p L z) (envStart s b L z)).card ≤ envCost N p L z := by
  let R := envRadius N p L z
  let x := envStart s b L z
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hn' : (0 : ℝ) < N := by exact_mod_cast hn
  have hR : 0 ≤ R := by
    unfold R envRadius
    exact add_nonneg (div_nonneg zero_le_one hn'.le)
      (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) (by linarith))
  have hi := integerWindow_card_bounds (show -((p : ℝ)*R)-(b : ℝ)*x ≤
      (p : ℝ)*R-(b : ℝ)*x by linarith [mul_nonneg hp'.le hR])
  have he : (N : ℝ) * ((p : ℝ)*R-(b : ℝ)*x - (-((p : ℝ)*R)-(b : ℝ)*x) + 1)
      = (envCost N p L z : ℝ) := by
    unfold R envRadius envCost
    push_cast
    rw [show (z.natAbs : ℝ) = |(z : ℝ)| by
      rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]]
    field_simp
    ring
  rw [eligibleGrid_eq_image b p hc hp]
  apply le_trans (Nat.mul_le_mul_left N Finset.card_image_le)
  have hh := (mul_le_mul_of_nonneg_left hi.2 hn'.le).trans he.le
  exact_mod_cast hh

/-- All L+1 shifts survive simultaneously on the main group. -/
theorem env_escape (N p k L : ℕ) (s : ℝ) (M : Finset ℕ) (z : ℕ → ℤ)
    (hn : 0 < N) (hp : 0 < p)
    (hc : ∀ b ∈ M, 0 < b ∧ b.Coprime p ∧ (p : ℤ) ∣ (b : ℤ)*k-z b)
    (hcost : ∑ b ∈ M, envCost N p L (z b) < N*p) :
    ∃ j < p, ∀ b ∈ M, ∀ i ≤ L, ∀ n : ℤ,
      1 / (N : ℝ) < |(b : ℝ)*orbitPoint p k j s i-n| := by
  let G (b : ℕ) := eligibleGrid b p (envRadius N p L (z b)) (envStart s b L (z b))
  have ht := Finset.sum_le_sum (s := M) (fun b hb => env_cost N p b L s (z b) hn hp (hc b hb).2.1)
  rw [← Finset.mul_sum] at ht
  have hu : (M.biUnion G).card < (Finset.range p).card := by
    rw [Finset.card_range]
    exact Finset.card_biUnion_le.trans_lt (Nat.lt_of_mul_lt_mul_left (ht.trans_lt hcost))
  obtain ⟨j,hj,hout⟩ := Finset.exists_mem_notMem_of_card_lt_card hu
  refine ⟨j,Finset.mem_range.mp hj,?_⟩
  intro b hb i hi n
  by_contra! h
  obtain ⟨hb₀,_,hz⟩ := hc b hb
  exact hout (Finset.mem_biUnion.mpr ⟨b,hb,
    env_cover N p k j i L b s (z b) hp hb₀ hi (Finset.mem_range.mp hj) hz ⟨n,h⟩⟩)

#print axioms env_cover
#print axioms env_cost
#print axioms env_escape
end R9Corank
