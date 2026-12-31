import ScaledBlocks

/-! Lower bound from the complete blocks, with all phases allowed. -/
noncomputable section
namespace GB18.Multi.Scaled
open Finset GB18.Mesh GB18.Blend GB18.Label PrimeBlockTools
open scoped Classical
set_option maxHeartbeats 850000
variable {N K p u v a b : ℕ} {σ : ℤ} {s : ℝ}

def slopeStart (N p u b : ℕ) (s : ℝ) (i : ℕ) : ℤ :=
  ⌈-(p:ℝ)/(N:ℝ)-u*s⌉+(b:ℤ)*i

theorem slopeStart_good (hN : 20 ≤ N) {i t : ℕ} (hb : 0<b) (hi : i < (2*p)/(N*b)) (ht : t<b) :
    |((slopeStart N p u b s i+(t:ℤ):ℤ):ℝ)+u*s| ≤ (p:ℝ)/(N:ℝ) := by
  have hq := (Nat.le_div_iff_mul_le (by positivity : 0<N*b)).mp (show i+1≤(2*p)/(N*b) by omega)
  have hq' : ((i:ℝ)+1)*(N*b) ≤ 2*p := by exact_mod_cast hq
  have hh : ((i:ℝ)+1)*b ≤ 2*((p:ℝ)/N) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (by positivity : (0:ℝ)<N)).mpr
    linarith only [hq']
  have ht' : (t:ℝ)+1 ≤ b := by exact_mod_cast (show t+1 ≤ b by omega)
  have h := Int.le_ceil (-(p:ℝ)/(N:ℝ)-u*s)
  have h' := Int.ceil_lt_add_one (-(p:ℝ)/(N:ℝ)-u*s)
  unfold slopeStart
  rw [abs_le]
  rw [neg_div] at h h' ⊢
  push_cast
  constructor
  · linarith only [h,(Nat.cast_nonneg t : (0:ℝ) ≤ t),mul_nonneg (Nat.cast_nonneg b : (0:ℝ) ≤ b) (Nat.cast_nonneg i)]
  · linarith only [h',ht',hh]

theorem slopeStart_sep {i j : ℕ} (h : slopeStart N p u b s i < slopeStart N p u b s j) :
    slopeStart N p u b s i+b ≤ slopeStart N p u b s j := by
  have hij : i<j := by
    by_contra! h'
    have := mul_le_mul_of_nonneg_left (show (j:ℤ) ≤ i by omega) (Int.natCast_nonneg b)
    unfold slopeStart at h
    omega
  unfold slopeStart
  have := mul_le_mul_of_nonneg_left (show (i:ℤ)+1 ≤ j by omega) (Int.natCast_nonneg b)
  rw [mul_add,mul_one] at this
  omega

theorem slopeStart_inj (hb : 0<b) :
    Function.Injective (slopeStart N p u b s) := by
  intro i j hij
  unfold slopeStart at hij
  have := mul_left_cancel₀ (show (b:ℤ) ≠ 0 by omega) (add_left_cancel hij)
  omega

theorem slope_pair_tally (hN : 20 ≤ N) (hK : 2*(a+b)<K*N) (hp : 0<p) (hu : u.Coprime p)
    (hc : a.Coprime b) (hb : 0<b) (hb' : b.Coprime p)
    (hσ : |σ|=1) (hs : (p:ℤ) ∣ (b:ℤ)*σ*v-a*u) (s : ℝ) :
    ((2*p)/(N*b))*((2*b)/N) ≤ (arc N p s u ∩ arc N p s v).card + (K) := by
  let I := range ((2*p)/(N*b)) ×ˢ range ((2*b)/N)
  let X := fun i : ℕ × ℕ => slopeStart N p u b s i.1
  let V := σ*v
  let L := fun i => ((a:ℝ)*X i+(b:ℝ)*V*s-(b:ℝ)*p/(N:ℝ))/p
  let R := fun i : ℕ × ℕ => ⌈L i⌉+(i.2:ℤ)
  rw [show (2*p)/(N*b)*((2*b)/N) = I.card by simp [I]]
  apply slope_box_count (X:=X) (R:=R) hN hK hp hu hc hb hb' hσ hs
  · intro i hi t ht
    exact slopeStart_good hN hb (mem_range.mp (mem_product.mp hi).1) ht
  · intro i hi
    have hi' := mem_range.mp (mem_product.mp hi).2
    have hN' : (0:ℝ)<N := by positivity
    have hi'' : ((i.2:ℝ)+1) ≤ 2*((b:ℝ)/N) := by
      rw [← mul_div_assoc]
      apply (le_div_iff₀ hN').mpr
      exact_mod_cast (Nat.le_div_iff_mul_le (show 0<N by omega)).mp (Nat.succ_le_of_lt hi')
    have hpR : (0:ℝ)<p := by positivity
    have h₁ := (div_le_iff₀ hpR).mp (Int.le_ceil (L i))
    have h₂ : ((R i:ℝ) - ((i.2:ℝ)+1))*(p:ℝ) ≤
        (a:ℝ)*X i+(b:ℝ)*V*s-(b:ℝ)*p/(N:ℝ) := by
      apply (le_div_iff₀ hpR).mp
      change _ ≤ L i
      unfold R
      push_cast
      linarith only [Int.ceil_lt_add_one (L i)]
    change |(a:ℝ)*X i-(p:ℝ)*R i+(b:ℝ)*V*s| ≤ (b:ℝ)*p/(N:ℝ)
    rw [abs_le]
    constructor
    · linarith only [h₂,mul_le_mul_of_nonneg_right hi'' hpR.le,
        show (b:ℝ)*p/N=(b/N)*(p:ℝ) by ring]
    · unfold R
      push_cast
      linarith only [h₁,mul_nonneg hpR.le (Nat.cast_nonneg i.2)]
  · exact fun _ _ _ _ h => slopeStart_sep h
  · intro i _ j _ hX hR
    have hL : L i=L j := by unfold L; rw [hX]
    unfold R at hR
    rw [hL] at hR
    exact Prod.ext (slopeStart_inj hb hX) (by omega)

end GB18.Multi.Scaled
