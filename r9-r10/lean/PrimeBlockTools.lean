import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Union
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Private working file for the prime block. The finite grid count follows
Orc-Lee-Chem/LonelyRunner at 2d0f3ded, modules SingleSpeedMeasure and
CoprimeGridCount. The final result requires a separate overlap estimate. -/

noncomputable section
open Set
open scoped BigOperators Classical
namespace PrimeBlockTools

def forbidden (v : ℕ) (r : ℝ) : Set ℝ :=
  {t | ∃ k : ℤ, |(v : ℝ) * t - (k : ℝ)| ≤ r}

def integerWindow (L U : ℝ) : Finset ℤ := Finset.Icc ⌈L⌉ ⌊U⌋
def gridResidue (a b : ℕ) (m : ℤ) : ℕ := ((Nat.gcdA a b*m) % (b:ℤ)).toNat
def eligibleGrid (a b : ℕ) (r z : ℝ) : Finset ℕ :=
  (Finset.range b).filter (fun j => (j+z)/(b:ℝ)∈forbidden a r)

theorem mem_integerWindow {L U : ℝ} {m : ℤ} :
    m∈integerWindow L U ↔ L≤(m:ℝ) ∧ (m:ℝ)≤U := by
  simp [integerWindow,Int.ceil_le,Int.le_floor]

theorem integerWindow_card_bounds {L U : ℝ} (hLU : L≤U) :
    U-L-1≤((integerWindow L U).card:ℝ) ∧ ((integerWindow L U).card:ℝ)≤U-L+1 := by
  have he : ⌈L⌉≤⌊U⌋+1 := Int.ceil_le.mpr (by
    push_cast
    linarith [Int.lt_floor_add_one U])
  have hc := Int.card_Icc_of_le ⌈L⌉ ⌊U⌋ he
  have hcR := congrArg (fun t : ℤ => (t:ℝ)) hc
  push_cast at hcR
  change ((integerWindow L U).card:ℝ)=(⌊U⌋:ℝ)+1-(⌈L⌉:ℝ) at hcR
  have hfl := Int.lt_floor_add_one U
  have hcl := Int.ceil_lt_add_one L
  constructor <;> linarith [Int.floor_le U,Int.le_ceil L]

theorem gridResidue_lt (a b : ℕ) (hb : 0<b) (m : ℤ) : gridResidue a b m<b := by
  have hbI : (0:ℤ)<b := by exact_mod_cast hb
  have hlo := Int.emod_nonneg (Nat.gcdA a b*m) hbI.ne'
  have hhi := Int.emod_lt_of_pos (Nat.gcdA a b*m) hbI
  unfold gridResidue
  exact_mod_cast (show ((Nat.gcdA a b*m) % (b:ℤ)).toNat < (b:ℤ) by
    rwa [Int.toNat_of_nonneg hlo])

theorem gridResidue_solution (a b : ℕ) (hab : a.Coprime b) (hb : 0<b) (m : ℤ) :
    ∃ k : ℤ,(a:ℤ)*(gridResidue a b m:ℤ)-(b:ℤ)*k=m := by
  have hz := Nat.gcd_eq_gcd_ab a b
  rw [hab.gcd_eq_one] at hz
  norm_num only [Int.natCast_one] at hz
  have hbI : (0:ℤ)<b := by exact_mod_cast hb
  let e := Nat.gcdA a b*m
  have hrem : (gridResidue a b m:ℤ)=e % (b:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hbI.ne')
  have he := Int.mul_ediv_add_emod e (b:ℤ)
  rw [←hrem] at he
  refine ⟨-Nat.gcdB a b*m-(a:ℤ)*(e/(b:ℤ)),?_⟩
  dsimp [e] at he ⊢
  linear_combination -m*hz+(a:ℤ)*he

theorem solution_gridResidue (a b : ℕ) (hab : a.Coprime b) {j : ℕ} (hj : j<b)
    (m k : ℤ) (h : (a:ℤ)*(j:ℤ)-(b:ℤ)*k=m) : gridResidue a b m=j := by
  have hz := Nat.gcd_eq_gcd_ab a b
  rw [hab.gcd_eq_one] at hz
  norm_num only [Int.natCast_one] at hz
  have he : Nat.gcdA a b*m=(b:ℤ)*(-Nat.gcdB a b*(j:ℤ)-Nat.gcdA a b*k)+(j:ℤ) := by
    linear_combination -(j:ℤ)*hz-Nat.gcdA a b*h
  have hji : (j:ℤ)<b := by exact_mod_cast hj
  simp [gridResidue,he,Int.add_emod,
    Int.emod_eq_of_lt (Int.natCast_nonneg j) hji]

theorem grid_witness_iff (a b j : ℕ) (hb : 0<b) (r z : ℝ) (k : ℤ) :
    |(a:ℝ)*((j:ℝ)+z)/(b:ℝ)-(k:ℝ)|≤r ↔
      -((b:ℝ)*r)-(a:ℝ)*z≤((a:ℤ)*(j:ℤ)-(b:ℤ)*k:ℤ) ∧
      (((a:ℤ)*(j:ℤ)-(b:ℤ)*k:ℤ):ℝ)≤(b:ℝ)*r-(a:ℝ)*z := by
  have hbR : (0:ℝ)<b := by exact_mod_cast hb
  rw [abs_le]
  have h1 : -(r:ℝ)≤(a:ℝ)*((j:ℝ)+z)/(b:ℝ)-(k:ℝ) ↔
      -(b:ℝ)*r-(a:ℝ)*z≤((a:ℤ)*(j:ℤ)-(b:ℤ)*k:ℤ) := by
    rw [le_sub_iff_add_le,le_div_iff₀ hbR]
    push_cast
    constructor <;> intro h <;> nlinarith only [h]
  have h2 : (a:ℝ)*((j:ℝ)+z)/(b:ℝ)-(k:ℝ)≤r ↔
      (((a:ℤ)*(j:ℤ)-(b:ℤ)*k:ℤ):ℝ)≤(b:ℝ)*r-(a:ℝ)*z := by
    rw [sub_le_iff_le_add,div_le_iff₀ hbR]
    push_cast
    constructor <;> intro h <;> nlinarith only [h]
  simpa only [neg_mul] using and_congr h1 h2

theorem eligibleGrid_eq_image (a b : ℕ) (hab : a.Coprime b) (hb : 0<b) (r z : ℝ) :
    eligibleGrid a b r z=(integerWindow (-((b:ℝ)*r)-(a:ℝ)*z) ((b:ℝ)*r-(a:ℝ)*z)).image (gridResidue a b) := by
  ext j
  constructor
  · intro hj
    obtain ⟨hj,hjx⟩ := Finset.mem_filter.mp hj
    obtain ⟨k,hk⟩ := hjx
    have hm := (grid_witness_iff a b j hb r z k).mp (by simpa [mul_div_assoc] using hk)
    exact Finset.mem_image.mpr ⟨(a:ℤ)*(j:ℤ)-(b:ℤ)*k,mem_integerWindow.mpr hm,
      solution_gridResidue a b hab (Finset.mem_range.mp hj) _ k rfl⟩
  · intro hj
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨k,hk⟩ := gridResidue_solution a b hab hb m
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (gridResidue_lt a b hb m),k,?_⟩
    have hh := (grid_witness_iff a b (gridResidue a b m) hb r z k).mpr (by
      rw [hk]
      exact mem_integerWindow.mp hm)
    simpa [mul_div_assoc] using hh

theorem gridResidue_inj_window (a b : ℕ) (hab : a.Coprime b) (hb : 0<b)
    (r z : ℝ) (hr : r<1/2) :
    Set.InjOn (gridResidue a b) (integerWindow (-((b:ℝ)*r)-(a:ℝ)*z) ((b:ℝ)*r-(a:ℝ)*z)) := by
  intro m hm l hl heq
  obtain ⟨k,hk⟩ := gridResidue_solution a b hab hb m
  obtain ⟨k',hk'⟩ := gridResidue_solution a b hab hb l
  rw [heq] at hk
  have hd : (b:ℤ)∣m-l := ⟨k'-k,by linear_combination hk'-hk⟩
  have hmR := mem_integerWindow.mp hm
  have hlR := mem_integerWindow.mp hl
  have hbR : (0:ℝ)<b := by exact_mod_cast hb
  have hdist : |((m-l:ℤ):ℝ)|<(b:ℝ) := by
    push_cast
    rw [abs_lt]
    constructor <;> nlinarith only [hmR.1,hmR.2,hlR.1,hlR.2,mul_pos hbR (show 0<1-2*r by linarith)]
  have hdistI : |m-l|<(b:ℤ) := by exact_mod_cast hdist
  exact sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hd hdistI)

theorem eligibleGrid_card_bounds (a b : ℕ) (hab : a.Coprime b) (hb : 0<b)
    {r : ℝ} (hr : 0≤r) (hrhalf : r<1/2) (z : ℝ) :
    2*(b:ℝ)*r-1≤((eligibleGrid a b r z).card:ℝ) ∧
      ((eligibleGrid a b r z).card:ℝ)≤2*(b:ℝ)*r+1 := by
  rw [eligibleGrid_eq_image a b hab hb r z,Finset.card_image_of_injOn (gridResidue_inj_window a b hab hb r z hrhalf)]
  have hbR : (0:ℝ)≤b := Nat.cast_nonneg _
  have hh := integerWindow_card_bounds (show -((b:ℝ)*r)-(a:ℝ)*z≤(b:ℝ)*r-(a:ℝ)*z by
    nlinarith only [mul_nonneg hbR hr])
  constructor <;> linarith only [hh.1,hh.2]

def rho (x : ℝ) : ℝ := min (Int.fract x) (1 - Int.fract x)

theorem rho_of_all_integers {r x : ℝ} (h : ∀ k : ℤ, r ≤ |x - (k : ℝ)|) :
    r ≤ rho x := by
  have h₀ := h ⌊x⌋
  have h₁ := h (⌊x⌋ + 1)
  push_cast at h₁
  rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le x))] at h₀
  rw [abs_of_nonpos (sub_nonpos.mpr (Int.lt_floor_add_one x).le)] at h₁
  unfold rho Int.fract
  exact le_min h₀ (by linarith only [h₁])

/-- Count only new bad positions. D a may omit part of the overlap.
Every discounted position must already be bad for some smaller speed. -/
theorem exists_outside_discounted_union
    (B : Finset ℕ) (E D : ℕ → Finset ℕ) (p : ℕ)
    (hD : ∀ a ∈ B, ∀ j ∈ D a, ∃ u ∈ B, u < a ∧ j ∈ E u)
    (hcost : ∑ a ∈ B, ((E a) \ (D a)).card < p) :
    ∃ j < p, ∀ a ∈ B, j ∉ E a := by
  let T := B.biUnion (fun a => E a \ D a)
  have hc : T.card < (Finset.range p).card := by
    rw [Finset.card_range]
    exact lt_of_le_of_lt Finset.card_biUnion_le hcost
  obtain ⟨j,hj,hjt⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  refine ⟨j,Finset.mem_range.mp hj,?_⟩
  intro a ha hja
  let S := B.filter (fun u => j ∈ E u)
  have hS : S.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨ha,hja⟩⟩
  obtain ⟨hm,hjm⟩ := Finset.mem_filter.mp (S.min'_mem hS)
  apply hjt
  refine Finset.mem_biUnion.mpr ⟨S.min' hS,hm,Finset.mem_sdiff.mpr ⟨hjm,?_⟩⟩
  intro hd
  obtain ⟨u,hu,hum,hju⟩ := hD _ hm j hd
  exact (not_lt_of_ge (S.min'_le u (Finset.mem_filter.mpr ⟨hu,hju⟩))) hum

theorem cost_of_overlap
    (B : Finset ℕ) (D : ℕ → Finset ℕ) (p : ℕ) (z r : ℝ)
    (hp : 0 < p) (hr : 0 ≤ r) (hrhalf : r < 1 / 2)
    (hc : ∀ a ∈ B, a.Coprime p)
    (hoverlap : (B.card : ℝ) * (2 * p * r + 1) <
      p + ∑ a ∈ B, (((eligibleGrid a p r z) ∩ D a).card : ℝ)) :
    ∑ a ∈ B, ((eligibleGrid a p r z) \ D a).card < p := by
  have bound : ∑ a ∈ B, ((eligibleGrid a p r z).card : ℝ) ≤
      (B.card : ℝ) * (2 * p * r + 1) := by
    calc
      _ ≤ ∑ _a ∈ B, (2 * (p : ℝ) * r + 1) :=
        Finset.sum_le_sum (fun a ha => (eligibleGrid_card_bounds a p (hc a ha) hp hr hrhalf z).2)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have sum_eq :
      (∑ a ∈ B, (((eligibleGrid a p r z) \ D a).card : ℝ)) +
        (∑ a ∈ B, (((eligibleGrid a p r z) ∩ D a).card : ℝ)) =
        ∑ a ∈ B, ((eligibleGrid a p r z).card : ℝ) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    exact_mod_cast Finset.card_sdiff_add_card_inter (eligibleGrid a p r z) (D a)
  have hlt : ∑ a ∈ B, (((eligibleGrid a p r z) \ D a).card : ℝ) < (p : ℝ) := by
    linarith only [sum_eq, bound, hoverlap]
  rw [← Nat.cast_sum] at hlt
  exact_mod_cast hlt

/-- Sufficient condition at a single safe phase. The members of A are
the speeds divisible by p after division. The members of B are unchanged. -/
theorem prime_block_of_overlap
    (A B : Finset ℕ) (D : ℕ → Finset ℕ) (p : ℕ) (z r : ℝ)
    (hp : 0 < p) (hz : 0 < z) (hr : 0 ≤ r) (hrhalf : r < 1 / 2)
    (hA : ∀ d ∈ A, ∀ k : ℤ, r ≤ |(d : ℝ) * z - (k : ℝ)|)
    (hc : ∀ a ∈ B, a.Coprime p)
    (hD : ∀ a ∈ B, ∀ j ∈ D a, ∃ u ∈ B, u < a ∧ j ∈ eligibleGrid u p r z)
    (hoverlap : (B.card : ℝ) * (2 * p * r + 1) <
      p + ∑ a ∈ B, (((eligibleGrid a p r z) ∩ D a).card : ℝ)) :
    ∃ t : ℝ, 0 < t ∧
      (∀ d ∈ A, r ≤ rho (((p * d : ℕ) : ℝ) * t)) ∧
      (∀ a ∈ B, r ≤ rho ((a : ℝ) * t)) := by
  have hcost := cost_of_overlap B D p z r hp hr hrhalf hc hoverlap
  obtain ⟨j,hj,hout⟩ := exists_outside_discounted_union B
    (fun a => eligibleGrid a p r z) D p hD hcost
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  refine ⟨((j : ℝ) + z) / (p : ℝ), div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg j) hz) hpR, ?_, ?_⟩
  · intro d hd
    apply rho_of_all_integers
    intro k
    have hh := hA d hd (k - (d : ℤ) * j)
    push_cast at hh ⊢
    rw [show (p : ℝ) * d * ((j + z) / (p : ℝ)) - k =
        d * z - ((k : ℝ) - d * j) by field_simp; ring]
    exact hh
  · intro a ha
    apply rho_of_all_integers
    intro k
    by_contra! h
    exact hout a ha (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,k,h.le⟩)


/-- The first phase always exists. The auxiliary modulus is one more than a
common multiple of the divided speeds and is large enough for the union bound. -/
theorem exists_safe_phase (A : Finset ℕ) (N : ℕ) (hN : 3 ≤ N)
    (hA : ∀ a ∈ A, 0 < a) (hsize : 2 * A.card < N) :
    ∃ z : ℝ, 0 < z ∧ ∀ d ∈ A, ∀ k : ℤ, 1 / (N : ℝ) < |(d : ℝ) * z - (k : ℝ)| := by
  let M := ∏ d ∈ A, d
  let q := M * (A.card * N) + 1
  have hm : 0 < M := Nat.pos_of_ne_zero
    (Finset.prod_ne_zero_iff.mpr (fun d hd => (hA d hd).ne'))
  have hq : 0 < q := Nat.succ_pos _
  have hqsize : A.card * N < q := Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ hm)
  have hc : ∀ d ∈ A, d.Coprime q := by
    intro d hd
    have hdM : d ∣ M := Finset.dvd_prod_of_mem (fun x : ℕ => x) hd
    obtain ⟨l,hl⟩ := hdM
    unfold q
    rw [hl,Nat.mul_assoc,Nat.coprime_mul_left_add_right]
    exact Nat.coprime_one_right d
  have hnR : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hn : (0 : ℝ) < N := by linarith
  have hhalf : 1 / (N : ℝ) < 1 / 2 := by rw [div_lt_div_iff₀ hn (by norm_num)]; linarith
  have hbudget : (A.card : ℝ) * (2 * q * (1 / (N : ℝ)) + 1) < q := by
    have h₁ : 2 * (A.card : ℝ) + 1 ≤ N := by exact_mod_cast hsize
    have h₂ : (A.card : ℝ) * N < q := by exact_mod_cast hqsize
    have h₃ := mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
    field_simp
    linarith only [h₂,h₃]
  have hcost := cost_of_overlap A (fun _ => ∅) q 1 (1 / (N : ℝ))
    hq (div_nonneg zero_le_one hn.le) hhalf hc (by simpa using hbudget)
  obtain ⟨j,hj,hout⟩ := exists_outside_discounted_union A
    (fun d => eligibleGrid d q (1 / (N : ℝ)) 1) (fun _ => ∅) q
    (by intro a ha i hi; simp at hi) hcost
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  refine ⟨((j : ℝ) + 1) / (q : ℝ),div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg j) zero_lt_one) hqR,?_⟩
  intro d hd k
  by_contra! h
  exact hout d hd (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,k,h⟩)


def divided {ι : Type} [Fintype ι] (p : ℕ) (v : ι → ℕ) : Finset ℕ :=
  (Finset.univ.filter (fun i => p ∣ v i)).image (fun i => v i / p)

def remaining {ι : Type} [Fintype ι] (p : ℕ) (v : ι → ℕ) : Finset ℕ :=
  (Finset.univ.filter (fun i => ¬ p ∣ v i)).image v

def safePhase {ι : Type} [Fintype ι] (N p : ℕ) (v : ι → ℕ) (z : ℝ) : Prop :=
  0 < z ∧ ∀ d ∈ divided p v, ∀ k : ℤ, 1 / (N : ℝ) < |(d : ℝ) * z - (k : ℝ)|

theorem safe_phase_for_block (N p : ℕ) (hN : 20 ≤ N)
    (v : Fin (N - 1) → ℕ) (hv : ∀ i, 0 < v i)
    (hm : (Finset.univ.filter (fun i => p ∣ v i)).card = 2 * N / 5) :
    ∃ z, safePhase N p v z := by
  have ha : ∀ d ∈ divided p v, 0 < d := by
    intro d hd
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hd
    have hdiv := (Finset.mem_filter.mp hi).2
    exact Nat.pos_of_mul_pos_left (show 0 < p * (v i / p) by rw [Nat.mul_div_cancel' hdiv]; exact hv i)
  have hc : (divided p v).card ≤ 2 * N / 5 :=
    Finset.card_image_le.trans hm.le
  exact exists_safe_phase (divided p v) N (by omega) ha (by omega)

def overlapAt {ι : Type} [Fintype ι] (N p : ℕ) (v : ι → ℕ) (z : ℝ) : Prop :=
  let E := fun a => eligibleGrid a p (1 / (N : ℝ)) z
  let B := remaining p v
  ∃ D : ℕ → Finset ℕ,
    (∀ a ∈ B, ∀ j ∈ D a, ∃ u ∈ B, u < a ∧ j ∈ E u) ∧
    (B.card : ℝ) * (2 * p * (1 / (N : ℝ)) + 1) <
      p + ∑ a ∈ B, (((E a) ∩ D a).card : ℝ)

/-- The remaining mathematical hypothesis is the existence of enough
overlap at some safe phase. The safe phase alone has been proved above. -/
theorem prime_block_reduction (N p : ℕ) (hN : 20 ≤ N) (hp : p.Prime)
    (v : Fin (N - 1) → ℕ)
    (h : ∃ z, safePhase N p v z ∧ overlapAt N p v z) :
    let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1 / (N : ℝ) ≤ ρ ((v i : ℝ) * t) := by
  obtain ⟨z,⟨hz,hA⟩,D,hD,hoverlap⟩ := h
  have hs : (20 : ℝ) ≤ N := by exact_mod_cast hN
  have hn : (0 : ℝ) < N := by linarith
  have hhalf : 1 / (N : ℝ) < 1 / 2 := by rw [div_lt_div_iff₀ hn (by norm_num)]; linarith
  have hc : ∀ a ∈ remaining p v, a.Coprime p := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    exact (hp.coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hi).2).symm
  obtain ⟨t,ht,htA,htB⟩ := prime_block_of_overlap
    (divided p v) (remaining p v) D p z (1 / (N : ℝ))
    hp.pos hz (div_nonneg zero_le_one hn.le) hhalf (fun d hd k => (hA d hd k).le)
    hc hD hoverlap
  refine ⟨t,ht,?_⟩
  intro i
  by_cases hpi : p ∣ v i
  · have hi : v i / p ∈ divided p v :=
      Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hpi⟩,rfl⟩
    have hh := htA _ hi
    rw [Nat.mul_div_cancel' hpi] at hh
    exact hh
  · exact htB _ (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hpi⟩,rfl⟩)

end PrimeBlockTools
