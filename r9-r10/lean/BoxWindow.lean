import BoxMeans

/-! A window in any number of independent directions. -/
noncomputable section
namespace GB18.Mesh
open Finset PrimeBlockTools
open scoped Classical
set_option maxHeartbeats 850000

variable {ι κ : Type} {u : ι → ℕ} {S : Finset ι}
    {v : κ → ℕ} {B : Finset κ} {N p M K L R : ℕ}

def joint (M K p : ℕ) (z : ℝ) (u : ι → ℕ) (S : Finset ι) (j : ℕ) :=
  ∏ i ∈ S, glow M K p z (u i) j

def missing (M K p : ℕ) (z : ℝ) (u : ι → ℕ) (S : Finset ι) (i : ι) (j : ℕ) :=
  rim M K p z (u i) j * joint M K p z u (S.erase i) j

theorem joint_sum (hp : 0 < p) (hm : 2 ≤ M) (h : independentBox p M u S)
    (K : ℕ) (z : ℝ) :
    ∑ j ∈ range p, joint M K p z u S j = p * ((K:ℝ)/M)^S.card := by
  have hh := box_product hp (by omega) h _ _ (fun i => glow_mean hm K p z (u i))
  simpa only [prod_const,joint] using hh

theorem missing_sum (hp : 0 < p) (hm : 2 ≤ M) (h : independentBox p M u S)
    (hk : 0 < K) (z : ℝ) {i : ι} (hi : i ∈ S) :
    ∑ j ∈ range p, missing M K p z u S i j = p * ((K:ℝ)/M)^S.card / K := by
  have h' : independentBox p M u (insert i (S.erase i)) := by rwa [insert_erase hi]
  obtain ⟨he,ha⟩ := h'.reduce (by omega) (notMem_erase i S)
  have hc := (rim_mean hm K p z (u i)).weighted (joint M K p z u (S.erase i))
    (ha.weighted hp (by omega) _ _ (fun k => glow_mean hm K p z (u k)))
  rw [joint_sum hp hm he,card_erase_of_mem hi] at hc
  have hn : (0:ℝ)<K := by positivity
  have hs : 0 < S.card := card_pos.mpr ⟨i,hi⟩
  have ht : p*((K:ℝ)/M)^S.card/K =
      p*((K:ℝ)/M)^(S.card-1)*(1/M) := by
    conv_lhs => rw [← Nat.sub_add_cancel hs,pow_succ]
    field_simp
  rw [ht]
  simpa only [missing,mul_comm] using hc

theorem weighted_bad (hp : 0 < p) (hm : 2 ≤ M) (h : independentBox p M u S)
    (he : ArcMesh L R N) (K : ℕ) (s z : ℝ) {w : ℕ} (hw : away p M L u S w) :
    ∑ j ∈ range p, joint M K p z u S j * cap L R N p s w j =
      (p * ((K:ℝ)/M)^S.card) * ((R+1:ℝ)/L) := by
  have hc := (cap_mean he.hm R N p s w).weighted (joint M K p z u S)
    (hw.weighted hp (by omega) _ _ (fun k => glow_mean hm K p z (u k)))
  rwa [joint_sum hp hm h] at hc

theorem joint_nonneg (M K p : ℕ) (z : ℝ) (u : ι → ℕ) (S : Finset ι) (j : ℕ) :
    0 ≤ joint M K p z u S j := prod_nonneg (fun _ _ => glow_nonneg ..)

theorem missing_nonneg (M K p : ℕ) (z : ℝ) (u : ι → ℕ) (S : Finset ι) (i : ι) (j : ℕ) :
    0 ≤ missing M K p z u S i j := mul_nonneg (rim_nonneg ..) (joint_nonneg ..)

theorem miss_point (hm : 2 ≤ M) (he : ArcMesh L R N) (K : ℕ) (s z : ℝ)
    {j : ℕ} (hj : j ∈ range p)
    (hc : (∀ i ∈ S, j ∈ eligibleGrid (u i) p (K/(2*M:ℝ)) z) →
      ∃ l ∈ B, j ∈ arc N p s (v l)) :
    joint M K p z u S j ≤ (∑ i ∈ S, missing M K p z u S i j) +
      (∑ l ∈ B, joint M K p z u S j * cap L R N p s (v l) j) := by
  have hw := joint_nonneg M K p z u S j
  have hA (i : ι) (_ : i ∈ S) := missing_nonneg M K p z u S i j
  have hB (l : κ) (_ : l ∈ B) := mul_nonneg hw (cap_nonneg L R N p s (v l) j)
  by_cases hu : ∀ i ∈ S, j ∈ eligibleGrid (u i) p (K/(2*M:ℝ)) z
  · obtain ⟨l,hl,hb⟩ := hc hu
    exact le_trans (le_trans (le_mul_of_one_le_right hw (cap_hit he hb)) (single_le_sum hB hl))
      (le_add_of_nonneg_left (sum_nonneg hA))
  · push Not at hu
    obtain ⟨i,hi,ho⟩ := hu
    have hu : joint M K p z u S j ≤ missing M K p z u S i j := by
      unfold missing
      conv_lhs => rw [joint,← mul_prod_erase _ _ hi]
      exact mul_le_mul_of_nonneg_right (glow_outside hm hj ho) (joint_nonneg ..)
    exact le_trans (le_trans hu (single_le_sum hA hi)) (le_add_of_nonneg_right (sum_nonneg hB))

theorem box_window (hp : 0 < p) (hm : 2 ≤ M) (hk : 0 < K)
    (h : independentBox p M u S) (he : ArcMesh L R N)
    (hb : ∀ l ∈ B, away p M L u S (v l))
    (hs : S.card*L + B.card*(R+1)*K < L*K) (s z : ℝ) :
    ∃ j < p, (∀ i ∈ S, j ∈ eligibleGrid (u i) p (K/(2*M:ℝ)) z) ∧
      ∀ l ∈ B, j ∉ arc N p s (v l) := by
  by_contra! hfail
  let W := (p:ℝ) * ((K:ℝ)/M)^S.card
  have hW : 0 < W := by unfold W; positivity
  have ha : ∑ j ∈ range p, ∑ i ∈ S, missing M K p z u S i j = S.card * (W/K) := by
    rw [sum_comm]
    calc
      _ = ∑ _i ∈ S, W/K :=
        sum_congr rfl (fun _ hi => missing_sum hp hm h hk z hi)
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  have hc : ∑ j ∈ range p, ∑ l ∈ B, joint M K p z u S j * cap L R N p s (v l) j =
      B.card * (W * ((R+1:ℝ)/L)) := by
    rw [sum_comm]
    calc
      _ = ∑ _l ∈ B, W*((R+1:ℝ)/L) :=
        sum_congr rfl (fun l hl => weighted_bad hp hm h he K s z (hb l hl))
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  have ht := sum_le_sum (s:=range p)
    (fun j hj => miss_point hm he K s z hj (hfail j (mem_range.mp hj)))
  rw [sum_add_distrib,ha,hc,joint_sum hp hm h] at ht
  change W ≤ S.card*(W/K)+B.card*(W*((R+1:ℝ)/L)) at ht
  have hl : (0:ℝ)<L := by exact_mod_cast (show 0<L from lt_of_lt_of_le (by decide) he.hm)
  have hu : (S.card:ℝ)*L+B.card*(R+1:ℝ)*K < L*K := by exact_mod_cast hs
  field_simp at ht
  linarith only [ht,hu]

end GB18.Mesh
