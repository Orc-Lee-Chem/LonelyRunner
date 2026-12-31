import ProductBand

/-! Quantitative obstruction to all shifts being covered.
A = arbitrary mask block, B = separated from its spectrum, E = exceptions. -/
noncomputable section
namespace GB18.Mesh
open Finset
open scoped Classical
set_option maxHeartbeats 800000

variable {N p M K L R : ℕ} {ι : Type} {v : ι → ℕ} {A B E : Finset ι}

theorem unit_free {u : ℕ} (hp : 0 < p) (hm : M ≤ p) (hu : u.Coprime p) :
    freeAt p M (fun _ => 1) u 0 := by
  intro n hn k hk hkn
  apply constant_zero hp
  rw [zero_add]
  rintro ⟨l,hl⟩
  have hh := Nat.gcd_eq_gcd_ab u p
  rw [hu.gcd_eq_one,Int.natCast_one] at hh
  have hd : (p:ℤ) ∣ (n:ℤ)-k := by
    refine ⟨l*Nat.gcdA u p + ((n:ℤ)-k)*Nat.gcdB u p,?_⟩
    linear_combination ((n:ℤ)-k)*hh + Nat.gcdA u p * hl
  have he := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
  omega

def weight (M K N p : ℕ) (s : ℝ) (v : ι → ℕ) (A : Finset ι) (j : ℕ) :=
  ∏ i ∈ A, mask M K N p s (v i) j

theorem weight_lower (s : ℝ) (hp : 0 < p) (h : ArcMesh M K N) (hm : M ≤ p)
    (hu : ∀ i ∈ A, (v i).Coprime p) :
    p*(1-A.card*((K:ℝ)/M)) ≤ ∑ j ∈ range p, weight M K N p s v A j := by
  apply sum_weight (F:=fun i => mask M K N p s (v i)) (fun _ _ => mask_bounds h _ _ _ _)
  exact fun i hi => (mask_mean h.hm K N p s (v i)).total (unit_free hp hm (hu i hi))

theorem weight_point (s : ℝ) (h : ArcMesh M K N) (g : ArcMesh L R N)
    (j : ℕ) (hj : ∃ i ∈ A ∪ B ∪ E, j ∈ arc N p s (v i)) :
    let W := weight M K N p s v A j
    W ≤ (∑ i ∈ A, loss M K N p s (v i) j) +
      (∑ i ∈ B, W * cap L R N p s (v i) j) + (∑ i ∈ E, cap L R N p s (v i) j) := by
  let W := weight M K N p s v A j
  have hh (i : ι) := mask_bounds h p s (v i) j
  have hw : 0 ≤ W := (prod_bounds hh A).1
  have hw' : W ≤ 1 := (prod_bounds hh A).2.1
  have hl (i : ι) : 0 ≤ loss M K N p s (v i) j := loss_nonneg ..
  have hc (i : ι) : 0 ≤ cap L R N p s (v i) j := cap_nonneg ..
  have ha := sum_nonneg (s:=A) (fun i _ => hl i)
  have hb := sum_nonneg (s:=B) (fun i _ => mul_nonneg hw (hc i))
  have he := sum_nonneg (s:=E) (fun i _ => hc i)
  obtain ⟨i,hi,hi'⟩ := hj
  rcases mem_union.mp hi with h₁ | h₂
  · rcases mem_union.mp h₁ with ha'|hb'
    · have hq : W ≤ loss M K N p s (v i) j :=
        (prod_hit hh ha').trans (mask_hit h hi')
      exact le_trans (le_trans hq (single_le_sum (fun k _ => hl k) ha'))
        ((le_add_of_nonneg_right hb).trans (le_add_of_nonneg_right he))
    · have hq : W ≤ W * cap L R N p s (v i) j := le_mul_of_one_le_right hw (cap_hit g hi')
      exact le_trans (le_trans hq (single_le_sum (fun k _ => mul_nonneg hw (hc k)) hb'))
        ((le_add_of_nonneg_left ha).trans (le_add_of_nonneg_right he))
  · have hq : W ≤ cap L R N p s (v i) j := hw'.trans (cap_hit g hi')
    exact le_trans (le_trans hq (single_le_sum (fun k _ => hc k) h₂))
      (le_add_of_nonneg_left (add_nonneg ha hb))

theorem weight_total (s : ℝ) (hp : 0 < p) (h : ArcMesh M K N) (g : ArcMesh L R N)
    (hm : M ≤ p) (hg : L ≤ p)
    (hu : ∀ i ∈ A, (v i).Coprime p) (he : ∀ i ∈ E, (v i).Coprime p)
    (hb : ∀ i ∈ B, away p M L v A (v i))
    (hc : ∀ j ∈ range p, ∃ i ∈ A ∪ B ∪ E, j ∈ arc N p s (v i)) :
    let S := ∑ j ∈ range p, weight M K N p s v A j
    S ≤ A.card*(p*(1/(M:ℝ)))+B.card*(S*((R+1:ℝ)/L))+E.card*(p*((R+1:ℝ)/L)) := by
  let W := weight M K N p s v A
  let S := ∑ j ∈ range p, W j
  have ht := sum_le_sum (s:=range p) (fun j hj => weight_point s h g j (hc j hj))
  have ha' : ∑ j ∈ range p, ∑ i ∈ A, loss M K N p s (v i) j = A.card*(p*(1/(M:ℝ))) := by
    rw [sum_comm]
    calc
      _ = ∑ _i ∈ A, p*(1/(M:ℝ)) :=
        sum_congr rfl (fun i hi => (loss_mean h.hm K N p s (v i)).total (unit_free hp hm (hu i hi)))
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  have hb' : (∑ j ∈ range p, ∑ i ∈ B, W j * cap L R N p s (v i) j) =
      B.card*(S*((R+1:ℝ)/L)) := by
    rw [sum_comm]
    calc
      _ = ∑ _i ∈ B, S*((R+1:ℝ)/L) := by
        apply sum_congr rfl
        intro i hi
        have h₀ : 0 < M := lt_of_lt_of_le (by decide) h.hm
        exact (cap_mean g.hm R N p s (v i)).weighted W
          ((hb i hi).weighted hp h₀ _ _ (fun k => mask_mean h.hm K N p s (v k)))
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  have he' : ∑ j ∈ range p, ∑ i ∈ E, cap L R N p s (v i) j = E.card*(p*((R+1:ℝ)/L)) := by
    rw [sum_comm]
    calc
      _ = ∑ _i ∈ E, p*((R+1:ℝ)/L) :=
        sum_congr rfl (fun i hi => (cap_mean g.hm R N p s (v i)).total (unit_free hp hg (he i hi)))
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  rw [sum_add_distrib,sum_add_distrib,ha',hb',he'] at ht
  exact ht

theorem product_obstruction (s : ℝ) (hp : 0 < p) (h : ArcMesh M K N) (g : ArcMesh L R N)
    (hm : M ≤ p) (hg : L ≤ p)
    (hu : ∀ i ∈ A, (v i).Coprime p) (he : ∀ i ∈ E, (v i).Coprime p)
    (hb : ∀ i ∈ B, away p M L v A (v i))
    (hc : ∀ j ∈ range p, ∃ i ∈ A ∪ B ∪ E, j ∈ arc N p s (v i))
    (hsize : B.card*(R+1) ≤ L) :
    ((M:ℝ)-A.card*K)*(L-B.card*(R+1:ℝ)) ≤ A.card*L+E.card*M*(R+1:ℝ) := by
  have hm' : (0:ℝ)<M := by exact_mod_cast (show 0 < M from lt_of_lt_of_le (by decide) h.hm)
  have hl' : (0:ℝ)<L := by exact_mod_cast (show 0 < L from lt_of_lt_of_le (by decide) g.hm)
  have hr : (0:ℝ) < p := by positivity
  have hu' := weight_lower s hp h hm hu
  have ht := weight_total s hp h g hm hg hu he hb hc
  have hnn : 0 ≤ (L:ℝ)-B.card*(R+1:ℝ) := sub_nonneg.mpr (by exact_mod_cast hsize)
  field_simp at hu' ht
  apply le_of_mul_le_mul_left _ hr
  linarith only [mul_le_mul_of_nonneg_right hu' hnn,ht]

end GB18.Mesh
