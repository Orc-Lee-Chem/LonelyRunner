import BernoulliBand

/-! A coverage obstruction for a polynomial mask, with arbitrary exceptional indices. -/
noncomputable section
namespace GB18.Blend
open Finset GB18.Mesh
open scoped Classical
set_option maxHeartbeats 850000

variable {N p M K L R d : ℕ} {ι : Type} {v : ι → ℕ} {A B E : Finset ι}
    {f : ℕ → ℝ} {ε : ℝ}

theorem sparse_total (s : ℝ) (hp : 0 < p) (h : ArcMesh M K N) (g : ArcMesh L R N)
    (hm : M ≤ p) (hg : L ≤ p)
    (hu : ∀ i ∈ A, (v i).Coprime p) (he : ∀ i ∈ E, (v i).Coprime p)
    (hb : ∀ i ∈ B, sparseAway p M L d v A (v i))
    (hf : approx A.card d ε f)
    (hc : ∀ j ∈ range p, ∃ i ∈ A ∪ B ∪ E, j ∈ arc N p s (v i)) :
    let S := ∑ j ∈ range p, weight M K N p s v A j
    S ≤ A.card*(p*(1/(M:ℝ)))+B.card*(((1-ε)*S+p*ε)*((R+1:ℝ)/L))+E.card*(p*((R+1:ℝ)/L)) := by
  let W := weight M K N p s v A
  let S := ∑ j ∈ range p, W j
  have ht := sum_le_sum (s:=range p) (fun j hj => weight_point s h g j (hc j hj))
  have ha' : ∑ j ∈ range p, ∑ i ∈ A, loss M K N p s (v i) j = A.card*(p*(1/(M:ℝ))) := by
    rw [sum_comm]
    calc
      _ = ∑ _i ∈ A, p*(1/(M:ℝ)) :=
        sum_congr rfl (fun i hi => (loss_mean h.hm K N p s (v i)).total (unit_free hp hm (hu i hi)))
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  have hb' : (∑ j ∈ range p, ∑ i ∈ B, W j * cap L R N p s (v i) j) ≤
      B.card*(((1-ε)*S+p*ε)*((R+1:ℝ)/L)) := by
    rw [sum_comm]
    calc
      _ ≤ ∑ _i ∈ B, ((1-ε)*S+p*ε)*((R+1:ℝ)/L) :=
        sum_le_sum (fun i hi => sparse_cap_cost s hp h g (hb i hi) hf)
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  have he' : ∑ j ∈ range p, ∑ i ∈ E, cap L R N p s (v i) j = E.card*(p*((R+1:ℝ)/L)) := by
    rw [sum_comm]
    calc
      _ = ∑ _i ∈ E, p*((R+1:ℝ)/L) :=
        sum_congr rfl (fun i hi => (cap_mean g.hm R N p s (v i)).total (unit_free hp hg (he i hi)))
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  rw [sum_add_distrib,sum_add_distrib,ha',he'] at ht
  exact ht.trans (add_le_add_left (add_le_add_right hb' _) _)

theorem sparse_obstruction (s : ℝ) (hp : 0 < p) (h : ArcMesh M K N) (g : ArcMesh L R N)
    (hm : M ≤ p) (hg : L ≤ p)
    (hu : ∀ i ∈ A, (v i).Coprime p) (he : ∀ i ∈ E, (v i).Coprime p)
    (hb : ∀ i ∈ B, sparseAway p M L d v A (v i))
    (hf : approx A.card d ε f) (hε : 0 ≤ ε)
    (hc : ∀ j ∈ range p, ∃ i ∈ A ∪ B ∪ E, j ∈ arc N p s (v i))
    (hsize : B.card*(R+1) ≤ L) :
    ((M:ℝ)-A.card*K)*(L-B.card*(R+1:ℝ)) ≤ A.card*L+E.card*M*(R+1:ℝ)+
      ε*A.card*K*B.card*(R+1:ℝ) := by
  have hm' : (0:ℝ)<M := by exact_mod_cast (show 0 < M from lt_of_lt_of_le (by decide) h.hm)
  have hl' : (0:ℝ)<L := by exact_mod_cast (show 0 < L from lt_of_lt_of_le (by decide) g.hm)
  have hr : (0:ℝ) < p := by positivity
  have hu' := weight_lower s hp h hm hu
  have ht := sparse_total s hp h g hm hg hu he hb hf hc
  have hnn : 0 ≤ (L:ℝ)-B.card*(R+1:ℝ) := sub_nonneg.mpr (by exact_mod_cast hsize)
  have hnn' := add_nonneg hnn (show 0 ≤ ε*B.card*(R+1:ℝ) by positivity)
  field_simp at hu' ht
  apply le_of_mul_le_mul_left _ hr
  linarith only [mul_le_mul_of_nonneg_right hu' hnn',ht]

end GB18.Blend

