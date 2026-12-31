import BoxWindow
noncomputable section
namespace GB18.Cones
open Finset GB18.Mesh PrimeBlockTools
open scoped Classical
set_option maxHeartbeats 2100000
variable {I J : Type} {u : I → ℕ} {v : J → ℕ} {S : Finset I} {B : Finset J}
variable {N M L R p : ℕ} {K : I → ℕ}


def volume (M p : ℕ) (K : I → ℕ) (S : Finset I) : ℝ :=
  (p:ℝ) * ∏ i ∈ S, ((K i:ℝ)/M)

def weight (M p : ℕ) (K : I → ℕ) (z : I → ℝ) (u : I → ℕ) (S : Finset I) (j : ℕ) :=
  ∏ i ∈ S, glow M (K i) p (z i) (u i) j

def loss (M p : ℕ) (K : I → ℕ) (z : I → ℝ) (u : I → ℕ) (S : Finset I) (i : I) (j : ℕ) :=
  rim M (K i) p (z i) (u i) j * weight M p K z u (S.erase i) j

theorem weight_nonneg (M p : ℕ) (K : I → ℕ) (z : I → ℝ) (u : I → ℕ) (S : Finset I) (j : ℕ) :
    0 ≤ weight M p K z u S j := prod_nonneg (fun _ _ => glow_nonneg ..)

theorem weight_sum (hp : 0<p) (hm : 2≤M) (h : independentBox p M u S)
    (K : I → ℕ) (z : I → ℝ) :
    ∑ j ∈ range p, weight M p K z u S j = volume M p K S :=
  box_product hp (by omega) h _ _ (fun i => glow_mean hm (K i) p (z i) (u i))

theorem loss_sum (hp : 0<p) (hm : 2≤M) (h : independentBox p M u S)
    (K : I → ℕ) (z : I → ℝ) {i : I} (hi : i∈S) (hk : 0<K i) :
    ∑ j ∈ range p, loss M p K z u S i j = volume M p K S * (1/K i) := by
  have h' : independentBox p M u (insert i (S.erase i)) := by rwa [insert_erase hi]
  obtain ⟨he,ha⟩ := h'.reduce (by omega) (notMem_erase i S)
  have hc := (rim_mean hm (K i) p (z i) (u i)).weighted (weight M p K z u (S.erase i))
    (ha.weighted hp (by omega) _ _ (fun t => glow_mean hm (K t) p (z t) (u t)))
  rw [weight_sum hp hm he] at hc
  have hK : 0<(K i:ℝ) := by positivity
  have hv : volume M p K S = volume M p K (S.erase i)*((K i:ℝ)/M) := by
    unfold volume
    rw [mul_assoc,prod_erase_mul _ _ hi]
  rw [hv,mul_assoc,show (K i:ℝ)/M*(1/K i)=1/M by field_simp]
  simpa only [loss,mul_comm] using hc

theorem external_sum (hp : 0<p) (hm : 2≤M) (h : independentBox p M u S)
    (he : ArcMesh L R N) (K : I → ℕ) (s : ℝ) (z : I → ℝ)
    {w : ℕ} (hw : away p M L u S w) :
    ∑ j ∈ range p, weight M p K z u S j * cap L R N p s w j =
      volume M p K S * ((R+1:ℝ)/L) := by
  have hc := (cap_mean he.hm R N p s w).weighted (weight M p K z u S)
    (hw.weighted hp (by omega) _ _ (fun i => glow_mean hm (K i) p (z i) (u i)))
  rwa [weight_sum hp hm h] at hc

end GB18.Cones
