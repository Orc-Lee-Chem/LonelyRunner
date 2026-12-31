-- Connect the modular rank directly to the discrete mixed-bandwidth estimate.
import FieldT2
import JointBound
namespace GB18.Modular
open Finset Module GB18.Multi GB18.Mesh GB18.Blend GB18.Label PrimeBlockTools
open scoped Classical
set_option maxHeartbeats 1500000
variable {p : ℕ} [Fact p.Prime]

theorem sorted_joint {v : Fin 19 → ℕ} (h : Function.Injective v)
    (hp : p.Prime) (hp' : 400 ≤ p) (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 8)
    (hd : finrank (ZMod p) (shortSpace (sorted h hm)) ≤ 9) (hl : ¬ lonely 20 v) :
    finrank (ZMod p) (shortSpace (sorted h hm)) = 9 ∧
      ∃ z, loneColumn p v z ∧ 160000 ≤ p ∧ ∃ o ∈ (units (N:=20) p v).erase z,
        ∃ e : Fin 19, ∀ i ∈ ((units (N:=20) p v).erase z).erase o,
          ∃ (a b : ℕ) (σ d : ℤ), 0<a ∧ a ≤ b ∧ b ≤ 49 ∧ (i ≠ e → b ≤ 29) ∧
            a.Coprime b ∧ |σ|=1 ∧ (b:ℤ)*σ*v i=(a:ℤ)*v o+p*d ∧
            ∀ s : ℝ, (((arc 20 p s (v o) ∩ arc 20 p s (v i)) ∩ arc 20 p s (v z)).card:ℝ) ≤
              (41/400:ℝ)*((arc 20 p s (v o) ∩ arc 20 p s (v i)).card+
                (((a+b)/10+1:ℕ):ℝ)*(2*p/branchWidth a b)) := by
  obtain ⟨he,z,hz⟩ := sorted_reduction hp hp' h hv hm hd hl
  obtain ⟨hp₀,o,ho,e,hs⟩ := isolated_slopes hp hp' hv hm hz hl
  have hu := (hp.coprime_iff_not_dvd.mpr (mem_filter.mp (mem_erase.mp ho).2).2).symm
  refine ⟨he,z,hz,hp₀,o,ho,e,?_⟩
  intro i hi
  obtain ⟨a,b,σ,d,T,ha,hab,hb,he',hc,hσ,hv',ht,hf⟩ := hs i hi
  have hbw := branch_bounds (a:=a) (b:=b) (by omega) (by omega)
  exact ⟨a,b,σ,d,ha,hab,hb,he',hc,hσ,hv',
    joint_upper hp.pos hu hc (by omega) hσ ⟨d,by omega⟩ ht (by omega) hf⟩


end GB18.Modular
