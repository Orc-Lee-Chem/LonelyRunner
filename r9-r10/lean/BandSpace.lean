import FibreProducts

/-! Spectral transfer between two finite weighted lists. -/
noncomputable section
namespace GB18.Band
open Finset GB18.Mesh Complex
open scoped ComplexConjugate
set_option maxHeartbeats 850000

def avg (s : Finset ℕ) (X : ℕ → ℝ) (W : ℕ → ℂ) (F : ℝ → ℂ) :=
  ∑ j ∈ s, W j * F (X j)

def test (n : ℤ) (x : ℝ) := e (n*x)

def band (M : ℕ) (F : ℝ → ℂ) : Prop :=
  ∀ s t X Y W Z, (∀ n : ℤ, |n| < M → avg s X W (test n) = avg t Y Z (test n)) →
    avg s X W F = avg t Y Z F

variable {M L : ℕ} {F G : ℝ → ℂ}

theorem band.scale (h : band M F) (c : ℂ) : band M (fun x => c*F x) := by
  intro s t X Y W Z he
  have hh := congrArg (fun z => c*z) (h s t X Y W Z he)
  simpa only [avg,mul_sum,mul_left_comm c] using hh

theorem band.add (h : band M F) (g : band M G) : band M (fun x => F x+G x) := by
  intro s t X Y W Z he
  unfold avg
  rw [show (∑ j ∈ s, W j*(F (X j)+G (X j))) = avg s X W F+avg s X W G by
      simp only [avg,mul_add,sum_add_distrib],h _ _ _ _ _ _ he,g _ _ _ _ _ _ he]
  simp only [avg,mul_add,sum_add_distrib]

theorem band.sub (h : band M F) (g : band M G) : band M (fun x => F x-G x) := by
  simpa only [neg_mul,one_mul,sub_eq_add_neg] using h.add (g.scale (-1))

theorem band_sum {ι : Type} (A : Finset ι) (f : ι → ℝ → ℂ) (h : ∀ i ∈ A, band M (f i)) :
    band M (fun x => ∑ i ∈ A, f i x) := by
  intro s t X Y W Z he
  simp only [avg,mul_sum]
  rw [sum_comm,sum_comm (s:=t)]
  exact sum_congr rfl fun i hi => h i hi s t X Y W Z he

theorem band.mul {R : ℕ} (h : band M F) (g : band L G) (hr : M+L ≤ R+1) :
    band R (fun x => F x*G x) := by
  intro s t X Y W Z he
  have h₀ (n m : ℤ) (hn : |n| < M) (hm : |m| < L) :
      avg s X (fun j => W j*test n (X j)) (test m) =
      avg t Y (fun j => Z j*test n (Y j)) (test m) := by
    have hh := he (n+m) (by have := abs_add_le n m; omega)
    simp only [avg,test,Int.cast_add,add_mul,e_add,← mul_assoc] at hh
    exact hh
  have h₁ (n : ℤ) (hn : |n| < M) :
      avg s X (fun j => W j*G (X j)) (test n) =
      avg t Y (fun j => Z j*G (Y j)) (test n) := by
    have hh := g _ _ _ _ _ _ (fun m hm => h₀ n m hn hm)
    simpa only [avg,mul_right_comm _ (test n _)] using hh
  have hh := h _ _ _ _ _ _ h₁
  simpa only [avg,mul_assoc,mul_comm (G _) (F _)] using hh

theorem band_atom {n k : ℕ} (hn : n < M) (hk : k < M) (u v : ℝ) :
    band M (fun x => e (n*(x+u))*conj (e (k*(x+v)))) := by
  have he : band M (test ((n:ℤ)-k)) := by
    intro s t X Y W Z h
    exact h _ (by rw [abs_lt]; omega)
  have he' : (fun x => e (n*(x+u))*conj (e (k*(x+v)))) =
      (fun x => e (n*u-k*v)*test ((n:ℤ)-k) x) := by
    ext x
    rw [e_mul_conj,test,← e_add]
    push_cast
    ring_nf
  rw [he']
  exact he.scale _

theorem band_D (M : ℕ) (u v : ℝ) :
    band M (fun x => D M (x+u)*conj (D M (x+v))) := by
  simp only [D,map_sum]
  conv =>
    arg 2
    ext x
    rw [sum_mul]
    simp only [mul_sum]
  let F := fun (n k : ℕ) (x : ℝ) => e (n*(x+u))*conj (e (k*(x+v)))
  exact band_sum (range M) (fun n x => ∑ k ∈ range M, F n k x)
    (fun n hn => band_sum (range M) (F n) fun k hk =>
      band_atom (mem_range.mp hn) (mem_range.mp hk) u v)

theorem band_C (M : ℕ) (u v : ℝ) :
    band M (fun x => (GB18.Mesh.C M (x+u) (x+v):ℂ)) := by
  simp only [GB18.Mesh.C,re_product,div_eq_inv_mul]
  exact ((band_D M u v).add (band_D M v u)).scale _

theorem band_mass (M : ℕ) (u : ℝ) (j : ℕ) :
    band M (fun x => (mass M (x+u) j:ℂ)) := by
  simp only [mass,node,add_sub_assoc]
  exact band_C _ _ _

theorem band_edge (M : ℕ) (u : ℝ) (j : ℕ) :
    band M (fun x => (edge M (x+u) j:ℂ)) := by
  simp only [edge,node,add_sub_assoc]
  exact band_C _ _ _

theorem band_major (M K : ℕ) (u : ℝ) :
    band M (fun x => (major M K (x+u):ℂ)) := by
  simp only [major,ofReal_add,ofReal_sum,ofReal_sub]
  exact (band_mass M u K).add (band_sum _ _ (fun j _ => (band_mass M u j).sub (band_edge M u j)))

end GB18.Band

