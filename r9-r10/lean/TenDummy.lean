import TenLevel
import OrbitRigid

/-! A single long step can be split by a freely chosen auxiliary point.
The two auxiliary points for two tours can be matched after multiplying
by ten, so the eleven-point rigidity lemma applies verbatim. -/
noncomputable section
open scoped Classical BigOperators
open PrimeBlockTools R9Corank Finset
namespace GB18.Ten
set_option maxHeartbeats 2000000


variable {A : Finset ℤ} {b : ℕ} {D : ℤ} {s t : ℝ}

def Inserts (A : Finset ℤ) (s : ℝ) (c : ℤ) : Prop :=
  ∀ r : ℝ, 0.04<r → r<0.1 →
    (∀ a∈A, a≠c → ∃ d∈A, ∃ n : ℤ, 0 < d*s-a*s-n ∧ d*s-a*s-n < 1/10) ∧
    (∃ d∈A, ∃ n : ℤ, 0 < d*s-(c*s+r)-n ∧ d*s-(c*s+r)-n < 1/10)

theorem split_step (T : Tour A b D s) (hc : A.card≤10) (hb : b=3 ∨ b=7) :
    ∃ c∈A, Inserts A s c := by
  have hb₀ : 2≤b := by omega
  obtain ⟨hN,_,hv⟩ := one_turn T hc hb₀
  obtain ⟨K,hK,hu,m,hm,hstep⟩ := level T hc hb₀ (by omega)
  have hmod := hu m hm hstep
  have hstrict (i : ℕ) (hi : i<10) (hne : i≠m) : height T (i+1) < height T i := by
    by_contra! h
    have hh := hu i hi h
    rcases hb with h|h <;> rw [h] at hmod hh <;> push_cast at hmod hh <;> omega
  let L (i : ℕ) := (T.w (i+1):ℝ)*s-T.w i*s-(T.z (i+1)-T.z i:ℤ)
  have hrep (i : ℕ) :
      height T (i+1)-height T i = (b:ℝ)*(10*L i-1) := by
    unfold height score offset balance L
    push_cast
    ring
  have hb' : (3:ℝ)≤b := by exact_mod_cast (show 3≤b by omega)
  have hp : (0:ℝ)<b := by linarith
  have hm₁ : 0.1 ≤ L m := by
    have hh : 0 ≤ (b:ℝ)*(10*L m-1) := by rw [← hrep]; linarith
    have := nonneg_of_mul_nonneg_right hh hp
    linarith
  have hm₂ : L m < 0.14 := by
    have h₁ := (hK (m+1) (by omega)).2
    have h₂ := (hK m hm.le).1
    by_contra! h
    have h₃ := mul_le_mul_of_nonneg_left (show 0.4≤10*L m-1 by linarith) hp.le
    linarith only [h₁,h₂,h₃,hb',hrep m]
  refine ⟨T.w m,T.mem _,?_⟩
  intro r hr hu
  constructor
  · intro a ha hne
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (hv.symm ▸ ha : a∈(range T.N).image T.w)
    have hi' : i<10 := by rw [hN] at hi; exact mem_range.mp hi
    have hh := hstrict i hi' (by rintro rfl; exact hne rfl)
    refine ⟨T.w (i+1),T.mem _,T.z (i+1)-T.z i,(T.move i).1,?_⟩
    change L i < 1/10
    by_contra! h
    have h₁ := mul_nonneg hp.le (show 0≤10*L i-1 by linarith)
    rw [← hrep] at h₁
    linarith
  · refine ⟨T.w (m+1),T.mem _,T.z (m+1)-T.z m,?_⟩
    unfold L at hm₁ hm₂
    constructor <;> linarith only [hm₁,hm₂,hr,hu]

theorem match_extras (x y : ℝ) : ∃ r r' : ℝ, 0.04<r ∧ r<0.1 ∧
    0.04<r' ∧ r'<0.1 ∧ ∃ n : ℤ, 10*(x+r-(y+r'))=n := by
  let k := ⌊10*(x-y)+1/2⌋
  let E := (k:ℝ)-10*(x-y)
  have hh : (k:ℝ)≤10*(x-y)+1/2 := Int.floor_le _
  have hl : 10*(x-y)+1/2 < (k:ℝ)+1 := Int.lt_floor_add_one _
  refine ⟨0.07+E/20,0.07-E/20,?_,?_,?_,?_,k,?_⟩ <;> unfold E <;> linarith

def added (w : ℕ → ℤ) (a c : ℤ) (s r : ℝ) (i : ℕ) : ℝ :=
  if i=10 then ((c:ℝ)-a)*s+r else ((w i:ℝ)-a)*s

theorem pack_added {w : ℕ → ℤ} {a c : ℤ} {r : ℝ}
    (hw : (range 10).image w=A)
    (h : Inserts A s c) (hr : 0.04<r) (hr' : r<0.1) :
    Orbit.Packed (range 11) (added w a c s r) := by
  obtain ⟨h₁,h₂⟩ := h r hr hr'
  have hmem {i : ℕ} (hi : i<10) : w i∈A := hw ▸ mem_image_of_mem w (mem_range.mpr hi)
  have idx {d : ℤ} (hd : d∈A) : ∃ j, j<10 ∧ w j=d := by
    obtain ⟨j,hj,he⟩ := mem_image.mp (hw.symm ▸ hd : d∈(range 10).image w)
    exact ⟨j,mem_range.mp hj,he⟩
  intro i hi
  have hi' := mem_range.mp hi
  by_cases hm : i=10
  · obtain ⟨d,hd,n,hh,hh'⟩ := h₂
    obtain ⟨j,hj,he⟩ := idx hd
    refine ⟨j,mem_range.mpr (by omega),n,?_⟩
    simp only [added,hm,if_true,ite_eq_right hj.ne,he]
    constructor <;> linarith only [hh,hh']
  by_cases he : w i=c
  · refine ⟨10,mem_range.mpr (by decide),0,?_⟩
    simp only [added,if_true,ite_eq_right hm,he,Int.cast_zero]
    constructor <;> linarith
  obtain ⟨d,hd,n,hh,hh'⟩ := h₁ _ (hmem (by omega : i<10)) he
  obtain ⟨j,hj,he'⟩ := idx hd
  refine ⟨j,mem_range.mpr (by omega),n,?_⟩
  simp only [added,ite_eq_right hm,ite_eq_right hj.ne,he']
  constructor <;> linarith only [hh,hh']

#check Inserts
#print axioms Inserts
#check split_step
#print axioms split_step
#check match_extras
#print axioms match_extras
#check added
#print axioms added
#check pack_added
#print axioms pack_added

end GB18.Ten
