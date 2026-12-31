import OrbitRigid
import OrbitNormalize

/-! Ten translates of a primitive integer configuration. -/
noncomputable section
open scoped Classical BigOperators
open PrimeBlockTools R9Corank Finset
namespace GB18.Orbit
set_option maxHeartbeats 2000000

variable {A : Finset ℕ} {Q g m j k : ℕ}

def scaled (m j i : ℕ) : ℝ := (i:ℝ)*(j/(10*(m:ℝ)))

theorem label_eq (hz : 0∈A) (hc : A.card≤11) (hu : A.gcd id=1)
    (hm : 0<m) (hj : j<10*m) (hjk : k≤j) (he : k%m=j%m)
    (hp : Packed A (scaled m j)) (hp' : Packed A (scaled m k)) :
    k=j := by
  have hd := (Nat.modEq_iff_dvd' hjk (n:=m)).mp he
  obtain ⟨r,hr⟩ := hd
  have hm' : (0:ℝ)<m := by exact_mod_cast hm
  have he' : (j:ℝ)-k=(m:ℝ)*r := by
    have hx : ((j-k:ℕ):ℝ)=(m:ℝ)*r := by exact_mod_cast hr
    rwa [Nat.cast_sub hjk] at hx
  have ht (i : ℕ) (_ : i∈A) : ∃ z : ℤ, 10*(scaled m j i - scaled m k i)=z := by
    refine ⟨(i:ℤ)*r,?_⟩
    unfold scaled
    push_cast
    field_simp
    nlinarith only [congrArg (fun x : ℝ => (i:ℝ)*x) he']
  have hf := packed_rigid hz hc hp hp' ht
  have hmul (i : ℕ) (hi : i∈A) : 10*m ∣ id i * (j-k) := by
    obtain ⟨z,hz'⟩ := hf i hi
    simp only [scaled,Nat.cast_zero,zero_mul,sub_zero] at hz'
    have hy : ((i*(j-k):ℕ):ℝ) = ((10*m:ℕ):ℝ)*z := by
      rw [Nat.cast_mul,Nat.cast_sub hjk]
      push_cast
      field_simp at hz'
      linarith only [hz']
    have hy' : ((i*(j-k):ℕ):ℤ) = ((10*m:ℕ):ℤ)*z := by exact_mod_cast hy
    exact Int.natCast_dvd_natCast.mp ⟨z,hy'⟩
  have hdiv : 10*m ∣ A.gcd (fun i => id i * (j-k)) := Finset.dvd_gcd hmul
  rw [Finset.gcd_mul_right,hu,one_mul] at hdiv
  have hd' : 10*m ∣ j-k := by simpa using hdiv
  have := Nat.eq_zero_of_dvd_of_lt hd' (by omega)
  omega

def orbitIndex (Q g α : ℕ) : ℕ := (g*α)%Q

def packedSet (A : Finset ℕ) (Q g m : ℕ) : Finset ℕ :=
  (range Q).filter fun α => Packed A (scaled m (orbitIndex Q g α))

theorem packed_count (hz : 0∈A) (hc : A.card≤11) (hu : A.gcd id=1)
    (hq : 0<Q) (hm : Q<10*m) (hg : g.Coprime Q) :
    (packedSet A Q g m).card ≤ m := by
  have hm' : 0<m := by omega
  let f (α : ℕ) := orbitIndex Q g α % m
  have hs : Set.MapsTo f (packedSet A Q g m) (range m) :=
    fun _ _ => mem_range.mpr (Nat.mod_lt _ hm')
  have hi : Set.InjOn f (packedSet A Q g m) := by
    intro α hα β hβ he
    obtain ⟨ha,hpa⟩ := mem_filter.mp hα
    obtain ⟨hb,hpb⟩ := mem_filter.mp hβ
    have hi (t : ℕ) : orbitIndex Q g t < 10*m := (Nat.mod_lt _ hq).trans hm
    have he' : orbitIndex Q g α = orbitIndex Q g β := by
      rcases le_total (orbitIndex Q g α) (orbitIndex Q g β) with hl|hl
      · exact label_eq hz hc hu hm' (hi β) hl he hpb hpa
      · exact (label_eq hz hc hu hm' (hi α) hl he.symm hpa hpb).symm
    have he'' : g*α ≡ g*β [MOD Q] := he'
    exact (Nat.ModEq.cancel_left_of_coprime hg.symm he'').eq_of_lt_of_lt
      (mem_range.mp ha) (mem_range.mp hb)
  exact (card_le_card_of_injOn f hs hi).trans (le_of_eq (card_range m))

#check scaled
#print axioms scaled
#check label_eq
#print axioms label_eq
#check orbitIndex
#print axioms orbitIndex
#check packedSet
#print axioms packedSet
#check packed_count
#print axioms packed_count

end GB18.Orbit
