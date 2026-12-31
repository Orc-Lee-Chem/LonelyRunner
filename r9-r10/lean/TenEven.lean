import TenLevel
import TenTriple
import Mathlib.Algebra.GCDMonoid.Finset

/-! The ten different drifts yield at least four distinct positive
absolute frequencies. Choose one odd reduced frequency and two further
ones of matching parity. -/
noncomputable section
open scoped Classical BigOperators
open PrimeBlockTools R9Corank Finset
namespace GB18.Ten
set_option maxHeartbeats 2000000


variable {A : Finset ℤ} {b : ℕ} {D : ℤ}

theorem select_three {S : Finset ℕ} (hc : 4≤S.card) (hp : ∀ a∈S, 0<a) :
    ∃ g a b c : ℕ, 0<g ∧ 0<a ∧ 0<b ∧ 0<c ∧ a≠b ∧ b≠c ∧ a≠c ∧
      (a+b+c)%2=1 ∧ g*a∈S ∧ g*b∈S ∧ g*c∈S := by
  let g := S.gcd id
  have hd (i : ℕ) (hi : i∈S) : g ∣ i := Finset.gcd_dvd (f:=id) hi
  obtain ⟨m,hm⟩ := card_pos.mp (show 0<S.card by omega)
  have hg : 0<g := Nat.pos_of_dvd_of_pos (hd m hm) (hp m hm)
  have he (i : ℕ) (hi : i∈S) : g*(i/g)=i := Nat.mul_div_cancel' (hd i hi)
  have ho : ∃ i∈S, (i/g)%2=1 := by
    by_contra! h
    have hdiv : 2*g ∣ g := by
      change 2*g ∣ S.gcd id
      apply Finset.dvd_gcd
      intro i hi
      have hh := h i hi
      obtain ⟨q,hq⟩ := Nat.dvd_of_mod_eq_zero (show (i/g)%2=0 by omega)
      refine ⟨q,?_⟩
      change i=2*g*q
      calc
        _ = g*(i/g) := (he _ hi).symm
        _ = _ := by rw [hq]; ring
    have := Nat.le_of_dvd hg hdiv
    omega
  obtain ⟨i,hi,hi'⟩ := ho
  have hcount : (range 2).card<(S.erase i).card := by
    rw [card_range,card_erase_of_mem hi]
    omega
  obtain ⟨j,hj,k,hk,hne,hmod⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hcount
    (f:=fun l => (l/g)%2) (fun _ _ => mem_range.mpr (Nat.mod_lt _ (by decide)))
  obtain ⟨hji,hj'⟩ := mem_erase.mp hj
  obtain ⟨hki,hk'⟩ := mem_erase.mp hk
  have hpos (l : ℕ) (hl : l∈S) : 0<l/g :=
    Nat.pos_of_mul_pos_left (show 0<g*(l/g) by rw [he l hl]; exact hp l hl)
  have hne' {l m : ℕ} (hl : l∈S) (hm : m∈S) (hne : l≠m) : l/g≠m/g := by
    intro h
    exact hne (by rw [← he l hl,h,he m hm])
  refine ⟨g,i/g,j/g,k/g,hg,hpos i hi,hpos j hj',hpos k hk',
    hne' hi hj' hji.symm,hne' hj' hk' hne,hne' hi hk' hki.symm,?_,?_⟩
  · change (j/g)%2=(k/g)%2 at hmod
    omega
  rw [he i hi,he j hj',he k hk']
  exact ⟨hi,hj',hk'⟩

def tones (A : Finset ℤ) (b : ℕ) (D : ℤ) : Finset ℕ :=
  (A.image fun a => ((b:ℤ)*a-D).natAbs).erase 0

theorem tones_card (hc : A.card=10) (hb : 0<b) (D : ℤ) :
    4 ≤ (tones A b D).card := by
  let f (a : ℤ) := (b:ℤ)*a-D
  let B := A.image (fun a => (f a).natAbs)
  let X := B.image (fun m : ℕ => (m:ℤ))
  let Y := B.image (fun m : ℕ => -(m:ℤ))
  have hsub : A.image f ⊆ X∪Y := by
    intro i hi
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    have hm : (f a).natAbs∈B := mem_image_of_mem _ ha
    rcases le_total 0 (f a) with h|h
    · exact mem_union_left _ (mem_image.mpr ⟨_,hm,by rw [Int.natCast_natAbs,abs_of_nonneg h]⟩)
    · exact mem_union_right _ (mem_image.mpr
        ⟨_,hm,by rw [Int.natCast_natAbs,abs_of_nonpos h,neg_neg]⟩)
  have hinj : Set.InjOn f A := by
    intro a _ c _ he
    have hn : (b:ℤ)≠0 := by omega
    unfold f at he
    exact mul_left_cancel₀ hn (by linarith only [he])
  have hsize := (card_le_card hsub).trans
    ((card_union_le X Y).trans (Nat.add_le_add card_image_le card_image_le))
  rw [card_image_iff.mpr hinj,hc] at hsize
  change 4 ≤ (B.erase 0).card
  by_cases h : 0∈B
  · rw [card_erase_of_mem h]
    omega
  · rw [erase_eq_of_notMem h]
    omega

theorem exclude_even (h : Dense A b D) (hc : A.card≤10)
    (hb : b=2 ∨ b=4 ∨ b=6 ∨ b=8) : False := by
  have hcard := tones_card (b:=b) (dense_card h hc (by omega)) (by omega) D
  obtain ⟨g,a,d,c,hg,ha,hd,hc',had,hdc,hac,hodd,hA,hB,hC⟩ :=
    select_three hcard (fun i hi => Nat.pos_of_ne_zero (mem_erase.mp hi).1)
  have hf : ∃ k : ℤ, 2*flip b=k := by
    unfold flip
    split
    · exact ⟨1,by norm_num⟩
    · exact ⟨0,by norm_num⟩
  apply reject_triple h (Nat.mul_pos (by decide : 0<5) hg) ha hd hc' had hdc hac hodd hf
  intro s hs
  obtain ⟨T⟩ := hs
  have hu (m : ℕ) (hm : g*m∈tones A b D) : tone (5*g*m) (flip b) s=1 := by
    obtain ⟨j,hj,he⟩ := mem_image.mp (mem_erase.mp hm).2
    obtain ⟨n,hn⟩ := half_project T hc hb hj
    rw [he] at hn
    rw [mul_assoc]
    unfold tone sign
    apply ite_eq_left
    refine ⟨n,?_⟩
    rw [abs_lt] at hn
    push_cast at hn ⊢
    constructor <;> linarith only [hn]
  exact ⟨hu a hA,hu d hB,hu c hC⟩

#check select_three
#print axioms select_three
#check tones
#print axioms tones
#check tones_card
#print axioms tones_card
#check exclude_even
#print axioms exclude_even

end GB18.Ten
