import ShiftMesh

/-! Compare two translates of an intersection. A small outside count
forces a bound on every local lift of the third coordinate. -/
noncomputable section
namespace GB18.Mesh
open Finset
open scoped Classical
set_option maxHeartbeats 1000000

def smallLift (U V Z R : ℝ) : Prop :=
  ∀ h m n : ℤ, |h*U-m| ≤ R → |h*V-n| ≤ R → ∃ l : ℤ, |h*Z-l| ≤ 1/10

def offset (p : ℕ) (h : ℤ) (j : ℕ) := (((j:ℤ)+h)%p).toNat

variable {p u v z M K N j : ℕ} {s R : ℝ}

theorem offset_spec (hp : 0 < p) (h : ℤ) (j : ℕ) :
    offset p h j ∈ range p ∧ ∃ l : ℤ, (offset p h j:ℤ) = j+h-p*l := by
  have hp' : (0:ℤ) < p := by exact_mod_cast hp
  have he : (offset p h j:ℤ) = ((j:ℤ)+h)%p :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hp'.ne')
  refine ⟨mem_range.mpr ?_, ((j:ℤ)+h)/p,?_⟩
  · have hh := Int.emod_lt_of_pos ((j:ℤ)+h) hp'
    omega
  · rw [he]
    linarith only [Int.emod_add_mul_ediv ((j:ℤ)+h) p]

theorem offset_injective (hp : 0 < p) (h : ℤ) :
    Set.InjOn (offset p h) (range p) := by
  intro i hi j hj he
  obtain ⟨x,hx⟩ := (offset_spec hp h i).2
  obtain ⟨y,hy⟩ := (offset_spec hp h j).2
  rw [he] at hx
  have hd : (p:ℤ) ∣ (i:ℤ)-j := ⟨x-y, by linarith only [hx,hy]⟩
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  have := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
  omega

theorem offset_real (hp : 0 < p) (u : ℕ) (h : ℤ) (j : ℕ) (s : ℝ) :
    ∃ k : ℤ, (u:ℝ)*(((offset p h j:ℕ):ℝ)+s)/p =
      (u:ℝ)*(j+s)/p + h*((u:ℝ)/p) - k := by
  obtain ⟨l,hl⟩ := (offset_spec hp h j).2
  have hh : (offset p h j:ℝ) = j+(h:ℝ)-p*l := by exact_mod_cast hl
  refine ⟨(u:ℤ)*l,?_⟩
  rw [hh]
  push_cast
  field_simp
  ring

def midWindow (p M K u : ℕ) (s : ℝ) (h m : ℤ) :=
  centered p M K u (-((u:ℝ)*s/p) - (h*((u:ℝ)/p)-m)/2)

theorem offset_hits (hp : 0 < p) {h m : ℤ}
    (hm : |h*((u:ℝ)/p)-m| ≤ R) (hr : (K:ℝ)/(2*M)+R/2 ≤ 1/20)
    (hj : j ∈ midWindow p M K u s h m) :
    j ∈ arc 20 p s u ∧ offset p h j ∈ arc 20 p s u := by
  obtain ⟨hj',k,hk⟩ := mem_filter.mp hj
  obtain ⟨l,hl⟩ := offset_real hp u h j s
  have he : (u:ℝ)*j/p-k-(-((u:ℝ)*s/p) - (h*((u:ℝ)/p)-m)/2) =
      (u:ℝ)*(j+s)/p + (h*((u:ℝ)/p)-m)/2 - k := by ring
  rw [he] at hk
  obtain ⟨hm₁,hm₂⟩ := abs_le.mp hm
  obtain ⟨hk₁,hk₂⟩ := abs_le.mp hk
  constructor
  · refine mem_filter.mpr ⟨hj',k,abs_le.mpr ?_⟩
    rw [← mul_div_assoc]
    push_cast
    constructor <;> linarith only [hr,hm₁,hm₂,hk₁,hk₂]
  · refine mem_filter.mpr ⟨(offset_spec hp h j).1,k+m-l,abs_le.mpr ?_⟩
    rw [← mul_div_assoc,hl]
    push_cast
    constructor <;> linarith only [hr,hm₁,hm₂,hk₁,hk₂]

theorem offset_miss (hp : 0 < p) {h : ℤ} (hf : ¬∃ l : ℤ, |h*((z:ℝ)/p)-l| ≤ 1/10)
    (hj : j ∈ arc 20 p s z) : offset p h j ∉ arc 20 p s z := by
  intro hj'
  obtain ⟨_,k,hk⟩ := mem_filter.mp hj
  obtain ⟨_,k',hk'⟩ := mem_filter.mp hj'
  obtain ⟨l,hl⟩ := offset_real hp z h j s
  rw [← mul_div_assoc,hl] at hk'
  rw [← mul_div_assoc] at hk
  apply hf
  refine ⟨k'-k+l,abs_le.mpr ?_⟩
  push_cast at hk hk' ⊢
  constructor <;> linarith only [(abs_le.mp hk).1,(abs_le.mp hk).2,
    (abs_le.mp hk').1,(abs_le.mp hk').2]

theorem offset_card (hp : 0 < p) {h m n : ℤ}
    (hm : |h*((u:ℝ)/p)-m| ≤ R) (hn : |h*((v:ℝ)/p)-n| ≤ R)
    (hr : (K:ℝ)/(2*M)+R/2 ≤ 1/20) (hf : ¬∃ l : ℤ, |h*((z:ℝ)/p)-l| ≤ 1/10)
    (s : ℝ) :
    (midWindow p M K u s h m ∩ midWindow p M K v s h n).card ≤
      2*((arc 20 p s u ∩ arc 20 p s v) \ arc 20 p s z).card := by
  let S := midWindow p M K u s h m ∩ midWindow p M K v s h n
  let T := (arc 20 p s u ∩ arc 20 p s v) \ arc 20 p s z
  let E := arc 20 p s z
  have ha : (S \ E).card ≤ T.card := by
    apply card_le_card
    intro j hj
    obtain ⟨hj₀,hj₁⟩ := mem_sdiff.mp hj
    obtain ⟨hj₂,hj₃⟩ := mem_inter.mp hj₀
    exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨(offset_hits hp hm hr hj₂).1,
      (offset_hits hp hn hr hj₃).1⟩,hj₁⟩
  have hb : (S ∩ E).card ≤ T.card := by
    apply card_le_card_of_injOn (offset p h)
    · intro j hj
      obtain ⟨hj₀,hj₁⟩ := mem_inter.mp hj
      obtain ⟨hj₂,hj₃⟩ := mem_inter.mp hj₀
      exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨(offset_hits hp hm hr hj₂).2,
        (offset_hits hp hn hr hj₃).2⟩,offset_miss hp hf hj₁⟩
    · apply (offset_injective hp h).mono
      intro j hj
      exact (mem_filter.mp (mem_inter.mp hj).2).1
  change S.card ≤ 2*T.card
  have := card_sdiff_add_card_inter S E
  omega

theorem smallLift_of_count (hp : 0 < p) (hk : 2 ≤ K) (hkm : K < M)
    (he : free2 p M u v) (hr : (K:ℝ)/(2*M)+R/2 ≤ 1/20)
    (hK : 2028*(M:ℝ)^2 < 1000000*(((K:ℝ)-1)*((K:ℝ)-1)-(1-1/(K:ℝ))*(1-1/(K:ℝ))))
    (hc : 1000000*((arc 20 p s u ∩ arc 20 p s v) \ arc 20 p s z).card ≤ 1014*p) :
    smallLift (u/(p:ℝ)) (v/(p:ℝ)) (z/(p:ℝ)) R := by
  intro h m n hm hn
  by_contra hf
  have hb := offset_card hp hm hn hr hf s
  have hh := centered_pair hp hk hkm hk hkm he
    (-((u:ℝ)*s/p) - (h*((u:ℝ)/p)-m)/2)
    (-((v:ℝ)*s/p) - (h*((v:ℝ)/p)-n)/2)
  have hq : (1000000:ℝ)*(midWindow p M K u s h m ∩ midWindow p M K v s h n).card ≤ 2028*p := by
    exact_mod_cast (show 1000000*(midWindow p M K u s h m ∩ midWindow p M K v s h n).card ≤ 2028*p by omega)
  unfold midWindow at hq
  linarith only [hh,mul_lt_mul_of_pos_right hK (show (0:ℝ)<p by positivity),
    mul_le_mul_of_nonneg_left hq (sq_nonneg (M:ℝ))]

end GB18.Mesh
