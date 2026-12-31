import ShiftTriple

/-! The two-point comparison at arbitrary N. The two midpoint offsets
are centred independently before halving. -/
noncomputable section
namespace GB18.GeneralArc
open Finset GB18.Mesh
open scoped Classical
set_option maxHeartbeats 1300000

def narrow (U V Z R δ : ℝ) : Prop :=
  ∀ h m n : ℤ, |h*U-m| ≤ R → |h*V-n| ≤ R → ∃ l : ℤ, |h*Z-l| ≤ δ

variable {p u v z M K N j : ℕ} {s R : ℝ}

theorem offset_hits (hp : 0 < p) {h m : ℤ}
    (hm : |h*((u:ℝ)/p)-m| ≤ R) (hr : (K:ℝ)/(2*M)+R/2 ≤ 1/(N:ℝ))
    (hj : j ∈ midWindow p M K u s h m) :
    j ∈ arc N p s u ∧ offset p h j ∈ arc N p s u := by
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
    constructor <;> linarith only [hr,hm₁,hm₂,hk₁,hk₂]
  · refine mem_filter.mpr ⟨(offset_spec hp h j).1,k+m-l,abs_le.mpr ?_⟩
    rw [← mul_div_assoc,hl]
    push_cast
    constructor <;> linarith only [hr,hm₁,hm₂,hk₁,hk₂]

theorem offset_miss (hp : 0 < p) {h : ℤ} (hf : ¬∃ l : ℤ, |h*((z:ℝ)/p)-l| ≤ 2/(N:ℝ))
    (hj : j ∈ arc N p s z) : offset p h j ∉ arc N p s z := by
  intro hj'
  obtain ⟨_,k,hk⟩ := mem_filter.mp hj
  obtain ⟨_,k',hk'⟩ := mem_filter.mp hj'
  obtain ⟨l,hl⟩ := offset_real hp z h j s
  rw [← mul_div_assoc,hl] at hk'
  rw [← mul_div_assoc] at hk
  apply hf
  refine ⟨k'-k+l,abs_le.mpr ?_⟩
  push_cast at hk hk' ⊢
  rw [show 2/(N:ℝ)=1/N+1/N by ring]
  constructor <;> linarith only [(abs_le.mp hk).1,(abs_le.mp hk).2,
    (abs_le.mp hk').1,(abs_le.mp hk').2]

theorem offset_card (hp : 0 < p) {h m n : ℤ}
    (hm : |h*((u:ℝ)/p)-m| ≤ R) (hn : |h*((v:ℝ)/p)-n| ≤ R)
    (hr : (K:ℝ)/(2*M)+R/2 ≤ 1/(N:ℝ)) (hf : ¬∃ l : ℤ, |h*((z:ℝ)/p)-l| ≤ 2/(N:ℝ))
    (s : ℝ) :
    (midWindow p M K u s h m ∩ midWindow p M K v s h n).card ≤
      2*((arc N p s u ∩ arc N p s v) \ arc N p s z).card := by
  let S := midWindow p M K u s h m ∩ midWindow p M K v s h n
  let T := (arc N p s u ∩ arc N p s v) \ arc N p s z
  let E := arc N p s z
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

theorem narrow_of_count (hp : 0 < p) (hk : 2 ≤ K) (hkm : K < M)
    (he : free2 p M u v) (hr : (K:ℝ)/(2*M)+R/2 ≤ 1/(N:ℝ))
    (hK : 24*(M:ℝ)^2 ≤ 25*(N:ℝ)^2*(((K:ℝ)-1)*((K:ℝ)-1)-(1-1/(K:ℝ))*(1-1/(K:ℝ))))
    (hc : 25*N^2*((arc N p s u ∩ arc N p s v) \ arc N p s z).card < 12*p) :
    narrow (u/(p:ℝ)) (v/(p:ℝ)) (z/(p:ℝ)) R (2/(N:ℝ)) := by
  intro h m n hm hn
  by_contra hf
  have hb := offset_card hp hm hn hr hf s
  have hh := centered_pair hp hk hkm hk hkm he
    (-((u:ℝ)*s/p) - (h*((u:ℝ)/p)-m)/2)
    (-((v:ℝ)*s/p) - (h*((v:ℝ)/p)-n)/2)
  have hq : 25*(N:ℝ)^2*(midWindow p M K u s h m ∩ midWindow p M K v s h n).card < 24*p := by
    exact_mod_cast (show 25*N^2*(midWindow p M K u s h m ∩ midWindow p M K v s h n).card < 24*p by
      linarith only [hc,Nat.mul_le_mul_left (25*N^2) hb])
  have hM : 0 < M := by omega
  unfold midWindow at hq
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg (N:ℝ)),
    mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg p : (0:ℝ)≤p),
    mul_lt_mul_of_pos_left hq (show (0:ℝ)<M^2 by positivity)]

end GB18.GeneralArc
