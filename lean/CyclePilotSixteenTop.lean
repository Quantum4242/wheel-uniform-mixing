import CyclePilotSixteenCentral
/-! The Z7 top group used by the exact D16 quarter-row packing. -/
noncomputable section
namespace CyclePilotSixteenTop
open scoped BigOperators
open Finset CyclePilotSixteenCentral CyclePilotEvenRoot CyclePilotResidueBlock
open CyclePilotEightfoldSmall CyclePilotDyadicMarkers CyclePilotFourfoldPowerTags
open CyclePilotCenteredRank CyclePilotBalancedDigits
variable {h k : ℕ}
local notation "p" => (2*h+1)
local notation "q" => (p^k)
local notation "m" => (q*p)
local notation "B" => (ZMod p×ZMod 7)
local notation "A" => (Fin k→ZMod p)
local notation "G" => (A×B)

theorem W_reflect (a : ZMod p) : W (-a)=W a := by simp [W,evenPrimeMask_reflect]
theorem W_unit (a : ZMod p) : IsUnit (W a) := signed_power_two_unit (by decide : Odd 7) _ (evenPrimeMask_signed a)
theorem W_sum (hp : 3≤p) : ∑ a : ZMod p,W a=0 := by
  have he := congrArg (fun z : ℤ => (z:ZMod 7)) (evenPrimeMask_sum hp (show Odd p from ⟨h,by ring⟩))
  simpa [W,Int.cast_sum] using he
theorem W_mul_ne (a : ZMod p) (x y : ZMod 7) (hxy : x≠y) : x*W a≠y*W a :=
  fun he => hxy ((W_unit a).mul_right_cancel he)

structure Top7 (h : ℕ) extends Top h (ZMod (2*h+1)×ZMod 7) where
  C_sep : ∀ a,(C a).2≠W (C a).1 ∧ (C a).2≠ -W (C a).1
  U_eq : ∀ a,U a=(a,2*W a)
  S_eq : ∀ a,S a=(a,0)

def top7 (hp : Nat.Prime p) : Top7 h := by
  classical
  have hp3 : 3≤p := by have := hp.two_le; omega
  have hex : ∃ C : ZMod p→B, (∀ a,C (-a)=C a) ∧ (∀ a b,C a=C b ↔ a=b ∨ a=-b) ∧
      (∀ a b,C a≠ -C b) ∧ (∀ a,(C a).2≠0 ∧ (C a).2≠W (C a).1 ∧ (C a).2≠ -W (C a).1) ∧ ∑ a,C a=0 := by
    by_cases h1 : h=1
    · subst h; exact central_exists3
    by_cases h2 : h=2
    · subst h; exact central_exists5
    · exact central_exists7 hp (by omega)
  let C := Classical.choose hex
  obtain ⟨hCr,hCe,hCn,hC0,hCs⟩ := Classical.choose_spec hex
  have hsumP : ∑ a : ZMod p,a=0 := by
    letI : Fact (Nat.Prime p) := ⟨hp⟩
    have h2 : (2:ZMod p)≠0 := by
      intro hzero
      have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hzero)
      have := Nat.le_of_dvd (by decide : 0<2) hd
      omega
    have he : (∑ a : ZMod p,a) = ∑ a : ZMod p,-a :=
      Fintype.sum_equiv (Equiv.neg _) _ _ (by intro a; simp)
    rw [sum_neg_distrib] at he
    have hzero : (2:ZMod p)*(∑ a : ZMod p,a)=0 := by linear_combination he
    exact (mul_eq_zero.mp hzero).resolve_left h2
  refine {
    C := C
    U := fun a => (a,2*W a)
    S := fun a => (a,0)
    C_reflect := hCr
    C_eq := hCe
    C_ne_neg := hCn
    U_inj := fun _ _ he => congrArg Prod.fst he
    S_inj := fun _ _ he => congrArg Prod.fst he
    S_neg := by simp
    S_zero := rfl
    C_ne_S := fun a b he => (hC0 a).1 (congrArg Prod.snd he)
    U_ne_S := fun a b he => W_mul_ne a 2 0 (by decide) (by simpa using congrArg Prod.snd he)
    C_sum := hCs
    U_sum := ?_
    S_sum := ?_
    C_sep := fun a => (hC0 a).2
    U_eq := fun a => rfl
    S_eq := fun a => rfl
  }
  · apply Prod.ext
    · simpa [Prod.fst_sum] using hsumP
    · simp [Prod.snd_sum,← mul_sum,W_sum hp3]
  · apply Prod.ext
    · simpa [Prod.fst_sum] using hsumP
    · simp [Prod.snd_sum]

variable (T : Top7 h)
def reg (j : ℕ) (c : ZMod m) : G :=
    (lowerVec c,(upperTag c,(j:ZMod 7)*marker c))
theorem reg_eq (i j : ℕ) (hi : i<7) (hj : j<7) (c d : ZMod m) (he : reg i c=reg j d) :
    i=j ∧ c=d := by
  have hc := lower_upper_injective (lowerVec_injective c d (congrArg Prod.fst he))
    (upperTag_injective c d (congrArg (fun z : G => z.2.1) he))
  subst d
  exact ⟨marker_product_injective (by decide : Odd 7) i j hi hj c (congrArg (fun z:G=>z.2.2) he),rfl⟩

theorem reg_ne_neg (i j : ℕ) (hi : 0 < i ∧ i≤2) (hj : 0 < j ∧ j≤2) (c d : ZMod m) :
    reg i c≠ -reg j d := by
  intro he
  have hf : lowerVec c=-lowerVec d := congrArg Prod.fst he
  have hs : upperTag c=-upperTag d := congrArg (fun z:G=>z.2.1) he
  have hc := lower_upper_injective (lowerVec_injective c (-d) (by rwa [lowerVec_reflect]))
    (upperTag_injective c (-d) (by rwa [upperTag_reflect]))
  subst c
  have he' : (i:ZMod 7)*marker (-d)= -((j:ZMod 7)*marker d) := congrArg (fun z:G=>z.2.2) he
  rw [marker_reflect,← neg_mul] at he'
  have hh := (marker_unit (by decide : Odd 7) d).mul_right_cancel he'
  have hz : ((i+j:ℕ):ZMod 7)=0 := by push_cast; rw [hh,neg_add_cancel]
  have hv := congrArg ZMod.val hz
  rw [ZMod.val_natCast_of_lt (by omega : i+j<7),ZMod.val_zero] at hv
  omega

theorem reg_nonzero (i : ℕ) (hi : 0 < i) (hi7 : i<7) (c : ZMod m) : reg i c≠0 := by
  intro he
  exact marker_product_nonzero (by decide : Odd 7) i hi hi7 c (congrArg (fun z:G=>z.2.2) he)

theorem spack_reg_ne (i : ℕ) (hi : 0 < i) (hi7 : i<7) (c d : ZMod m) :
    spack T.toTop c≠reg i d := by
  intro he
  have hs := congrArg (fun z:G=>z.2.2) he
  exact marker_product_nonzero (by decide : Odd 7) i hi hi7 d (by simpa [spack,T.S_eq,reg] using hs.symm)

theorem spack_reg_ne_neg (i : ℕ) (hi : 0 < i) (hi7 : i<7) (c d : ZMod m) :
    spack T.toTop c≠ -reg i d := by
  intro he
  have he' : spack T.toTop (-c)=reg i d := by rw [spack_reflect,he,neg_neg]
  exact spack_reg_ne T i hi hi7 (-c) d he'

theorem top_U_ne_W (x y : ZMod p) : T.U x≠(y,W y) := by
  intro he
  rw [T.U_eq] at he
  have hh : x=y := congrArg Prod.fst he
  subst y
  exact W_mul_ne x 2 1 (by decide) (by simpa using congrArg Prod.snd he)

theorem top_U_ne_negW (x y : ZMod p) : T.U x≠ -(y,W y) := by
  intro he
  rw [T.U_eq] at he
  have hh : x=-y := congrArg Prod.fst he
  have hs : 2*W x= -W y := congrArg Prod.snd he
  rw [hh,W_reflect] at hs
  exact W_mul_ne y 2 (-1) (by decide) (by simpa using hs)

theorem top_C_ne_W (x y : ZMod p) : T.C x≠(y,W y) := by
  intro he
  have hf := congrArg Prod.fst he
  have hs := congrArg Prod.snd he
  exact (T.C_sep x).1 (by simpa [hf] using hs)

theorem top_C_ne_negW (x y : ZMod p) : T.C x≠ -(y,W y) := by
  intro he
  have hf : (T.C x).1=-y := congrArg Prod.fst he
  have hs : (T.C x).2= -W y := congrArg Prod.snd he
  exact (T.C_sep x).2 (by simpa [hf,W_reflect] using hs)

theorem cpack_reg_ne (c d : ZMod m) : cpack T.toTop c≠reg 1 d := by
  intro he
  have hs := congrArg Prod.snd he
  unfold cpack reg at hs
  split_ifs at hs
  · exact top_C_ne_W T _ _ (by simpa [marker,W] using hs)
  · exact top_U_ne_W T _ _ (by simpa [marker,W] using hs)
  · exact top_U_ne_W T _ _ (by simpa [marker,W] using hs)

theorem cpack_reg_ne_neg (c d : ZMod m) : cpack T.toTop c≠ -reg 1 d := by
  intro he
  have hs := congrArg Prod.snd he
  unfold cpack reg at hs
  split_ifs at hs
  · exact top_C_ne_negW T _ _ (by simpa [marker,W] using hs)
  · exact top_U_ne_negW T _ _ (by simpa [marker,W] using hs)
  · exact top_U_ne_negW T _ _ (by simpa [marker,W] using hs)

theorem reg_fibre (hp : 3≤p) (i : ℕ) (c : ZMod m) :
    ∑ l : Fin p,reg i (c+((q*l.val:ℕ):ZMod m))=0 := by
  have hf := sineTag_fibre_sum c
  apply Prod.ext
  · simpa [reg,sineTag,Prod.fst_sum] using congrArg Prod.fst hf
  · apply Prod.ext
    · simpa [reg,sineTag,Prod.fst_sum,Prod.snd_sum] using congrArg Prod.snd hf
    · simpa [reg,Prod.snd_sum] using marker_product_fibre (R:=7) hp i c
theorem reg_reflected_fibre (hp : 3≤p) (i : ℕ) (c : ZMod m) :
    ∑ l : Fin p,reg i (-(c+((q*l.val:ℕ):ZMod m)))=0 := by
  have hf := sineTag_fibre_sum c
  apply Prod.ext
  · simp only [reg,Prod.fst_sum,Prod.fst_zero,lowerVec_reflect,lowerVec_fibre,sum_neg_distrib,sum_const,Finset.card_univ,Fintype.card_fin,digit_exponent,neg_zero]
  · apply Prod.ext
    · simp only [reg,Prod.fst_sum,Prod.snd_sum,Prod.fst_zero,Prod.snd_zero,upperTag_reflect,sum_neg_distrib]
      have hh : ∑ l : Fin p,upperTag (c+((q*l.val:ℕ):ZMod m))=0 := by simpa [sineTag,Prod.snd_sum] using congrArg Prod.snd hf
      rw [hh,neg_zero]
    · simpa [reg,Prod.snd_sum] using marker_product_reflected_fibre (R:=7) hp i c

#print axioms top7
#print axioms reg_ne_neg
#print axioms cpack_reg_ne
#print axioms cpack_reg_ne_neg
#print axioms reg_reflected_fibre
end CyclePilotSixteenTop
