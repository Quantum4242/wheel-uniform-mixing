import CyclePilotCompactEightfoldPhysical
/-! Compact root 105 exact tables, with linear-size left-inverse checks
for pairwise separation rather than quadratic pair enumeration. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
open scoped BigOperators
namespace CyclePilotCompactEightfold
open CyclePilotProductCharacters CyclePilotRadical
abbrev F105 := ZMod 3×(ZMod 5×ZMod 7)
def C105 (a : ZMod 105) : F105×ZMod 3 :=
  (![((2,(2,1)),1),((1,(2,3)),1),((0,(3,0)),2),((1,(2,6)),2),((1,(2,3)),2),((0,(4,1)),1),((0,(0,1)),1),((1,(1,5)),2),((0,(2,2)),1),((2,(0,0)),2),((1,(3,3)),1),((1,(0,6)),2),((2,(2,3)),2),((0,(0,0)),1),((0,(0,5)),2),((1,(1,0)),2),((1,(4,3)),2),((2,(0,3)),2),((1,(0,2)),2),((1,(4,0)),2),((0,(0,1)),2),((0,(1,4)),2),((1,(2,0)),1),((2,(2,0)),2),((0,(3,6)),2),((0,(1,5)),1),((2,(3,2)),2),((2,(1,1)),1),((0,(1,3)),2),((0,(1,0)),1),((2,(2,4)),1),((0,(4,3)),2),((1,(3,0)),2),((2,(4,3)),2),((1,(3,6)),1),((2,(4,3)),1),((1,(0,5)),1),((1,(3,4)),2),((1,(0,1)),2),((2,(4,1)),2),((1,(4,2)),1),((0,(4,6)),1),((2,(3,6)),2),((1,(2,4)),1),((2,(2,5)),2),((2,(1,6)),1),((2,(2,2)),2),((2,(1,4)),2),((2,(3,0)),1),((0,(4,5)),2),((2,(4,6)),2),((1,(2,4)),2),((0,(0,2)),2),((0,(0,2)),2),((1,(2,4)),2),((2,(4,6)),2),((0,(4,5)),2),((2,(3,0)),1),((2,(1,4)),2),((2,(2,2)),2),((2,(1,6)),1),((2,(2,5)),2),((1,(2,4)),1),((2,(3,6)),2),((0,(4,6)),1),((1,(4,2)),1),((2,(4,1)),2),((1,(0,1)),2),((1,(3,4)),2),((1,(0,5)),1),((2,(4,3)),1),((1,(3,6)),1),((2,(4,3)),2),((1,(3,0)),2),((0,(4,3)),2),((2,(2,4)),1),((0,(1,0)),1),((0,(1,3)),2),((2,(1,1)),1),((2,(3,2)),2),((0,(1,5)),1),((0,(3,6)),2),((2,(2,0)),2),((1,(2,0)),1),((0,(1,4)),2),((0,(0,1)),2),((1,(4,0)),2),((1,(0,2)),2),((2,(0,3)),2),((1,(4,3)),2),((1,(1,0)),2),((0,(0,5)),2),((0,(0,0)),1),((2,(2,3)),2),((1,(0,6)),2),((1,(3,3)),1),((2,(0,0)),2),((0,(2,2)),1),((1,(1,5)),2),((0,(0,1)),1),((0,(4,1)),1),((1,(2,3)),2),((1,(2,6)),2),((0,(3,0)),2),((1,(2,3)),1)] : Fin 105→F105×ZMod 3) ⟨a.val,ZMod.val_lt a⟩
def V105 (a : ZMod 105) : F105 :=
  (![(0,(0,0)),(1,(1,1)),(2,(2,2)),(0,(1,1)),(2,(1,4)),(1,(0,1)),(0,(3,2)),(1,(1,0)),(2,(3,1)),(0,(2,3)),(1,(0,2)),(1,(4,4)),(0,(1,4)),(1,(3,6)),(2,(2,0)),(0,(0,1)),(1,(1,2)),(1,(3,3)),(0,(1,6)),(1,(4,5)),(1,(0,4)),(0,(4,0)),(1,(2,1)),(2,(3,2)),(0,(3,1)),(1,(0,5)),(2,(1,5)),(0,(1,2)),(1,(4,0)),(2,(4,1)),(0,(0,2)),(2,(4,3)),(1,(3,4)),(0,(4,4)),(1,(4,6)),(1,(0,0)),(0,(3,5)),(1,(2,2)),(1,(2,3)),(0,(3,6)),(2,(0,1)),(2,(1,6)),(0,(3,0)),(1,(3,1)),(2,(4,2)),(0,(0,3)),(2,(4,4)),(2,(2,5)),(0,(4,2)),(1,(2,0)),(1,(0,3)),(0,(3,3)),(2,(3,3)),(1,(2,4)),(0,(2,4)),(2,(0,4)),(2,(3,0)),(0,(1,5)),(1,(3,2)),(1,(1,3)),(0,(0,4)),(1,(1,5)),(2,(2,6)),(0,(2,0)),(1,(4,1)),(1,(0,6)),(0,(2,1)),(2,(3,4)),(2,(3,5)),(0,(2,2)),(2,(0,0)),(2,(1,1)),(0,(1,3)),(2,(2,3)),(1,(1,4)),(0,(0,5)),(1,(1,6)),(2,(1,0)),(0,(4,5)),(1,(4,2)),(2,(0,2)),(0,(2,6)),(1,(2,5)),(2,(3,6)),(0,(1,0)),(2,(0,3)),(2,(1,2)),(0,(4,1)),(2,(2,4)),(2,(4,5)),(0,(0,6)),(1,(3,0)),(2,(2,1)),(0,(4,3)),(2,(1,3)),(2,(0,5)),(0,(3,4)),(1,(2,6)),(2,(4,0)),(0,(2,5)),(2,(0,6)),(1,(4,3)),(0,(4,6)),(1,(3,5)),(2,(4,6))] : Fin 105→F105) ⟨a.val,ZMod.val_lt a⟩
def code105 (x : F105) : Fin 105 :=
  ⟨(x.1.val*5+x.2.1.val)*7+x.2.2.val,by
    have h3 := ZMod.val_lt x.1
    have h5 := ZMod.val_lt x.2.1
    have h7 := ZMod.val_lt x.2.2
    omega⟩
def code315 (x : F105×ZMod 3) : Fin 315 :=
  ⟨(code105 x.1).val*3+x.2.val,by
    have h1 := (code105 x.1).isLt
    have h2 := ZMod.val_lt x.2
    omega⟩
def decodeV105 (x : F105) : ZMod 105 :=
  (![0,15,30,45,60,75,90,84,3,27,72,12,57,18,63,66,69,9,54,99,81,42,24,6,51,96,36,39,21,87,48,93,33,78,102,35,5,10,50,20,25,65,7,1,16,59,74,61,76,49,22,37,38,53,82,97,91,43,58,17,32,103,13,28,64,79,101,11,19,34,70,40,80,85,55,95,100,77,71,86,94,4,26,41,14,92,2,73,88,47,62,56,8,23,52,67,68,83,98,29,44,31,46,89,104] : Fin 105→ZMod 105) (code105 x)
def decodeC105 (x : F105×ZMod 3) : Option (ZMod 105) :=
  (![none,some 13,none,none,some 6,some 20,none,none,some 52,none,none,none,none,none,none,none,none,some 14,none,none,none,none,some 29,none,none,none,none,none,none,none,none,none,some 28,none,none,some 21,none,some 25,none,none,none,none,none,none,none,none,none,none,none,some 8,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 2,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 24,none,none,none,none,some 5,none,none,none,none,none,none,some 31,none,none,none,none,none,some 49,none,some 41,none,none,none,none,none,none,some 38,none,none,some 18,none,none,none,none,none,none,none,some 36,none,none,none,some 11,none,none,some 15,none,none,none,none,none,none,none,none,none,none,none,none,none,none,some 7,none,none,none,none,some 22,none,none,none,none,none,none,none,none,some 1,some 4,none,some 43,some 51,none,none,none,none,none,some 3,none,none,some 32,none,none,none,none,none,none,none,some 10,none,none,none,some 37,none,none,none,none,some 34,none,none,none,some 19,none,none,none,none,some 40,none,none,none,some 16,none,none,none,none,none,none,none,none,none,none,none,some 9,none,none,none,none,none,none,none,none,some 17,none,none,none,none,none,none,none,none,none,none,none,none,none,some 27,none,none,none,none,none,none,none,none,none,some 47,none,none,none,none,some 45,none,none,none,some 23,none,some 0,none,none,none,some 46,none,none,some 12,none,some 30,none,none,none,some 44,none,none,none,none,some 48,none,none,none,none,none,none,some 26,none,none,none,none,none,none,none,none,none,none,none,some 42,none,none,none,none,none,some 39,none,none,none,none,some 35,some 33,none,none,none,none,none,none,none,none,some 50] : Fin 315→Option (ZMod 105)) (code315 x)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem V105_left : ∀ a,decodeV105 (V105 a)=a := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem C105_pos : ∀ a : ZMod 105,decodeC105 (C105 a)=some (if a.val≤52 then a else -a) := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem C105_neg : ∀ a,decodeC105 (-C105 a)=none := by decide
theorem C105_sep : ∀ a b,C105 a=C105 b → b=a ∨ b= -a := by
  intro a b h
  have hd := congrArg decodeC105 h
  rw [C105_pos,C105_pos,Option.some.injEq] at hd
  split_ifs at hd
  · exact Or.inl hd.symm
  · exact Or.inr (by rw [hd,neg_neg])
  · exact Or.inr hd.symm
  · exact Or.inl (neg_injective hd).symm
theorem C105_noopp : ∀ a b,C105 a≠ -C105 b := by
  intro a b h
  have hd := congrArg decodeC105 h
  rw [C105_pos,C105_neg] at hd
  contradiction
theorem fibre105 {C : Type*} [AddCommMonoid C] (g : ZMod 105→C)
    (h3 : ∀ a:ZMod 105,∑ l : Fin 3,g (a+(l:ℕ) • (35:ZMod 105))=0)
    (h5 : ∀ a:ZMod 105,∑ l : Fin 5,g (a+(l:ℕ) • (21:ZMod 105))=0)
    (h7 : ∀ a:ZMod 105,∑ l : Fin 7,g (a+(l:ℕ) • (15:ZMod 105))=0)
    (r : ℕ) (hr : Nat.Prime r) (hd : r∣105) (a : ZMod 105) :
    ∑ l : Fin r,g (a+(l:ℕ) • ((105/r:ℕ):ZMod 105))=0 := by
  have he : r∣3*(5*7) := hd
  rcases hr.dvd_mul.mp he with h|h
  · have he := (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 3)).mp h
    subst r
    exact h3 a
  · rcases hr.dvd_mul.mp h with h|h
    · have he := (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 5)).mp h
      subst r
      exact h5 a
    · have he := (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 7)).mp h
      subst r
      exact h7 a
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem V105_reflect : ∀ a,V105 (-a)=-V105 a := by decide
theorem V105_inj : Function.Injective V105 := Function.LeftInverse.injective V105_left
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem V105_fibre : ∀ p : ℕ,Nat.Prime p → p∣105 → ∀ a : ZMod 105,
    ∑ l : Fin p,V105 (a+(l:ℕ) • ((105/p:ℕ):ZMod 105))=0 :=
  fibre105 V105 (by decide) (by decide) (by decide)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
def data105 : RootData 105 F105 F105 where
  C := C105
  U := V105
  V := V105
  Cr := by decide
  Ce := C105_sep
  Cn := C105_noopp
  Cm := by decide
  Ur := V105_reflect
  Ui := V105_inj
  U0 := by decide
  Vr := V105_reflect
  Vi := V105_inj
  Cf := fibre105 C105 (by decide) (by decide) (by decide)
  Uf := V105_fibre
  Vf := V105_fibre
theorem finiteUniform_compact_root105 (M : ℕ) [NeZero M] [NeZero (M*105)] [NeZero (8*(M*105))]
    (hoM : Odd M) (hcover : ∀ r : ℕ,Nat.Prime r → r∣M*105 → r∣105) :
    residueLaw (8*(M*105)) := by
  classical
  exact finiteUniform_compact_root (M:=M) (N:=105) data105 (by decide) (by decide)
    (by change Squarefree (3*(5*7)); rw [Nat.squarefree_mul (by decide : Nat.Coprime 3 (5*7)),
      Nat.squarefree_mul (by decide : Nat.Coprime 5 7)];
        exact ⟨(by decide : Nat.Prime 3).squarefree,(by decide : Nat.Prime 5).squarefree,(by decide : Nat.Prime 7).squarefree⟩)
    hoM hcover (by decide) (by decide) (by decide)
    (prodChar (cyclicChar 3) (prodChar (cyclicChar 5) (cyclicChar 7))) (prodChar (cyclicChar 3) (prodChar (cyclicChar 5) (cyclicChar 7)))
    (prodChar_sym _ _ (cyclicChar_sym 3) (prodChar_sym _ _ (cyclicChar_sym 5) (cyclicChar_sym 7)))
    (prodChar_sym _ _ (cyclicChar_sym 3) (prodChar_sym _ _ (cyclicChar_sym 5) (cyclicChar_sym 7)))
    (prodChar_sep _ _ (cyclicChar_sym 3) (prodChar_sym _ _ (cyclicChar_sym 5) (cyclicChar_sym 7)) (cyclicChar_sep 3) (prodChar_sep _ _ (cyclicChar_sym 5) (cyclicChar_sym 7) (cyclicChar_sep 5) (cyclicChar_sep 7)))
    (prodChar_sep _ _ (cyclicChar_sym 3) (prodChar_sym _ _ (cyclicChar_sym 5) (cyclicChar_sym 7)) (cyclicChar_sep 3) (prodChar_sep _ _ (cyclicChar_sym 5) (cyclicChar_sym 7) (cyclicChar_sep 5) (cyclicChar_sep 7)))
theorem finiteUniform_eightfold_radical105 {m : ℕ} [NeZero m] [NeZero (8*m)]
    (ho : Odd m) (hr : radical m=105) : residueLaw (8*m) := by
  have hprod := excess_mul_radical m
  rw [hr] at hprod
  letI : NeZero (excess m) := ⟨by intro h; rw [h,zero_mul] at hprod; exact NeZero.ne m hprod.symm⟩
  letI : NeZero (excess m*105) := ⟨by rw [hprod]; exact NeZero.ne m⟩
  letI : NeZero (8*(excess m*105)) := ⟨by rw [hprod]; exact NeZero.ne (8*m)⟩
  have hcover : ∀ r : ℕ,Nat.Prime r → r∣excess m*105 → r∣105 := by
    intro r hp hd
    rw [hprod] at hd
    rw [← hr]
    exact radical_prime_cover (NeZero.ne m) hp hd
  exact residueLaw_congr (congrArg (fun n : ℕ=>8*n) hprod)
    (finiteUniform_compact_root105 (excess m) (excess_odd ho) hcover)
#print axioms data105
#print axioms finiteUniform_compact_root105
#print axioms finiteUniform_eightfold_radical105
end CyclePilotCompactEightfold
