import CyclePilotExceptionLayout

/-! Explicit reflected pairs in an odd cyclic prime axis. The first e
positive representatives are exceptional, and the rest regular. -/
noncomputable section
namespace CyclePilotExceptionLayoutConcrete
open Finset CyclePilotExceptionLayout
variable (h e : ℕ) 
local notation "p" => (2*h+1)
local notation "R" => (Fin (h-e)×Fin 2)
local notation "K" => Fin e
local notation "C" => Column R K

def code : C→ℕ
  | Sum.inl (Sum.inl _) => 0
  | Sum.inl (Sum.inr (k,b)) => if b=0 then k.val+1 else p-(k.val+1)
  | Sum.inr (r,b) => if b=0 then e+r.val+1 else p-(e+r.val+1)

theorem code_lt (he:e≤h) (c : C) : code h e c<p := by
  rcases c with (u|⟨k,b⟩)|⟨r,b⟩
  · simp [code]
  · have hk := k.isLt
    by_cases hb:b=0 <;> simp [code,hb] <;> omega
  · have hr := r.isLt
    by_cases hb:b=0 <;> simp [code,hb] <;> omega

def point (c : C) : ZMod p := (code h e c:ℕ)

theorem point_surjective (he:e≤h) : Function.Surjective (point h e) := by
  intro x
  have hx := ZMod.val_lt x
  by_cases hz:x.val=0
  · refine ⟨central,?_⟩
    apply ZMod.val_injective p
    rw [point,ZMod.val_natCast_of_lt (code_lt h e he _)]
    exact hz.symm
  by_cases hp:x.val≤h
  · by_cases hsmall:x.val≤e
    · let k : Fin e := ⟨x.val-1,by omega⟩
      refine ⟨ordinary k 0,?_⟩
      apply ZMod.val_injective p
      rw [point,ZMod.val_natCast_of_lt (code_lt h e he _)]
      simp only [ordinary,code,ite_true]
      dsimp [k]
      omega
    · let r : Fin (h-e) := ⟨x.val-e-1,by omega⟩
      refine ⟨regular (r,0),?_⟩
      apply ZMod.val_injective p
      rw [point,ZMod.val_natCast_of_lt (code_lt h e he _)]
      simp only [regular,code,ite_true]
      dsimp [r]
      omega
  · let y := p-x.val
    have hy1 : 0<y := by dsimp [y]; omega
    have hyh : y≤h := by dsimp [y]; omega
    by_cases hy:y≤e
    · let k : Fin e := ⟨y-1,by omega⟩
      refine ⟨ordinary k 1,?_⟩
      apply ZMod.val_injective p
      rw [point,ZMod.val_natCast_of_lt (code_lt h e he _)]
      simp [ordinary,code,k,y]
      omega
    · let r : Fin (h-e) := ⟨y-e-1,by omega⟩
      refine ⟨regular (r,1),?_⟩
      apply ZMod.val_injective p
      rw [point,ZMod.val_natCast_of_lt (code_lt h e he _)]
      simp [regular,code,r,y]
      omega

theorem card_eq (he:e≤h) : Fintype.card C=Fintype.card (ZMod p) := by
  simp [Fintype.card_sum,Fintype.card_prod,ZMod.card]
  omega

def equiv (he:e≤h) : C≃ZMod p :=
  Equiv.ofBijective (point h e)
    ((Fintype.bijective_iff_surjective_and_card (point h e)).2
       ⟨point_surjective h e he,card_eq h e he⟩)

theorem point_ordinary_neg (he:e≤h) (k : Fin e) :
    point h e (ordinary k 1)= -point h e (ordinary k 0) := by
  unfold point
  simp only [ordinary,code,ite_true,show (1:Fin 2)≠0 by decide,ite_false]
  rw [Nat.cast_sub (by omega : k.val+1≤p),ZMod.natCast_self,zero_sub]

theorem point_regular_neg (he:e≤h) (r : Fin (h-e)) :
    point h e (regular (r,1))= -point h e (regular (r,0)) := by
  unfold point
  simp only [regular,code,ite_true,show (1:Fin 2)≠0 by decide,ite_false]
  rw [Nat.cast_sub (by omega : e+r.val+1≤p),ZMod.natCast_self,zero_sub]

def layout (he:e≤h) : Layout p R K where
  coord := equiv h e he
  center_zero := by rfl
  ordinary_neg := point_ordinary_neg h e he
  regular_neg := by
    rintro ⟨r,b⟩
    fin_cases b
    · exact ⟨(r,1),point_regular_neg h e he r⟩
    · refine ⟨(r,0),?_⟩
      change point h e (regular (r,0))= -point h e (regular (r,1))
      rw [point_regular_neg h e he r,neg_neg]

#print axioms point_surjective
#print axioms card_eq
#print axioms layout
end CyclePilotExceptionLayoutConcrete
