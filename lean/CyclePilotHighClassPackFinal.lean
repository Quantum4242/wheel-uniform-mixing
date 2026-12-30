import CyclePilotHighClassPack
open scoped BigOperators
noncomputable section
namespace CyclePilotHighClass
open Finset CyclePilotDyadicMixedMask CyclePilotDyadicMixedRegular CyclePilotDyadicMixedPhysical
variable {a m : ℕ} [NeZero m] {A : Type*} [AddCommGroup A]
variable (B : HighRows m A)
local notation "t" => (2^a)
local notation "k" => (t/2-1)
local notation "G" => (A×ZMod k)
variable [NeZero (2^a/2-1)]
variable (W : Mask m (2^a/2-1))
def pack (ht : 8≤t) : Pack a m G G where
  f := base (a:=a) B W
  cosine := fun x=>by simp [base,evenTag,B.Cr]
  sine := by
    intro x
    have ht0 : 2*t≠0 := by omega
    have he : (2*t)%2=0 := by omega
    simp [base,evenTag,ht0,he,B.Sr]
  zero_iff := base_zero (a:=a) B W ht
  eq := base_eq (a:=a) B W ht
  neg_eq := base_neg_eq (a:=a) B W ht
  sector := by intro i hi x; by_cases he : i%2=0 <;> simp [base,he]
  fibre := fun i _ p hp hd x=>base_fibre (a:=a) B W p hp hd i x
  fibre_reflected := fun i _ p hp hd x=>
    reflected_fibre (base (a:=a) B W i) p hp hd (base_fibre (a:=a) B W p hp hd i) x
#print axioms pack
end CyclePilotHighClass
