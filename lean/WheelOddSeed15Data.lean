import WheelSeedReadout
import WheelOddFamilies

noncomputable section
namespace WheelOddSeed15
open scoped BigOperators
open Finset WheelSeedReadout WheelOddFamilies
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def f (a:Fin 4) (j:ZMod 15) : ZMod 16 :=
  ((([[1,2,15,6,2,12,14,5,6,15,3,0,12,4,15],[1,2,14,3,13,7,10,14,2,14,8,4,4,11,5],[1,6,8,12,11,4,11,7,7,7,11,15,1,13,14],[1,4,13,3,2,1,10,12,13,11,14,2,7,0,3]]:List (List ℕ))[a.val]!).getD j.val 0:ℕ)
def units (x:Fin 8) : ℕ := ([1,2,4,7,8,11,13,14]:List ℕ)[x.val]!
def w (a:Fin 4) : ℕ := ([2680,2550,1927,5515]:List ℕ)[a.val]!
def lagTable (a:Fin 4) (d:ZMod 15) : ℤ :=
  (([[57,12,4,4,4,-4,-6,12,12,-6,-4,4,4,4,12],[57,-4,-12,4,4,4,-12,-4,-4,-12,4,4,4,-12,-4],[57,-4,-2,2,4,-12,4,4,4,4,-12,4,2,-2,-4],[57,4,2,4,-12,4,-2,-4,-4,-2,4,-12,4,2,4]]:List (List ℤ))[a.val]!).getD d.val 0
theorem g0 : ∀ a:Fin 4,f a 0=1 := by decide
theorem gu : ∀ x:Fin 8,(units x).Coprime 15 := by decide
theorem mass : ∑ a:Fin 4,w a=12672 := by decide
theorem fibre3 : ∀ a:Fin 4,∀ j:ZMod 15,∑ l:Fin 3,f a (j+(l:ℕ) • (5:ZMod 15))=0 := by decide
theorem fibre5 : ∀ a:Fin 4,∀ j:ZMod 15,∑ l:Fin 5,f a (j+(l:ℕ) • (3:ZMod 15))=0 := by decide
theorem fibres (a:Fin 4) (p:ℕ) (hp:p.Prime) (hd:p∣15) (j:ZMod 15) :
    ∑ l:Fin p,f a (j+(l:ℕ) • ((15/p:ℕ):ZMod 15))=0 := by
  have h : p∣(3*5:ℕ) := hd
  rcases hp.dvd_mul.mp h with hleft|hright
  · have he := (Nat.prime_dvd_prime_iff_eq hp (by decide:Nat.Prime 3)).mp hleft
    subst p
    exact fibre3 a j
  · have he := (Nat.prime_dvd_prime_iff_eq hp (by decide:Nat.Prime 5)).mp hright
    subst p
    exact fibre5 a j

-- Individually checked exact integer certificate; do not expand
-- orbit rotations into large replays of the same lag arithmetic.
theorem tab : ∀ a:Fin 4,∀ d:ZMod 15,lagInt (s:=4) (f a) d=lagTable a d := by decide
theorem neg_table : ∀ d:ZMod 15,d≠0→
    ∑ a:Fin 4,(w a:ℤ)*∑ x:Fin 8,lagTable a ((units x:ZMod 15)*d)= -(12672:ℤ) := by decide
theorem neg_cert (d:ZMod 15) (hd:d≠0) :
    ∑ a:Fin 4,(w a:ℤ)*∑ x:Fin 8,lagInt (s:=4) (f a) ((units x:ZMod 15)*d)= -(12672:ℤ) := by
  simp_rw [tab]
  exact neg_table d hd

#print axioms neg_cert
#print axioms fibres
end WheelOddSeed15
