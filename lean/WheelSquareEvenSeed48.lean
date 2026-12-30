import WheelSquareEvenSeedLaw

noncomputable section
namespace WheelSquareEvenSeed48
open scoped BigOperators
open Finset WheelSeedReadout WheelSquareEvenSeedLaw WheelOddFamilies
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def f (a:Fin 10) (j:ZMod 48) : ZMod 28 :=
  ((([[1,4,23,23,19,13,8,1,19,13,11,15,3,10,25,6,18,9,16,20,12,25,17,5,27,24,5,5,9,15,20,27,9,15,17,13,25,18,3,22,10,19,12,8,16,3,11,23],[1,10,1,5,20,19,23,24,13,12,10,15,27,14,12,17,12,2,9,10,7,23,17,21,27,18,27,23,8,9,5,4,15,16,18,13,1,14,16,11,16,26,19,18,21,5,11,7],[1,19,10,27,9,14,24,17,8,20,13,0,11,8,19,19,7,1,3,1,2,22,23,2,27,9,18,1,19,14,4,11,20,8,15,0,17,20,9,9,21,27,25,27,26,6,5,26],[1,2,22,14,24,25,20,19,21,23,16,24,26,10,23,23,20,21,22,10,2,13,3,4,27,26,6,14,4,3,8,9,7,5,12,4,2,18,5,5,8,7,6,18,26,15,25,24],[1,11,2,17,4,13,8,17,6,20,26,27,22,11,11,17,5,9,24,10,18,26,3,0,27,17,26,11,24,15,20,11,22,8,2,1,6,17,17,11,23,19,4,18,10,2,25,0],[1,8,14,14,8,0,2,14,7,17,7,12,24,13,11,22,6,9,21,26,16,13,9,8,27,20,14,14,20,0,26,14,21,11,21,16,4,15,17,6,22,19,7,2,12,15,19,20],[1,21,19,10,9,0,10,3,13,5,7,20,11,15,9,22,12,12,16,10,2,15,27,19,27,7,9,18,19,0,18,25,15,23,21,8,17,13,19,6,16,16,12,18,26,13,1,9],[1,11,26,22,16,27,17,4,2,2,13,16,13,27,27,16,1,19,15,22,25,0,10,12,27,17,2,6,12,1,11,24,26,26,15,12,15,1,1,12,27,9,13,6,3,0,18,16],[1,13,11,4,7,20,6,6,14,13,1,23,14,16,15,9,13,0,18,19,7,24,9,3,27,15,17,24,21,8,22,22,14,15,27,5,14,12,13,19,15,0,10,9,21,4,19,25],[1,15,1,5,9,12,5,18,21,11,23,20,11,25,9,6,20,24,22,15,2,13,4,16,27,13,27,23,19,16,23,10,7,17,5,8,17,3,19,22,8,4,6,13,26,15,24,12]]:List (List ℕ))[a.val]!).getD j.val 0:ℕ)
def units (x:Fin 16) : ℕ := ([1,5,7,11,13,17,19,23,25,29,31,35,37,41,43,47]:List ℕ)[x.val]!
def w (a:Fin 10) : ℕ := ([1287453801975,3367575534314,9465042380010,486777344732,2191400394024,298085334554,120797271572,702205299700,1902255543018,4022529890341]:List ℕ)[a.val]!
def lagTable (a:Fin 10) (d:ZMod 48) : ℤ :=
  (([[330,0,-14,0,-28,0,0,0,-14,-56,42,-28,14,56,-28,56,0,30,16,-28,42,14,-16,28,-42,28,-16,14,42,-28,16,30,0,56,-28,56,14,-28,42,-56,-14,0,0,0,-28,0,-14,0],[330,0,14,28,-14,0,-14,-2,-14,-28,14,0,-28,0,0,0,14,-28,-14,28,-14,0,0,0,42,0,0,0,-14,28,-14,-28,14,0,0,0,-28,0,14,-28,-14,-2,-14,0,-14,28,14,0],[330,28,-14,-28,14,0,-14,-42,14,0,-72,-56,0,2,42,0,0,56,14,0,-14,0,42,-28,-42,-28,42,0,-14,0,14,56,0,0,42,2,0,-56,-72,0,14,-42,-14,0,14,-28,-14,28],[330,0,-28,0,-30,56,56,28,14,0,14,28,14,0,14,0,14,14,28,0,-14,28,-14,-14,42,-14,-14,28,-14,0,28,14,14,0,14,0,14,28,14,0,14,28,56,56,-30,0,-28,0],[330,0,-14,0,42,0,14,30,-14,0,14,-14,-14,0,42,0,-56,0,-28,28,-14,0,14,0,42,0,14,0,-14,28,-28,0,-56,0,42,0,-14,-14,14,0,-14,30,14,0,42,0,-14,0],[330,0,14,-28,14,98,14,0,42,28,42,28,14,56,14,-28,14,28,14,0,-12,28,56,-28,42,-28,56,28,-12,0,14,28,14,-28,14,56,14,28,42,28,42,0,14,98,14,-28,14,0],[330,14,14,0,-14,0,12,0,14,0,42,0,14,28,0,28,0,0,-14,0,-42,0,16,0,-14,0,16,0,-42,0,-14,0,0,28,0,28,14,0,42,0,14,0,12,0,-14,0,14,14],[330,0,-28,-30,0,28,14,0,-42,-56,14,0,14,0,14,28,14,28,14,28,14,-28,-14,0,70,0,-14,-28,14,28,14,28,14,28,14,0,14,0,14,-56,-42,0,14,28,0,-30,-28,0],[330,0,-14,30,0,0,-28,0,14,0,-14,0,14,28,-70,0,28,-2,-14,0,-14,0,-14,0,42,0,-14,0,-14,0,-14,-2,28,0,-70,28,14,0,-14,0,14,0,-28,0,0,30,-14,0],[330,-28,-14,28,28,0,14,26,-14,0,14,-28,14,0,-14,28,0,28,14,0,-14,2,14,0,14,0,14,2,-14,0,14,28,0,28,-14,0,14,-28,14,0,-14,26,14,0,28,28,-14,-28]]:List (List ℤ))[a.val]!).getD d.val 0
private theorem g0 : ∀ a:Fin 10,f a 0=1 := by decide
private theorem gu : ∀ x:Fin 16,(units x).Coprime 48 := by decide
private theorem mass : ∑ a:Fin 10,w a=23844122794240 := by decide
private theorem fibre2 : ∀ a:Fin 10,∀ j:ZMod 48,∑ l:Fin 2,f a (j+(l:ℕ) • (24:ZMod 48))=0 := by decide
private theorem fibre3 : ∀ a:Fin 10,∀ j:ZMod 48,∑ l:Fin 3,f a (j+(l:ℕ) • (16:ZMod 48))=0 := by decide
private theorem fibres (a:Fin 10) (p:ℕ) (hp:p.Prime) (hd:p∣48) (j:ZMod 48) :
    ∑ l:Fin p,f a (j+(l:ℕ) • ((48/p:ℕ):ZMod 48))=0 := by
  have h : p∣(2*2*2*2*3:ℕ) := hd
  rcases hp.dvd_mul.mp h with hleft|hright
  · rcases hp.dvd_mul.mp hleft with hleft|hright
    · rcases hp.dvd_mul.mp hleft with hleft|hright
      · rcases hp.dvd_mul.mp hleft with hleft|hright
        · have he := (Nat.prime_dvd_prime_iff_eq hp (by decide:Nat.Prime 2)).mp hleft
          subst p
          exact fibre2 a j
        · have he := (Nat.prime_dvd_prime_iff_eq hp (by decide:Nat.Prime 2)).mp hright
          subst p
          exact fibre2 a j
      · have he := (Nat.prime_dvd_prime_iff_eq hp (by decide:Nat.Prime 2)).mp hright
        subst p
        exact fibre2 a j
    · have he := (Nat.prime_dvd_prime_iff_eq hp (by decide:Nat.Prime 2)).mp hright
      subst p
      exact fibre2 a j
  · have he := (Nat.prime_dvd_prime_iff_eq hp (by decide:Nat.Prime 3)).mp hright
    subst p
    exact fibre3 a j

-- Individually checked exact integer certificate; do not expand
-- orbit rotations into large replays of the same lag arithmetic.
private theorem tab : ∀ a:Fin 10,∀ d:ZMod 48,lagInt (s:=7) (f a) d=lagTable a d := by decide
private theorem neg_table : ∀ d:ZMod 48,d≠0→
    ∑ a:Fin 10,(w a:ℤ)*∑ x:Fin 16,lagTable a ((units x:ZMod 48)*d)= if d.val%2=0 then -(23844122794240:ℤ) else 0 := by decide
private theorem neg_cert (d:ZMod 48) (hd:d≠0) :
    ∑ a:Fin 10,(w a:ℤ)*∑ x:Fin 16,lagInt (s:=7) (f a) ((units x:ZMod 48)*d)= if d.val%2=0 then -(23844122794240:ℤ) else 0 := by
  simp_rw [tab]
  exact neg_table d hd

theorem late (B:ℝ) (hB:0≤B) : lateLaw 48 B := by
  have hs : WheelPhaseLaw.q 48=(7:ℝ) :=
    WheelSquareBudget.square_q (by decide : 48+1=7^2)
  exact seed_lateLaw (m:=24) (s:=7) (by decide) hs B hB f units gu g0 fibres w 23844122794240
    (by decide) mass (by decide) neg_cert

#print axioms late
end WheelSquareEvenSeed48
