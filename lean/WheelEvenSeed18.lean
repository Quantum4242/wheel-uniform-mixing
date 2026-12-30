import WheelEvenSeedLaw
noncomputable section
namespace WheelEvenSeed18
open scoped BigOperators
open Finset WheelEvenGrid WheelOddFamilies WheelEvenSeedLaw
set_option maxHeartbeats 2000000
set_option maxRecDepth 30000

def rows : List (List (ZMod 12)) := [[2, 10, 1, 7, 10, 3, 5, 0, 2, 10, 2, 11, 5, 2, 9, 7, 0, 10], [8, 7, 9, 10, 5, 7, 2, 10, 10, 4, 5, 3, 2, 7, 5, 10, 2, 2], [4, 11, 5, 10, 10, 10, 6, 11, 5, 8, 1, 7, 2, 2, 2, 6, 1, 7], [2, 1, 5, 8, 3, 0, 6, 2, 7, 10, 11, 7, 4, 9, 0, 6, 10, 5], [8, 2, 5, 7, 0, 0, 11, 10, 7, 4, 10, 7, 5, 0, 0, 1, 2, 5]]
def f (a:Fin 5) (j:ZMod 18) : ZMod 12 := (rows[a.val]!)[j.val]!
def units (x:Fin 6) : ℕ := ([1, 5, 7, 11, 13, 17]:List ℕ)[x.val]!
def w (a:Fin 5) : ℕ := ([598, 216, 54, 139, 193]:List ℕ)[a.val]!
theorem gu : ∀ x:Fin 6,(units x).Coprime 18 := by decide
theorem mass : ∑ a:Fin 5,w a=1200 := by decide
theorem fibre2 : ∀ a:Fin 5,∀ j:ZMod 18,∑ l:Fin 2,f a (j+(l:ℕ) • (9:ZMod 18))=0 := by decide
theorem fibre3 : ∀ a:Fin 5,∀ j:ZMod 18,∑ l:Fin 3,f a (j+(l:ℕ) • (6:ZMod 18))=0 := by decide
theorem fibres (a:Fin 5) (p:ℕ) (hp:p.Prime) (hd:p∣18) (j:ZMod 18) : ∑ l:Fin p,f a (j+(l:ℕ) • ((18/p:ℕ):ZMod 18))=0 := by
  have hh : p ∈ ([2, 3]:List ℕ) := by
    have hle : p≤18 := Nat.le_of_dvd (by decide) hd
    interval_cases p <;> first | contradiction | decide
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with h|h <;> subst p
  · exact fibre2 a j
  · exact fibre3 a j

def lagRows : List (List ℤ) := [[0, 0, -6, 0, -2, 0, -4, 0, 4, 0, 4, 0, -4, 0, -2, 0, -6, 0], [0, 0, -2, 0, 0, 0, 4, -2, -2, -4, -2, -2, 4, 0, 0, 0, -2, 0], [0, 6, -2, -4, -2, -2, 0, -2, 6, 12, 6, -2, 0, -2, -2, -4, -2, 6], [0, -2, 6, -4, 2, -2, 4, -2, 2, -4, 2, -2, 4, -2, 2, -4, 6, -2], [0, 6, 2, 4, 2, 0, 4, 0, 2, 4, 2, 0, 4, 0, 2, 4, 2, 6]]
def lagTable (a:Fin 5) (d:ZMod 18) : ℤ := (lagRows[a.val]!)[d.val]!
theorem tab : ∀ a:Fin 5,∀ d:ZMod 18,d≠0→lag (m:=9) (s:=3) (f a) d=lagTable a d := by decide
theorem neg_table : ∀ d:ZMod 18,d≠0→ ∑ a:Fin 5,(w a:ℤ)*∑ x:Fin 6,lagTable a ((units x:ZMod 18)*d)=if d.val%2=0 then -(1200:ℤ) else 0 := by decide
theorem neg_cert (d:ZMod 18) (hd:d≠0) : ∑ a:Fin 5,(w a:ℤ)*∑ x:Fin 6,lag (m:=9) (s:=3) (f a) ((units x:ZMod 18)*d)=if d.val%2=0 then -(1200:ℤ) else 0 := by
  have hne (x:Fin 6) : (units x:ZMod 18)*d≠0 := by
    have hu : IsUnit (units x:ZMod 18) := (ZMod.isUnit_iff_coprime _ _).mpr (gu x)
    intro h
    apply hd
    apply hu.mul_left_cancel
    simpa using h
  simp_rw [tab _ _ (hne _)]
  exact neg_table d hd
private theorem nonsquare : ¬IsSquare (18+1:ℕ) := by
  rintro ⟨a,ha⟩
  have h:a≤4 := by by_contra! hh; nlinarith
  interval_cases a <;> norm_num at ha
theorem late (B:ℝ) (hB:0≤B) : lateLaw 18 B := by
  exact seed_lateLaw (m:=9) (s:=3) (by decide) (WheelClockArithmetic.clock_sound nonsquare) B hB f units gu fibres w 1200 (by decide) mass (by decide) neg_cert
#print axioms late
end WheelEvenSeed18
