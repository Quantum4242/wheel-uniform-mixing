import WheelEvenSeedLaw
noncomputable section
namespace WheelEvenSeed12
open scoped BigOperators
open Finset WheelEvenGrid WheelOddFamilies WheelEvenSeedLaw
set_option maxHeartbeats 2000000
set_option maxRecDepth 30000

def rows : List (List (ZMod 12)) := [[10, 1, 0, 11, 2, 10, 2, 11, 0, 1, 10, 2], [4, 3, 3, 2, 11, 11, 8, 9, 9, 10, 1, 1], [7, 9, 4, 0, 9, 3, 5, 3, 8, 0, 3, 9], [6, 10, 7, 2, 1, 4, 6, 2, 5, 10, 11, 8], [9, 3, 9, 9, 0, 6, 3, 9, 3, 3, 0, 6], [6, 1, 10, 5, 4, 4, 6, 11, 2, 7, 8, 8]]
def f (a:Fin 6) (j:ZMod 12) : ZMod 12 := (rows[a.val]!)[j.val]!
def units (x:Fin 4) : ℕ := ([1, 5, 7, 11]:List ℕ)[x.val]!
def w (a:Fin 6) : ℕ := ([138, 46, 252, 47, 338, 11]:List ℕ)[a.val]!
theorem gu : ∀ x:Fin 4,(units x).Coprime 12 := by decide
theorem mass : ∑ a:Fin 6,w a=832 := by decide
theorem fibre2 : ∀ a:Fin 6,∀ j:ZMod 12,∑ l:Fin 2,f a (j+(l:ℕ) • (6:ZMod 12))=0 := by decide
theorem fibre3 : ∀ a:Fin 6,∀ j:ZMod 12,∑ l:Fin 3,f a (j+(l:ℕ) • (4:ZMod 12))=0 := by decide
theorem fibres (a:Fin 6) (p:ℕ) (hp:p.Prime) (hd:p∣12) (j:ZMod 12) : ∑ l:Fin p,f a (j+(l:ℕ) • ((12/p:ℕ):ZMod 12))=0 := by
  have hh : p ∈ ([2, 3]:List ℕ) := by
    have hle : p≤12 := Nat.le_of_dvd (by decide) hd
    interval_cases p <;> first | contradiction | decide
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with h|h <;> subst p
  · exact fibre2 a j
  · exact fibre3 a j

def lagRows : List (List ℤ) := [[0, 0, 2, 0, -2, 0, -2, 0, -2, 0, 2, 0], [0, 4, 2, 4, 4, 2, 2, 2, 4, 4, 2, 4], [0, 0, -2, 0, 0, 0, 6, 0, 0, 0, -2, 0], [0, -2, -2, 10, -2, -2, 10, -2, -2, 10, -2, -2], [0, 4, 0, -2, 0, -4, -6, -4, 0, -2, 0, 4], [0, -4, 2, 2, -2, -4, 2, -4, -2, 2, 2, -4]]
def lagTable (a:Fin 6) (d:ZMod 12) : ℤ := (lagRows[a.val]!)[d.val]!
theorem tab : ∀ a:Fin 6,∀ d:ZMod 12,d≠0→lag (m:=6) (s:=3) (f a) d=lagTable a d := by decide
theorem neg_table : ∀ d:ZMod 12,d≠0→ ∑ a:Fin 6,(w a:ℤ)*∑ x:Fin 4,lagTable a ((units x:ZMod 12)*d)=if d.val%2=0 then -(832:ℤ) else 0 := by decide
theorem neg_cert (d:ZMod 12) (hd:d≠0) : ∑ a:Fin 6,(w a:ℤ)*∑ x:Fin 4,lag (m:=6) (s:=3) (f a) ((units x:ZMod 12)*d)=if d.val%2=0 then -(832:ℤ) else 0 := by
  have hne (x:Fin 4) : (units x:ZMod 12)*d≠0 := by
    have hu : IsUnit (units x:ZMod 12) := (ZMod.isUnit_iff_coprime _ _).mpr (gu x)
    intro h
    apply hd
    apply hu.mul_left_cancel
    simpa using h
  simp_rw [tab _ _ (hne _)]
  exact neg_table d hd
private theorem nonsquare : ¬IsSquare (12+1:ℕ) := by
  rintro ⟨a,ha⟩
  have h:a≤3 := by by_contra! hh; nlinarith
  interval_cases a <;> norm_num at ha
theorem late (B:ℝ) (hB:0≤B) : lateLaw 12 B := by
  exact seed_lateLaw (m:=6) (s:=3) (by decide) (WheelClockArithmetic.clock_sound nonsquare) B hB f units gu fibres w 832 (by decide) mass (by decide) neg_cert
#print axioms late
end WheelEvenSeed12
