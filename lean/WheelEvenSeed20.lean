import WheelEvenSeedLaw
noncomputable section
namespace WheelEvenSeed20
open scoped BigOperators
open Finset WheelEvenGrid WheelOddFamilies WheelEvenSeedLaw
set_option maxHeartbeats 2000000
set_option maxRecDepth 30000

def rows : List (List (ZMod 12)) := [[6, 7, 4, 3, 0, 4, 9, 9, 7, 1, 6, 5, 8, 9, 0, 8, 3, 3, 5, 11], [0, 2, 11, 3, 4, 4, 11, 10, 6, 7, 0, 10, 1, 9, 8, 8, 1, 2, 6, 5], [11, 6, 8, 6, 3, 4, 1, 5, 7, 1, 1, 6, 4, 6, 9, 8, 11, 7, 5, 11], [1, 5, 7, 2, 2, 0, 11, 0, 3, 9, 11, 7, 5, 10, 10, 0, 1, 0, 9, 3], [8, 4, 2, 0, 8, 5, 11, 9, 9, 0, 4, 8, 10, 0, 4, 7, 1, 3, 3, 0], [1, 0, 6, 7, 8, 4, 0, 1, 9, 4, 11, 0, 6, 5, 4, 8, 0, 11, 3, 8]]
def f (a:Fin 6) (j:ZMod 20) : ZMod 12 := (rows[a.val]!)[j.val]!
def units (x:Fin 8) : ℕ := ([1, 3, 7, 9, 11, 13, 17, 19]:List ℕ)[x.val]!
def w (a:Fin 6) : ℕ := ([1699, 225, 19552, 21028, 1080, 64]:List ℕ)[a.val]!
theorem gu : ∀ x:Fin 8,(units x).Coprime 20 := by decide
theorem mass : ∑ a:Fin 6,w a=43648 := by decide
theorem fibre2 : ∀ a:Fin 6,∀ j:ZMod 20,∑ l:Fin 2,f a (j+(l:ℕ) • (10:ZMod 20))=0 := by decide
theorem fibre5 : ∀ a:Fin 6,∀ j:ZMod 20,∑ l:Fin 5,f a (j+(l:ℕ) • (4:ZMod 20))=0 := by decide
theorem fibres (a:Fin 6) (p:ℕ) (hp:p.Prime) (hd:p∣20) (j:ZMod 20) : ∑ l:Fin p,f a (j+(l:ℕ) • ((20/p:ℕ):ZMod 20))=0 := by
  have hh : p ∈ ([2, 5]:List ℕ) := by
    have hle : p≤20 := Nat.le_of_dvd (by decide) hd
    interval_cases p <;> first | contradiction | decide
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with h|h <;> subst p
  · exact fibre2 a j
  · exact fibre5 a j

def lagRows : List (List ℤ) := [[0, -2, -4, -2, 8, 2, -4, -2, 8, -2, 2, -2, 8, -2, -4, 2, 8, -2, -4, -2], [0, 8, 6, 0, 2, 10, 10, 12, 6, 4, 2, 4, 6, 12, 10, 10, 2, 0, 6, 8], [0, 4, 2, 0, 2, 4, 0, -4, -2, -4, 2, -4, -2, -4, 0, 4, 2, 0, 2, 4], [0, -2, -4, 2, -2, -4, 2, 4, 0, 0, -2, 0, 0, 4, 2, -4, -2, 2, -4, -2], [0, -2, 0, 4, 0, 0, 2, -4, 2, 4, -6, 4, 2, -4, 2, 0, 0, 4, 0, -2], [0, -2, -2, 4, 2, 4, 0, 0, -2, 0, 2, 0, -2, 0, 0, 4, 2, 4, -2, -2]]
def lagTable (a:Fin 6) (d:ZMod 20) : ℤ := (lagRows[a.val]!)[d.val]!
theorem tab : ∀ a:Fin 6,∀ d:ZMod 20,d≠0→lag (m:=10) (s:=3) (f a) d=lagTable a d := by decide
theorem neg_table : ∀ d:ZMod 20,d≠0→ ∑ a:Fin 6,(w a:ℤ)*∑ x:Fin 8,lagTable a ((units x:ZMod 20)*d)=if d.val%2=0 then -(43648:ℤ) else 0 := by decide
theorem neg_cert (d:ZMod 20) (hd:d≠0) : ∑ a:Fin 6,(w a:ℤ)*∑ x:Fin 8,lag (m:=10) (s:=3) (f a) ((units x:ZMod 20)*d)=if d.val%2=0 then -(43648:ℤ) else 0 := by
  have hne (x:Fin 8) : (units x:ZMod 20)*d≠0 := by
    have hu : IsUnit (units x:ZMod 20) := (ZMod.isUnit_iff_coprime _ _).mpr (gu x)
    intro h
    apply hd
    apply hu.mul_left_cancel
    simpa using h
  simp_rw [tab _ _ (hne _)]
  exact neg_table d hd
private theorem nonsquare : ¬IsSquare (20+1:ℕ) := by
  rintro ⟨a,ha⟩
  have h:a≤4 := by by_contra! hh; nlinarith
  interval_cases a <;> norm_num at ha
theorem late (B:ℝ) (hB:0≤B) : lateLaw 20 B := by
  exact seed_lateLaw (m:=10) (s:=3) (by decide) (WheelClockArithmetic.clock_sound nonsquare) B hB f units gu fibres w 43648 (by decide) mass (by decide) neg_cert
#print axioms late
end WheelEvenSeed20
