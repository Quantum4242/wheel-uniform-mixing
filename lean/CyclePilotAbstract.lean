import Std

/-! Generic finite half-period cancellation kernel. Only the identities
supplied by shift/offset are used. The actual trigonometric specialization
and spectral readout require separate verification. -/
namespace CyclePilotAbstract

variable {R : Type} [Add R] [Zero R]
  [Std.Associative (fun x y : R => x + y)]
  [Std.Commutative (fun x y : R => x + y)]
  [Std.LawfulLeftIdentity (fun x y : R => x + y) 0]

private theorem cancelPairs {α : Type} (T : List α) (f g : α → R)
    (h : ∀ t, f t + g t = 0) :
    (T.map f).sum + (T.map g).sum = 0 := by
  induction T with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact Std.LawfulLeftIdentity.left_id 0
  | cons t T ih =>
    simp only [List.map_cons, List.sum_cons]
    calc
      f t + (T.map f).sum + (g t + (T.map g).sum) =
          (f t + g t) + ((T.map f).sum + (T.map g).sum) := by ac_rfl
      _ = 0 := by rw [h t, ih]; exact Std.LawfulLeftIdentity.left_id 0

/-- A common finite nonempty list of admissible sample times annihilates
every frequency, for all offsets, if each frequency has an admissible
half-period shift and all shifts act by translating offsets. -/
theorem finiteAnnihilator {Time F Offset : Type}
    (good : Time → Prop) (start : Time) (hstart : good start)
    (shift : F → Time → Time) (move : F → Offset → Offset)
    (val : F → Time → Offset → R)
    (hgood : ∀ w t, good t → good (shift w t))
    (htranslate : ∀ v w t a, val v (shift w t) a = val v t (move w a))
    (hhalf : ∀ w t a, val w t a + val w (shift w t) a = 0)
    (S : List F) :
    ∃ T : List Time, T ≠ [] ∧ (∀ t ∈ T, good t) ∧
      ∀ w ∈ S, ∀ a : Offset, (T.map (fun t => val w t a)).sum = 0 := by
  induction S with
  | nil => exact ⟨[start], by simp, by simpa using hstart, by simp⟩
  | cons w S ih =>
    obtain ⟨T, hT, hpos, hz⟩ := ih
    refine ⟨T ++ T.map (shift w), by simp [hT], ?_, ?_⟩
    · intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · exact hpos t ht
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
        exact hgood w u (hpos u hu)
    · intro v hv a
      simp only [List.map_append, List.sum_append, List.map_map]
      rcases List.mem_cons.mp hv with rfl | hv
      · apply cancelPairs
        intro t
        exact hhalf v t a
      · rw [hz v hv a]
        change 0 + (T.map (fun t => val v (shift w t) a)).sum = 0
        have hh : (T.map (fun t => val v (shift w t) a)).sum =
            (T.map (fun t => val v t (move w a))).sum := by
          simp only [htranslate]
        rw [hh, hz v hv (move w a)]
        exact Std.LawfulLeftIdentity.left_id 0

#print axioms finiteAnnihilator
end CyclePilotAbstract
