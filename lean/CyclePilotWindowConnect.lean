import CyclePilotCharacterWindow
import CyclePilotWindowMass

/-! Actual finite raw-box support representatives, signed integer words,
and exact support-intersection to overlap-union conversion. -/
noncomputable section
namespace CyclePilotWindowConnect
open Finset CyclePilotWindow CyclePilotWindowMass CyclePilotCharacterWindow

variable {I : Type*} [Fintype I]

def generators (a : I → ℝ) : List ℝ := Finset.univ.toList.map a

theorem generator_mem (a : I → ℝ) (i : I) : a i ∈ generators a := by
  exact List.mem_map.mpr ⟨i, by simp, rfl⟩

def singleWord (i : I) (k : ℤ) : I → ℤ := by
  classical
  exact fun j => if j=i then k else 0

theorem freq_single (a : I → ℝ) (i : I) (k : ℤ) :
    freq a (singleWord i k) = (k:ℝ)*a i := by
  classical
  unfold freq singleWord
  rw [sum_eq_single i]
  · simp
  · intro j hj hne
    simp [hne]
  · simp

theorem support_word (n : ℕ) (a : I → ℝ) (A : List ℝ)
    (hA : ∀ b ∈ A, ∃ i, b=a i) (v : ℝ) (hv : v ∈ boxSupport n A) :
    ∃ w : I → ℤ, freq a w = v := by
  induction A generalizing v with
  | nil =>
    have he : v=0 := by simpa [boxSupport] using hv
    refine ⟨0, ?_⟩
    simp [freq, he]
  | cons b A ih =>
    change v ∈ (range n).biUnion (fun k => (boxSupport n A).image (fun x => x+(k:ℝ)*b)) at hv
    obtain ⟨k,hk,hv⟩ := mem_biUnion.mp hv
    obtain ⟨u,hu,huv⟩ := mem_image.mp hv
    obtain ⟨w,hw⟩ := ih (fun x hx => hA x (by simp [hx])) u hu
    obtain ⟨i,hi⟩ := hA b (by simp)
    refine ⟨w+singleWord i k, ?_⟩
    rw [freq_add, hw, freq_single, Int.cast_natCast, ← hi]
    exact huv

theorem support_rep (n : ℕ) (a : I → ℝ) :
    ∃ rep : ℝ → I → ℤ, ∀ v ∈ boxSupport n (generators a), freq a (rep v) = v := by
  classical
  have h (v : ℝ) (hv : v ∈ boxSupport n (generators a)) :
      ∃ w : I → ℤ, freq a w = v := by
    apply support_word n a _ _ v hv
    intro b hb
    obtain ⟨i,hi,he⟩ := List.mem_map.mp hb
    exact ⟨i,he.symm⟩
  refine ⟨fun v => if hv : v ∈ boxSupport n (generators a) then Classical.choose (h v hv) else 0, ?_⟩
  intro v hv
  simp only [dite_eq_left hv]
  exact Classical.choose_spec (h v hv)

def signedCopies (a : ℝ) : ℤ → List ℝ
  | .ofNat k => List.replicate k a
  | .negSucc k => List.replicate (k+1) (-a)

theorem signedCopies_sum (a : ℝ) (k : ℤ) :
    (signedCopies a k).sum = (k:ℝ)*a := by
  cases k with
  | ofNat k => simp [signedCopies, List.sum_replicate, nsmul_eq_mul]
  | negSucc k =>
    simp [signedCopies, List.sum_replicate, nsmul_eq_mul, Int.cast_negSucc]
    ring

theorem signedCopies_mem (a b : ℝ) (k : ℤ) (h : b ∈ signedCopies a k) :
    b=a ∨ -b=a := by
  cases k with
  | ofNat k =>
    exact Or.inl (List.eq_of_mem_replicate h)
  | negSucc k =>
    have he : b = -a := List.eq_of_mem_replicate h
    exact Or.inr (by rw [he, neg_neg])

def wordList (a : I → ℝ) (w : I → ℤ) : List ℝ :=
  Finset.univ.toList.flatMap (fun i => signedCopies (a i) (w i))

omit [Fintype I] in
private theorem sum_flat (l : List I) (f : I → List ℝ) :
    (l.flatMap f).sum = (l.map (fun i => (f i).sum)).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp [ih]

theorem wordList_sum (a : I → ℝ) (w : I → ℤ) :
    (wordList a w).sum = freq a w := by
  rw [wordList, sum_flat]
  simp_rw [signedCopies_sum]
  unfold freq
  classical
  conv => rhs; rw [← Finset.univ.toList_toFinset, List.sum_toFinset _ Finset.univ.nodup_toList]

theorem wordList_mem (a : I → ℝ) (w : I → ℤ) (b : ℝ) (hb : b ∈ wordList a w) :
    b ∈ generators a ∨ -b ∈ generators a := by
  obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp hb
  rcases signedCopies_mem (a i) b (w i) hm with h|h
  · exact Or.inl (by rw [h]; exact generator_mem a i)
  · exact Or.inr (by rw [h]; exact generator_mem a i)

def amp (n : ℕ) (A : List ℝ) (v : ℝ) : ℝ := Real.sqrt (box n A v)

theorem amp_outside (n : ℕ) (A : List ℝ) (v : ℝ) (hv : v ∉ boxSupport n A) :
    amp n A v = 0 := by simp [amp, box_outside n A v hv]

theorem amp_mass (n : ℕ) (A : List ℝ) (hn : 0 < n) :
    ∑ v ∈ boxSupport n A, (amp n A v)^2 = 1 := by
  simp_rw [amp, Real.sq_sqrt (box_nonneg n A _)]
  exact box_mass n A hn _ (fun v hv => hv)

/-- Forward-support intersection moment equals the union-support overlap
used in the TV bound, including all boundary zeros. -/
theorem intersection_overlap (n : ℕ) (A : List ℝ) (w : ℝ) :
    (∑ v ∈ boxSupport n A, if v+w ∈ boxSupport n A then amp n A v*amp n A (v+w) else 0) =
      overlap n A w := by
  let S := boxSupport n A
  let U := overlapSupport n A w
  let b := amp n A
  have hs : S ⊆ shiftSet U w := by
    intro v hv
    apply mem_image.mpr
    exact ⟨v+w, mem_union_right _ (mem_image.mpr ⟨v,hv,rfl⟩), by ring⟩
  calc
    _ = ∑ v ∈ S, b v*b (v+w) := by
      apply sum_congr rfl
      intro v hv
      by_cases hm : v+w ∈ S
      · change (if v+w ∈ S then b v*b (v+w) else 0) = b v*b (v+w)
        simp [hm]
      · have hz : b (v+w)=0 := amp_outside n A _ hm
        change (if v+w ∈ S then b v*b (v+w) else 0) = b v*b (v+w)
        simp [hm,hz]
    _ = ∑ v ∈ shiftSet U w, b v*b (v+w) := by
      apply sum_subset hs
      intro v hv hne
      rw [show b v=0 from amp_outside n A v hne, zero_mul]
    _ = ∑ x ∈ U, b (x-w)*b ((x-w)+w) := sum_shift U w _
    _ = _ := by
      unfold overlap
      apply sum_congr rfl
      intro x hx
      rw [show x-w+w=x by ring, mul_comm]
      rfl

#print axioms support_rep
#print axioms wordList_sum
#print axioms amp_mass
#print axioms intersection_overlap
end CyclePilotWindowConnect
