import CyclePilotRatioCombine
import CyclePilotTwiceOddHaar

/-! Exact integer negative-law difference kernel, after auxiliary
orthogonality eliminates all pairs except equal or reflected base rows.
The q-1 denominator is postponed to a separate probability readout. -/
noncomputable section
namespace CyclePilotBalancedRows
open Finset
variable {G H K : Type*} [AddCommGroup G] [AddCommGroup H]
  [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H] [DecidableEq K]

def rowKernel (f : G→H→K) (a : G) (c : H) (i : G) (b : H) : ℤ :=
  if i+a=i ∨ i+a= -i then (if f (i+a) (b+c)=f i b then (Fintype.card H:ℤ) else 0)-1
  else 0

theorem unique_sum (p : H→Prop) [DecidablePred p] (b₀ : H)
    (hp : ∀ b,p b ↔ b=b₀) :
    (∑ b:H, ((if p b then (Fintype.card H:ℤ) else 0)-1))=0 := by
  simp_rw [hp]
  rw [sum_sub_distrib,sum_ite_eq',if_pos (mem_univ b₀),sum_const,card_univ,nsmul_eq_mul,mul_one,sub_self]

theorem double_surj_eq (h : Function.Bijective (fun x:H=> x+x)) (c : H) :
    ∃ b₀ : H, ∀ b,b+c= -b ↔ b=b₀ := by
  obtain ⟨b₀,hb₀⟩ := h.2 (-c)
  change b₀+b₀ = -c at hb₀
  refine ⟨b₀,fun b=>⟨?_,?_⟩⟩
  · intro hb
    apply h.1
    change b+b=b₀+b₀
    rw [hb₀]
    apply eq_neg_iff_add_eq_zero.mpr
    calc b+b+c=(b+c)+b := by abel
         _=0 := by rw [hb,neg_add_cancel]
  · intro hb
    subst b
    apply eq_neg_iff_add_eq_zero.mpr
    calc
      b₀+c+b₀ = (b₀+b₀)+c := by abel
      _ = 0 := by rw [hb₀,neg_add_cancel]

theorem nonzero_shift (f : G→H→K)
    (hG : Function.Bijective (fun i:G=>i+i)) (hH : Function.Bijective (fun b:H=>b+b))
    (hf : ∀ i b,f (-i) (-b)=f i b)
    (hinj : ∀ i,i≠0 → Function.Injective (f i))
    (a : G) (ha : a≠0) (c : H) :
    (∑ i:G,∑ b:H,rowKernel f a c i b)=0 := by
  obtain ⟨i₀,hi₀⟩ := hG.2 (-a)
  change i₀+i₀ = -a at hi₀
  have hi0 : i₀+a= -i₀ := by
    apply eq_neg_iff_add_eq_zero.mpr
    calc
      i₀+a+i₀=(i₀+i₀)+a := by abel
      _=0 := by rw [hi₀,neg_add_cancel]
  have hn0 : i₀≠0 := by
    intro h; apply ha; simpa [h] using hi0
  rw [show (∑ i:G,∑ b:H,rowKernel f a c i b)=(∑ b:H,rowKernel f a c i₀ b) from by
    apply sum_eq_single i₀
    · intro i _ hi
      have hne : i+a≠i := by intro he; apply ha; exact add_left_cancel (show i+a=i+0 by simpa using he)
      have hne' : i+a≠-i := by
        intro he; apply hi; apply hG.1
        change i+i=i₀+i₀
        rw [hi₀]
        apply eq_neg_iff_add_eq_zero.mpr
        calc i+i+a=(i+a)+i := by abel
             _=0 := by rw [he,neg_add_cancel]
      simp [rowKernel,hne,hne']
    · simp]
  obtain ⟨b₀,hb₀⟩ := double_surj_eq hH c
  have he (b : H) : f (-i₀) (b+c)=f i₀ b ↔ b=b₀ := by
    rw [← neg_neg (b+c),hf, (hinj i₀ hn0).eq_iff]
    constructor
    · intro h; apply (hb₀ b).1; simpa using congrArg Neg.neg h
    · intro h; rw [(hb₀ b).2 h,neg_neg]
  simp only [rowKernel,hi0,or_true,ite_true]
  exact unique_sum _ b₀ he

theorem pure_axis (f : G→H→K)
    (hH : Function.Bijective (fun b:H=>b+b))
    (hinj : ∀ i,i≠0 → Function.Injective (f i))
    (hzero : ∀ b b', f 0 b=f 0 b' ↔ b=b' ∨ b= -b')
    (c : H) (hc : c≠0) :
    (∑ i:G,∑ b:H,rowKernel f 0 c i b)=
      -((Fintype.card G:ℤ)-1)*(Fintype.card H:ℤ) := by
  obtain ⟨b₀,hb₀⟩ := double_surj_eq hH c
  have hz : (∑ b:H,rowKernel f 0 c 0 b)=0 := by
    simp only [rowKernel,add_zero,true_or,ite_true]
    apply unique_sum _ b₀
    intro b
    rw [hzero]
    have hne : b+c≠b := by intro h; apply hc; exact add_left_cancel (show b+c=b+0 by simpa using h)
    rw [or_iff_right hne,hb₀]
  have hn (i:G) (hi:i≠0) : (∑ b:H,rowKernel f 0 c i b)= -(Fintype.card H:ℤ) := by
    simp only [rowKernel,add_zero,true_or,ite_true,(hinj i hi).eq_iff]
    have hne (b:H) : b+c≠b := by intro h; apply hc; exact add_left_cancel (show b+c=b+0 by simpa using h)
    simp [hne]
  rw [Fintype.sum_eq_add_sum_subtype_ne _ (0:G)]
  have hh (i : {x:G//x≠0}) : (∑ b:H,rowKernel f 0 c i.val b)= -(Fintype.card H:ℤ) := hn i.val i.property
  simp_rw [hz,hh]
  rw [zero_add,sum_const,card_univ,Fintype.card_subtype_compl]
  simp
  have hcard : 1 ≤ Fintype.card G := Fintype.card_pos
  rw [Nat.cast_sub hcard]
  push_cast
  ring

#print axioms unique_sum
#print axioms double_surj_eq
#print axioms nonzero_shift
#print axioms pure_axis
end CyclePilotBalancedRows
