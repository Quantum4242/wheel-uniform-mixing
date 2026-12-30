import CyclePilotBalancedDigits

/-! Centered rank coordinates: reflection complements both the lower
residue and upper prime digit, and a prime fibre permutes only the upper
digit. -/
noncomputable section
namespace CyclePilotCenteredRank
open scoped BigOperators
open Finset CyclePilotBalancedDigits

def rank {n : ℕ} (c : ZMod n) : ℕ := (c+(((n-1)/2:ℕ):ZMod n)).val

theorem rank_lt {n : ℕ} [NeZero n] (c : ZMod n) : rank c<n := ZMod.val_lt _

theorem rank_injective {n : ℕ} [NeZero n] : Function.Injective (@rank n) := by
  intro c d he
  have hh := ZMod.val_injective n he
  exact add_right_cancel hh

theorem rank_neg {n : ℕ} [NeZero n] (hn : Odd n) (c : ZMod n) :
    rank (-c)=n-1-rank c := by
  have hc := rank_lt c
  have hpos : 0<n := NeZero.pos n
  have he : n-1=2*((n-1)/2) := by obtain ⟨r,hr⟩ := hn; omega
  have hz : ((n-1-rank c:ℕ):ZMod n)= -c+(((n-1)/2:ℕ):ZMod n) := by
    have hcast := congrArg (fun j : ℕ => (j:ZMod n)) he
    rw [Nat.cast_mul] at hcast
    rw [Nat.cast_sub (by omega : rank c≤n-1),hcast]
    unfold rank
    rw [ZMod.natCast_zmod_val]
    push_cast
    ring
  rw [← ZMod.val_natCast_of_lt (by omega : n-1-rank c<n),hz]
  rfl

theorem rank_add_nat {n : ℕ} [NeZero n] (c : ZMod n) (a : ℕ) :
    rank (c+(a:ZMod n))=(rank c+a)%n := by
  unfold rank
  rw [add_right_comm,ZMod.val_add,ZMod.val_natCast]
  exact Nat.add_mod_mod _ _ _

/-- Arithmetic of a full prime fibre of length p, with arbitrary lower
modulus q; the rank's lower residue is unchanged. -/
theorem rank_fibre {p q : ℕ} [NeZero (q*p)] (hp : 0<p) (hq : 0<q)
    (c : ZMod (q*p)) (l : ℕ) :
    rank (c+((q*l:ℕ):ZMod (q*p))) =
      rank c%q+q*((rank c/q+l)%p) := by
  rw [rank_add_nat]
  let a := rank c%q
  let t := rank c/q
  let s := (t+l)%p
  let j := (t+l)/p
  have ha : a<q := Nat.mod_lt _ hq
  have hs : s<p := Nat.mod_lt _ hp
  have hx : rank c = a+q*t := (Nat.mod_add_div _ _).symm
  have ht : t+l=s+p*j := (Nat.mod_add_div _ _).symm
  have hsplit : rank c+q*l=(a+q*s)+(q*p)*j := by
    rw [hx,show a+q*t+q*l=a+q*(t+l) by ring,ht]
    ring
  have hlt : a+q*s<q*p := by
    have h₁ : q*(s+1)≤q*p := Nat.mul_le_mul_left q (by omega)
    rw [Nat.mul_add,Nat.mul_one] at h₁
    omega
  rw [hsplit,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hlt]

def lower {p q : ℕ} (c : ZMod (q*p)) : ℕ := rank c%q
def upper {p q : ℕ} (c : ZMod (q*p)) : ℕ := rank c/q

theorem lower_lt {p q : ℕ} (hq : 0<q) (c : ZMod (q*p)) : lower c<q := Nat.mod_lt _ hq

theorem upper_lt {p q : ℕ} [NeZero (q*p)] (hq : 0<q) (c : ZMod (q*p)) : upper c<p := by
  exact (Nat.div_lt_iff_lt_mul hq).2 (by simpa [Nat.mul_comm] using rank_lt c)

theorem lower_upper_injective {p q : ℕ} [NeZero (q*p)]
    {x y : ZMod (q*p)} (hl : lower x=lower y) (hu : upper x=upper y) : x=y := by
  apply rank_injective
  have hx : lower x+q*upper x=rank x := Nat.mod_add_div _ _
  have hy : lower y+q*upper y=rank y := Nat.mod_add_div _ _
  rw [hl,hu] at hx
  exact hx.symm.trans hy

theorem lower_neg {p q : ℕ} [NeZero (q*p)] (hp : 0<p) (hq : 0<q)
    (hn : Odd (q*p)) (c : ZMod (q*p)) :
    lower (-c)=q-1-lower c := by
  unfold lower
  rw [rank_neg hn]
  exact (comp_split q p (rank c) hq hp (rank_lt c)).1

theorem upper_neg {p q : ℕ} [NeZero (q*p)] (hp : 0<p) (hq : 0<q)
    (hn : Odd (q*p)) (c : ZMod (q*p)) :
    upper (-c)=p-1-upper c := by
  unfold upper
  rw [rank_neg hn]
  exact (comp_split q p (rank c) hq hp (rank_lt c)).2

theorem lower_fibre {p q : ℕ} [NeZero (q*p)] (hp : 0<p) (hq : 0<q)
    (c : ZMod (q*p)) (l : ℕ) :
    lower (c+((q*l:ℕ):ZMod (q*p)))=lower c := by
  unfold lower
  rw [rank_fibre hp hq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (Nat.mod_lt _ hq)]

theorem upper_fibre {p q : ℕ} [NeZero (q*p)] (hp : 0<p) (hq : 0<q)
    (c : ZMod (q*p)) (l : ℕ) :
    upper (c+((q*l:ℕ):ZMod (q*p)))=(upper c+l)%p := by
  unfold upper
  rw [rank_fibre hp hq,Nat.add_mul_div_left _ _ hq,Nat.div_eq_of_lt (Nat.mod_lt _ hq),zero_add]

#print axioms rank_neg
#print axioms rank_fibre
#print axioms lower_upper_injective
#print axioms lower_neg
#print axioms upper_neg
#print axioms lower_fibre
#print axioms upper_fibre
end CyclePilotCenteredRank
