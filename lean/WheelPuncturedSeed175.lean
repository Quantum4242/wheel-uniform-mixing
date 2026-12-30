import WheelPuncturedSixthRaw
import WheelPuncturedReduction
noncomputable section
namespace WheelPuncturedSeed175
open scoped BigOperators
open Finset CyclePilotCorePacked CyclePilotPackedOdd CyclePilotCoreMargin WheelPuncturedBuckets WheelPuncturedAggregate
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
def data : Fin 12→ℕ := ![0x291b6b0aba0d8939520638d240152d75a25b6c92196488815482218cd6e40c9628,0x94daebaab089a8bae5450a98895a8254ab4a8dbb5c44036d402a096538e30e9aa4,0x8eda2904a861a8a45caad0ca08dad1545a8d2ea6a022c0e322b924328aac002612,0xb0b6ca0e971176b55a22aa434d3ad2b10492a8d2a0a54a428cbb216e500215d0d8,0x8d328ba5180205374296800a34b26a0ed2a45436eb6a892ba64b0490db698122a4,0x122643a0d051021a414a090da9c64914124b4d996c6da8db8a170822b02d085894,0x992e508d860ae416a050b436e22d5124b12a6988c2a04034d266b31a4c2368684,0x95994a4e161d4e391a32548b05491dac18a126c2d56a5b19152a136d8a8a05caec,0x74d8c55280100080e32a2919544aa35692c30dd608aaba8969914314055811c280,0x70d76910a2e9114285b5316db020127230dba6d8204e914992a8a88614d34e8b2a,0x86568a4c1741644b0ca056d5a4009495c604a2072168b6ea06ba858532db81116c,0xa10b232d1918465a2976302a2c00c40ea96361ca5a84a72ab4a7188eb68b169448]
def W : Fin 12→ℤ := ![649991445359500288619,1500549865874059878735,1642723859042914241581,1347550821659606241815,4520108134448449635288,1663512635868315912466,1606277969747709714648,505075955052650992793,2175121090404587365143,1952126901174280248614,2540695412298005432478,373720582660368383420]
private theorem wpos : ∀ a,0≤W a := by decide +kernel
private theorem mass : ∑ a,W a=20477454673590448335600 := by decide +kernel
private theorem fibre5 (a:Fin 12) (j:ZMod 175) :
    ∑ l:Fin 5,label (M:=6) 3 (data a) (j+(l:ℕ) • (35:ZMod 175))=0 := by
  apply fibre_from_raw (N:=175) (Q:=6) 3 (data a) 5
  have h : ∀ a:Fin 12,∀ j:Fin 175,rawFibre 175 6 3 (data a) 5 j.val%6=0 := by decide +kernel
  exact h a
private theorem fibre7 (a:Fin 12) (j:ZMod 175) :
    ∑ l:Fin 7,label (M:=6) 3 (data a) (j+(l:ℕ) • (25:ZMod 175))=0 := by
  apply fibre_from_raw (N:=175) (Q:=6) 3 (data a) 7
  have h : ∀ a:Fin 12,∀ j:Fin 175,rawFibre 175 6 3 (data a) 7 j.val%6=0 := by decide +kernel
  exact h a
private theorem fibres (a:Fin 12) (p:ℕ) (hp:p.Prime) (hd:p∣175) (j:ZMod 175) :
    ∑ l:Fin p,label (M:=6) 3 (data a) (j+(l:ℕ) • ((175/p:ℕ):ZMod 175))=0 := by
  have h:p∣(5*5*7:ℕ):=hd
  rcases hp.dvd_mul.mp h with h|h
  · rcases hp.dvd_mul.mp h with h|h <;> have he := (Nat.prime_dvd_prime_iff_eq hp (by decide:Nat.Prime 5)).mp h <;> subst p <;> exact fibre5 a j
  · have he := (Nat.prime_dvd_prime_iff_eq hp (by decide:Nat.Prime 7)).mp h
    subst p; exact fibre7 a j
private theorem diff (v:ℕ) (hv:v∈(175:ℕ).divisors) :
    20*rawPunct6D 175 v 3 data W=2*aggregate v (target (N:=175) 20477454673590448335600 2 1 20) := by
  rw [show (175:ℕ).divisors={1,5,7,25,35,175} by decide +kernel] at hv
  simp only [mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private theorem sums (v:ℕ) (hv:v∈(175:ℕ).divisors) : rawPunct6S 175 v 3 data W=0 := by
  rw [show (175:ℕ).divisors={1,5,7,25,35,175} by decide +kernel] at hv
  simp only [mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
def law : WheelPuncturedLaw.Law 175 (TwirlIndex 175 (Fin 12) (Fin 2)) (1/20) :=
  WheelPuncturedSixthRaw.certify (by decide) (by decide) 3 data W 20477454673590448335600 (by decide) wpos mass fibres diff sums
#print axioms law
end WheelPuncturedSeed175
