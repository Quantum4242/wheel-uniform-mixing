import WheelSquareEvenSeed80Row0
import WheelSquareEvenSeed80Row1
import WheelSquareEvenSeed80Row2
import WheelSquareEvenSeed80Row3
import WheelSquareEvenSeed80Row4
import WheelSquareEvenSeed80Row5
import WheelSquareEvenSeed80Row6
import WheelSquareEvenSeed80Row7
import WheelSquareEvenSeed80Row8
import WheelSquareEvenSeed80Row9

noncomputable section
namespace WheelSquareEvenSeed80
open scoped BigOperators
open Finset WheelSeedReadout WheelSquareEvenSeedLaw WheelOddFamilies
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private theorem tab (a:Fin 10) (d:ZMod 80) : lagInt (s:=9) (f a) d=lagTable a d := by
  fin_cases a
  · exact tab0 d
  · exact tab1 d
  · exact tab2 d
  · exact tab3 d
  · exact tab4 d
  · exact tab5 d
  · exact tab6 d
  · exact tab7 d
  · exact tab8 d
  · exact tab9 d
def weightedTable (d:ZMod 80) : ℤ := ([2743404661368898560, 52951260414395178, 63266450238902234, -63296850639762594, -33395473218842730, 35038260042911136, -109777456418999184, -13808022214499802, 51209303572781478, -43793571366042874, -41174099866052622, -15742514569309668, -32173335382561182, -61512933162343284, 63167956088533812, 33232023297521496, -30034147112342190, 42820670329505082, -181474653100445498, 30278817078788410, -120409263578340, 17168149223541108, 12166748209254152, 13840774924112966, -51450122099938158, -62762490240135624, 4271495047461018, -19604299208889062, 68102966746294092, -14229396525845466, 40933281338895942, 32925085018058172, 29793328585185510, 21086188627693858, 55488511167595308, -5507793100297008, -3015795199203540, -5162198683472956, 91927674659071438, 26078840754070932, -120409263578340, 26078840754070932, 91927674659071438, -5162198683472956, -3015795199203540, -5507793100297008, 55488511167595308, 21086188627693858, 29793328585185510, 32925085018058172, 40933281338895942, -14229396525845466, 68102966746294092, -19604299208889062, 4271495047461018, -62762490240135624, -51450122099938158, 13840774924112966, 12166748209254152, 17168149223541108, -120409263578340, 30278817078788410, -181474653100445498, 42820670329505082, -30034147112342190, 33232023297521496, 63167956088533812, -61512933162343284, -32173335382561182, -15742514569309668, -41174099866052622, -43793571366042874, 51209303572781478, -13808022214499802, -109777456418999184, 35038260042911136, -33395473218842730, -63296850639762594, 63266450238902234, 52951260414395178]:List ℤ)[d.val]!
private theorem wtab : ∀ d:ZMod 80,∑ a:Fin 10,(w a:ℤ)*lagTable a d=weightedTable d := by decide +kernel
private theorem orbit_table : ∀ d:ZMod 80,d≠0→∑ x:Fin 32,weightedTable ((units x:ZMod 80)*d)=if d.val%2=0 then -(3853096434506880:ℤ) else 0 := by decide +kernel
private theorem neg_table (d:ZMod 80) (hd:d≠0) :
    ∑ a:Fin 10,(w a:ℤ)*∑ x:Fin 32,lagTable a ((units x:ZMod 80)*d)= if d.val%2=0 then -(3853096434506880:ℤ) else 0 := by
  simp_rw [mul_sum]
  rw [sum_comm]
  simp_rw [wtab]
  exact orbit_table d hd
private theorem neg_cert (d:ZMod 80) (hd:d≠0) :
    ∑ a:Fin 10,(w a:ℤ)*∑ x:Fin 32,lagInt (s:=9) (f a) ((units x:ZMod 80)*d)= if d.val%2=0 then -(3853096434506880:ℤ) else 0 := by
  simp_rw [tab]
  exact neg_table d hd

theorem late (B:ℝ) (hB:0≤B) : lateLaw 80 B := by
  have hs : WheelPhaseLaw.q 80=(9:ℝ) :=
    WheelSquareBudget.square_q (by decide +kernel : 80+1=9^2)
  exact seed_lateLaw (m:=40) (s:=9) (by decide +kernel) hs B hB f units gu g0 fibres w 3853096434506880
    (by decide +kernel) mass (by decide +kernel) neg_cert

#print axioms late
end WheelSquareEvenSeed80
