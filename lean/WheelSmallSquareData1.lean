import WheelSmallSquareCertificate

noncomputable section
namespace WheelSmallSquareData1
open WheelSmallSquareCertificate WheelRationalMixture CyclePilotCorrelatedCategories
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
def cert21 : Cert 21 165 where
  row j i := (([[1,2,3,4,5,6,7,8,9,9,8,7,6,5,4,3,2,1],[1,0,2,0,3,0,4,0,5,0,4,0,3,0,2,0,1,0],[1,0,0,2,0,0,3,0,0,3,0,0,2,0,0,1,0,0]]:List (List ℤ))[j.val]!).getD i 0
  u j := ([400,125,1008]:List ℕ)[j.val]!
  D := 266849
  C := 224400
  hs := by decide
  hD := by decide
  hC := by decide
  hcoeff := by decide
  c := (-10001:ℝ)/2180000
  d := (10001:ℝ)/236530000
  a := (2270227:ℝ)/654000000
  b := (651729773:ℝ)/654000000
  hc := by norm_num
  ha := by norm_num
  hb := by norm_num
  hab := by norm_num
  haeq := by norm_num
  hneg := by norm_num
  hodd := by norm_num
  hP := by intro u v; cases u <;> cases v <;> norm_num [mass,joint,marginal]
  hQ := by intro u v; cases u <;> cases v <;> norm_num [mass,joint,marginal]
#print axioms cert21

def cert29 : Cert 29 315 where
  row j i := (([[1,2,3,4,5,6,7,8,9,10,11,12,13,13,12,11,10,9,8,7,6,5,4,3,2,1],[1,0,2,0,3,0,4,0,5,0,6,0,7,0,6,0,5,0,4,0,3,0,2,0,1,0],[1,0,0,2,0,0,3,0,0,4,0,0,5,0,0,4,0,0,3,0,0,2,0,0,1,0]]:List (List ℤ))[j.val]!).getD i 0
  u j := ([224,37,266]:List ℕ)[j.val]!
  D := 398069
  C := 364000
  hs := by decide
  hD := by decide
  hC := by decide
  hcoeff := by decide
  c := (-10001:ℝ)/4180000
  d := (10001:ℝ)/871530000
  a := (48674867:ℝ)/54340000000
  b := (54291325133:ℝ)/54340000000
  hc := by norm_num
  ha := by norm_num
  hb := by norm_num
  hab := by norm_num
  haeq := by norm_num
  hneg := by norm_num
  hodd := by norm_num
  hP := by intro u v; cases u <;> cases v <;> norm_num [mass,joint,marginal]
  hQ := by intro u v; cases u <;> cases v <;> norm_num [mass,joint,marginal]
#print axioms cert29

def cert37 : Cert 37 513 where
  row j i := (([[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1],[1,0,2,0,3,0,4,0,5,0,6,0,7,0,8,0,9,0,8,0,7,0,6,0,5,0,4,0,3,0,2,0,1,0],[1,0,0,2,0,0,3,0,0,4,0,0,5,0,0,6,0,0,6,0,0,5,0,0,4,0,0,3,0,0,2,0,0,1]]:List (List ℤ))[j.val]!).getD i 0
  u j := ([5280,539,3810]:List ℕ)[j.val]!
  D := 19806591
  C := 18759840
  hs := by decide
  hD := by decide
  hC := by decide
  hcoeff := by decide
  c := (-10001:ℝ)/6820000
  d := (10001:ℝ)/2322210000
  a := (3489518917:ℝ)/10661842400000
  b := (10658352881083:ℝ)/10661842400000
  hc := by norm_num
  ha := by norm_num
  hb := by norm_num
  hab := by norm_num
  haeq := by norm_num
  hneg := by norm_num
  hodd := by norm_num
  hP := by intro u v; cases u <;> cases v <;> norm_num [mass,joint,marginal]
  hQ := by intro u v; cases u <;> cases v <;> norm_num [mass,joint,marginal]
#print axioms cert37

def cert45 : Cert 45 759 where
  row j i := (([[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1],[1,0,2,0,3,0,4,0,5,0,6,0,7,0,8,0,9,0,10,0,11,0,10,0,9,0,8,0,7,0,6,0,5,0,4,0,3,0,2,0,1,0],[1,0,0,2,0,0,3,0,0,4,0,0,5,0,0,6,0,0,7,0,0,7,0,0,6,0,0,5,0,0,4,0,0,3,0,0,2,0,0,1,0,0]]:List (List ℤ))[j.val]!).getD i 0
  u j := ([80080,5551,46640]:List ℕ)[j.val]!
  D := 548294901
  C := 528608080
  hs := by decide
  hD := by decide
  hC := by decide
  hcoeff := by decide
  c := (-10001:ℝ)/10100000
  d := (10001:ℝ)/5095450000
  a := (2556985673:ℝ)/17334226000000
  b := (17331669014327:ℝ)/17334226000000
  hc := by norm_num
  ha := by norm_num
  hb := by norm_num
  hab := by norm_num
  haeq := by norm_num
  hneg := by norm_num
  hodd := by norm_num
  hP := by intro u v; cases u <;> cases v <;> norm_num [mass,joint,marginal]
  hQ := by intro u v; cases u <;> cases v <;> norm_num [mass,joint,marginal]
#print axioms cert45

def cert53 : Cert 53 1053 where
  row j i := (([[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1],[1,0,2,0,3,0,4,0,5,0,6,0,7,0,8,0,9,0,10,0,11,0,12,0,13,0,12,0,11,0,10,0,9,0,8,0,7,0,6,0,5,0,4,0,3,0,2,0,1,0],[1,0,0,2,0,0,3,0,0,4,0,0,5,0,0,6,0,0,7,0,0,8,0,0,9,0,0,8,0,0,7,0,0,6,0,0,5,0,0,4,0,0,3,0,0,2,0,0,1,0]]:List (List ℤ))[j.val]!).getD i 0
  u j := ([43680,2190,17381]:List ℕ)[j.val]!
  D := 494380419
  C := 481572000
  hs := by decide
  hD := by decide
  hC := by decide
  hcoeff := by decide
  c := (-10001:ℝ)/14020000
  d := (10001:ℝ)/9821010000
  a := (3284538421:ℝ)/43279740000000
  b := (43276455461579:ℝ)/43279740000000
  hc := by norm_num
  ha := by norm_num
  hb := by norm_num
  hab := by norm_num
  haeq := by norm_num
  hneg := by norm_num
  hodd := by norm_num
  hP := by intro u v; cases u <;> cases v <;> norm_num [mass,joint,marginal]
  hQ := by intro u v; cases u <;> cases v <;> norm_num [mass,joint,marginal]
#print axioms cert53

def cert61 : Cert 61 1395 where
  row j i := (([[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,29,28,27,26,25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1],[1,0,2,0,3,0,4,0,5,0,6,0,7,0,8,0,9,0,10,0,11,0,12,0,13,0,14,0,15,0,14,0,13,0,12,0,11,0,10,0,9,0,8,0,7,0,6,0,5,0,4,0,3,0,2,0,1,0],[1,0,0,2,0,0,3,0,0,4,0,0,5,0,0,6,0,0,7,0,0,8,0,0,9,0,0,10,0,0,10,0,0,9,0,0,8,0,0,7,0,0,6,0,0,5,0,0,4,0,0,3,0,0,2,0,0,1]]:List (List ℤ))[j.val]!).getD i 0
  u j := ([42560,1615,12488]:List ℕ)[j.val]!
  D := 741459185
  C := 726967360
  hs := by decide
  hD := by decide
  hC := by decide
  hcoeff := by decide
  c := (-10001:ℝ)/18580000
  d := (10001:ℝ)/17251530000
  a := (5797309673:ℝ)/135070535488000
  b := (135064738178327:ℝ)/135070535488000
  hc := by norm_num
  ha := by norm_num
  hb := by norm_num
  hab := by norm_num
  haeq := by norm_num
  hneg := by norm_num
  hodd := by norm_num
  hP := by intro u v; cases u <;> cases v <;> norm_num [mass,joint,marginal]
  hQ := by intro u v; cases u <;> cases v <;> norm_num [mass,joint,marginal]
#print axioms cert61

end WheelSmallSquareData1
