import WheelSmallSquareCertificate

noncomputable section
namespace WheelSmallSquareData3
open WheelSmallSquareCertificate WheelRationalMixture CyclePilotCorrelatedCategories
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
def cert25 : Cert 25 273 where
  row j i := (([[1,2,3,4,5,6,7,8,9,10,11,11,10,9,8,7,6,5,4,3,2,1],[1,0,2,0,3,0,4,0,5,0,6,0,5,0,4,0,3,0,2,0,1,0],[1,0,0,2,0,0,3,0,0,4,0,0,4,0,0,3,0,0,2,0,0,1]]:List (List ℤ))[j.val]!).getD i 0
  u j := ([280,62,395]:List ℕ)[j.val]!
  D := 316112
  C := 280280
  hs := by decide
  hD := by decide
  hC := by decide
  hcoeff := by decide
  c := (-10001:ℝ)/3100000
  d := (10001:ℝ)/478950000
  a := (44794479:ℝ)/27152125000
  b := (27107330521:ℝ)/27152125000
  hc := by norm_num
  ha := by norm_num
  hb := by norm_num
  hab := by norm_num
  haeq := by norm_num
  hneg := by norm_num
  hodd := by norm_num
  hP := by intro u v; cases u <;> cases v <;> norm_num [mass,joint,marginal]
  hQ := by intro u v; cases u <;> cases v <;> norm_num [mass,joint,marginal]
#print axioms cert25

def cert33 : Cert 33 459 where
  row j i := (([[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1],[1,0,2,0,3,0,4,0,5,0,6,0,7,0,8,0,7,0,6,0,5,0,4,0,3,0,2,0,1,0],[1,0,0,2,0,0,3,0,0,4,0,0,5,0,0,5,0,0,4,0,0,3,0,0,2,0,0,1,0,0]]:List (List ℤ))[j.val]!).getD i 0
  u j := ([1680,215,1776]:List ℕ)[j.val]!
  D := 4435720
  C := 4141200
  hs := by decide
  hD := by decide
  hC := by decide
  hcoeff := by decide
  c := (-10001:ℝ)/5420000
  d := (10001:ℝ)/1466110000
  a := (73637363:ℝ)/140283150000
  b := (140209512637:ℝ)/140283150000
  hc := by norm_num
  ha := by norm_num
  hb := by norm_num
  hab := by norm_num
  haeq := by norm_num
  hneg := by norm_num
  hodd := by norm_num
  hP := by intro u v; cases u <;> cases v <;> norm_num [mass,joint,marginal]
  hQ := by intro u v; cases u <;> cases v <;> norm_num [mass,joint,marginal]
#print axioms cert33

def cert41 : Cert 41 735 where
  row j i := (([[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1],[1,0,2,0,3,0,4,0,5,0,6,0,7,0,8,0,9,0,10,0,9,0,8,0,7,0,6,0,5,0,4,0,3,0,2,0,1,0],[1,0,0,2,0,0,3,0,0,4,0,0,5,0,0,6,0,0,7,0,0,6,0,0,5,0,0,4,0,0,3,0,0,2,0,0,1,0]]:List (List ℤ))[j.val]!).getD i 0
  u j := ([672,56,429]:List ℕ)[j.val]!
  D := 3456299
  C := 3306912
  hs := by decide
  hD := by decide
  hC := by decide
  hcoeff := by decide
  c := (-10001:ℝ)/8380000
  d := (10001:ℝ)/3507030000
  a := (213431341:ℝ)/989711520000
  b := (989498088659:ℝ)/989711520000
  hc := by norm_num
  ha := by norm_num
  hb := by norm_num
  hab := by norm_num
  haeq := by norm_num
  hneg := by norm_num
  hodd := by norm_num
  hP := by intro u v; cases u <;> cases v <;> norm_num [mass,joint,marginal]
  hQ := by intro u v; cases u <;> cases v <;> norm_num [mass,joint,marginal]
#print axioms cert41

def cert49 : Cert 49 1125 where
  row j i := (([[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1],[1,0,2,0,3,0,4,0,5,0,6,0,7,0,8,0,9,0,10,0,11,0,12,0,11,0,10,0,9,0,8,0,7,0,6,0,5,0,4,0,3,0,2,0,1,0],[1,0,0,2,0,0,3,0,0,4,0,0,5,0,0,6,0,0,7,0,0,8,0,0,8,0,0,7,0,0,6,0,0,5,0,0,4,0,0,3,0,0,2,0,0,1]]:List (List ℤ))[j.val]!).getD i 0
  u j := ([2288,134,1001]:List ℕ)[j.val]!
  D := 20349936
  C := 19734000
  hs := by decide
  hD := by decide
  hC := by decide
  hcoeff := by decide
  c := (-10001:ℝ)/11980000
  d := (10001:ℝ)/7170030000
  a := (16041604:ℝ)/153914921875
  b := (153898880271:ℝ)/153914921875
  hc := by norm_num
  ha := by norm_num
  hb := by norm_num
  hab := by norm_num
  haeq := by norm_num
  hneg := by norm_num
  hodd := by norm_num
  hP := by intro u v; cases u <;> cases v <;> norm_num [mass,joint,marginal]
  hQ := by intro u v; cases u <;> cases v <;> norm_num [mass,joint,marginal]
#print axioms cert49

def cert57 : Cert 57 1421 where
  row j i := (([[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,27,26,25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1],[1,0,2,0,3,0,4,0,5,0,6,0,7,0,8,0,9,0,10,0,11,0,12,0,13,0,14,0,13,0,12,0,11,0,10,0,9,0,8,0,7,0,6,0,5,0,4,0,3,0,2,0,1,0],[1,0,0,2,0,0,3,0,0,4,0,0,5,0,0,6,0,0,7,0,0,8,0,0,9,0,0,9,0,0,8,0,0,7,0,0,6,0,0,5,0,0,4,0,0,3,0,0,2,0,0,1,0,0]]:List (List ℤ))[j.val]!).getD i 0
  u j := ([340340,14773,125580]:List ℕ)[j.val]!
  D := 4815786682
  C := 4707923220
  hs := by decide
  hD := by decide
  hC := by decide
  hcoeff := by decide
  c := (-10001:ℝ)/16220000
  d := (10001:ℝ)/13146310000
  a := (77053034533:ℝ)/1363616332650000
  b := (1363539279615467:ℝ)/1363616332650000
  hc := by norm_num
  ha := by norm_num
  hb := by norm_num
  hab := by norm_num
  haeq := by norm_num
  hneg := by norm_num
  hodd := by norm_num
  hP := by intro u v; cases u <;> cases v <;> norm_num [mass,joint,marginal]
  hQ := by intro u v; cases u <;> cases v <;> norm_num [mass,joint,marginal]
#print axioms cert57

end WheelSmallSquareData3
