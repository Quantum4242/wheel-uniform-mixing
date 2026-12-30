import WheelSmallSquareCertificate

noncomputable section
namespace WheelSmallSquareData2
open WheelSmallSquareCertificate WheelRationalMixture CyclePilotCorrelatedCategories
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
def cert23 : Cert 23 231 where
  row j i := (([[149,295,434,563,680,782,866,931,975,997,997,975,931,866,782,680,563,434,295,149],[282,0,541,0,756,0,910,0,990,0,990,0,910,0,756,0,541,0,282,0],[383,0,0,707,0,0,924,0,0,1000,0,0,924,0,0,707,0,0,383,0]]:List (List ℤ))[j.val]!).getD i 0
  u j := ([464734690184,28776498993,104940999880]:List ℕ)[j.val]!
  D := 5457764876558331434
  C := 4825051687937867736
  hs := by decide
  hD := by decide
  hC := by decide
  hcoeff := by decide
  c := (-10001:ℝ)/2620000
  d := (10001:ℝ)/341910000
  a := (166520121036664669571:ℝ)/83168654094718509660000
  b := (83002133973681844990429:ℝ)/83168654094718509660000
  hc := by norm_num
  ha := by norm_num
  hb := by norm_num
  hab := by norm_num
  haeq := by norm_num
  hneg := by norm_num
  hodd := by norm_num
  hP := by intro u v; cases u <;> cases v <;> norm_num [mass,joint,marginal]
  hQ := by intro u v; cases u <;> cases v <;> norm_num [mass,joint,marginal]
#print axioms cert23

def cert31 : Cert 31 405 where
  row j i := (([[1,2,3,4,5,6,7,8,9,10,11,12,13,14,14,13,12,11,10,9,8,7,6,5,4,3,2,1],[1,0,2,0,3,0,4,0,5,0,6,0,7,0,7,0,6,0,5,0,4,0,3,0,2,0,1,0],[1,0,0,2,0,0,3,0,0,4,0,0,5,0,0,5,0,0,4,0,0,3,0,0,2,0,0,1]]:List (List ℤ))[j.val]!).getD i 0
  u j := ([1365,200,1339]:List ℕ)[j.val]!
  D := 2974240
  C := 2751840
  hs := by decide
  hD := by decide
  hC := by decide
  hcoeff := by decide
  c := (-10001:ℝ)/4780000
  d := (10001:ℝ)/1140030000
  a := (1390139:ℝ)/2055280500
  b := (2053890361:ℝ)/2055280500
  hc := by norm_num
  ha := by norm_num
  hb := by norm_num
  hab := by norm_num
  haeq := by norm_num
  hneg := by norm_num
  hodd := by norm_num
  hP := by intro u v; cases u <;> cases v <;> norm_num [mass,joint,marginal]
  hQ := by intro u v; cases u <;> cases v <;> norm_num [mass,joint,marginal]
#print axioms cert31

def cert39 : Cert 39 665 where
  row j i := (([[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1],[1,0,2,0,3,0,4,0,5,0,6,0,7,0,8,0,9,0,9,0,8,0,7,0,6,0,5,0,4,0,3,0,2,0,1,0],[1,0,0,2,0,0,3,0,0,4,0,0,5,0,0,6,0,0,6,0,0,5,0,0,4,0,0,3,0,0,2,0,0,1,0,0]]:List (List ℤ))[j.val]!).getD i 0
  u j := ([8976,832,6885]:List ℕ)[j.val]!
  D := 39588078
  C := 37699200
  hs := by decide
  hD := by decide
  hC := by decide
  hcoeff := by decide
  c := (-10001:ℝ)/7580000
  d := (10001:ℝ)/2869030000
  a := (3148444813:ℝ)/11906664000000
  b := (11903515555187:ℝ)/11906664000000
  hc := by norm_num
  ha := by norm_num
  hb := by norm_num
  hab := by norm_num
  haeq := by norm_num
  hneg := by norm_num
  hodd := by norm_num
  hP := by intro u v; cases u <;> cases v <;> norm_num [mass,joint,marginal]
  hQ := by intro u v; cases u <;> cases v <;> norm_num [mass,joint,marginal]
#print axioms cert39

def cert47 : Cert 47 1035 where
  row j i := (([[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1],[1,0,2,0,3,0,4,0,5,0,6,0,7,0,8,0,9,0,10,0,11,0,11,0,10,0,9,0,8,0,7,0,6,0,5,0,4,0,3,0,2,0,1,0],[1,0,0,2,0,0,3,0,0,4,0,0,5,0,0,6,0,0,7,0,0,8,0,0,7,0,0,6,0,0,5,0,0,4,0,0,3,0,0,2,0,0,1,0]]:List (List ℤ))[j.val]!).getD i 0
  u j := ([48048,3072,23881]:List ℕ)[j.val]!
  D := 376008248
  C := 363627264
  hs := by decide
  hD := by decide
  hC := by decide
  hcoeff := by decide
  c := (-10001:ℝ)/11020000
  d := (10001:ℝ)/6066510000
  a := (201010099:ℝ)/1626287520000
  b := (1626086509901:ℝ)/1626287520000
  hc := by norm_num
  ha := by norm_num
  hb := by norm_num
  hab := by norm_num
  haeq := by norm_num
  hneg := by norm_num
  hodd := by norm_num
  hP := by intro u v; cases u <;> cases v <;> norm_num [mass,joint,marginal]
  hQ := by intro u v; cases u <;> cases v <;> norm_num [mass,joint,marginal]
#print axioms cert47

def cert55 : Cert 55 1323 where
  row j i := (([[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,26,25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1],[1,0,2,0,3,0,4,0,5,0,6,0,7,0,8,0,9,0,10,0,11,0,12,0,13,0,13,0,12,0,11,0,10,0,9,0,8,0,7,0,6,0,5,0,4,0,3,0,2,0,1,0],[1,0,0,2,0,0,3,0,0,4,0,0,5,0,0,6,0,0,7,0,0,8,0,0,9,0,0,9,0,0,8,0,0,7,0,0,6,0,0,5,0,0,4,0,0,3,0,0,2,0,0,1]]:List (List ℤ))[j.val]!).getD i 0
  u j := ([911625,42636,323375]:List ℕ)[j.val]!
  D := 11560134768
  C := 11282271000
  hs := by decide
  hD := by decide
  hC := by decide
  hcoeff := by decide
  c := (-10001:ℝ)/15100000
  d := (10001:ℝ)/11392950000
  a := (1272397227:ℝ)/19501178125000
  b := (19499905727773:ℝ)/19501178125000
  hc := by norm_num
  ha := by norm_num
  hb := by norm_num
  hab := by norm_num
  haeq := by norm_num
  hneg := by norm_num
  hodd := by norm_num
  hP := by intro u v; cases u <;> cases v <;> norm_num [mass,joint,marginal]
  hQ := by intro u v; cases u <;> cases v <;> norm_num [mass,joint,marginal]
#print axioms cert55

def cert63 : Cert 63 1581 where
  row j i := (([[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,30,29,28,27,26,25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1],[1,0,2,0,3,0,4,0,5,0,6,0,7,0,8,0,9,0,10,0,11,0,12,0,13,0,14,0,15,0,15,0,14,0,13,0,12,0,11,0,10,0,9,0,8,0,7,0,6,0,5,0,4,0,3,0,2,0,1,0],[1,0,0,2,0,0,3,0,0,4,0,0,5,0,0,6,0,0,7,0,0,8,0,0,9,0,0,10,0,0,10,0,0,9,0,0,8,0,0,7,0,0,6,0,0,5,0,0,4,0,0,3,0,0,2,0,0,1,0,0]]:List (List ℤ))[j.val]!).getD i 0
  u j := ([374680,13376,113883]:List ℕ)[j.val]!
  D := 7206061190
  C := 7073958400
  hs := by decide
  hD := by decide
  hC := by decide
  hcoeff := by decide
  c := (-10001:ℝ)/19820000
  d := (10001:ℝ)/19631710000
  a := (132116000279:ℝ)/3505146387200000
  b := (3505014271199721:ℝ)/3505146387200000
  hc := by norm_num
  ha := by norm_num
  hb := by norm_num
  hab := by norm_num
  haeq := by norm_num
  hneg := by norm_num
  hodd := by norm_num
  hP := by intro u v; cases u <;> cases v <;> norm_num [mass,joint,marginal]
  hQ := by intro u v; cases u <;> cases v <;> norm_num [mass,joint,marginal]
#print axioms cert63

end WheelSmallSquareData2
