import WheelSmallSquareCertificate

noncomputable section
namespace WheelSmallSquareData0
open WheelSmallSquareCertificate WheelRationalMixture CyclePilotCorrelatedCategories
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
def cert19 : Cert 19 135 where
  row j i := (([[1,2,3,4,5,6,7,8,8,7,6,5,4,3,2,1],[1,0,2,0,3,0,4,0,4,0,3,0,2,0,1,0],[1,0,0,2,0,0,3,0,0,3,0,0,2,0,0,1]]:List (List ℤ))[j.val]!).getD i 0
  u j := ([140,55,308]:List ℕ)[j.val]!
  D := 69044
  C := 56000
  hs := by decide
  hD := by decide
  hC := by decide
  hcoeff := by decide
  c := (-10001:ℝ)/1780000
  d := (10001:ℝ)/157530000
  a := (32613261:ℝ)/6230000000
  b := (6197386739:ℝ)/6230000000
  hc := by norm_num
  ha := by norm_num
  hb := by norm_num
  hab := by norm_num
  haeq := by norm_num
  hneg := by norm_num
  hodd := by norm_num
  hP := by intro u v; cases u <;> cases v <;> norm_num [mass,joint,marginal]
  hQ := by intro u v; cases u <;> cases v <;> norm_num [mass,joint,marginal]
#print axioms cert19

def cert27 : Cert 27 273 where
  row j i := (([[1,2,3,4,5,6,7,8,9,10,11,12,12,11,10,9,8,7,6,5,4,3,2,1],[1,0,2,0,3,0,4,0,5,0,6,0,6,0,5,0,4,0,3,0,2,0,1,0],[1,0,0,2,0,0,3,0,0,4,0,0,4,0,0,3,0,0,2,0,0,1,0,0]]:List (List ℤ))[j.val]!).getD i 0
  u j := ([616,119,957]:List ℕ)[j.val]!
  D := 879878
  C := 793408
  hs := by decide
  hD := by decide
  hC := by decide
  hcoeff := by decide
  c := (-10001:ℝ)/3620000
  d := (10001:ℝ)/653410000
  a := (86478647:ℝ)/71803424000
  b := (71716945353:ℝ)/71803424000
  hc := by norm_num
  ha := by norm_num
  hb := by norm_num
  hab := by norm_num
  haeq := by norm_num
  hneg := by norm_num
  hodd := by norm_num
  hP := by intro u v; cases u <;> cases v <;> norm_num [mass,joint,marginal]
  hQ := by intro u v; cases u <;> cases v <;> norm_num [mass,joint,marginal]
#print axioms cert27

def cert35 : Cert 35 459 where
  row j i := (([[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1],[1,0,2,0,3,0,4,0,5,0,6,0,7,0,8,0,8,0,7,0,6,0,5,0,4,0,3,0,2,0,1,0],[1,0,0,2,0,0,3,0,0,4,0,0,5,0,0,6,0,0,5,0,0,4,0,0,3,0,0,2,0,0,1,0]]:List (List ℤ))[j.val]!).getD i 0
  u j := ([200,23,170]:List ℕ)[j.val]!
  D := 632604
  C := 595200
  hs := by decide
  hD := by decide
  hC := by decide
  hcoeff := by decide
  c := (-10001:ℝ)/6100000
  d := (10001:ℝ)/1857450000
  a := (31173117:ℝ)/75640000000
  b := (75608826883:ℝ)/75640000000
  hc := by norm_num
  ha := by norm_num
  hb := by norm_num
  hab := by norm_num
  haeq := by norm_num
  hneg := by norm_num
  hodd := by norm_num
  hP := by intro u v; cases u <;> cases v <;> norm_num [mass,joint,marginal]
  hQ := by intro u v; cases u <;> cases v <;> norm_num [mass,joint,marginal]
#print axioms cert35

def cert43 : Cert 43 693 where
  row j i := (([[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1],[1,0,2,0,3,0,4,0,5,0,6,0,7,0,8,0,9,0,10,0,10,0,9,0,8,0,7,0,6,0,5,0,4,0,3,0,2,0,1,0],[1,0,0,2,0,0,3,0,0,4,0,0,5,0,0,6,0,0,7,0,0,7,0,0,6,0,0,5,0,0,4,0,0,3,0,0,2,0,0,1]]:List (List ℤ))[j.val]!).getD i 0
  u j := ([103740,7917,57380]:List ℕ)[j.val]!
  D := 617630090
  C := 593392800
  hs := by decide
  hD := by decide
  hC := by decide
  hcoeff := by decide
  c := (-10001:ℝ)/9220000
  d := (10001:ℝ)/4245810000
  a := (314801477:ℝ)/1776325200000
  b := (1776010398523:ℝ)/1776325200000
  hc := by norm_num
  ha := by norm_num
  hb := by norm_num
  hab := by norm_num
  haeq := by norm_num
  hneg := by norm_num
  hodd := by norm_num
  hP := by intro u v; cases u <;> cases v <;> norm_num [mass,joint,marginal]
  hQ := by intro u v; cases u <;> cases v <;> norm_num [mass,joint,marginal]
#print axioms cert43

def cert51 : Cert 51 975 where
  row j i := (([[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1],[1,0,2,0,3,0,4,0,5,0,6,0,7,0,8,0,9,0,10,0,11,0,12,0,12,0,11,0,10,0,9,0,8,0,7,0,6,0,5,0,4,0,3,0,2,0,1,0],[1,0,0,2,0,0,3,0,0,4,0,0,5,0,0,6,0,0,7,0,0,8,0,0,8,0,0,7,0,0,6,0,0,5,0,0,4,0,0,3,0,0,2,0,0,1,0,0]]:List (List ℤ))[j.val]!).getD i 0
  u j := ([9200,500,4209]:List ℕ)[j.val]!
  D := 92527272
  C := 89939200
  hs := by decide
  hD := by decide
  hC := by decide
  hcoeff := by decide
  c := (-10001:ℝ)/12980000
  d := (10001:ℝ)/8417530000
  a := (3235413509:ℝ)/36481588000000
  b := (36478352586491:ℝ)/36481588000000
  hc := by norm_num
  ha := by norm_num
  hb := by norm_num
  hab := by norm_num
  haeq := by norm_num
  hneg := by norm_num
  hodd := by norm_num
  hP := by intro u v; cases u <;> cases v <;> norm_num [mass,joint,marginal]
  hQ := by intro u v; cases u <;> cases v <;> norm_num [mass,joint,marginal]
#print axioms cert51

def cert59 : Cert 59 1305 where
  row j i := (([[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,28,27,26,25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1],[1,0,2,0,3,0,4,0,5,0,6,0,7,0,8,0,9,0,10,0,11,0,12,0,13,0,14,0,14,0,13,0,12,0,11,0,10,0,9,0,8,0,7,0,6,0,5,0,4,0,3,0,2,0,1,0],[1,0,0,2,0,0,3,0,0,4,0,0,5,0,0,6,0,0,7,0,0,8,0,0,9,0,0,10,0,0,9,0,0,8,0,0,7,0,0,6,0,0,5,0,0,4,0,0,3,0,0,2,0,0,1,0]]:List (List ℤ))[j.val]!).getD i 0
  u j := ([11088,451,3612]:List ℕ)[j.val]!
  D := 174401234
  C := 170755200
  hs := by decide
  hD := by decide
  hC := by decide
  hcoeff := by decide
  c := (-10001:ℝ)/17380000
  d := (10001:ℝ)/15094530000
  a := (2604570431:ℝ)/52995096000000
  b := (52992491429569:ℝ)/52995096000000
  hc := by norm_num
  ha := by norm_num
  hb := by norm_num
  hab := by norm_num
  haeq := by norm_num
  hneg := by norm_num
  hodd := by norm_num
  hP := by intro u v; cases u <;> cases v <;> norm_num [mass,joint,marginal]
  hQ := by intro u v; cases u <;> cases v <;> norm_num [mass,joint,marginal]
#print axioms cert59

end WheelSmallSquareData0
