import WheelDyadicAllPackExists
import WheelSmallSquareData0
import WheelSmallSquareData1
import WheelSmallSquareData2
import WheelSmallSquareData3

noncomputable section
namespace WheelSmallSquareClosed
open WheelOddFamilies WheelDyadicPackExists WheelDyadicPackSources
set_option maxHeartbeats 1000000
theorem late19 (B:ℝ) (hB:0≤B) : lateLaw 360 B := by
  exact realize_small (s:=19) (card:=135) (by decide) (by decide) (by decide) WheelSmallSquareData0.cert19
    (by simpa [cardSize] using (WheelDyadicAllPackExists.factored 0 45 (by decide))) B hB
#print axioms late19

theorem late21 (B:ℝ) (hB:0≤B) : lateLaw 440 B := by
  exact realize_small (s:=21) (card:=165) (by decide) (by decide) (by decide) WheelSmallSquareData1.cert21
    (by simpa [cardSize] using (WheelDyadicAllPackExists.factored 0 55 (by decide))) B hB
#print axioms late21

theorem late23 (B:ℝ) (hB:0≤B) : lateLaw 528 B := by
  exact realize_small (s:=23) (card:=231) (by decide) (by decide) (by decide) WheelSmallSquareData2.cert23
    (by simpa [cardSize] using (WheelDyadicAllPackExists.factored 1 33 (by decide))) B hB
#print axioms late23

theorem late25 (B:ℝ) (hB:0≤B) : lateLaw 624 B := by
  exact realize_small (s:=25) (card:=273) (by decide) (by decide) (by decide) WheelSmallSquareData3.cert25
    (by simpa [cardSize] using (WheelDyadicAllPackExists.factored 1 39 (by decide))) B hB
#print axioms late25

theorem late27 (B:ℝ) (hB:0≤B) : lateLaw 728 B := by
  exact realize_small (s:=27) (card:=273) (by decide) (by decide) (by decide) WheelSmallSquareData0.cert27
    (by simpa [cardSize] using (WheelDyadicAllPackExists.factored 0 91 (by decide))) B hB
#print axioms late27

theorem late29 (B:ℝ) (hB:0≤B) : lateLaw 840 B := by
  exact realize_small (s:=29) (card:=315) (by decide) (by decide) (by decide) WheelSmallSquareData1.cert29
    (by simpa [cardSize] using (WheelDyadicAllPackExists.factored 0 105 (by decide))) B hB
#print axioms late29

theorem late31 (B:ℝ) (hB:0≤B) : lateLaw 960 B := by
  exact realize_small (s:=31) (card:=405) (by decide) (by decide) (by decide) WheelSmallSquareData2.cert31
    (by simpa [cardSize] using (WheelDyadicAllPackExists.factored 3 15 (by decide))) B hB
#print axioms late31

theorem late33 (B:ℝ) (hB:0≤B) : lateLaw 1088 B := by
  exact realize_small (s:=33) (card:=459) (by decide) (by decide) (by decide) WheelSmallSquareData3.cert33
    (by simpa [cardSize] using (WheelDyadicAllPackExists.factored 3 17 (by decide))) B hB
#print axioms late33

theorem late35 (B:ℝ) (hB:0≤B) : lateLaw 1224 B := by
  exact realize_small (s:=35) (card:=459) (by decide) (by decide) (by decide) WheelSmallSquareData0.cert35
    (by simpa [cardSize] using (WheelDyadicAllPackExists.factored 0 153 (by decide))) B hB
#print axioms late35

theorem late37 (B:ℝ) (hB:0≤B) : lateLaw 1368 B := by
  exact realize_small (s:=37) (card:=513) (by decide) (by decide) (by decide) WheelSmallSquareData1.cert37
    (by simpa [cardSize] using (WheelDyadicAllPackExists.factored 0 171 (by decide))) B hB
#print axioms late37

theorem late39 (B:ℝ) (hB:0≤B) : lateLaw 1520 B := by
  exact realize_small (s:=39) (card:=665) (by decide) (by decide) (by decide) WheelSmallSquareData2.cert39
    (by simpa [cardSize] using (WheelDyadicAllPackExists.factored 1 95 (by decide))) B hB
#print axioms late39

theorem late41 (B:ℝ) (hB:0≤B) : lateLaw 1680 B := by
  exact realize_small (s:=41) (card:=735) (by decide) (by decide) (by decide) WheelSmallSquareData3.cert41
    (by simpa [cardSize] using (WheelDyadicAllPackExists.factored 1 105 (by decide))) B hB
#print axioms late41

theorem late43 (B:ℝ) (hB:0≤B) : lateLaw 1848 B := by
  exact realize_small (s:=43) (card:=693) (by decide) (by decide) (by decide) WheelSmallSquareData0.cert43
    (by simpa [cardSize] using (WheelDyadicAllPackExists.factored 0 231 (by decide))) B hB
#print axioms late43

theorem late45 (B:ℝ) (hB:0≤B) : lateLaw 2024 B := by
  exact realize_small (s:=45) (card:=759) (by decide) (by decide) (by decide) WheelSmallSquareData1.cert45
    (by simpa [cardSize] using (WheelDyadicAllPackExists.factored 0 253 (by decide))) B hB
#print axioms late45

theorem late47 (B:ℝ) (hB:0≤B) : lateLaw 2208 B := by
  exact realize_small (s:=47) (card:=1035) (by decide) (by decide) (by decide) WheelSmallSquareData2.cert47
    (by simpa [cardSize] using (WheelDyadicAllPackExists.factored 2 69 (by decide))) B hB
#print axioms late47

theorem late49 (B:ℝ) (hB:0≤B) : lateLaw 2400 B := by
  exact realize_small (s:=49) (card:=1125) (by decide) (by decide) (by decide) WheelSmallSquareData3.cert49
    (by simpa [cardSize] using (WheelDyadicAllPackExists.factored 2 75 (by decide))) B hB
#print axioms late49

theorem late51 (B:ℝ) (hB:0≤B) : lateLaw 2600 B := by
  exact realize_small (s:=51) (card:=975) (by decide) (by decide) (by decide) WheelSmallSquareData0.cert51
    (by simpa [cardSize] using (WheelDyadicAllPackExists.factored 0 325 (by decide))) B hB
#print axioms late51

theorem late53 (B:ℝ) (hB:0≤B) : lateLaw 2808 B := by
  exact realize_small (s:=53) (card:=1053) (by decide) (by decide) (by decide) WheelSmallSquareData1.cert53
    (by simpa [cardSize] using (WheelDyadicAllPackExists.factored 0 351 (by decide))) B hB
#print axioms late53

theorem late55 (B:ℝ) (hB:0≤B) : lateLaw 3024 B := by
  exact realize_small (s:=55) (card:=1323) (by decide) (by decide) (by decide) WheelSmallSquareData2.cert55
    (by simpa [cardSize] using (WheelDyadicAllPackExists.factored 1 189 (by decide))) B hB
#print axioms late55

theorem late57 (B:ℝ) (hB:0≤B) : lateLaw 3248 B := by
  exact realize_small (s:=57) (card:=1421) (by decide) (by decide) (by decide) WheelSmallSquareData3.cert57
    (by simpa [cardSize] using (WheelDyadicAllPackExists.factored 1 203 (by decide))) B hB
#print axioms late57

theorem late59 (B:ℝ) (hB:0≤B) : lateLaw 3480 B := by
  exact realize_small (s:=59) (card:=1305) (by decide) (by decide) (by decide) WheelSmallSquareData0.cert59
    (by simpa [cardSize] using (WheelDyadicAllPackExists.factored 0 435 (by decide))) B hB
#print axioms late59

theorem late61 (B:ℝ) (hB:0≤B) : lateLaw 3720 B := by
  exact realize_small (s:=61) (card:=1395) (by decide) (by decide) (by decide) WheelSmallSquareData1.cert61
    (by simpa [cardSize] using (WheelDyadicAllPackExists.factored 0 465 (by decide))) B hB
#print axioms late61

theorem late63 (B:ℝ) (hB:0≤B) : lateLaw 3968 B := by
  exact realize_small (s:=63) (card:=1581) (by decide) (by decide) (by decide) WheelSmallSquareData2.cert63
    (by simpa [cardSize] using (WheelDyadicAllPackExists.factored 4 31 (by decide))) B hB
#print axioms late63

theorem all {n s:ℕ} [NeZero n] (hs:n+1=s^2) (ho:Odd s) (hlo:19≤s) (hhi:s≤63)
    (B:ℝ) (hB:0≤B) : lateLaw n B := by
  obtain ⟨t,ht⟩:=ho
  have h1:9≤t:=by omega
  have h2:t≤31:=by omega
  interval_cases t
  · have he:n=360 := by rw [ht] at hs; norm_num at hs; omega
    exact (lateLaw_congr he B).mpr (late19 B hB)
  · have he:n=440 := by rw [ht] at hs; norm_num at hs; omega
    exact (lateLaw_congr he B).mpr (late21 B hB)
  · have he:n=528 := by rw [ht] at hs; norm_num at hs; omega
    exact (lateLaw_congr he B).mpr (late23 B hB)
  · have he:n=624 := by rw [ht] at hs; norm_num at hs; omega
    exact (lateLaw_congr he B).mpr (late25 B hB)
  · have he:n=728 := by rw [ht] at hs; norm_num at hs; omega
    exact (lateLaw_congr he B).mpr (late27 B hB)
  · have he:n=840 := by rw [ht] at hs; norm_num at hs; omega
    exact (lateLaw_congr he B).mpr (late29 B hB)
  · have he:n=960 := by rw [ht] at hs; norm_num at hs; omega
    exact (lateLaw_congr he B).mpr (late31 B hB)
  · have he:n=1088 := by rw [ht] at hs; norm_num at hs; omega
    exact (lateLaw_congr he B).mpr (late33 B hB)
  · have he:n=1224 := by rw [ht] at hs; norm_num at hs; omega
    exact (lateLaw_congr he B).mpr (late35 B hB)
  · have he:n=1368 := by rw [ht] at hs; norm_num at hs; omega
    exact (lateLaw_congr he B).mpr (late37 B hB)
  · have he:n=1520 := by rw [ht] at hs; norm_num at hs; omega
    exact (lateLaw_congr he B).mpr (late39 B hB)
  · have he:n=1680 := by rw [ht] at hs; norm_num at hs; omega
    exact (lateLaw_congr he B).mpr (late41 B hB)
  · have he:n=1848 := by rw [ht] at hs; norm_num at hs; omega
    exact (lateLaw_congr he B).mpr (late43 B hB)
  · have he:n=2024 := by rw [ht] at hs; norm_num at hs; omega
    exact (lateLaw_congr he B).mpr (late45 B hB)
  · have he:n=2208 := by rw [ht] at hs; norm_num at hs; omega
    exact (lateLaw_congr he B).mpr (late47 B hB)
  · have he:n=2400 := by rw [ht] at hs; norm_num at hs; omega
    exact (lateLaw_congr he B).mpr (late49 B hB)
  · have he:n=2600 := by rw [ht] at hs; norm_num at hs; omega
    exact (lateLaw_congr he B).mpr (late51 B hB)
  · have he:n=2808 := by rw [ht] at hs; norm_num at hs; omega
    exact (lateLaw_congr he B).mpr (late53 B hB)
  · have he:n=3024 := by rw [ht] at hs; norm_num at hs; omega
    exact (lateLaw_congr he B).mpr (late55 B hB)
  · have he:n=3248 := by rw [ht] at hs; norm_num at hs; omega
    exact (lateLaw_congr he B).mpr (late57 B hB)
  · have he:n=3480 := by rw [ht] at hs; norm_num at hs; omega
    exact (lateLaw_congr he B).mpr (late59 B hB)
  · have he:n=3720 := by rw [ht] at hs; norm_num at hs; omega
    exact (lateLaw_congr he B).mpr (late61 B hB)
  · have he:n=3968 := by rw [ht] at hs; norm_num at hs; omega
    exact (lateLaw_congr he B).mpr (late63 B hB)
#print axioms all
end WheelSmallSquareClosed
