import CyclePilotCorePackedPeriod
import WheelPuncturedBuckets
import WheelPuncturedSixthRaw
import CyclePilotCoreScalarCertificate

noncomputable section
namespace WheelPuncturedSeed315
open scoped BigOperators
open Finset CyclePilotPackedOdd CyclePilotCorePacked WheelPuncturedBuckets CyclePilotCoreMargin CyclePilotSixthCertificate WheelPuncturedTwirl WheelPuncturedRaw WheelPuncturedAggregate
set_option maxRecDepth 120000
set_option maxHeartbeats 10000000

def data0 : Fin 11→ℕ := ![0xc02172831014c82aa0c5139282a3a230032e1aab34436c41c805492350a8521512586222a09ca8c0556c2100a9188d80d1528458ea6d571192a00a,0x2c255b440a48d422285161329bae52906ec00a062858b4a15c75224902d0938c92492a44401255018c06483040533293126cd75a4084812c864269c,0x342c0600894e0ae9acd06d2801258a03186e9b2a84126da0b9128e090252134021a60d61b71a4296a48d50eca4d01901171966268070901ca918c2,0x2b00b4c231c06d8c06250196d304882901c623a650a1444a6171225091aa832d40480ac2d022a715ae06dc3240280ac69aa6035a55b56b85326c244,0x14254c800cb5806951d668a8d76b8695414a1554b5db62ae8a8155875044b921a1016d11d35d14d10d4e240864906322a06d3224412ea56a16d15a,0x28ada72571d56390c95a56d2924ca75931262b9024e3a95a140e4aab700509b0830889495b618a8189882d561a09a548c208968d5692d9a1a51b000,0x1361021a0c549c01c0e540444b85bb4b0550e92590dab1470c71b06a568501321b6db495294616e0028aec11556c66d952681698490b1caca64c560,0x1c0114a5a6b66828526b924b256aa75d10ab5c2426e1a99b0d149acc00b81864002068a5048ca84a2a340275822b1600ac729461918ad264a485a98,0x1c06c2696e910001860a7210980db362718b4a81914432c8c44e26d5699662b1828284421a4484513282dcaa988094052160d6e96cd0da36441daa8,0x2aaca05101a2494dd34ab236e34a44d40e38520cc213205a1261a75800b8e39596144d586d4d8b2a09a3058892cba504612e96dd85544a46265296c,0x18a998a33124c80696eb69206d32810c4d9645014815b1a80546ca8424d76511cb422aa2e02a90e565c6641054cd24c2e382b749a22b1d408304292]
def t0 (a:Fin 11) (j:ZMod 315) : ZMod 6 := label 3 (data0 a) j
def W0 (a:Fin 11) : ℤ := ([296339614192833085221731672566477384476820818544255, 1214551644448806089198540832726501726433568261163495, 1013942103671152171330713336106823449128006949054279, 610199521828345592813763539016012349501918388319541, 313527590873947272782331288178580491116961548756797, 532631302734381837015289412485814239230793769518499, 1524660062358525928164511675179569465070886684015444, 264293685595235649502783347392068243266946071626516, 514025178357559705472058275505491021124530618017131, 376943760352503996731827592485853755147118763986594, 1290474239450976459345760355155327212303083315892193]:List ℤ)[a.val]!
theorem sym0 (a:Fin 11) (j:ZMod 315) : t0 a (-j)=t0 a j := by simp [t0,label,distance_reflect]
theorem nonneg0 : ∀ a:Fin 11,0≤W0 a := by decide +kernel
theorem fibre0_3 (a:Fin 11) (j:ZMod 315) :
    ∑ l:Fin 3,t0 a (j+(l:ℕ) • (105:ZMod 315))=0 := by
  apply CyclePilotCorePacked.fibre_from_period_raw (N:=315) (Q:=6) 3 (data0 a) 3 (by decide) (by decide)
  have h : ∀ a:Fin 11,∀ j:Fin (315/3),rawFibre 315 6 3 (data0 a) 3 j.val%6=0 := by decide +kernel
  exact h a
theorem fibre0_5 (a:Fin 11) (j:ZMod 315) :
    ∑ l:Fin 5,t0 a (j+(l:ℕ) • (63:ZMod 315))=0 := by
  apply CyclePilotCorePacked.fibre_from_period_raw (N:=315) (Q:=6) 3 (data0 a) 5 (by decide) (by decide)
  have h : ∀ a:Fin 11,∀ j:Fin (315/5),rawFibre 315 6 3 (data0 a) 5 j.val%6=0 := by decide +kernel
  exact h a
theorem fibre0_7 (a:Fin 11) (j:ZMod 315) :
    ∑ l:Fin 7,t0 a (j+(l:ℕ) • (45:ZMod 315))=0 := by
  apply CyclePilotCorePacked.fibre_from_period_raw (N:=315) (Q:=6) 3 (data0 a) 7 (by decide) (by decide)
  have h : ∀ a:Fin 11,∀ j:Fin (315/7),rawFibre 315 6 3 (data0 a) 7 j.val%6=0 := by decide +kernel
  exact h a
theorem fibres0 (a:Fin 11) (p:ℕ) (hp:p.Prime) (hd:p∣315) (j:ZMod 315) :
    ∑ l:Fin p,t0 a (j+(l:ℕ) • ((315/p:ℕ):ZMod 315))=0 := by
  have hle:=Nat.le_of_dvd (by decide : 0<315) hd
  have hp2:=hp.two_le
  have he:p=3 ∨ p=5 ∨ p=7 := by
    interval_cases p <;> revert hp hd <;> decide
  rcases he with rfl|rfl|rfl
  · exact fibre0_3 a j
  · exact fibre0_5 a j
  · exact fibre0_7 a j
def FD0 := weightedPunct (diff6) t0 W0
def FS0 := weightedPunct (sum6) t0 W0
def μ0 : ℝ := ((∑ a,W0 a:ℤ):ℝ)/43591882943856442000817417774448910122168216232390070
def R0 : Raw 315 (TwirlIndex 315 (Fin 11) (Fin 2)) μ0
    (fun h=>(orbitSum FD0 h:ℂ)/((43591882943856442000817417774448910122168216232390070:ℂ)*Fintype.card (UnitIndex 315)*2))
    (fun h=>(orbitSum FS0 h:ℂ)/((43591882943856442000817417774448910122168216232390070:ℂ)*Fintype.card (UnitIndex 315)*2)) := by
  apply fromTwirl (by decide) (by decide) signs6 t0 W0 43591882943856442000817417774448910122168216232390070 2 (by decide) (by decide) (diff6) (sum6) _ _ sym0 fibres0 nonneg0
  · intro x y; rw [signs6_spec,diff6]; norm_num
  · intro x y; rw [signs6_spec,sum6]; norm_num
instance : Nonempty (NonzeroScalar 11) := ⟨⟨1,by decide⟩⟩
def data1 : Fin 8→ℕ := ![0x82675637490664012182606646487526396a202a4197192a597aa322883a10363a8784127a768a108461a2a175822444479731961237339a83971353529476aa1a56470261048141244a4936490292,0x19201a0a2318215447a01248562927a964aa97465a3638226406a2796307a2786874a1331351619555067288183225195a18a9282857204a24a99783a674933791001337a4490300804139796a9432,0x957160005039173347587249052a34a732273a77939a15810a800a94a965a497022346a6158223a33666a2a9390226429747757a3a78594748947828a4671531783a9654a73a949222148018118510,0x52614450483154a68708a06aaa6842179892a689431235016a62287471a811588a126069536a70994999aa900156326906975695424742085752831743424227383730a4185796323a058791998917,0x58a13a4a6174322127a1176545609992234152980055a6137a409a7a88a506a33720604043534650146644976149987219aa92a142228a283488aa059383669a266059a86583a09078870100072014,0xa23873275aa70553967702a8834a9a97611014261a604724965551542112800309aa679981723594852835092523779638a651962a3a2a2a736384343074a81a96497aa63811448a7a950a28601151,0x6a95837812800a346473a8446199a6900423012339a316584a212aa480a9529885517097a185525a06314a292317752866a7098a97258315841164574392982415080705a1008494305365773a8a07,0x1584617254537647048150296693154033197005749a2aa796529371556857928a088228131930a5749348269a76a0995a681620a0611429a19885a052112280990387868708073077545446a84a64]
def t1 (a:Fin 8) (j:ZMod 315) : ZMod 11 := label 4 (data1 a) j
def W1 (a:Fin 8) : ℤ := ([1014086669296581983060985344629399319742691968023730, 5713279708618521228656867984405994539101183738587025, 3479535560125231916305934444402186933615959331699535, 1667397273932740219894214365989178447922560390757750, 414258273328246956969098982900657395266528874896965, 399355730072734254566213502862026881058386574779200, 8904345275484451975515634082557084904625142386413295, 17879912594720451044701273132537343362089952282590]:List ℤ)[a.val]!
theorem sym1 (a:Fin 8) (j:ZMod 315) : t1 a (-j)=t1 a j := by simp [t1,label,distance_reflect]
theorem nonneg1 : ∀ a:Fin 8,0≤W1 a := by decide +kernel
theorem fibre1_3 (a:Fin 8) (j:ZMod 315) :
    ∑ l:Fin 3,t1 a (j+(l:ℕ) • (105:ZMod 315))=0 := by
  apply CyclePilotCorePacked.fibre_from_period_raw (N:=315) (Q:=11) 4 (data1 a) 3 (by decide) (by decide)
  have h : ∀ a:Fin 8,∀ j:Fin (315/3),rawFibre 315 11 4 (data1 a) 3 j.val%11=0 := by decide +kernel
  exact h a
theorem fibre1_5 (a:Fin 8) (j:ZMod 315) :
    ∑ l:Fin 5,t1 a (j+(l:ℕ) • (63:ZMod 315))=0 := by
  apply CyclePilotCorePacked.fibre_from_period_raw (N:=315) (Q:=11) 4 (data1 a) 5 (by decide) (by decide)
  have h : ∀ a:Fin 8,∀ j:Fin (315/5),rawFibre 315 11 4 (data1 a) 5 j.val%11=0 := by decide +kernel
  exact h a
theorem fibre1_7 (a:Fin 8) (j:ZMod 315) :
    ∑ l:Fin 7,t1 a (j+(l:ℕ) • (45:ZMod 315))=0 := by
  apply CyclePilotCorePacked.fibre_from_period_raw (N:=315) (Q:=11) 4 (data1 a) 7 (by decide) (by decide)
  have h : ∀ a:Fin 8,∀ j:Fin (315/7),rawFibre 315 11 4 (data1 a) 7 j.val%11=0 := by decide +kernel
  exact h a
theorem fibres1 (a:Fin 8) (p:ℕ) (hp:p.Prime) (hd:p∣315) (j:ZMod 315) :
    ∑ l:Fin p,t1 a (j+(l:ℕ) • ((315/p:ℕ):ZMod 315))=0 := by
  have hle:=Nat.le_of_dvd (by decide : 0<315) hd
  have hp2:=hp.two_le
  have he:p=3 ∨ p=5 ∨ p=7 := by
    interval_cases p <;> revert hp hd <;> decide
  rcases he with rfl|rfl|rfl
  · exact fibre1_3 a j
  · exact fibre1_5 a j
  · exact fibre1_7 a j
def FD1 := weightedPunct (scalarKernel id) t1 W1
def FS1 := weightedPunct (scalarKernel Neg.neg) t1 W1
def μ1 : ℝ := ((∑ a,W1 a:ℤ):ℝ)/43591882943856442000817417774448910122168216232390070
def R1 : Raw 315 (TwirlIndex 315 (Fin 8) (NonzeroScalar 11)) μ1
    (fun h=>(orbitSum FD1 h:ℂ)/((43591882943856442000817417774448910122168216232390070:ℂ)*Fintype.card (UnitIndex 315)*10))
    (fun h=>(orbitSum FS1 h:ℂ)/((43591882943856442000817417774448910122168216232390070:ℂ)*Fintype.card (UnitIndex 315)*10)) := by
  apply fromTwirl (by decide) (by decide) scalarCoeff t1 W1 43591882943856442000817417774448910122168216232390070 10 (by decide) (by decide) (scalarKernel id) (scalarKernel Neg.neg) _ _ sym1 fibres1 nonneg1
  · intro x y
    rw [scalar_spec (by decide : 1<11)]
    simp [scalarKernel,sub_eq_zero]
  · intro x y
    rw [scalar_spec (by decide : 1<11)]
    simp [scalarKernel,add_eq_zero_iff_eq_neg]
instance : Nonempty (NonzeroScalar 13) := ⟨⟨1,by decide⟩⟩
def data2 : Fin 5→ℕ := ![0x8b1433ca597424b22c75a2b983715c0508b1568c476ab972a4a7c648110003524bb994154577c92693cb536c129b68751b02a7a8a872208157cc15b69a205b031944397639018cb735420246a21c02,0x29b5cbc722aa933098c4839ba6077ac4156a1b692a9829570418b5772902765a19c4004229655c5161b7c53802530776686010cb29638028b5599475b4ab46361a6871b80a633cb88a6cc428ab2504,0xa289067509b2ab360bc13a947c3100c0c2918c377564a80467370914928157b5575c49376743278c12959078cb3b28161ba086ba355a43952c90004bc6257113ab7899686b2000751812883456aac,0xc4bb83b1765c7c179a20b42b91b3849a8940370a6a06961641a1cc739081c53a1a6b3c15292b64009462823341b5aa2c70c4a8a177857863cc8649915008b775b8c26cb273c81787666a2564709902,0x9482097466b3baa8201672b5c9257976655b3874214630a3661b9288670cb7c16ac72c27720c03cbaba3a3c4b97a25386529826a31cc958441cc506990904985a46c5656501638b7c5ba0c1331c408]
def t2 (a:Fin 5) (j:ZMod 315) : ZMod 13 := label 4 (data2 a) j
def W2 (a:Fin 5) : ℤ := ([5054268801276122891577479492343832149955331885536980, 1318213685513140158137189545692045708043925812556988, 789315835107962277492433950136220663141113741546782, 6824471893481033550768560547799918680423571541831772, 43885621160686349248792930799307819109094844582714]:List ℤ)[a.val]!
theorem sym2 (a:Fin 5) (j:ZMod 315) : t2 a (-j)=t2 a j := by simp [t2,label,distance_reflect]
theorem nonneg2 : ∀ a:Fin 5,0≤W2 a := by decide +kernel
theorem fibre2_3 (a:Fin 5) (j:ZMod 315) :
    ∑ l:Fin 3,t2 a (j+(l:ℕ) • (105:ZMod 315))=0 := by
  apply CyclePilotCorePacked.fibre_from_period_raw (N:=315) (Q:=13) 4 (data2 a) 3 (by decide) (by decide)
  have h : ∀ a:Fin 5,∀ j:Fin (315/3),rawFibre 315 13 4 (data2 a) 3 j.val%13=0 := by decide +kernel
  exact h a
theorem fibre2_5 (a:Fin 5) (j:ZMod 315) :
    ∑ l:Fin 5,t2 a (j+(l:ℕ) • (63:ZMod 315))=0 := by
  apply CyclePilotCorePacked.fibre_from_period_raw (N:=315) (Q:=13) 4 (data2 a) 5 (by decide) (by decide)
  have h : ∀ a:Fin 5,∀ j:Fin (315/5),rawFibre 315 13 4 (data2 a) 5 j.val%13=0 := by decide +kernel
  exact h a
theorem fibre2_7 (a:Fin 5) (j:ZMod 315) :
    ∑ l:Fin 7,t2 a (j+(l:ℕ) • (45:ZMod 315))=0 := by
  apply CyclePilotCorePacked.fibre_from_period_raw (N:=315) (Q:=13) 4 (data2 a) 7 (by decide) (by decide)
  have h : ∀ a:Fin 5,∀ j:Fin (315/7),rawFibre 315 13 4 (data2 a) 7 j.val%13=0 := by decide +kernel
  exact h a
theorem fibres2 (a:Fin 5) (p:ℕ) (hp:p.Prime) (hd:p∣315) (j:ZMod 315) :
    ∑ l:Fin p,t2 a (j+(l:ℕ) • ((315/p:ℕ):ZMod 315))=0 := by
  have hle:=Nat.le_of_dvd (by decide : 0<315) hd
  have hp2:=hp.two_le
  have he:p=3 ∨ p=5 ∨ p=7 := by
    interval_cases p <;> revert hp hd <;> decide
  rcases he with rfl|rfl|rfl
  · exact fibre2_3 a j
  · exact fibre2_5 a j
  · exact fibre2_7 a j
def FD2 := weightedPunct (scalarKernel id) t2 W2
def FS2 := weightedPunct (scalarKernel Neg.neg) t2 W2
def μ2 : ℝ := ((∑ a,W2 a:ℤ):ℝ)/43591882943856442000817417774448910122168216232390070
def R2 : Raw 315 (TwirlIndex 315 (Fin 5) (NonzeroScalar 13)) μ2
    (fun h=>(orbitSum FD2 h:ℂ)/((43591882943856442000817417774448910122168216232390070:ℂ)*Fintype.card (UnitIndex 315)*12))
    (fun h=>(orbitSum FS2 h:ℂ)/((43591882943856442000817417774448910122168216232390070:ℂ)*Fintype.card (UnitIndex 315)*12)) := by
  apply fromTwirl (by decide) (by decide) scalarCoeff t2 W2 43591882943856442000817417774448910122168216232390070 12 (by decide) (by decide) (scalarKernel id) (scalarKernel Neg.neg) _ _ sym2 fibres2 nonneg2
  · intro x y
    rw [scalar_spec (by decide : 1<13)]
    simp [scalarKernel,sub_eq_zero]
  · intro x y
    rw [scalar_spec (by decide : 1<13)]
    simp [scalarKernel,add_eq_zero_iff_eq_neg]
def J (i:Fin 3) : Type :=
  match i.val with
  | 0 => TwirlIndex 315 (Fin 11) (Fin 2)
  | 1 => TwirlIndex 315 (Fin 8) (NonzeroScalar 11)
  | _ => TwirlIndex 315 (Fin 5) (NonzeroScalar 13)
instance (i:Fin 3) : Fintype (J i) := by
  refine Fin.cases ?_ (fun j=>?_) i
  · change Fintype (TwirlIndex 315 (Fin 11) (Fin 2)); infer_instance
  · refine Fin.cases ?_ (fun j=>?_) j
    · change Fintype (TwirlIndex 315 (Fin 8) (NonzeroScalar 11)); infer_instance
    · refine Fin.cases ?_ (fun j=>?_) j
      · change Fintype (TwirlIndex 315 (Fin 5) (NonzeroScalar 13)); infer_instance
      · exact Fin.elim0 j
def μ (i:Fin 3) : ℝ :=
  match i.val with
  | 0 => μ0
  | 1 => μ1
  | _ => μ2
def D (i:Fin 3) : ZMod 315→ℤ :=
  match i.val with
  | 0 => FD0
  | 1 => FD1
  | _ => FD2
def S (i:Fin 3) : ZMod 315→ℤ :=
  match i.val with
  | 0 => FS0
  | 1 => FS1
  | _ => FS2
def scale (i:Fin 3) : ℤ :=
  match i.val with
  | 0 => 2
  | 1 => 10
  | _ => 12
def c (i:Fin 3) : ℤ :=
  match i.val with
  | 0 => 30
  | 1 => 6
  | _ => 5
def R (i:Fin 3) : Raw 315 (J i) (μ i)
    (fun h=>(orbitSum (D i) h:ℂ)/((43591882943856442000817417774448910122168216232390070:ℂ)*Fintype.card (UnitIndex 315)*(scale i:ℂ)))
    (fun h=>(orbitSum (S i) h:ℂ)/((43591882943856442000817417774448910122168216232390070:ℂ)*Fintype.card (UnitIndex 315)*(scale i:ℂ))) := by
  refine Fin.cases ?_ (fun j=>?_) i
  · change Raw 315 (TwirlIndex 315 (Fin 11) (Fin 2)) μ0 (fun h=>(orbitSum FD0 h:ℂ)/((43591882943856442000817417774448910122168216232390070:ℂ)*Fintype.card (UnitIndex 315)*2)) (fun h=>(orbitSum FS0 h:ℂ)/((43591882943856442000817417774448910122168216232390070:ℂ)*Fintype.card (UnitIndex 315)*2)); exact R0
  · refine Fin.cases ?_ (fun j=>?_) j
    · change Raw 315 (TwirlIndex 315 (Fin 8) (NonzeroScalar 11)) μ1 (fun h=>(orbitSum FD1 h:ℂ)/((43591882943856442000817417774448910122168216232390070:ℂ)*Fintype.card (UnitIndex 315)*10)) (fun h=>(orbitSum FS1 h:ℂ)/((43591882943856442000817417774448910122168216232390070:ℂ)*Fintype.card (UnitIndex 315)*10)); exact R1
    · refine Fin.cases ?_ (fun j=>?_) j
      · change Raw 315 (TwirlIndex 315 (Fin 5) (NonzeroScalar 13)) μ2 (fun h=>(orbitSum FD2 h:ℂ)/((43591882943856442000817417774448910122168216232390070:ℂ)*Fintype.card (UnitIndex 315)*12)) (fun h=>(orbitSum FS2 h:ℂ)/((43591882943856442000817417774448910122168216232390070:ℂ)*Fintype.card (UnitIndex 315)*12)); exact R2
      · exact Fin.elim0 j
theorem mass : ∑ i,μ i=1 := by
  have hsum : ∀ i:Fin 3,μ i=(([7951588703864267787579311326798519336800635188894744, 21610138403453228986013649980879065764694543217440090, 14030155836538945227224456466771325020673037826055236]:List ℤ)[i.val]!:ℝ)/43591882943856442000817417774448910122168216232390070 := by
    intro i; fin_cases i
    · change μ0=(7951588703864267787579311326798519336800635188894744:ℝ)/43591882943856442000817417774448910122168216232390070
      unfold μ0
      rw [show (∑ a,W0 a)=7951588703864267787579311326798519336800635188894744 by decide +kernel]
      norm_num
    · change μ1=(21610138403453228986013649980879065764694543217440090:ℝ)/43591882943856442000817417774448910122168216232390070
      unfold μ1
      rw [show (∑ a,W1 a)=21610138403453228986013649980879065764694543217440090 by decide +kernel]
      norm_num
    · change μ2=(14030155836538945227224456466771325020673037826055236:ℝ)/43591882943856442000817417774448910122168216232390070
      unfold μ2
      rw [show (∑ a,W2 a)=14030155836538945227224456466771325020673037826055236 by decide +kernel]
      norm_num
  simp_rw [hsum,Fin.sum_univ_succ]
  norm_num
theorem scalePos : ∀ i,0<scale i := by decide
theorem scaleC : ∀ i,c i*scale i=60 := by decide
end WheelPuncturedSeed315
