module

public import SymPlGH.Paper.Section14PlusDiscRotHalves
public import SymPlGH.Paper.Section14PlusDiscFamilyRotFirst
public import SymPlGH.Paper.Section14PlusDiscFamilyRotSecond
public import SymPlGH.Paper.Section14PlusDiscFamilyRotThird
public import SymPlGH.Paper.Section14PlusDiscFamilyCapGroupSide
public import SymPlGH.Paper.Section14RecordPlusRunsSimRotMap

/-!
# The port half of the map of a rotated form (Lemma 14.47)

The cup and two identity lists are read by the common key. The dual
identities are read by the left output of the corresponding wrap.
At the last band the child's target steps and the two lists of wrap
outputs feed the pairing. Its last identities supply the target clause.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}
  {RT : RecordDatum P.L} {H : Type} [Group H]
  {T : LiftedLetters RT P.R.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr P.R.signature → H} {X : CompressedExpansion P.R.signature}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {lm : ℕ × ℕ → ℕ × ℕ} {U : ℕ × ℕ → Prop}
  {cT cD : CExpr P.R.signature} {yT yD : List (Fin d)}
  {o i vb oD vbD oJ vbJ : ℕ} {l lD lJ : H} {G J dJ F : CExpr P.R.signature}
  {Lw ps rest qs rs : List (ℕ × Bool)}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram ws
local notation "𝐒" => Cat.idPorts ws Lw
local notation "𝐔" => Cat.cupPorts ws (dualPorts ps)
local notation "𝐏" => Cat.idPorts ws ps
local notation "𝐐" => Cat.idPorts ws (dualPorts ps)
local notation "𝐀" => CExpr.tensor 𝐒 𝐔
local notation "𝐁" => CExpr.tensor G 𝐏
local notation "𝐂" => CExpr.tensor 𝐐 (.tensor J 𝐏)
local notation "𝐙" => CExpr.tensor (Cat.capPorts ws ps) (Cat.idPorts ws (rest ++ ps))
local notation "𝐄" => Cat.rotMapE ws J G Lw ps rest
local notation "𝐃" => CExpr.comp F (.tensor (Cat.idPorts ws [])
    (.tensor (Cat.capPorts ws qs) (Cat.idPorts ws rs)))
local notation "𝐨𝐁" => o + leafCount 𝐀
local notation "𝐨𝐂" => o + leafCount 𝐀 + leafCount 𝐁
local notation "𝐨𝐙" => o + leafCount 𝐀 + leafCount 𝐁 + leafCount 𝐂
local notation "𝐯𝐂" => vb + nVars 𝐀 + nVars 𝐁
local notation "𝐨" => oD + leafCount F + 1
local notation "𝐬" => (runTgt 𝐖 𝐒 o).length
local notation "𝐧" => (portLens 𝐖 ps).sum
local notation "𝐦" => (runTgt 𝐖 J (𝐨𝐂 + leafCount 𝐐)).length
local notation "𝐰" => WireMove T code act inProgram outP X 𝐖 passes 1 cD yD
local notation "𝐭" => topCL code act inProgram outP

/-- The whole port half. All image hypotheses are restricted to the letters of U. -/
theorem rotPortsHalf_of_grouped
    (ht : PosAt cT 𝐄 o i vb)
    (hJ : NodeSim T code act inProgram outP X 𝐖 passes lm U cT cD yT yD
      J dJ (𝐨𝐂 + leafCount 𝐐) oJ (𝐯𝐂 + nVars 𝐐) vbJ (permLift (outP 𝐏) l) lJ)
    (htop : 𝐭 𝐄 ((yT.drop vb).take (nVars 𝐄)) l = 𝐭 𝐃 ((yD.drop vbD).take (nVars 𝐃)) lD)
    (hact : ∀ t, act t 1 = 1) (hocc : Occless G)
    (hin : (runSrc 𝐖 G 𝐨𝐁).length = 𝐬 + 𝐧)
    (hout : (runTgt 𝐖 G 𝐨𝐁).length = 𝐧 + (runSrc 𝐖 J (𝐨𝐂 + leafCount 𝐐)).length)
    (key left : ℕ → ℕ × ℕ)
    (hcup : ∀ x j, cupGroupIndex (cupGroupLens 𝐖 (dualPorts ps)) (o + leafCount 𝐒) x = some j →
      U x → lm x = key j)
    (hG₁ : ∀ j x, j < 𝐧 → ((runSrc 𝐖 G 𝐨𝐁).map Prod.fst)[𝐬 + j]? = some x → U x → lm x = key j)
    (hG₂ : ∀ j < 𝐧, ∀ x, ((runTgt 𝐖 G 𝐨𝐁).map Prod.fst)[j]? = some x → U x → lm x = key j)
    (hP₁ : ∀ (x : ℕ × ℕ) j, 𝐨𝐁 + leafCount G ≤ x.1 →
      identsLetter (portLens 𝐖 ps) (x.1 - (𝐨𝐁 + leafCount G)) x.2 = some j →
      U x → lm x = key (𝐧 - 1 - j))
    (hQ : ∀ (x : ℕ × ℕ) j, 𝐨𝐂 ≤ x.1 →
      identsLetter (portLens 𝐖 (dualPorts ps)) (x.1 - 𝐨𝐂) x.2 = some j → U x → lm x = left j)
    (hP : ∀ (x : ℕ × ℕ) j, 𝐨𝐂 + leafCount 𝐐 + leafCount J ≤ x.1 →
      identsLetter (portLens 𝐖 ps) (x.1 - (𝐨𝐂 + leafCount 𝐐 + leafCount J)) x.2 = some j →
      U x → lm x = key (𝐧 - 1 - j))
    (hc : ∀ x j, capGroupIndex (portLens 𝐖 ps) 𝐨𝐙 x = some j → U x →
      lm x = (𝐨 + capSlotBase Cat ws qs j, 0))
    (hid : ∀ (x : ℕ × ℕ) j, 𝐨𝐙 + leafCount (Cat.capPorts ws ps) ≤ x.1 →
      identsLetter (portLens 𝐖 (rest ++ ps)) (x.1 - (𝐨𝐙 + leafCount (Cat.capPorts ws ps))) x.2 = some j →
      U x → lm x = (𝐨 + leafCount (Cat.capPorts ws qs) + j, 0))
    (hw : ∀ j < 𝐧, 𝐰 (key j) (left j)
      (armMove T code act inProgram outP X 𝐖 𝐐 (.tensor J 𝐏) l yT 𝐯𝐂 j))
    (hleft : ∀ j < 𝐧, ((runTgt 𝐖 F oD).map Prod.fst)[j]? = some (left j))
    (hmid : ∀ j z, ((runTgt 𝐖 dJ oJ)[j]?).map Prod.fst = some z →
      ((runTgt 𝐖 F oD).map Prod.fst)[𝐧 + j]? = some z)
    (hright : ∀ j < 𝐧, ∃ z, ((runTgt 𝐖 F oD).map Prod.fst)[𝐧 + 𝐦 + j]? = some z ∧
      𝐰 (key (𝐧 - 1 - j)) z 1)
    (hpair : WireBands T code act inProgram outP X 𝐖 passes 1 cD yD lD 𝐃 oD vbD)
    (hp : ∀ p ∈ qs, (portWordAt 𝐖 p).length = 1)
    (hr : ∀ r ∈ rs, (portWordAt 𝐖 r).length = 1)
    (hn : qs.length = 𝐧) (hts : rs.length = (portLens 𝐖 (rest ++ ps)).sum) :
    RotPortsHalf T code act inProgram outP X 𝐖 passes lm U cT cD yT yD
      𝐒 𝐔 G 𝐏 𝐐 J 𝐏 𝐙 𝐃 o vb oD vbD l lD := by
  unfold PlusCatalogue.rotMapE at ht
  refine ⟨.wireCups ht.compL.tens_r hact key hcup, .wireIds ht.compR.compL.tens_r,
    .wireIds ht.compR.compR.compL.tens_l, .wireIds ht.compR.compR.compL.tens_r.tens_r,
    .wireCapTensor ht.compR.compR.compR hact (fun j => (𝐨 + capSlotBase Cat ws qs j, 0)) hc,
    ?_, ?_, ?_, ?_, htop⟩
  · exact rotPorts_band1_grouped hact hocc key hin hcup hP₁ hG₁
  · exact rotPorts_band2 Cat ws ps key left hact hout hQ hP₁ hP hG₂ hw
  · exact rotPorts_band3_grouped hpair hact hp hr hn hts hc hid
      (rotThird_input hJ key left hQ hP hleft hmid hright)
  · intro k x hx hu
    simp only [runTgt, runTgt_capPorts Cat ws, List.nil_append] at hx
    exact rotThird_tgt F hr hts hid k x hx hu


end SymPlGH.Paper.Section14Record
