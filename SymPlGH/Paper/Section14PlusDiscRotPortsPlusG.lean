module

public import SymPlGH.Paper.Section14PlusDiscRotPortsPlusS
public import SymPlGH.Paper.Section14PlusDiscFamilyFrontRun
public import SymPlGH.Paper.Section14PlusDiscFamilyFrontHist

/-!
# The port half at the actual paired disc of a map of a rotated form (Section 14.10, Lemma 14.47)

After later insertions of cups, the part of the disc of a map of a rotated form before the final pairing is an actual
disc `Gf`, which need not keep the shape of `rotMidDisc`. The disc of the map of the form stays a contiguous segment of
its target (`FrontSeg`, from the insertion history by `DiscInsE.project_front`), read through the index map `τ` of the
insertions inside it. The middle block of the target of `Gf` is then the target of that segment
(`FrontSeg.get_fst_on`), and the port half follows from `rotPortsHalf_of_groupedS` (`rotPortsHalf_plusTG`).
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
  {o i vb oD iD vbD vbJ : ℕ} {l lD lJ : H} {G J : CExpr P.R.signature}
  {Lw ps rest rs : List (ℕ × Bool)}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram ws
local notation "𝐊" => plusKinds Cat ws
local notation "𝐅" δ:arg => flatten Cat ws (Disc.term 𝐊 δ)
local notation "𝐒" => Cat.idPorts ws Lw
local notation "𝐔" => Cat.cupPorts ws (dualPorts ps)
local notation "𝐏" => Cat.idPorts ws ps
local notation "𝐐" => Cat.idPorts ws (dualPorts ps)
local notation "𝐀" => CExpr.tensor 𝐒 𝐔
local notation "𝐁" => CExpr.tensor G 𝐏
local notation "𝐂" => CExpr.tensor 𝐐 (.tensor J 𝐏)
local notation "𝐙" => CExpr.tensor (Cat.capPorts ws ps) (Cat.idPorts ws (rest ++ ps))
local notation "𝐄" => Cat.rotMapE ws J G Lw ps rest
local notation "𝐪𝐬" => Section14Composite.leafPorts Cat ws (Cat.pws ws ps)
local notation "𝐨𝐁" => o + leafCount 𝐀
local notation "𝐨𝐂" => o + leafCount 𝐀 + leafCount 𝐁
local notation "𝐨𝐙" => o + leafCount 𝐀 + leafCount 𝐁 + leafCount 𝐂
local notation "𝐯𝐂" => vb + nVars 𝐀 + nVars 𝐁
local notation "𝐬" => (runTgt 𝐖 𝐒 o).length
local notation "𝐧" => (portLens 𝐖 ps).sum
local notation "𝐦" => (runTgt 𝐖 J (𝐨𝐂 + leafCount 𝐐)).length
local notation "𝐰" => WireMove T code act inProgram outP X 𝐖 passes 1 cD yD
local notation "𝐭" => topCL code act inProgram outP

variable {σ τ : ℕ → ℕ} {Gf FJ : Disc Letter (Section14Composite.Piece P)} {pJ : List Step} {iJ : ℕ}

local notation "𝐆" => 𝐅 Gf
local notation "𝐃" => CExpr.comp 𝐆 (.tensor (Cat.idPorts ws []) (.tensor (Cat.capPorts ws 𝐪𝐬) (Cat.idPorts ws rs)))
local notation "𝐨" => oD + leafCount 𝐆 + 1
local notation "𝐬𝐢" => tensorσ (2 * 𝐧) (2 * 𝐧) id σ

/-- **The port half at the actual paired disc of a map of a rotated form**: the part before the final pairing is an
actual disc `Gf`, valid and with the densities of its parts, in which the disc of the map of the form is the segment
`FJ` at the path `pJ` and the offset `iJ` of the target, read through `τ` as `σ` reads the target of `Gf` (`heq`); the
map of the form is simulated by `FJ` through `τ`. The reads of the entries of the cups, of the identities of the ports
and of the dual ports, of the caps and of the final identities (through `σ`), the arms of the wraps and the outer
blocks of the target of `Gf` are the inputs. -/
theorem rotPortsHalf_plusTG
    (ht : PosAt cT 𝐄 o i vb)
    (hp : PosAtL outP 1 cD 𝐃 oD iD vbD lD)
    (hvF : Gf.Valid 𝐊) (hdF : PartsDen Cat ws (Gf.term 𝐊))
    (hseg : FrontSeg 𝐊 Gf pJ FJ iJ) (heq : ∀ j < 𝐦, 𝐬𝐢 (𝐧 + j) = iJ + τ j)
    (hJ : NodeSimS T code act inProgram outP X 𝐖 passes lm U cT cD yT yD
      τ J (𝐅 FJ) (𝐨𝐂 + leafCount 𝐐) (compressedBase 𝐆 pJ oD) (𝐯𝐂 + nVars 𝐐) vbJ (permLift (outP 𝐏) l) lJ)
    (htop : 𝐭 𝐄 ((yT.drop vb).take (nVars 𝐄)) l = 𝐭 𝐃 ((yD.drop vbD).take (nVars 𝐃)) lD)
    (hact : ∀ t, act t 1 = 1) (hocc : Occless G) (hW : Cat.WordsListed ws)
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
      lm x = (𝐨 + capSlotBase Cat ws 𝐪𝐬 j, 0))
    (hid : ∀ (x : ℕ × ℕ) j, 𝐨𝐙 + leafCount (Cat.capPorts ws ps) ≤ x.1 →
      identsLetter (portLens 𝐖 (rest ++ ps)) (x.1 - (𝐨𝐙 + leafCount (Cat.capPorts ws ps))) x.2 = some j →
      U x → ((runTgt 𝐖 𝐃 oD)[σ j]?).map Prod.fst = some (lm x))
    (hw : ∀ j < 𝐧, 𝐰 (key j) (left j)
      (armMove T code act inProgram outP X 𝐖 𝐐 (.tensor J 𝐏) l yT 𝐯𝐂 j))
    (hleft : ∀ j < 𝐧, ((runTgt 𝐖 𝐆 oD).map Prod.fst)[j]? = some (left j))
    (hright : ∀ j < 𝐧, ∃ z, ((runTgt 𝐖 𝐆 oD).map Prod.fst)[𝐬𝐢 (𝐧 + 𝐦 + j)]? = some z ∧
      𝐰 (key (𝐧 - 1 - j)) z 1)
    (hr : ∀ r ∈ rs, (portWordAt 𝐖 r).length = 1)
    (hts : ∀ j < (portLens 𝐖 (rest ++ ps)).sum, σ j < rs.length) :
    RotPortsHalfS T code act inProgram outP X 𝐖 passes lm U cT cD yT yD
      𝐒 𝐔 G 𝐏 𝐐 J 𝐏 𝐙 𝐃 o vb oD vbD l lD σ := by
  have hmid : ∀ j < 𝐦, ∀ z, ((runTgt 𝐖 (𝐅 FJ) (compressedBase 𝐆 pJ oD))[τ j]?).map Prod.fst = some z →
      ((runTgt 𝐖 𝐆 oD).map Prod.fst)[𝐬𝐢 (𝐧 + j)]? = some z :=
    hseg.get_fst_on hvF hdF oD heq
  have hpair := hp.wireBands (T := T) (code := code) (act := act) (inProgram := inProgram) (X := X) (ws := 𝐖)
    (passes := passes) (y := yD)
  exact rotPortsHalf_of_groupedS ht hJ htop hact hocc hin hout key left hcup hG₁ hG₂ hP₁ hQ hP hc hid hw hleft
    hmid hright hpair (portWordAt_leafPorts_length Cat ws (pws_listedW Cat ws hW ps)) hr
    (length_leafPorts_pws Cat ws ps) hts

end SymPlGH.Paper.Section14Record
