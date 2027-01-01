module

public import SymPlGH.Paper.Section14PlusDiscFamilyEntTarget
public import SymPlGH.Paper.Section14PlusDiscFamilyRotKeys

/-! # Typed identity letters on the left arms of rotation wraps -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Decision.Even.Exist

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H}
  {c : CExpr P.R.signature} {ρ l : H} {o i v j : ℕ} {w : Word} {a : Fin RT.letters}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐖" => Cat.plusProgram ws
local notation "𝐢" => inPC T P.X 𝐖
local notation "𝐨" => outPC T P.X 𝐖
local notation "𝐄" => LeafEntry T 𝐢 𝐨 P.X 𝐖 ρ c 0
local notation "𝐈𝐝" w:arg => Cat.idPorts ws (Section14Composite.leafPorts Cat ws w)

/-- The identity on the leaf ports preserves the actual typed letter at each position. -/
theorem idSlot_entry (hw : Cat.Listed w)
    (hp : PosAtL 𝐨 ρ c (𝐈𝐝 w) o i v l)
    (ha : (T.word (w.map P.X.letterOf) (leftLift T.σ (w.map P.X.letterOf) l))[j]? = some a) :
    𝐄 (o + j, 0) a := by
  have hj : j < w.length := by
    simpa only [LiftedLetters.length_word, List.length_map] using (List.getElem?_eq_some_iff.mp ha).1
  apply posAtL_typed_target hp (bandIds_out Cat ws P.X w hw) _ ha
  rw [← rotPos_ends, wireIdent_src Cat ws _ (bandIds_single Cat ws w hw) o j
    (by simpa [Section14Composite.leafPorts] using hj)]
  rfl

variable {q : ℕ × Bool} {oR oL : Option (RotSide P)}
  {Δ : Disc Letter (Section14Composite.Piece P)}

local notation "𝐊" => plusKinds Cat ws
local notation "𝐅" δ:arg => flatten Cat ws (Disc.term 𝐊 δ)
local notation "𝐘" => Cat.pws ws [q]
local notation "𝐮" => (portWordAt 𝐖 q).map P.X.letterOf
local notation "𝐀" => 𝐈𝐝 𝐘
local notation "𝐃" => 𝐈𝐝 (dualStr 𝐊 𝐘)
local notation "𝐩" => rotSideColours Cat oR ++ rotSideColours Cat oL
local notation "𝐂" => CExpr.tensor (𝐈𝐝 (𝐩)) (Cat.cupPorts ws (Section14Composite.leafPorts Cat ws 𝐘))
local notation "𝐈" => CExpr.tensor (flatten Cat ws (rotChi Cat ws oR oL q)) (𝐃)
local notation "𝐑" δ:arg => CExpr.tensor (𝐅 δ) (𝐃)
local notation "𝐥" δ:arg => permLift (𝐨 (𝐑 δ)) l

/-- The local identity of a wrap by one port, at its own right lift. -/
theorem rotLeftSlot_entry (hW : Cat.WordsListed ws)
    (hp : PosAtL 𝐨 ρ c (𝐀) o i v l)
    (ha : (T.word 𝐮 (leftLift T.σ 𝐮 l))[j]? = some a) : 𝐄 (o + j, 0) a := by
  have hy : 𝐘 = portWordAt 𝐖 q := by simp [PlusCatalogue.pws]
  rw [hy] at hp
  exact idSlot_entry (PlusCatalogue.portWordAt_listed hW q) hp ha

/-- Descend from the wrap to its left identity, passing the child and right identity. -/
theorem rotWrapLeftSlot_entry (hW : Cat.WordsListed ws)
    (hp : PosAtL 𝐨 ρ c (𝐅 (rotWrap Cat ws oR oL q Δ)) o i v l)
    (ha : (T.word 𝐮 (leftLift T.σ 𝐮 (𝐥 Δ)))[j]? = some a) :
    𝐄 (o + leafCount 𝐂 + leafCount 𝐈 + j, 0) a := by
  change PosAtL 𝐨 ρ c (.comp 𝐂 (.comp 𝐈 (.tensor 𝐀 (𝐑 Δ)))) o i v l at hp
  exact rotLeftSlot_entry hW hp.compR.compR.tens_l ha

variable {ss : List (Option (RotSide P) × Option (RotSide P))}
  {dJ : Disc Letter (Section14Composite.Piece P)} {c₁ : List Item}
  {pre suf : List (ℕ × Bool)}
local notation "𝐐" => rotPorts Cat ws c₁
local notation "𝐁" => rotEdgeInside Cat ws oR oL ss pre suf dJ
local notation "𝐛" => rotEdgeBase Cat ws oR oL ss 𝐐 dJ pre o

/-- The leaf at the concrete left-arm image of an active position. -/
theorem rotLeftImage_entry (c₂ : List Item) (hW : Cat.WordsListed ws)
    (hs : 𝐐 = pre ++ q :: suf)
    (hp : PosAtL 𝐨 ρ c (𝐅 (rotWrap Cat ws oR oL q 𝐁)) 𝐛 i v l)
    (ha : (T.word 𝐮 (leftLift T.σ 𝐮 (𝐥 𝐁)))[j]? = some a) :
    𝐄 (rotLeftImage Cat ws oR oL ss dJ c₁ c₂ o ((Cat.pws ws pre).length + j)) a := by
  have hj : j < (portWordAt 𝐖 q).length := by
    simpa only [LiftedLetters.length_word, List.length_map] using (List.getElem?_eq_some_iff.mp ha).1
  rw [(rotImages_split Cat ws oR oL ss dJ c₁ c₂ o hW hs j hj).2]
  exact rotWrapLeftSlot_entry hW hp ha


end SymPlGH.Paper.Section14Record
