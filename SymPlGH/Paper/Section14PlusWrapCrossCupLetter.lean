module

public import SymPlGH.Paper.Section14PlusWrapRightTrans
public import SymPlGH.Paper.Section14PlusCrossChiShape

/-!
# The letter of `D⁺` at the cup of a letter of a crossing wrap (Lemma 14.36, Lemma 14.51)

At an entry of the list at the root with seams whose disc is a crossing wrap `.wrap p Y χ d` (`PlusCrossChiShape`)
with the key `(Y_n, o)`, the letter `j` of the node `Y_n` at its occurrence `o` is the letter of `D⁺` at the cup of the
letter `i` of the string, `i = j` or `i = |Y| - 1 - j` where the occurrence is reversed: the map of letters sends it to
the letter `2 i` of the cup of the wrap, which stands after the identities of the port `p`, and it is a letter of a cup
of a node of the program with the letter `Y[i]` (`PlusWrapCrossCupLetter`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
  SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs
open SymPlGH.Record.Direct.CompileProg (NB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)

set_option quotPrecheck false
set_option hygiene false

local notation "𝐂" => concreteCat X
local notation "𝐊" => recordKit X Cp.tagPeriod
local notation "𝔻" => Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))
local notation "𝐋'" x => plusRunList' X H.concrete (plusSeamCands X) x
local notation "𝐁𝐨" => Record.occOf (concreteCat X) (recordKit X Cp.tagPeriod) r o
local notation "𝐭𝐰𝐬" => Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r
/-- The flattened term of the disc of the root. -/
local notation "𝐜𝐑" => flatten (concreteCat X) r.program (Disc.term (plusKinds (concreteCat X) r.program) tD.Δ)
/-- The map of letters of `D⁺` to the flattened term of the disc of the root. -/
local notation "𝐥𝐦" => Record.letterMapD' (concreteCat X) (recordKit X Cp.tagPeriod) r
  (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (plusSeamCands X)
  (Record.c1Ext (concreteCat X) (recordKit X Cp.tagPeriod) r (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
    (plusSeamCands X)) (extMapAll (fun _ _ _ _ _ => none) (fun _ _ _ _ _ => none) (fun _ _ _ _ _ => none)) (𝐜𝐑)

/-- **The letter of the node of the key of a crossing wrap is the letter of `D⁺` at the cup of its letter**: at every
outcome of the run, with the disc with seams `tD` of the root, at every entry of the list at the root with seams whose
disc is a crossing wrap `.wrap p Yw χ d` (`PlusCrossChiShape`) with the key `(Yn, o)`, the letter `j` of the node `Yn`
at the occurrence `o` is sent by the map of letters to the letter `2 i` of the cup of the wrap, at the leaf
`leafCount (idPorts p) + 2 i` after the position of the entry, where `i = j`, or `i = |Yw| - 1 - j` when the occurrence
is reversed; and it is a letter of a cup of a node of the program with the letter `Yw[i]`. -/
def PlusWrapCrossCupLetter : Prop :=
  ∀ {x : Input D} {r : Record} {root : ℕ} (_h : (H.concrete.pieces.run x).outcome = some (r, root))
    (tD : PlusDiscText X Cp r) (_hΔ : tD.IsRoot' (plusSeamCands X) root)
    {t : ℕ} (ht : t < (𝐋' x).length) {p Yw : List Letter}
    {chi : Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))} {d : 𝔻}
    (_hk : ((𝐋' x)[t]).1 = .wrap p Yw chi d) (_hs : PlusCrossChiShape (𝐂) r.program p chi Yw)
    {Yn : ℕ} {o : List (ℕ × ℕ) × ℕ}
    (_hkey : (plusRunEntry' X H.concrete (plusSeamCands X) x ((𝐋' x)[t])).1.2.2.2.2 = some (Yn, o))
    {j : ℕ} (hj : j < Yw.length),
    (𝐥𝐦) (blockLetter (𝐭𝐰𝐬) Yn (𝐁𝐨) j) =
        (compressedBase (𝐜𝐑) ((𝐋' x)[t]).2.1 0 +
          leafCount ((𝐂).idPorts r.program (Section14Composite.leafPorts (𝐂) r.program p)) +
          2 * (if (𝐁𝐨).rev then Yw.length - 1 - j else j), 0) ∧
      ∃ w bb, ((blockLetter (𝐭𝐰𝐬) Yn (𝐁𝐨) j).1, CExpr.cup (w, bb)) ∈ leavesFrom (runText X Cp r) 0 ∧
        w < (𝐂).n0 r.program ∧
        (portWordAt (runWs X Cp r) (w, bb))[(blockLetter (𝐭𝐰𝐬) Yn (𝐁𝐨) j).2]? =
          Yw[if (𝐁𝐨).rev then Yw.length - 1 - j else j]?

end SymPlGH.Paper.Section14Record
