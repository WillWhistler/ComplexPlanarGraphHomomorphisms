module

public import SymPlGH.Paper.Section14PlusWrapFrontPerm
public import SymPlGH.Paper.Section14PlusWrapStageFacClose

/-! # The inside permutation program for all wraps -/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Paper.Section14Composite
open SymPlGH.Evaluation.Summation SymPlGH.Paper.StepsDiscs

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)
  (Cp₀ : FramedCyclicPresentation D period) (finite : Cp₀.HasFiniteRawType)
  (hcoupon : PlusTDCouponsMemT X (routeTyping X) (concExtra X))
  [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)]
set_option quotPrecheck false
set_option hygiene false

local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth

local notation "𝐃𝐱" => Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))

local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))

variable (words : List GroupWordNode)

set_option maxHeartbeats 4000000 in
/-- The same program works at every wrap. It only reads the index and the input. -/
theorem plusWrap_inside_exists :
    ∃ insideP : Program ((Input D × ℕ) × List (Fin 𝐝)) (Equiv.Perm (ClassVariant D DL DR C))
      (prodBitEncoding (prodBitEncoding (InputBits D) natBitEncoding) (listBitEncoding (finBitEncoding 𝐝)))
      (finTypeBits (Equiv.Perm (ClassVariant D DL DR C))),
    ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length) (p Yw : List Letter)
        (chi : Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))) (d : 𝐃𝐱),
      ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).1 = .wrap p Yw chi d → Yw ≠ [] →
      ∀ z, plusFoldDom X H.concrete words x z →
      insideP.run ((x, t), List.ofFn z) = wordPerm (𝐓𝐋𝐔).σ ((d.front (plusKinds (concreteCat X) r.program)).map
        (plusLo X (routeTyping X) (concExtra X))) := by
  obtain ⟨P, hP⟩ := wrapFrontPerm_exists X H
  refine ⟨P.comp (projectFirst _ _), ?_⟩
  intro x r root h t ht p Yw chi d hk _ z _
  rw [Program.comp_run, projectFirst_run]
  exact hP x r root h t ht p Yw chi d hk r


end SymPlGH.Paper.Section14Record
