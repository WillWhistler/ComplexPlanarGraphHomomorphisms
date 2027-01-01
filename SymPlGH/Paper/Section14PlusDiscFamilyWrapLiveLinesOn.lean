module

public import SymPlGH.Paper.Section14PlusDiscFamilyWrapLiveLines
public import SymPlGH.Paper.Section14PlusKeyFactsOn

/-!
# The old front of a disc of the family at a closed text

As `plusKey_oldFront` of `Section14PlusDiscFamilyWrapLiveLines`, at a closed text `t : ClosedTextOn X ws c` over the
program of the record: `plusKey_oldFront_on`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.StepsDiscs
open SymPlGH.Paper.Section14Composite

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
/-- The readers of the untyped letters. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
/-- The coupon matrices of the expansion with mirrors. -/
local notation "𝐦" => routeMatM (plusCore X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)

open SymPlGH.Paper.MovingNames SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit

variable {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

/-- The concrete old front of a disc of the family is numbered on expansion. -/
theorem plusKey_oldFront_on {r₀ : Record} {ws : WordProgram}
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} {t : ClosedTextOn X ws c} {k : PlusDiscKey X}
    (hws : ws = (concreteCat X).plusProgram r₀.program)
    (hidt : t.Tuple → ℕ → Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X))))
    {dimE : ℕ → ℕ} (h : PieceHyps (concreteCat X) r₀.program dimE)
    (hdk : PartsDen (concreteCat X) r₀.program (k.1.term (plusKinds (concreteCat X) r₀.program)))
    (hv : k.1.Valid (plusKinds (concreteCat X) r₀.program))
    (hold : ∀ a ∈ k.1.front (plusKinds (concreteCat X) r₀.program), a.1 ∈ (concreteCat X).oldNames)
    (d : PlusDiscAtDataOn X r₀ t) (hdv : d.Valid hidt k) :
    ∀ a ∈ d.v, (untypedLetter a).1 ∈ (routeTable X (routeTyping X)).oldLetters := by
  rw [(plusKey_port_front_on X hws hidt h hdk hv d hdv).2]
  exact plus_front_numbered X (routeTyping X) (concExtra X) (concreteCat X) (fun _ hm => hm) hold

end SymPlGH.Paper.Section14Record
