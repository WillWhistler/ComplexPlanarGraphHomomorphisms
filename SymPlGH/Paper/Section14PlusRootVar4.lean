module

public import SymPlGH.Paper.Section14PlusKeyVarFill4
public import SymPlGH.Paper.Section14PlusKeyGraph
public import SymPlGH.Paper.Section14PlusTableRootRun
public import SymPlGH.Paper.Section14PlusRootInputPair

/-!
# The reader codes of the root commute with the operation (Lemma 14.54, proof of Lemma 14.36)

The copy condition for the key programs of the root and of the text, needed only for paired readers at different lifts
(`PlusRootReaderCopy4`), and the selected reader codes of the root commuting with a Mal'tsev operation on the
invariant domain of the text (`plusRootRunOf_readerCodes4_concrete`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
  SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen
open SymPlGH.Paper.Section14Composite

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}
  {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)
  (s₁ : Fin (plusTDatum X (routeTyping X) (concExtra X)).slotWidth)

set_option quotPrecheck false
set_option hygiene false

local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐬𝐥" => Fin (𝐓𝐃).slotWidth
local notation "𝐫𝐓" => fun r : Record => rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod))
local notation "𝐫𝐃" => fun r : Record => rotDiscKeysS (concreteCat X) r.program
  (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (recordKit X Cp.tagPeriod)
  (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI
local notation "𝐤𝐓" => Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) ((𝐫𝐓) r) r
local notation "𝐤𝐃" => Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) (plusSeamCands X) r ((𝐫𝐃) r) root
local notation "rd" => plusRootRunOf X H.concrete (rotT := 𝐫𝐓) (rotD := 𝐫𝐃) (s₁ := s₁)
  (hS := (fun _ _ _ h => plusDiscText_starts H h))

set_option maxHeartbeats 4000000 in
/-- Copy compatibility for the actual key programs of the root and the text.
Only paired readers at different lifts require compatibility on their source sort. -/
def PlusRootReaderCopy4 (op : 𝐬𝐥 → 𝐬𝐥 → 𝐬𝐥 → 𝐬𝐥) : Prop :=
  ∀ (x : Input D) (r : Record) (t : PlusClosedText X Cp r), plusFoldText X H.concrete x = some ⟨r, t⟩ →
    ∀ root, (H.concrete.pieces.run x).outcome = some (r, root) →
    ∀ tD : PlusDiscText X Cp r, tD.IsRoot' (plusSeamCands X) root →
    PlusOneStart X (runWs X Cp r)
      (flatten (concreteCat X) r.program (tD.Δ.term (plusKinds (concreteCat X) r.program))) →
    KeyReaderCopy4 t.hE tD.hE 𝐤𝐓 𝐤𝐃 op

variable {op : 𝐬𝐥 → 𝐬𝐥 → 𝐬𝐥 → 𝐬𝐥}

set_option maxHeartbeats 4000000 in
/-- The selected reader codes of the actual root commute on the invariant domain of the text. -/
theorem plusRootRunOf_readerCodes4_concrete (words : List GroupWordNode) (hmal : IsMalTsev op)
    (hfam : PlusFamilyOp X (routeTyping X) (concExtra X) (le_refl _) op)
    (hcopy : PlusRootReaderCopy4 X H op) :
    ∀ (x : Input D) (r : Record) (t : PlusClosedText X Cp r), plusFoldText X H.concrete x = some ⟨r, t⟩ →
      ∀ (v : Fin (rd x r t).tD.ps.length) (a : Fin (𝐓𝐃).letters),
        (𝐓𝐋𝐔).kindAt 1 (rd x r t).tD.E ((rd x r t).tD.ps.get v) = .reader a →
        CommOn4 (ReaderCodes4 (𝐓𝐃) op a)
          (fun z => (plusCodes (runWs X Cp r) (rd x r t).tD.hE ((rd x r t).B.tuple z) v).val)
          (combineTuple op)
          (plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE words) := by
  intro x r t hx
  have h : ∃ root, (H.concrete.pieces.run x).outcome = some (r, root) := plusFoldText_outcome X H.concrete hx
  let tD := (plusDiscText_starts H h.choose_spec).choose
  obtain ⟨hroot, hstart, -, -⟩ := (plusDiscText_starts H h.choose_spec).choose_spec
  have he : rd x r t = plusRootReadRun X (plusSeamCands X) ((𝐫𝐓) r) ((𝐫𝐃) r) h.choose t tD
      (fun _ => plusFillTuple tD.hE (fun _ => some (textLabelCode 𝐓𝐃 1)) s₁)
      (fun _ => True) (fun _ _ => textLabelCode 𝐓𝐃 1) := by
    unfold plusRootRunOf
    rw [dite_eq_left h]
  rw [he]
  intro v a ha z₁ z₂ z₃ h₁ h₂ h₃
  exact keyBridgeL_readerCodes4_fill (fun _ => some (textLabelCode 𝐓𝐃 1)) s₁ (fun _ => True)
    (keyedPair_root (plusSeamCands X) h.choose t tD hroot)
    (hcopy x r t hx h.choose h.choose_spec tD hroot hstart) hmal hfam h₁ h₂ h₃ v a ha


end SymPlGH.Paper.Section14Record
