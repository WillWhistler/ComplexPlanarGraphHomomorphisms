module

public import SymPlGH.Paper.Section14PlusC1SeamFoldVals
public import SymPlGH.Paper.Section14PlusTableRootRun

/-!
# The closed text and the labels of the data of the root read through the keys (proof of Lemma 14.36)

At an input with the closed text `tT`, the closed text of the data of the root `plusRootRunOf` is the closed text of
the expansion of the disc with seams of the root (`plusRootRunOf_expand`), and its bridge carries the tuples of `Inv`
naming labels to tuples naming their relabelling when the keyed pairs have the same kind index or corresponding readers
and the variables of the disc with no key take the blocks of the code of `1` (`plusRootRunOf_rel`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute


variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} (S : Section14Concrete X Cp)

set_option quotPrecheck false
set_option hygiene false

/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The lifted letters of the expansion of the run on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The readers of the letters of the untyped datum. -/
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐦𝐌" => routeMatM (plusCore X (routeTyping X) (concExtra X)) 𝐟 𝐜
local notation "𝐀" => plusTwist X (routeTyping X) (concExtra X)
local notation "𝐚𝐜𝐭" => plusAct X (routeTyping X) (concExtra X)
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐌𝐋" => plusMLs X (routeTyping X) (concExtra X)
local notation "𝐕" => ClassVariant D DL DR C
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
local notation "𝐂" => (concreteCat X : PlusCatalogue (plusDataAt X (routeTyping X) (concExtra X)))
local notation "𝐄" => (𝐔).withMirrors.signature
local notation "𝐥𝐨" => (plusX X (routeTyping X) (concExtra X)).letterOf
/-- The pieces of the discs of the keys. -/
local notation "𝐡𝐰" => arrHw0 (n := (plusRD X (routeTyping X) (concExtra X)).letters)
local notation "𝐥𝐰" => arrLw0 (n := (plusRD X (routeTyping X) (concExtra X)).letters)
local notation "𝐀𝐏" => Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))




/-- The slot width of the expansion of the run. -/
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth

variable (rotT : Record → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey)
  (rotD : Record → ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey) (s₁ : Fin 𝐝)
  (hS : PlusRootStarts X S)

/-- The data of the root. -/
local notation "rd" => plusRootRunOf X S (rotT := rotT) (rotD := rotD) (s₁ := s₁) (hS := hS)

set_option maxHeartbeats 4000000 in
/-- **The closed text of the data of the root is the closed text of the expansion of the disc with seams of the root.** -/
theorem plusRootRunOf_expand {x : Input D} {r : Record} {tT : PlusClosedText X Cp r}
    (hT : plusFoldText X S x = some ⟨r, tT⟩) :
    CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ((concreteCat X).plusProgram r.program)
      (flatten (concreteCat X) r.program
        ((plusRunDisc' X S (plusSeamCands X) x).term (plusKinds (concreteCat X) r.program))) =
      some (⟨[], [], (rd x r tT).tD.E⟩, (rd x r tT).tD.ps) := by
  have h' : ∃ root, (S.pieces.run x).outcome = some (r, root) := plusFoldText_outcome X S hT
  unfold plusRootRunOf
  rw [dite_cond_eq_true (eq_true h')]
  have hroot := (hS x r h'.choose h'.choose_spec).choose_spec.1
  rw [plusRunDisc'_eq X S (plusSeamCands X) h'.choose_spec hroot]
  exact (hS x r h'.choose h'.choose_spec).choose.hE

set_option maxHeartbeats 4000000 in
/-- **The bridge of the data of the root read through the keys carries the tuples of `Inv` naming labels to tuples
naming their relabelling**, at the codes `fc` of the slots `fill z`. -/
theorem plusRootReadRun_rel (words : List GroupWordNode) (cands : Bool → List Letter)
    (rotT₁ : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey)
    (rotD₁ : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey) {r : Record} (root : ℕ)
    (t : PlusClosedText X Cp r) (tD : PlusDiscText X Cp r) (fill : plusTextTupleOf t.hE → plusTextTupleOf tD.hE)
    (ok : plusTextTupleOf t.hE → Prop)
    (fc : (Fin t.ps.length → Fin (textLabelCount 𝐓𝐃)) → Fin tD.ps.length → Fin (textLabelCount 𝐓𝐃))
    (hpair : ∀ v v', keyVarMap (psT := t.ps) (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotT₁ r)
      (Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) cands r rotD₁ root) v = some v' →
      (Expr.kindIdx tD.E)[tD.ps.get v]? = (Expr.kindIdx t.E)[t.ps.get v']? ∨
        ReaderPairOK t.hE tD.hE (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotT₁ r)
          (Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) cands r rotD₁ root) v v')
    (hfc : ∀ (z : plusTextTupleOf t.hE) (ℓ : Fin t.ps.length → Fin (textLabelCount 𝐓𝐃)),
      plusLab (runWs X Cp r) t.hE z = some ℓ → ∀ v : Fin tD.ps.length,
        keyVarMap (psT := t.ps) (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotT₁ r)
          (Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) cands r rotD₁ root) v = none →
        (RecordCodeLegs.ofSlots (plusTDatum X (routeTyping X) (concExtra X)) (le_refl _)
          (plusTD_laws X (routeTyping X) (concExtra X))).kindBlocks (textLabelCode 𝐓𝐃)
          ((routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
            (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))).liftKindAt 1
            tD.E (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) tD.hE v)).kindIndex
            (fc ℓ v) =
          some (SymPlGH.Evaluation.Summation.blocksOf (plusVarWidth tD.hE) (fill z) v)) :
    ∀ (z : plusTextTupleOf t.hE) (ℓ : Fin t.ps.length → Fin (textLabelCount 𝐓𝐃)),
      plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE words z →
      plusLab (runWs X Cp r) t.hE z = some ℓ →
        plusLab (runWs X Cp r) (plusRootReadRun X cands rotT₁ rotD₁ root t tD fill ok fc).tD.hE
          ((plusRootReadRun X cands rotT₁ rotD₁ root t tD fill ok fc).B.tuple z) =
          some ((plusRootReadRun X cands rotT₁ rotD₁ root t tD fill ok fc).relabel ℓ) := by
  intro z ℓ hi hz
  have H := keyBridgeL_hrel (hT := t.hE) (hD := tD.hE)
    (keysT := Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotT₁ r)
    (keysD := Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) cands r rotD₁ root) fill ok fc hpair hfc
    words z ℓ hi hz
  exact H

set_option maxHeartbeats 4000000 in
/-- **The bridge of the data of the root carries the tuples of `Inv` naming labels to tuples naming their relabelling**,
when at every closed disc of the root the keyed pairs have the same kind index or corresponding readers and the variables
of the disc with no key take the blocks of the code of `1`. -/
theorem plusRootRunOf_rel (words : List GroupWordNode)
    (hpair : ∀ x r t, plusFoldText X S x = some ⟨r, t⟩ → ∀ root, (S.pieces.run x).outcome = some (r, root) →
      ∀ tD : PlusDiscText X Cp r, tD.IsRoot' (plusSeamCands X) root →
      PlusOneStart X (runWs X Cp r) (flatten (concreteCat X) r.program (tD.Δ.term (plusKinds (concreteCat X) r.program))) →
        ∀ v v', keyVarMap (psT := t.ps) (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) (rotT r) r)
          (Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) (plusSeamCands X) r (rotD r) root) v = some v' →
          (Expr.kindIdx tD.E)[tD.ps.get v]? = (Expr.kindIdx t.E)[t.ps.get v']? ∨
            ReaderPairOK t.hE tD.hE (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) (rotT r) r)
              (Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) (plusSeamCands X) r (rotD r) root) v v')
    (hβ : ∀ x r t, plusFoldText X S x = some ⟨r, t⟩ → ∀ root, (S.pieces.run x).outcome = some (r, root) →
      ∀ tD : PlusDiscText X Cp r, tD.IsRoot' (plusSeamCands X) root →
      PlusOneStart X (runWs X Cp r) (flatten (concreteCat X) r.program (tD.Δ.term (plusKinds (concreteCat X) r.program))) →
        ∀ v : Fin tD.ps.length, keyVarMap (psT := t.ps) (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod)
          (rotT r) r) (Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) (plusSeamCands X) r (rotD r) root)
            v = none →
          ((RecordCodeLegs.ofSlots (plusTDatum X (routeTyping X) (concExtra X)) (le_refl _)
            (plusTD_laws X (routeTyping X) (concExtra X))).kindBlocks (textLabelCode 𝐓𝐃)
            ((routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
              (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))).liftKindAt
              1 tD.E (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) tD.hE v)).kindIndex
              (textLabelCode 𝐓𝐃 1)).isSome)
    {x : Input D} {r : Record} {tT : PlusClosedText X Cp r} (hT : plusFoldText X S x = some ⟨r, tT⟩) :
    ∀ (zT : PlusTextTuple X r tT) (ℓ : Fin tT.ps.length → Fin (textLabelCount 𝐓𝐃)),
      plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) tT.hE words zT →
      plusLab (runWs X Cp r) tT.hE zT = some ℓ →
        plusLab (runWs X Cp r) (rd x r tT).tD.hE ((rd x r tT).B.tuple zT) = some ((rd x r tT).relabel ℓ) := by
  have h : ∃ root, (S.pieces.run x).outcome = some (r, root) := plusFoldText_outcome X S hT
  obtain ⟨hroot, hstart, -, -⟩ := (hS x r h.choose h.choose_spec).choose_spec
  unfold plusRootRunOf
  rw [dite_cond_eq_true (eq_true h)]
  refine plusRootReadRun_rel X words (plusSeamCands X) (rotT r) (rotD r) h.choose tT _ _ (fun _ => True)
    (fun _ _ => textLabelCode 𝐓𝐃 1) (hpair x r tT hT _ h.choose_spec _ hroot hstart) ?_
  intro z ℓ _ v hv
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hβ x r tT hT _ h.choose_spec _ hroot hstart v hv)
  exact hb.trans (congrArg some ((chosenBlock_of_some (fun v =>
    (RecordCodeLegs.ofSlots (plusTDatum X (routeTyping X) (concExtra X)) (le_refl _)
      (plusTD_laws X (routeTyping X) (concExtra X))).kindBlocks (textLabelCode 𝐓𝐃)
      ((routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))).liftKindAt 1
        (hS x r h.choose h.choose_spec).choose.E (CExpr.selectOf (plusX X (routeTyping X) (concExtra X))
          (runWs X Cp r) (hS x r h.choose h.choose_spec).choose.hE v)).kindIndex)
    (fun _ => some (textLabelCode 𝐓𝐃 1)) s₁ rfl hb).symm.trans
    (blocksOf_chosenTuple _ (fun _ => some (textLabelCode 𝐓𝐃 1)) s₁ v).symm))

end SymPlGH.Paper.Section14Record
