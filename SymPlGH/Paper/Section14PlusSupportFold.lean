module

public import SymPlGH.Paper.Section14PlusOneTable
public import SymPlGH.Evaluation.Summation.FrameFold
public import SymPlGH.Evaluation.Summation.FoldDenote

/-!
# Lemma 14.36 (Support) at the table of the expansion `D⁺`

The support of the table `F` of the expansion `D⁺` of the closed record of an outcome of the run
(`plusLiftedTable`, the table of Lemmas 14.34, 14.35, 14.37 and 14.38) is exhibited as a fold in the sense of
Lemma 12.9 (`SupportFoldProgram`), as in the proof of Lemma 14.36.

The tuples of an input are those of the table of the closed text of its outcome (`plusFoldArity`, `plusFoldTable`):
the table of the expansion of its closed record when the run ends with one and the text closes, and the zero table
otherwise. `PlusDiscFold` is a fold of the support of these tables at an operation `φ`, and
`Section14Concrete.plusTable_14_36_of_fold` reads Lemma 14.36 off every such fold at a Mal'tsev operation.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.MovingNames SymPlGH.Paper.Decorations SymPlGH.Evaluation.Summation
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record FieldReaderCycle
open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.UnitEquation
open scoped BigOperators

attribute [local instance] SymPlGH.Evaluation.Odd.Record.Expr.labelsFintype

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion of the run on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The typed datum of the expansion. -/
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)

attribute [local instance] Classical.propDecidable

/-- **The closed text of a record**: the closed expression and the coordinates of the variables of the expansion of
the record, when the expansion closes. -/
structure PlusClosedText (Cp : FramedCyclicPresentation D period') (r : Record) where
  E : Expr (plusRD X (routeTyping X) (concExtra X)).signature [] []
  ps : List ℕ
  hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (runText X Cp r) =
    some (⟨[], [], E⟩, ps)

/-- **The closed text of an input**: that of the closed record of its outcome, when there is one and it closes. -/
def plusFoldText (S : Section14Concrete X Cp) (x : Input D) : Option (Σ r : Record, PlusClosedText X Cp r) :=
  match (S.pieces.run x).outcome with
  | some (r, _) =>
      if h : ∃ E ps, CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (runText X Cp r) =
          some (⟨[], [], E⟩, ps) then
        some ⟨r, ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec⟩⟩
      else none
  | none => none

/-- The number of positions of the table of a closed text. -/
abbrev plusTextArity : Option (Σ r : Record, PlusClosedText X Cp r) → ℕ
  | some ⟨r, t⟩ => ∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X (routeTyping X) (concExtra X)) (le_refl _) t.E
      (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE) j
  | none => 0

/-- The table of a closed text: the table `F` of its expansion (Lemma 14.34), the zero table without one. -/
abbrev plusTextTable : (o : Option (Σ r : Record, PlusClosedText X Cp r)) →
    (Fin (plusTextArity X o) → Fin (𝐓𝐃).slotWidth) → (routeLetters X).K.K
  | some ⟨r, t⟩ => plusLiftedTable (runWs X Cp r) t.hE
  | none => fun _ => 0

/-- **The number of positions of the table of an input.** -/
abbrev plusFoldArity (S : Section14Concrete X Cp) (x : Input D) : ℕ := plusTextArity X (plusFoldText X S x)

/-- **The table of an input**: the table `F` of the expansion of its closed text, the zero table without one. -/
abbrev plusFoldTable (S : Section14Concrete X Cp) (x : Input D) :
    (Fin (plusFoldArity X S x) → Fin (𝐓𝐃).slotWidth) → (routeLetters X).K.K :=
  plusTextTable X (plusFoldText X S x)

/-- **A fold of the support of the tables of the inputs** (Lemma 12.9, in the form of the proof of Lemma 14.36) at
the operation `φ`, with `r` labels. -/
abbrev PlusDiscFold (S : Section14Concrete X Cp) (r : ℕ)
    (φ : Fin (𝐓𝐃).slotWidth → Fin (𝐓𝐃).slotWidth → Fin (𝐓𝐃).slotWidth → Fin (𝐓𝐃).slotWidth) :=
  SupportFoldProgram (InputBits D) (𝐓𝐃).slotWidth r φ (plusFoldArity X S)
    (fun x t => plusFoldTable X S x t ≠ 0)

/-- **The closed text of an input** whose run ends with a closed record is the closed text of every closing of its
expansion. -/
theorem plusFoldText_eq (S : Section14Concrete X Cp) {x : Input D} {r : Record} {root : ℕ}
    (hout : (S.pieces.run x).outcome = some (r, root))
    {E : Expr (plusRD X (routeTyping X) (concExtra X)).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (runText X Cp r) =
      some (⟨[], [], E⟩, ps)) :
    plusFoldText X S x = some ⟨r, ⟨E, ps, hE⟩⟩ := by
  have hex : ∃ E ps, CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (runText X Cp r) =
      some (⟨[], [], E⟩, ps) := ⟨E, ps, hE⟩
  unfold plusFoldText
  rw [hout]
  simp only [hex, ↓reduceDIte]
  have h3 := Option.some.inj (hE.symm.trans hex.choose_spec.choose_spec)
  have hps : ps = hex.choose_spec.choose := congrArg Prod.snd h3
  have hE' : (⟨[], [], E⟩ : Σ u v, Expr (plusRD X (routeTyping X) (concExtra X)).signature u v) =
      ⟨[], [], hex.choose⟩ := congrArg Prod.fst h3
  have hEE : E = hex.choose := by
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at hE'
    exact hE'
  subst hps
  revert hE
  rw [hEE]
  intro hE
  rfl

/-- **Lemma 14.36 (Support) at the table of the expansion `D⁺`**, from a fold of the support at a Mal'tsev
operation: a polynomial-time program computing, at every input whose run ends with a closed record, and every closing
of its expansion, a witness set of the support of the table `F`. -/
theorem Section14Concrete.plusTable_14_36_of_fold (S : Section14Concrete X Cp) {r : ℕ} [NeZero r]
    {φ : Fin (𝐓𝐃).slotWidth → Fin (𝐓𝐃).slotWidth → Fin (𝐓𝐃).slotWidth → Fin (𝐓𝐃).slotWidth}
    (hmal : IsMalTsev φ) (P : PlusDiscFold X S r φ) :
    ∃ witness : Program (Input D) (List Unit × List (List (Fin (𝐓𝐃).slotWidth))) (InputBits D)
        (physicalTypeSearchSourceEncoding (𝐓𝐃).slotWidth),
      ∀ x r' root, (S.pieces.run x).outcome = some (r', root) →
        ∀ {E : Expr (plusRD X (routeTyping X) (concExtra X)).signature [] []} {ps : List ℕ}
          (hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r') (runText X Cp r') =
            some (⟨[], [], E⟩, ps)),
          IsSupportWitness (routeLetters X).K (plusLiftedTable (runWs X Cp r') hE) (witness.run x) := by
  refine ⟨P.witnessProgram ⟨0, plusTD_slotWidth_pos X (routeTyping X) (concExtra X)⟩,
    fun x r' root hout E ps hE => ?_⟩
  have hw := P.isSupportWitness (routeLetters X).K (record := plusFoldTable X S)
    ⟨0, plusTD_slotWidth_pos X (routeTyping X) (concExtra X)⟩ hmal x
  have ht := plusFoldText_eq X S hout hE
  revert hw
  generalize (P.witnessProgram ⟨0, plusTD_slotWidth_pos X (routeTyping X) (concExtra X)⟩).run x = w
  change IsSupportWitness _ (plusTextTable X (plusFoldText X S x)) w → _
  rw [ht]
  exact id

/-! ## Lemma 14.36 at every even datum of finite raw type -/

section Printed

open SymPlGH.Decision.ReplicaDatum

variable {q : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀} {D : FramedProductData P₀ R₀} {period : ℕ}
  (Cy : FramedCyclicPresentation D period) (hev : FramedCyclicPresentation.IsEvenDatum D period)
  (hraw : Cy.HasFiniteRawType)
  (E : EvenRouteEntrance (D.replica 1 (Cy.rootCoefficients 1)) (Cy.replicaAtRoots 1))

/-- **Lemma 14.36 (Support)** (`lemm:14.Support`) at every even datum of finite raw type, along the run of Lemma
14.23, for every entrance and wire system of the replica of order one at roots, from a fold of the support of the
tables of the run at a Mal'tsev operation: a polynomial-time program computes, for every instance `x` whose run ends
at a closed record, a witness set of the support of the table `F` of the expansion `D⁺` of the record. -/
theorem lemma_14_36_plus_of_fold
    (fold : letI := E.nonempty
      ∀ W : RouteWireSystem E.X,
        ∃ (r : ℕ) (_ : NeZero r) (φ : Fin (plusTDatum E.X (routeTyping E.X) (concExtra E.X)).slotWidth →
            Fin (plusTDatum E.X (routeTyping E.X) (concExtra E.X)).slotWidth →
            Fin (plusTDatum E.X (routeTyping E.X) (concExtra E.X)).slotWidth →
            Fin (plusTDatum E.X (routeTyping E.X) (concExtra E.X)).slotWidth),
          IsMalTsev φ ∧ Nonempty (PlusDiscFold E.X (partsEvery (Cy.replicaAtRoots 1)
            (FramedCyclicPresentation.isEvenDatum_replica one_pos _ hev)
            (Cy.hasFiniteRawType_of_replica one_pos (Cy.replicaAtRoots 1) hraw)
            (Cy.replicaAtRoots_conjugationRoots 1) E W).concrete r φ)) :
    letI := E.nonempty
    ∀ W : RouteWireSystem E.X,
      let S := (partsEvery (Cy.replicaAtRoots 1)
        (FramedCyclicPresentation.isEvenDatum_replica one_pos _ hev)
        (Cy.hasFiniteRawType_of_replica one_pos (Cy.replicaAtRoots 1) hraw)
        (Cy.replicaAtRoots_conjugationRoots 1) E W).concrete
      let lift := D.replicaOneConnected (Cy.rootCoefficients 1)
      ∃ witness : Program (Input D)
          (List Unit × List (List (Fin (plusTDatum E.X (routeTyping E.X) (concExtra E.X)).slotWidth)))
          (InputBits D) (physicalTypeSearchSourceEncoding (plusTDatum E.X (routeTyping E.X) (concExtra E.X)).slotWidth),
        ∀ (x : Input D) r root, (S.pieces.run (lift x)).outcome = some (r, root) →
          ∀ {E' : Expr (plusRD E.X (routeTyping E.X) (concExtra E.X)).signature [] []} {ps : List ℕ}
            (hE : CExpr.expandVars (plusX E.X (routeTyping E.X) (concExtra E.X))
              (runWs E.X (Cy.replicaAtRoots 1) r) (runText E.X (Cy.replicaAtRoots 1) r) =
                some (⟨[], [], E'⟩, ps)),
            IsSupportWitness (routeLetters E.X).K (plusLiftedTable (runWs E.X (Cy.replicaAtRoots 1) r) hE)
              (witness.run x) := by
  let _ := E.nonempty
  intro W
  obtain ⟨r, _, φ, hmal, ⟨P⟩⟩ := fold W
  obtain ⟨w, hw⟩ := Section14Concrete.plusTable_14_36_of_fold E.X _ hmal P
  exact ⟨w.comp (D.replicaOneConnectedProgram (Cy.rootCoefficients 1)),
    fun x r' root hout E' ps hE => hw _ r' root hout hE⟩

end Printed

end SymPlGH.Paper.Section14Record
