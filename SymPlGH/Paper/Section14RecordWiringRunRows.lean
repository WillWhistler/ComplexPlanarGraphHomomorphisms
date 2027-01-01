module

public import SymPlGH.Paper.Section14RecordWiringSeries
public import SymPlGH.Paper.Section14RecordTableLedgerRun
public import SymPlGH.Paper.Section14RecordAssemblyConcrete

/-!
# The records of the run of Lemma 14.23 follow each other by rows of steps (Lemma 14.39 (b), (d))

When every move is a row of steps of the wiring record (`MoveSpecSeries`), any two consecutive records of the run of
Lemma 14.23 are joined by a row of steps (`runMoves_rows`, `Section14Pieces.records_rows`): every operation of the
moves writes the program after the one before it and acts on the runs in series. At the matrix of the datum this holds
for the guarded moves of the run from the moves themselves (`Section14Concrete.records_rows`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

section Fold

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
  {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Pd : PlusData} {Cat : PlusCatalogue Pd}

/-- **The records written by the moves follow each other by rows of steps.** -/
theorem runMoves_rows {select : Record → Option (ℕ × ℕ)} {ops : MoveKind → Record → ℕ → Option Record}
    (hsel : SelectSpec D K Kt letters decs PM select)
    (hm : ∀ kind, MoveSpec D K Kt letters decs PM kind (ops kind))
    (hmp : ∀ kind, MoveSpecPlusCoverN Cat K D Kt letters decs PM kind (ops kind))
    (hd : ∀ kind, MoveSpecTgtShape D K Kt letters decs PM kind (ops kind))
    (hc : MovesClose D K Kt letters decs PM ops) (hr : ∀ kind, MoveSpecRotSides D K Kt letters decs PM kind (ops kind))
    (hser : ∀ kind, MoveSpecSeries Cat K D Kt letters decs PM kind (ops kind)) (x : Input D) :
    ∀ (f k : ℕ) (r : Record), RunStateCoverN D K Kt letters decs PM Cat x k r →
      List.IsChain (Record.RunRow Cat K) (r :: (runMoves select ops f r).1) := by
  intro f
  induction f with
  | zero => intro k r _; simp [runMoves]
  | succ f ih =>
      intro k r hs
      rcases hselr : select r with _ | ⟨c, d⟩
      · simp [runMoves, hselr]
      · obtain ⟨kind, hcode, ha⟩ := hsel.1 r c d hselr
        have hkind : MoveKind.ofCode c = kind := by rw [← hcode, MoveKind.ofCode_code]
        rcases hop : ops kind r d with _ | r'
        · simp [runMoves, hselr, hkind, hop]
        · have hs' := hs.step (hm kind) (hmp kind) (hd kind) hc (hr kind) ha hop
          have hrow := hser kind x r d hs.1.1 ha ⟨hs.1.2.2.2.2.2.2.1, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩
            hs.1.2.2.2.2.2.2.2 hs.2.2.2.2 r' hop
          simp only [runMoves, hselr, hkind, hop]
          exact List.IsChain.cons_cons hrow (ih (k + 1) r' hs')

end Fold

namespace Section14Pieces

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R} (S : Section14Pieces D)

/-- **Consecutive records of the run of Lemma 14.23 are joined by rows of steps of the wiring record**, when every
move is a row of steps. -/
theorem records_rows (hser : ∀ kind, MoveSpecSeries S.cat S.K D S.Kt S.letters S.decs S.PM kind (S.ops kind))
    (x : Input D) : List.IsChain (Record.RunRow S.cat S.K) (S.run x).records :=
  runMoves_rows (selectMove_spec D S.K S.Kt S.letters S.decs S.PM) S.moves S.movesPlus S.movesTgtShape S.close
    S.movesRotSides hser x (edges D x / 2) 0 (S.entrance x) (S.runState_entrance x)

end Section14Pieces

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

/-- **At the matrix of the datum, consecutive records of the run are joined by rows of steps**, when each of the five
moves is a row of steps. -/
theorem Section14Concrete.records_rows (S : Section14Concrete X Cp)
    (hser : ∀ kind, MoveSpecSeries (concreteCat X) (recordKit X Cp.tagPeriod) D (concreteKt X) (routeBlocks X).letters
      (routeBlocks X).decs (concretePM X) kind (S.op kind)) (x : Input D) :
    List.IsChain (Record.RunRow (concreteCat X) (recordKit X Cp.tagPeriod)) (S.pieces.run x).records :=
  S.pieces.records_rows (fun kind => moveSpecSeries_shapedOp (hser kind)) x

end Route

end SymPlGH.Paper.Section14Record
