module

public import SymPlGH.Even.Direct.Tag3.Tag3ChordShapes
public import SymPlGH.Even.Direct.Core.CoreTag3Read

/-!
# The shapes of the owners through the move of tag 3 at a state and a row

Theorem 14.10 and Lemmas 14.20 and 14.23. The move of tag 3 at a state and a row
reads the shape off the tables and runs the move of tag 3 on a white bigon of it (as `CoreProg.tag3Core_anchor`), so it
keeps the shapes of the owners (`CoreProg.tag3Core_shapes`) when the transport continues the letters it copies, no old
label is of list `1` or a decoder, the transport label is no decoder, the old letters are off the rails, and a letter
and its dual are rails together.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace CoreProg

section Core

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (tab : FuseTables) {G : Type} [CommGroup G]
  [Fintype (CommGroup.torsion G)] {k : ℕ} (lt : ScaleLedgers G k) {listOne decoder : ℕ → Bool}
  {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool}

/-- **The move of tag 3 at a state and a row keeps the shapes of the owners** (Section 14): on a written
route-typed shape whose corner-labelled nodes on the live legs are the corners, at a row whose map is the live map and
whose dart is a white bigon; when the transport continues the letters it copies, no old label is of list `1` or a
decoder, the transport label is no decoder, the old letters are off the rails, and a letter and its dual are rails
together. -/
theorem tag3Core_shapes [CharZero K] (htc : T.TransportContinues listOne tsrc)
    (oldNot : ∀ l ∈ T.oldLabels, listOne l = false) (decNot : ∀ l ∈ T.oldLabels, decoder l = false)
    (decTr : decoder T.transportLabel = false) (oldOff : ∀ a : Letter, a.1 ∈ T.oldLetters → rail a = false)
    (hdual : ∀ a, rail (dualLetter a) = rail a) (X : T.FoldedExtraction) (val : ScalarLedger G k →* K)
    (htab : tab.Correct T X) (hlt : lt.Correct X val) (entrance : MacroState) (M : LiveMap)
    (s : DirectState MacroState G k) (step : FieldedCheckerboardStep) {fb sb : ℕ → Bool}
    (hM : M = LiveMap.ofSchedule step.1.1 fb sb) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (shape : Shape T entrance M s.1 hostIn legs [] physical old)
    (hcn : CornerNodes T M s.1.1 hostIn) (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i)
    (bg : M.WhiteBigonAt (stepDart step)) {R : RouteTyping} (P : T.PhysicalOne R) (FR : X.FuseRouteTyped R)
    (typed : s.1.RouteTyped T R)
    (vacOne : ∀ s', ∀ ω ∈ T.vacua s', R.listOne ω = false)
    (vacTypes : ∀ s', ∀ ω ∈ T.vacua s', ∀ t ∈ R.types ω, t = (([] : Word), [(X.vacLetter ω, true)]))
    (vacPorts : ∀ v ∈ old, T.VacuumNode v → ∃ ω r, v = (.inl ω, [(r, false)]))
    (cupsOld : ∀ v ∈ old, ∀ vb va J₀, v.1 = .inr (.comp (.tensor vb va) J₀) →
      (∀ w, vb = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.1.word w)) ∧
        ∀ w, va = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.1.word w))
    {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf} {rf : ℕ → ℕ}
    (W : WrittenData T M s.1.1 hostIn legs physical old root stem fringe)
    (F : StemFaces T M s.1.1 old stem fringe rf) :
    RouteOwnerShapes T X listOne decoder tsrc rail T.transportLabel s.1 →
      RouteOwnerShapes T X listOne decoder tsrc rail T.transportLabel (tag3Core T tab lt s step).1 := by
  intro hs
  have A := readDataTab_agree hM W hcn
  obtain ⟨hu, -⟩ := tag3P_shape_run tab lt X val htab hlt entrance M s hostIn legs physical old shape col sh bg P
    typed vacOne vacTypes vacPorts cupsOld W F _ A
  unfold tag3Core
  rw [t3Ctx_readMap hM W hcn bg, hu]
  exact ReplayTable.Shape.tag3State_shapes T htc oldNot decNot decTr oldOff hdual X entrance M s.1 _ _ physical old
    (shape.of_agree col A.hostIn A.legs) col sh bg P FR typed vacOne vacTypes vacPorts cupsOld (W.of_agree A)
    (F.of_agree A.stem A.fringe) hs

end Core

end CoreProg

end SymPlGH.Record.Direct
