module

public import SymPlGH.Even.Direct.Core.CoreTag3Read
public import SymPlGH.Even.Direct.Tag3.Tag3LeafHistory

/-!
# The history of the leaves through the move of tag 3 at a state and a row

Theorem 14.10 and Lemma 14.23. The move of tag 3 at a state and a row
is the move at the drawing data of the table read off the state and the row, which agrees with written data of the
shape; so it keeps the history of the leaves (`CoreProg.tag3Core_leafHistory`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

namespace CoreProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.Source SymPlGH.Source.MapCode
open SymPlGH.Record SymPlGH.Record.Direct SymPlGH.Record.Direct.LiveMap

section Core

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (tab : FuseTables) {G : Type} [CommGroup G]
  [Fintype (CommGroup.torsion G)] {k : ℕ} (lt : ScaleLedgers G k)

/-- **The move of tag 3 at a state and a row keeps the history of the leaves** (for Lemma 14.13): at a
written route-typed shape whose corner-labelled nodes on the live legs are the corners, at a row whose map is the live
map and whose dart is a white bigon, with tables and ledgers of the folded extraction. -/
theorem tag3Core_leafHistory [CharZero K] (X : T.FoldedExtraction) (val : ScalarLedger G k →* K)
    (htab : tab.Correct T X) (hlt : lt.Correct X val) (entrance : MacroState) (M : LiveMap)
    (s : DirectState MacroState G k) (step : FieldedCheckerboardStep) {fb sb : ℕ → Bool}
    (hM : M = LiveMap.ofSchedule step.1.1 fb sb) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (shape : Shape T entrance M s.1 hostIn legs [] physical old)
    (hcn : CornerNodes T M s.1.1 hostIn) (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i)
    (bg : M.WhiteBigonAt (stepDart step)) {R : RouteTyping} (P : T.PhysicalOne R) (FR : X.FuseRouteTyped R)
    (typed : s.1.RouteTyped T R) (vacOne : ∀ s', ∀ ω ∈ T.vacua s', R.listOne ω = false)
    (vacTypes : ∀ s', ∀ ω ∈ T.vacua s', ∀ t ∈ R.types ω, t = (([] : Word), [(X.vacLetter ω, true)]))
    (vacPorts : ∀ v ∈ old, T.VacuumNode v → ∃ ω r, v = (.inl ω, [(r, false)]))
    (cupsOld : ∀ v ∈ old, ∀ vb va J₀, v.1 = .inr (.comp (.tensor vb va) J₀) →
      (∀ w, vb = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.1.word w)) ∧
        ∀ w, va = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.1.word w))
    {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf} {rf : ℕ → ℕ}
    (W : WrittenData T M s.1.1 hostIn legs physical old root stem fringe)
    (F : StemFaces T M s.1.1 old stem fringe rf) (h : s.1.LeafHistory T.oldLetters) :
    (tag3Core T tab lt s step).1.LeafHistory T.oldLetters := by
  have A := readDataTab_agree hM W hcn
  unfold tag3Core
  rw [t3Ctx_readMap hM W hcn bg, (tag3P_shape_run tab lt X val htab hlt entrance M s hostIn legs physical old shape col
    sh bg P typed vacOne vacTypes vacPorts cupsOld W F _ A).1]
  exact ReplayTable.Shape.tag3State_leafHistory T X entrance M s.1 _ _ physical old (shape.of_agree col A.hostIn A.legs)
    col sh bg P FR typed vacOne vacTypes vacPorts cupsOld (W.of_agree A) (F.of_agree A.stem A.fringe) h

end Core

end CoreProg

end SymPlGH.Record.Direct
