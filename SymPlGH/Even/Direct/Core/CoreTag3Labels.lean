module

public import SymPlGH.Even.Direct.Tag3.Tag3ChordLabels
public import SymPlGH.Even.Direct.Tag3.Tag3GatherLabels
public import SymPlGH.Even.Direct.Core.CoreTag3Read
public import SymPlGH.Even.Direct.FuseConnStmts

/-!
# The label invariants through the move of tag 3 at a state and a row

Theorem 14.10 and Lemmas 14.20 and 14.23. The move of tag 3
on a white bigon of a written route-typed shape (`ReplayTable.tag3State`) is the clearing and the gather
(`ReplayTable.Shape.tag3Gather_labels`) followed by the move on the bigon read as one chord
(`ReplayTable.tag3StateChord_routeStep`); so it carries the label invariants of a state
(`ReplayTable.Shape.tag3State_routeLabels`) when the transport continues the letters it copies, the old labels have
no table source, the owner recipes of the old nodes continue every letter at most once, and the strand correspondence
of the fusion holds. The move at a state and a row carries them when the transport is a table of list `1` continuing
the letters it copies (`CoreProg.tag3Core_routeLabels`): the strand correspondence of the fusion then holds
(`fuseJoinsStmt_of`, `fuseStartsStmt_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

variable (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) in
/-- **The move of tag 3 on a white bigon carries the label invariants of a state** (for
Lemma 14.13): at the host ribbons and COPY legs of a route-typed shape and roots, stems and fringe
leaves of written data
of it, with a face assignment of its stems; when the transport continues the letters it copies, the old labels have no
table source, the owner recipes of the old nodes continue every letter at most once, and the strand correspondence of
the fusion holds. The typing data take the physical coupons and the fusion, the vacua are not of list `1` and are
typed at their current only, and the node clauses hold at the old nodes of the shape. -/
theorem Shape.tag3State_routeLabels [CharZero K] (X : T.FoldedExtraction) (entrance : MacroState) (M : LiveMap)
    (s : MacroState) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex)
    (shape : Shape T entrance M s hostIn legs [] physical old) (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i)
    {d : ℕ} (bg : M.WhiteBigonAt d) {R : RouteTyping} (P : T.PhysicalOne R) (FR : X.FuseRouteTyped R)
    (typed : s.RouteTyped T R)
    (vacOne : ∀ s', ∀ ω ∈ T.vacua s', R.listOne ω = false)
    (vacTypes : ∀ s', ∀ ω ∈ T.vacua s', ∀ t ∈ R.types ω, t = (([] : Word), [(X.vacLetter ω,true)]))
    (vacPorts : ∀ v ∈ old, T.VacuumNode v → ∃ ω r, v = (.inl ω,[(r,false)]))
    (cupsOld : ∀ v ∈ old, ∀ vb va J₀, v.1 = .inr (.comp (.tensor vb va) J₀) →
      (∀ w, vb = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.word w)) ∧
        ∀ w, va = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.word w))
    {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf} {rf : ℕ → ℕ}
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (F : StemFaces T M s.1 old stem fringe rf)
    (htr : listOne T.transportLabel = true →
      ∀ n k j, tsrc T.transportLabel n k j = if j = 0 then none else some (j - 1))
    (hold : ∀ l ∈ T.oldLabels, listOne l = true → ∀ n k j, tsrc l n k j = none)
    (FJ : X.FuseJoinsStmt listOne tsrc) (FS : X.FuseStartsStmt listOne tsrc)
    (once : ∀ v ∈ old, ∀ r, v.1 = .inr r → r.TablesOnce s.1.1 listOne tsrc) :
    T.RouteLabels listOne tsrc s → T.RouteLabels listOne tsrc (T.tag3State X M hostIn legs root stem fringe d s) := by
  intro hs
  obtain ⟨L', hG⟩ := Shape.tag3Gather_labels listOne tsrc X entrance M s hostIn legs physical old shape col sh bg P
    typed vacOne vacTypes vacPorts cupsOld W F htr hold FJ FS once
  obtain ⟨rest, -, -, shape₂, W₂, -, C, -, -, -, -, -, -⟩ :=
    Shape.tag3Gather_next T X entrance M s hostIn legs physical old shape col sh bg P FR typed vacOne vacTypes
      vacPorts cupsOld W F
  set D₀ := clearData₀ s hostIn legs old root stem fringe rf with hD₀
  set G := T.tag3Gathered X M D₀ d s.freshBase s.1.1.length rest with hGd
  set s₂ := T.tag3GatherState X M D₀ d rest s with hs₂
  have Wg : WrittenData T M s₂.1 G.hostIn G.legs (T.stemPhysical M G.root G.stem G.fringe) G.old G.root G.stem
      G.fringe := W₂
  have hChord := tag3StateChord_routeStep listOne tsrc shape₂ Wg bg C (hG rest).2
  have e : T.tag3State X M hostIn legs root stem fringe d s = T.tag3StateFrom X M D₀ d rest s :=
    T.tag3StateFrom_eq X M (clearData₀_sameCore s hostIn legs [] old root stem fringe (fun _ => 0) rf) d [] rest s
  rw [e]
  exact hChord.1 ((hG rest).1 hs)

end ReplayTable

namespace CoreProg

section Core

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (tab : FuseTables) {G : Type} [CommGroup G]
  [Fintype (CommGroup.torsion G)] {k : ℕ} (lt : ScaleLedgers G k)

variable {T}

variable (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) in
/-- **The move of tag 3 at a state and a row carries the label invariants of a state** (for
Lemma 14.13): on a written route-typed shape whose corner-labelled nodes on the live legs are the
corners, at a row whose
map is the live map and whose dart is a white bigon; when the transport is a table of list `1` continuing the letters
it copies, the old labels have no table source and the owner recipes of the old nodes continue every letter at most
once. -/
theorem tag3Core_routeLabels [CharZero K] (X : T.FoldedExtraction) (val : ScalarLedger G k →* K)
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
    (F : StemFaces T M s.1.1 old stem fringe rf) (htc : T.TransportContinues listOne tsrc)
    (hold : ∀ l ∈ T.oldLabels, listOne l = true → ∀ n k j, tsrc l n k j = none)
    (once : ∀ v ∈ old, ∀ r, v.1 = .inr r → r.TablesOnce s.1.1.1 listOne tsrc) :
    T.RouteLabels listOne tsrc s.1 → T.RouteLabels listOne tsrc (tag3Core T tab lt s step).1 := by
  have A := readDataTab_agree hM W hcn
  obtain ⟨hu, -⟩ := tag3P_shape_run tab lt X val htab hlt entrance M s hostIn legs physical old shape col sh bg P
    typed vacOne vacTypes vacPorts cupsOld W F _ A
  unfold tag3Core
  rw [t3Ctx_readMap hM W hcn bg, hu]
  exact ReplayTable.Shape.tag3State_routeLabels T listOne tsrc X entrance M s.1 _ _ physical old
    (shape.of_agree col A.hostIn A.legs) col sh bg P FR typed vacOne vacTypes vacPorts cupsOld (W.of_agree A)
    (F.of_agree A.stem A.fringe) (fun _ => htc.2) hold (X.fuseJoinsStmt_of htc) (X.fuseStartsStmt_of htc) once

end Core

end CoreProg

end SymPlGH.Record.Direct
