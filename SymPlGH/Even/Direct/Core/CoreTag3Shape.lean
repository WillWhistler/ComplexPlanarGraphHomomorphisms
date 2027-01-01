module

public import SymPlGH.Even.Direct.Core.CoreTag3Prog
public import SymPlGH.Even.Direct.DataAgree
public import SymPlGH.Even.Direct.Tag3.Tag3MoveGrowth

/-!
# The program of the move of tag 3 at a white bigon of a route-typed shape

Theorem 14.10 and Lemmas 14.20, 14.23 and 14.34:
the program of the move of tag 3 (`tag3Program`) computes the move when its table holds the drawing data of the state and
the fusions of the gather take their disks (`tag3P_run`). At a white bigon of a route-typed shape both hold at the
drawing data of a table (`tabHostIn`, `tabLegs`, `tabRoot`, `tabStem`, `tabFringe`) that agrees with written data of
the shape at the black darts and the vertices (`LiveMap.DataAgree`): the first by definition
(`clearData₀_tab_sameCore`); for the second, those data write the shape as well (`Shape.of_agree`,
`WrittenData.of_agree`, `StemFaces.of_agree`), so the fusions of its gather take their disks
(`ReplayTable.Shape.tag3State_fuses`, from `ReplayTable.Shape.tag3Gather_fuses`). So the run of the program is the
move at the data of the table, with a ledger of its scale (`tag3P_shape_run`); it grows the replay state as
`MoveGrowth` asks (`tag3P_moveGrowth`) and writes a route-typed shape of the live map after the cut (`tag3P_next`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Record.Direct.LiveMap

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The fusions of the gather of the move of tag 3 take their disks** at a white bigon of a route-typed shape
(for Lemma 14.13): at the drawing data of written data of the shape, with no old nodes and no face
assignment, the data the move reads (`tag3State`). -/
theorem Shape.tag3State_fuses (X : T.FoldedExtraction) (entrance : MacroState) (M : LiveMap)
    (s : MacroState) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex)
    (shape : Shape T entrance M s hostIn legs [] physical old) (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i)
    {d : ℕ} (bg : M.WhiteBigonAt d) {R : RouteTyping}
    (P : T.PhysicalOne R) (typed : s.RouteTyped T R)
    (vacOne : ∀ s', ∀ ω ∈ T.vacua s', R.listOne ω = false)
    (vacTypes : ∀ s', ∀ ω ∈ T.vacua s', ∀ t ∈ R.types ω, t = (([] : Word), [(X.vacLetter ω, true)]))
    (vacPorts : ∀ v ∈ old, T.VacuumNode v → ∃ ω r, v = (.inl ω, [(r, false)]))
    (cupsOld : ∀ v ∈ old, ∀ vb va J₀, v.1 = .inr (.comp (.tensor vb va) J₀) →
      (∀ w, vb = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.word w)) ∧
        ∀ w, va = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.word w))
    {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf} {rf : ℕ → ℕ}
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (F : StemFaces T M s.1 old stem fringe rf) :
    X.GatherFuses M (T.tag3ClearedD M (clearData₀ s hostIn legs [] root stem fringe fun _ => 0) d s.freshBase
        s.1.1.length) d s.freshBase (sweepName s.freshBase 5 4)
      (T.tag3ClearedW M (clearData₀ s hostIn legs [] root stem fringe fun _ => 0) d s.freshBase s.1.1.length)
      (T.tag3Interior M (clearData₀ s hostIn legs [] root stem fringe fun _ => 0) d s.freshBase s.1.1.length) []
      (bigonIO (T.tag3Interior M (clearData₀ s hostIn legs [] root stem fringe fun _ => 0) d s.freshBase
        s.1.1.length) (sweepName s.freshBase 5 4)
        (T.tag3ClearedW M (clearData₀ s hostIn legs [] root stem fringe fun _ => 0) d s.freshBase s.1.1.length)) := by
  obtain ⟨rest, h⟩ := Shape.tag3Gather_fuses T X entrance M s hostIn legs physical old shape col sh bg P typed vacOne
    vacTypes vacPorts cupsOld W F
  have hs := clearData₀_sameCore s hostIn legs old [] root stem fringe rf fun _ => 0
  rw [T.tag3ClearedW_eq M hs, T.tag3Interior_eq M hs] at h
  exact FoldedExtraction.GatherFuses.of_sameCore X M (T.tag3ClearedD_sameCore M hs d _ _) d _ _ _ _ _ _
    (FoldedExtraction.GatherFuses.rest X M _ d _ _ _ _ rest [] _ h)

end ReplayTable

namespace CoreProg

/-! ## The drawing data of a table -/

/-- The host ribbons read by the corners, in a table of drawing data. -/
def tabHostIn (t : DataTab) (i : ℕ) : ℕ := (tabAt t i).1

/-- The COPY legs, in a table of drawing data. -/
def tabLegs (t : DataTab) (i : ℕ) : List ℕ := (tabAt t i).2.1

/-- The roots of the stems, in a table of drawing data. -/
def tabRoot (t : DataTab) (i : ℕ) : ℕ := (tabAt t i).2.2.1

/-- The stems, in a table of drawing data. -/
def tabStem (t : DataTab) (i : ℕ) : List StripLink := (tabAt t i).2.2.2.1

/-- The fringe leaves, in a table of drawing data. -/
def tabFringe (t : DataTab) (i : ℕ) : List FringeLeaf := (tabAt t i).2.2.2.2

/-- **The data before the clearing at the drawing data of a table** have the drawing data of the table. -/
theorem clearData₀_tab_sameCore (s : MacroState) (t : DataTab) :
    (clearData₀ s (tabHostIn t) (tabLegs t) [] (tabRoot t) (tabStem t) (tabFringe t) fun _ => 0).SameCore
      (toClear (s.1.extendWords [.empty]) t) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## The program at a white bigon of a route-typed shape -/

section Shape

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (tab : FuseTables) {G : Type} [CommGroup G]
  [Fintype (CommGroup.torsion G)] {k : ℕ} (lt : ScaleLedgers G k)

/-- **The program of the move of tag 3 at a white bigon of a route-typed shape** (for Lemma 14.13):
from a table that agrees with written data of the shape at the black darts and the vertices, with tables
and ledgers of the folded extraction, the run is the move at the drawing data of the table and a ledger whose value
is the value of the ledger of the state times the scale of the move and `q⁻¹`. -/
theorem tag3P_shape_run (X : T.FoldedExtraction) (val : ScalarLedger G k →* K) (htab : tab.Correct T X)
    (hlt : lt.Correct X val) (entrance : MacroState) (M : LiveMap) (s : DirectState MacroState G k)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex)
    (shape : Shape T entrance M s.1 hostIn legs [] physical old) (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i)
    {d : ℕ} (bg : M.WhiteBigonAt d) {R : RouteTyping} (P : T.PhysicalOne R) (typed : s.1.RouteTyped T R)
    (vacOne : ∀ s', ∀ ω ∈ T.vacua s', R.listOne ω = false)
    (vacTypes : ∀ s', ∀ ω ∈ T.vacua s', ∀ t ∈ R.types ω, t = (([] : Word), [(X.vacLetter ω, true)]))
    (vacPorts : ∀ v ∈ old, T.VacuumNode v → ∃ ω r, v = (.inl ω, [(r, false)]))
    (cupsOld : ∀ v ∈ old, ∀ vb va J₀, v.1 = .inr (.comp (.tensor vb va) J₀) →
      (∀ w, vb = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.1.word w)) ∧
        ∀ w, va = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.1.word w))
    {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf} {rf : ℕ → ℕ}
    (W : WrittenData T M s.1.1 hostIn legs physical old root stem fringe)
    (F : StemFaces T M s.1.1 old stem fringe rf) (t₀ : DataTab)
    (A : M.DataAgree hostIn (tabHostIn t₀) legs (tabLegs t₀) root (tabRoot t₀) stem (tabStem t₀) fringe
      (tabFringe t₀)) :
    let r := (tag3Program tab lt (ofTable T) (CompileProg.physList T)).run ((s.1, s.2), (t₀, t3Ctx M d))
    r.1 = T.tag3State X M (tabHostIn t₀) (tabLegs t₀) (tabRoot t₀) (tabStem t₀) (tabFringe t₀) d s.1 ∧
      val r.2 = val s.2 * T.tag3Scale X M (tabHostIn t₀) (tabLegs t₀) (tabRoot t₀) (tabStem t₀) (tabFringe t₀) d s.1 *
        (T.q : K)⁻¹ := by
  have hF := ReplayTable.Shape.tag3State_fuses T X entrance M s.1 _ _ physical old
    (shape.of_agree col A.hostIn A.legs) col sh bg P typed vacOne vacTypes vacPorts cupsOld (W.of_agree A)
    (F.of_agree A.stem A.fringe)
  exact tag3P_run tab lt X val htab hlt M d s.1 s.2 t₀ _ _ _ _ _ (clearData₀_tab_sameCore s.1 t₀) hF

open scoped Classical in
/-- **The program of the move of tag 3 grows the replay state as `MoveGrowth` asks** (Lemma 14.23) at a white bigon of a
route-typed shape of a live map with at most `n` darts, from a table that agrees with written data of the shape at
the black darts and the vertices, when the scale factors of the extraction and `q` are values of ledgers whose
exponents are at most `C` and `Cq`. -/
theorem tag3P_moveGrowth [CharZero K] (X : T.FoldedExtraction) (val : ScalarLedger G k →* K)
    (inj : Function.Injective val) (htab : tab.Correct T X) (hlt : lt.Correct X val) {C Cq : ℕ}
    (hX : X.FactorsRep val C) (hq : LedgerRep val Cq (T.q : K)) (entrance : MacroState) (M M' : LiveMap)
    (s : DirectState MacroState G k) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex)
    (shape : Shape T entrance M s.1 hostIn legs [] physical old) (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i)
    {d : ℕ} (bg : M.WhiteBigonAt d) (col' : M'.Coloured)
    (sh' : ∀ i < M'.count, M'.shore (M'.rot i) = M'.shore i ∧ M'.shore (M'.pair i) = !M'.shore i)
    (step : M.CutStep M' (dartCrosswalk M.count (M.bigonErased d)) (fun o => M.bigonSplice d (M.rot o)) M.pair)
    {R : RouteTyping} (P : T.PhysicalOne R) (FR : X.FuseRouteTyped R) (typed : s.1.RouteTyped T R)
    (vacOne : ∀ s', ∀ ω ∈ T.vacua s', R.listOne ω = false)
    (vacTypes : ∀ s', ∀ ω ∈ T.vacua s', ∀ t ∈ R.types ω, t = (([] : Word), [(X.vacLetter ω, true)]))
    (vacPorts : ∀ v ∈ old, T.VacuumNode v → ∃ ω r, v = (.inl ω, [(r, false)]))
    (cupsOld : ∀ v ∈ old, ∀ vb va J₀, v.1 = .inr (.comp (.tensor vb va) J₀) →
      (∀ w, vb = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.1.word w)) ∧
        ∀ w, va = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.1.word w))
    {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf} {rf : ℕ → ℕ}
    (W : WrittenData T M s.1.1 hostIn legs physical old root stem fringe)
    (F : StemFaces T M s.1.1 old stem fringe rf) {n : ℕ} (hn : M.count ≤ n) (t₀ : DataTab)
    (A : M.DataAgree hostIn (tabHostIn t₀) legs (tabLegs t₀) root (tabRoot t₀) stem (tabStem t₀) fringe
      (tabFringe t₀)) :
    MoveGrowth T (tag3GrowthConst X.vacLetters.length
      (∑ t : CommGroup.torsion G, (finiteTypeBitEncoding (CommGroup.torsion G)).size t) k C Cq) n s
      ((tag3Program tab lt (ofTable T) (CompileProg.physList T)).run ((s.1, s.2), (t₀, t3Ctx M d))) := by
  obtain ⟨hu, hf⟩ := tag3P_shape_run tab lt X val htab hlt entrance M s hostIn legs physical old shape col sh bg P
    typed vacOne vacTypes vacPorts cupsOld W F t₀ A
  exact ReplayTable.Shape.tag3_moveGrowth T X entrance M M' s _ _ _ physical old (shape.of_agree col A.hostIn A.legs)
    col sh bg col' sh' step P FR typed vacOne vacTypes vacPorts cupsOld (W.of_agree A) (F.of_agree A.stem A.fringe)
    val inj hX hq hn hu hf

/-- **The program of the move of tag 3 writes the live map after the cut** (for Lemma 14.13) at a white
bigon of a route-typed shape, from a table that agrees with written data of the shape at the black darts and the
vertices: its state has the value of the state up to `tag3Scale · q⁻¹` at the drawing data of the table, the scale a
unit, is a shape of the live map after the cut, and is route-typed. -/
theorem tag3P_next [CharZero K] (X : T.FoldedExtraction) (val : ScalarLedger G k →* K) (htab : tab.Correct T X)
    (hlt : lt.Correct X val) (entrance : MacroState) (M M' : LiveMap) (s : DirectState MacroState G k)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex)
    (shape : Shape T entrance M s.1 hostIn legs [] physical old) (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i)
    {d : ℕ} (bg : M.WhiteBigonAt d) (col' : M'.Coloured)
    (sh' : ∀ i < M'.count, M'.shore (M'.rot i) = M'.shore i ∧ M'.shore (M'.pair i) = !M'.shore i)
    (step : M.CutStep M' (dartCrosswalk M.count (M.bigonErased d)) (fun o => M.bigonSplice d (M.rot o)) M.pair)
    {R : RouteTyping} (P : T.PhysicalOne R) (FR : X.FuseRouteTyped R) (typed : s.1.RouteTyped T R)
    (vacOne : ∀ s', ∀ ω ∈ T.vacua s', R.listOne ω = false)
    (vacTypes : ∀ s', ∀ ω ∈ T.vacua s', ∀ t ∈ R.types ω, t = (([] : Word), [(X.vacLetter ω, true)]))
    (vacPorts : ∀ v ∈ old, T.VacuumNode v → ∃ ω r, v = (.inl ω, [(r, false)]))
    (cupsOld : ∀ v ∈ old, ∀ vb va J₀, v.1 = .inr (.comp (.tensor vb va) J₀) →
      (∀ w, vb = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.1.word w)) ∧
        ∀ w, va = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.1.word w))
    {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf} {rf : ℕ → ℕ}
    (W : WrittenData T M s.1.1 hostIn legs physical old root stem fringe)
    (F : StemFaces T M s.1.1 old stem fringe rf) (t₀ : DataTab)
    (A : M.DataAgree hostIn (tabHostIn t₀) legs (tabLegs t₀) root (tabRoot t₀) stem (tabStem t₀) fringe
      (tabFringe t₀)) :
    let r := (tag3Program tab lt (ofTable T) (CompileProg.physList T)).run ((s.1, s.2), (t₀, t3Ctx M d))
    ∃ (hostIn' : ℕ → ℕ) (legs' : ℕ → List ℕ) (physical' old' : List MacroVertex),
      macroDenote T.alphabet s.1.1 = T.tag3Scale X M (tabHostIn t₀) (tabLegs t₀) (tabRoot t₀) (tabStem t₀)
        (tabFringe t₀) d s.1 * (T.q : K)⁻¹ * macroDenote T.alphabet r.1.1 ∧
      T.tag3Scale X M (tabHostIn t₀) (tabLegs t₀) (tabRoot t₀) (tabStem t₀) (tabFringe t₀) d s.1 ≠ 0 ∧
      Shape T entrance M' r.1 hostIn' legs' [] physical' old' ∧ r.1.RouteTyped T R := by
  obtain ⟨hu, -⟩ := tag3P_shape_run tab lt X val htab hlt entrance M s hostIn legs physical old shape col sh bg P
    typed vacOne vacTypes vacPorts cupsOld W F t₀ A
  dsimp only
  rw [hu]
  exact ReplayTable.Shape.tag3State_next_of T X entrance M M' s.1 _ _ physical old
    (shape.of_agree col A.hostIn A.legs) col sh bg col' sh' step P FR typed vacOne vacTypes vacPorts cupsOld
    (W.of_agree A) (F.of_agree A.stem A.fringe)

end Shape

end CoreProg

end SymPlGH.Record.Direct
