module

public import SymPlGH.Paper.Section14RecordMoveWBTermForm
public import SymPlGH.Paper.Section14RecordKitFormOps

/-!
# The unshaded bigon on records: one term in three stages (Theorem 14.10)

One term of the unshaded bigon is, on the open state, the vacuum step (`OState.wbVacStage`), the host visit
(`OState.wbVisitState`) and the merge (`OState.wbUNext`). On records each stage is a record step that describes the
cleaned state after it, keeps the invariants between the stages and the sound forms, and stays within its bounds:

* `WBVacSpec`: the base vector of the left side leaves the disk through the crossing on the leg of the deleted `Q`;
  the disk stays unrotated, now on the first sides of `psX` and of the stack `psQ` of `Q`, and the trees of the two
  vertices keep their shapes (`StackShape`, `VisitShape`) with `psQ`;
* `WBVisitSpec`: the string of `Q` is carried across the part of `F₁`, at most three program nodes for each corner
  leaf and hanging tree, and one expression node for each dart and each hanging tree;
* `WBMergeSpec`: the bigon merges, on the darts of the cut, with the dart code `wbCode`.

`WBDiskFacts` collects the facts of the cleaned cleared state that read the disk. `wbTermSpec_of_stages`: the three
stages give `WBTermSpec`, with `termOf = wbTermOf K K.wire`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

/-! ## Corners and leaves -/

mutual
theorem RTree.wb_corners_le_leaves : ∀ t : RTree, t.corners ≤ t.leaves
  | .equality cs => RForest.wb_corners_le_leaves cs
  | .crossing _ _ _ c => RTree.wb_corners_le_leaves c
  | .readout _ _ _ _ => by simp [RTree.corners, RTree.leaves]
  | .corner _ => by simp [RTree.corners, RTree.leaves]

theorem RForest.wb_corners_le_leaves : ∀ cs : RForest, cs.corners ≤ cs.leaves
  | .nil => le_refl _
  | .cons t rest => by
      simp only [RForest.corners, RForest.leaves]
      have := RTree.wb_corners_le_leaves t
      have := RForest.wb_corners_le_leaves rest
      omega
end

theorem Record.wb_treeCorners_le (r : Record) : r.treeCorners ≤ r.treeLeaves := by
  unfold Record.treeCorners Record.treeLeaves
  induction r.trees with
  | nil => simp
  | cons t l ih =>
      simp only [List.map_cons, List.sum_cons]
      have := RTree.wb_corners_le_leaves t
      omega

/-! ## The stack of the deleted `Q` after the vacuum step -/

/-- **Whether a stack stands on the stem of the deleted `Q`** after the vacuum step at the dart `i`: the tree of the
vertex of `φ i`, or its first further leg when it is an equality tensor, is a crossing. -/
def Record.hasQ (r : Record) (i : ℕ) : Bool :=
  let T : RTree := match r.wbTreeAt (r.graph.F i) with
    | .equality (.cons T _) => T
    | T => T
  match T with
  | .crossing _ _ _ _ => true
  | _ => false

/-! ## The states of the stages -/

section States

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt]

/-- **The vacuum step of the term `τ`** at the white bigon `d` of the lift `st.liftAt c`: the state, the stack of the
deleted `Q`, and the map of the disk. -/
def wbVacOut (Kt : OpenKit) (vac : Letter → ℕ → ℂ) (st : OState Dt) (c d : Dt) (τ : NFTerm) :
    OState Dt × StripStack × (List ℕ → ℂ) :=
  OState.wbVacStage Kt vac ((st.liftAt c).wbClear Kt d) d ((st.liftAt c).wbRecY d).1 ((st.liftAt c).wbPsX Kt d)
    ((st.liftAt c).wbPsY Kt d) ((st.liftAt c).wbPartsY d).2.2 τ

/-- **The state after the host visit of the term `τ`.** -/
def wbVisitOut (Kt : OpenKit) (vac : Letter → ℕ → ℂ) (st : OState Dt) (c d : Dt) (τ : NFTerm) : OState Dt :=
  OState.wbVisitState Kt vac ((st.liftAt c).wbClear Kt d) d ((st.liftAt c).wbRecY d).1 ((st.liftAt c).wbPsX Kt d)
    ((st.liftAt c).wbPsY Kt d) ((st.liftAt c).wbPartsY d).2.2 τ

end States

/-- The expression nodes the merge writes, at most. -/
def mergeExprBound (lam : ℕ) : ℕ := 49 * lam + 40

section Specs

variable (Kt : OpenKit) (K : RecordKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ) (vac : Letter → ℕ → ℂ)
  (clean : ∀ {E : Type} [Fintype E] [DecidableEq E], OState E → OState E)

/-- **The facts of the cleaned cleared state that read the disk** (for `wbTermOf_disk`): the disk is the only white
face holding `d`, outside the outer face, reading the first sides of the two stacks, which are distinct legs whose
letters are those of the cleared state. -/
def WBDiskFacts : Prop :=
  ∀ {Dt : Type} [Fintype Dt] [DecidableEq Dt] (st : OState Dt) (ds : List Dt) (c d : Dt),
    UInv Kt letters decs PM st → st.Clean → st.pieces = [.face ds] → LiftSpot st ds c → OpenInv Kt letters decs PM (st.liftAt c) →
    WBAt (st.liftAt c) d →
    (∀ w ∈ (clean ((st.liftAt c).wbClear Kt d)).whites, d ∈ w.ds →
      w = ⟨[facePerm (st.liftAt c).S d, d], (st.liftAt c).wbClearR Kt d⟩) ∧
    (∀ ds₀, (clean ((st.liftAt c).wbClear Kt d)).pieces = [.face ds₀] → d ∉ ds₀) ∧
    (clean ((st.liftAt c).wbClear Kt d)).deco.reading [facePerm (st.liftAt c).S d, d] =
      (stackFirst ((st.liftAt c).wbPsX Kt d) ++ stackFirst ((st.liftAt c).wbPsY Kt d)).map Sum.inl ∧
    (stackFirst ((st.liftAt c).wbPsX Kt d) ++ stackFirst ((st.liftAt c).wbPsY Kt d)).Nodup ∧
    ((st.liftAt c).wbClear Kt d).legWord (stackFirst ((st.liftAt c).wbPsX Kt d) ++ stackFirst ((st.liftAt c).wbPsY Kt d)) =
      (stackFirst ((st.liftAt c).wbPsX Kt d) ++ stackFirst ((st.liftAt c).wbPsY Kt d)).map
        (clean ((st.liftAt c).wbClear Kt d)).ltr

/-- **The vacuum step on records** (proof of Theorem 14.10, `The content`). Let the record `r` (after the clearing)
describe the cleaned cleared state with the enumeration `e`, with its disk unrotated and the shapes of the two vertex
trees, and let `termOf r i` be a one-term expansion of the disk (`i = e d`). Then `vacR r i` describes, with some
naming and the same darts, the cleaned state after the vacuum step, with its disk unrotated on the first sides of
`psX` and of the stack `psQ` of `Q`, and the shapes with `psQ`; it keeps the invariants, the forms, the dart code,
the exponent, the leaves and the hanging trees, adds at most one crossing, and writes at most `12 + 2(2c + ρ)` program nodes, `c` the
crossings and `ρ` the readout leaves of the trees (three for each crossing it adds counted in), and thirty expression
nodes. -/
def WBVacSpec (termOf : Record → ℕ → NFTerm) (vacR : Record → ℕ → Record) : Prop :=
  KitLaws Kt letters decs → WhiteLaws Kt decs PM K.bank vac K.gen →
  ∀ ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f),
  ops.rotInv = true →
  MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f) → K.DetachedLocal →
  (∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) →
  (∀ N, (K.bank true (K.wire N) ∨ K.bank false (K.wire N)) →
    (K.base N).src = [] ∧ (K.base N).tgt = [K.wire N] ∧ ∀ a, (K.base N).f [a] [] = vac (K.wire N) a) →
  ∀ {Dt : Type} [Fintype Dt] [DecidableEq Dt] (st : OState Dt) (r : Record) (nm : Naming)
    (e : Dt ≃ Fin r.graph.count) (ds : List Dt) (c d : Dt),
    UInv Kt letters decs PM st → st.Clean → st.pieces = [.face ds] → LiftSpot st ds c → OpenInv Kt letters decs PM (st.liftAt c) →
    WBAt (st.liftAt c) d →
    DenotesE Kt K r nm e (clean ((st.liftAt c).wbClear Kt d)) → StageInv K letters r → r.FormsSound K Kt →
    DiskUnrotated K r nm (e d).val ((st.liftAt c).wbPsX Kt d) ((st.liftAt c).wbPsY Kt d)
      (((st.liftAt c).wbClear Kt d).legWord
        (stackFirst ((st.liftAt c).wbPsX Kt d) ++ stackFirst ((st.liftAt c).wbPsY Kt d))) →
    StackShape r nm (e d).val
      (((st.liftAt c).wbClear Kt d).cname ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.left⁻¹ d)))
      ((st.liftAt c).wbPsX Kt d) →
    StackShape r nm (e (facePerm (st.liftAt c).S d)).val
      (((st.liftAt c).wbClear Kt d).cname ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.right d)))
      ((st.liftAt c).wbPsY Kt d) →
    VisitShape r (e d).val (e (facePerm (st.liftAt c).S d)).val
      (((st.liftAt c).wbClear Kt d).cname ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.right d)))
      (((st.liftAt c).wbClear Kt d).cname ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.left⁻¹ d)))
      ((st.liftAt c).wbPsY Kt d) →
    NFExpansion Kt.dim Kt.q Kt.pass K.bank vac K.gen
        (((st.liftAt c).wbClear Kt d).legWord
          (stackFirst ((st.liftAt c).wbPsX Kt d) ++ stackFirst ((st.liftAt c).wbPsY Kt d)))
        ((st.liftAt c).wbClearR Kt d) [termOf r (e d).val] →
    ∃ (nm' : Naming) (e' : Dt ≃ Fin (vacR r (e d).val).graph.count),
      DenotesE Kt K (vacR r (e d).val) nm' e' (clean (wbVacOut Kt vac st c d (termOf r (e d).val)).1) ∧
      (∀ x, (e' x).val = (e x).val) ∧
      StageInv K letters (vacR r (e d).val) ∧ (vacR r (e d).val).FormsSound K Kt ∧
      DiskUnrotated K (vacR r (e d).val) nm' (e d).val ((st.liftAt c).wbPsX Kt d)
        (wbVacOut Kt vac st c d (termOf r (e d).val)).2.1
        ((wbVacOut Kt vac st c d (termOf r (e d).val)).1.legWord
          (stackFirst ((st.liftAt c).wbPsX Kt d) ++ stackFirst (wbVacOut Kt vac st c d (termOf r (e d).val)).2.1)) ∧
      StackShape (vacR r (e d).val) nm' (e d).val
        (((st.liftAt c).wbClear Kt d).cname ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.left⁻¹ d)))
        ((st.liftAt c).wbPsX Kt d) ∧
      StackShape (vacR r (e d).val) nm' (e (facePerm (st.liftAt c).S d)).val
        (((st.liftAt c).wbClear Kt d).cname ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.right d)))
        (wbVacOut Kt vac st c d (termOf r (e d).val)).2.1 ∧
      VisitShape (vacR r (e d).val) (e d).val (e (facePerm (st.liftAt c).S d)).val
        (((st.liftAt c).wbClear Kt d).cname ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.right d)))
        (((st.liftAt c).wbClear Kt d).cname ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.left⁻¹ d)))
        (wbVacOut Kt vac st c d (termOf r (e d).val)).2.1 ∧
      (vacR r (e d).val).graph = r.graph ∧ (vacR r (e d).val).q = r.q ∧
      (vacR r (e d).val).treeCorners = r.treeCorners ∧ (vacR r (e d).val).treeReadouts = r.treeReadouts ∧
      (vacR r (e d).val).vertexTrees.length = r.vertexTrees.length ∧
      (vacR r (e d).val).treeLeaves = r.treeLeaves ∧ (vacR r (e d).val).hangCount = r.hangCount ∧
      (vacR r (e d).val).programNodes + 3 * (vacR r (e d).val).treeCrossings ≤
        r.programNodes + 3 * r.treeCrossings + 12 + 2 * (2 * r.treeCrossings + r.treeReadouts) ∧
      (vacR r (e d).val).treeCrossings ≤ r.treeCrossings + 1 ∧
      (vacR r (e d).val).exprNodes ≤ r.exprNodes + 30

/-- **The host visit on records** (proof of Theorem 14.10, `The diagram`). Let the record `r` (after the vacuum step of
the term `τ`) describe the cleaned state after the vacuum step, as `WBVacSpec` gives it. Then `visitR r i` describes,
with some naming and the same darts, the cleaned state after the host visit, with the shapes `VOut` the merge reads (for `r.hasQ i`);
it keeps the invariants, the forms, the dart code, the exponent and the leaves, adds at most one crossing for each
corner leaf, each vertex and each hanging tree, and writes at most three program nodes
for each corner leaf, each vertex and each hanging tree, one for each face and one for each item a face can hold (two
for each crossing and one for each readout leaf; crossings counted three each), and one expression node for each
dart, two for each hanging tree, five for each face and five for each item a face can hold, and ten more. -/
def WBVisitSpec (VOut : ∀ {E : Type} [Fintype E] [DecidableEq E], OState E → E → E → NFTerm → Record → Naming → ℕ → Bool → Prop)
    (visitR : Record → ℕ → Record) : Prop :=
  KitLaws Kt letters decs → WhiteLaws Kt decs PM K.bank vac K.gen →
  ∀ ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f),
  ops.rotInv = true →
  MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f) → K.DetachedLocal →
  (∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) →
  ∀ {Dt : Type} [Fintype Dt] [DecidableEq Dt] (st : OState Dt) (r : Record) (nm : Naming)
    (e : Dt ≃ Fin r.graph.count) (ds : List Dt) (c d : Dt) (τ : NFTerm),
    UInv Kt letters decs PM st → st.Clean → st.pieces = [.face ds] → LiftSpot st ds c → OpenInv Kt letters decs PM (st.liftAt c) →
    WBAt (st.liftAt c) d →
    NFExpansion Kt.dim Kt.q Kt.pass K.bank vac K.gen
        (((st.liftAt c).wbClear Kt d).legWord
          (stackFirst ((st.liftAt c).wbPsX Kt d) ++ stackFirst ((st.liftAt c).wbPsY Kt d)))
        ((st.liftAt c).wbClearR Kt d) [τ] →
    DenotesE Kt K r nm e (clean (wbVacOut Kt vac st c d τ).1) → StageInv K letters r → r.FormsSound K Kt →
    DiskUnrotated K r nm (e d).val ((st.liftAt c).wbPsX Kt d) (wbVacOut Kt vac st c d τ).2.1
      ((wbVacOut Kt vac st c d τ).1.legWord
        (stackFirst ((st.liftAt c).wbPsX Kt d) ++ stackFirst (wbVacOut Kt vac st c d τ).2.1)) →
    StackShape r nm (e d).val
      (((st.liftAt c).wbClear Kt d).cname ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.left⁻¹ d)))
      ((st.liftAt c).wbPsX Kt d) →
    StackShape r nm (e (facePerm (st.liftAt c).S d)).val
      (((st.liftAt c).wbClear Kt d).cname ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.right d)))
      (wbVacOut Kt vac st c d τ).2.1 →
    VisitShape r (e d).val (e (facePerm (st.liftAt c).S d)).val
      (((st.liftAt c).wbClear Kt d).cname ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.right d)))
      (((st.liftAt c).wbClear Kt d).cname ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.left⁻¹ d)))
      (wbVacOut Kt vac st c d τ).2.1 →
    ∃ (nm' : Naming) (e' : Dt ≃ Fin (visitR r (e d).val).graph.count),
      DenotesE Kt K (visitR r (e d).val) nm' e' (clean (wbVisitOut Kt vac st c d τ)) ∧
      (∀ x, (e' x).val = (e x).val) ∧
      StageInv K letters (visitR r (e d).val) ∧ (visitR r (e d).val).FormsSound K Kt ∧
      VOut st c d τ (visitR r (e d).val) nm' (e d).val (r.hasQ (e d).val) ∧
      (visitR r (e d).val).graph = r.graph ∧ (visitR r (e d).val).q = r.q ∧
      (visitR r (e d).val).treeCorners = r.treeCorners ∧ (visitR r (e d).val).treeReadouts = r.treeReadouts ∧
      (visitR r (e d).val).vertexTrees.length = r.vertexTrees.length ∧
      (visitR r (e d).val).treeLeaves = r.treeLeaves ∧
      (visitR r (e d).val).programNodes + 3 * (visitR r (e d).val).treeCrossings ≤
        r.programNodes + 3 * r.treeCrossings + 3 * (r.treeCorners + r.vertexTrees.length + r.hangCount) +
          (r.graph.count + 1) + (2 * r.treeCrossings + r.treeReadouts) ∧
      (visitR r (e d).val).treeCrossings ≤
        r.treeCrossings + r.treeCorners + r.vertexTrees.length + r.hangCount ∧
      (visitR r (e d).val).exprNodes ≤ r.exprNodes + r.graph.count + 2 * r.hangCount + 5 * (r.graph.count + 1) +
        5 * (2 * r.treeCrossings + r.treeReadouts) + 10

/-- **The merge on records** (proof of Theorem 14.10, `The diagram`). Let the record `r` (after the host visit of the
term `τ`) describe the cleaned state after the host visit, with the shapes `VOut` for some `vis`. Then `mergeR vis r i` describes, with
some naming and an enumeration of the cut, the cleaned state after the term; it keeps the invariants and the forms,
has the dart code `wbCode`, the exponent one less, two corner leaves fewer, the readout leaves and the vertex trees,
and writes at most seven program nodes and two for each item a face can hold (two for each crossing and one for each
readout leaf; crossings counted three each) and `mergeExprBound λ` expression nodes. -/
def WBMergeSpec (VOut : ∀ {E : Type} [Fintype E] [DecidableEq E], OState E → E → E → NFTerm → Record → Naming → ℕ → Bool → Prop)
    (mergeR : Bool → Record → ℕ → Record) : Prop :=
  KitLaws Kt letters decs → WhiteLaws Kt decs PM K.bank vac K.gen →
  ∀ ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f),
  ops.rotInv = true →
  MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f) → K.DetachedLocal →
  (∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) →
  ∀ {Dt : Type} [Fintype Dt] [DecidableEq Dt] (st : OState Dt) (r : Record) (nm : Naming)
    (e : Dt ≃ Fin r.graph.count) (ds : List Dt) (c d : Dt) (τ : NFTerm),
    UInv Kt letters decs PM st → st.Clean → st.pieces = [.face ds] → LiftSpot st ds c → OpenInv Kt letters decs PM (st.liftAt c) →
    ∀ h : WBAt (st.liftAt c) d,
    NFExpansion Kt.dim Kt.q Kt.pass K.bank vac K.gen
        (((st.liftAt c).wbClear Kt d).legWord
          (stackFirst ((st.liftAt c).wbPsX Kt d) ++ stackFirst ((st.liftAt c).wbPsY Kt d)))
        ((st.liftAt c).wbClearR Kt d) [τ] →
    DenotesE Kt K r nm e (clean (wbVisitOut Kt vac st c d τ)) → StageInv K letters r → r.FormsSound K Kt →
    ∀ vis : Bool, VOut st c d τ r nm (e d).val vis → 0 < r.q →
    ∃ (nm' : Naming) (e' : (h.move.cut (st.liftAt c).C).Dart ≃ Fin (mergeR vis r (e d).val).graph.count),
      DenotesE Kt K (mergeR vis r (e d).val) nm' e' (clean ((st.liftAt c).wbUNext Kt vac d h τ)) ∧
      StageInv K letters (mergeR vis r (e d).val) ∧ (mergeR vis r (e d).val).FormsSound K Kt ∧
      (mergeR vis r (e d).val).graph = wbCode r.graph (e d).val ∧ (mergeR vis r (e d).val).q + 1 = r.q ∧
      (mergeR vis r (e d).val).treeCorners + 2 = r.treeCorners ∧
      (mergeR vis r (e d).val).treeReadouts = r.treeReadouts ∧
      (mergeR vis r (e d).val).vertexTrees.length = r.vertexTrees.length ∧
      (mergeR vis r (e d).val).programNodes + 3 * (mergeR vis r (e d).val).treeCrossings ≤
        r.programNodes + 3 * r.treeCrossings + 7 + 2 * (2 * r.treeCrossings + r.treeReadouts) ∧
      (mergeR vis r (e d).val).exprNodes ≤ r.exprNodes + mergeExprBound r.treeLeaves

end Specs

/-! ## One term from the three stages -/

/-- **One term on records from its three stages** (proof of Theorem 14.10): with the disk facts of the cleaned
cleared state, the operations of the kit on forms and the closure of its generated maps, the vacuum step, the host
visit and the merge give `WBTermSpec`, for the term `wbTermOf K K.wire` of the stored form of the disk. -/
theorem wbTermSpec_of_stages {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
    {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {vac : Letter → ℕ → ℂ}
    {clean : ∀ {E : Type} [Fintype E] [DecidableEq E], OState E → OState E}
    {VOut : ∀ {E : Type} [Fintype E] [DecidableEq E], OState E → E → E → NFTerm → Record → Naming → ℕ → Bool → Prop}
    {vacR visitR : Record → ℕ → Record} {mergeR : Bool → Record → ℕ → Record}
    (laws : KitLaws Kt letters decs) (wl : WhiteLaws Kt decs PM K.bank vac K.gen) (hK : K.DetachedLocal)
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (hdf : WBDiskFacts Kt letters decs PM clean)
    (hops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot : hops.rotInv = true) (hmc : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hvac : WBVacSpec Kt K letters decs PM vac clean (wbTermOf K K.wire) vacR)
    (hvis : WBVisitSpec Kt K letters decs PM vac clean VOut visitR)
    (hmer : WBMergeSpec Kt K letters decs PM vac clean VOut mergeR) :
    WBTermSpec Kt K letters decs PM vac clean K.bank K.gen K.wire (wbTermOf K K.wire)
      (fun r i => let v := vacR r i; mergeR (v.hasQ i) (visitR v i) i) := by
  intro hbase Dt _ _ st r₁ nm e ds c d lam hu hcl hp spot hoi h hden hs hfs hdisk hshX hshY hvsh hhang hcor hbanks hgen
    hlam hcr hrd hq0
  obtain ⟨d₁, d₂, d₃, d₄, d₅⟩ := hdf st ds c d hu hcl hp spot hoi h
  have hexp := wbTermOf_disk (letters := letters) (wire := K.wire) (vac := vac) (bank := K.bank) (GenMap := K.gen)
    hden hs hfs hbase hbanks hgen hdisk d₁ d₂ d₃ d₄ d₅
  refine ⟨hexp, ?_⟩
  -- the vacuum step
  obtain ⟨nmV, eV, hdV, heV, hsV, hfsV, hdiskV, hshXV, hshYV, hvshV, hgV, hqV, hcV, hrV, hvV, hlV, hhV, hpV, hkV,
      hxV⟩ :=
    hvac laws wl hops hrot hmc hK hbl hbase st r₁ nm e ds c d hu hcl hp spot hoi h hden hs hfs hdisk hshX hshY hvsh hexp
  have heVd : (eV d).val = (e d).val := heV d
  have heVφ : (eV (facePerm (st.liftAt c).S d)).val = (e (facePerm (st.liftAt c).S d)).val := heV _
  -- the host visit
  have hW := hvis laws wl hops hrot hmc hK hbl st (vacR r₁ (e d).val) nmV eV ds c d (wbTermOf K K.wire r₁ (e d).val)
    hu hcl hp spot hoi h hexp hdV hsV hfsV (by rw [heVd]; exact hdiskV) (by rw [heVd]; exact hshXV)
    (by rw [heVφ]; exact hshYV) (by rw [heVd, heVφ]; exact hvshV)
  rw [heVd] at hW
  obtain ⟨nmW, eW, hdW, heW, hsW, hfsW, hvo, hgW, hqW, hcW, hrW, hvW, hlW, hpW, hkW, hxW⟩ := hW
  have heWd : (eW d).val = (e d).val := (heW d).trans heVd
  -- the merge
  have hM := hmer laws wl hops hrot hmc hK hbl st _ nmW eW ds c d (wbTermOf K K.wire r₁ (e d).val) hu hcl hp spot hoi h hexp
    hdW hsW hfsW _ (by rw [heWd]; exact hvo) (by rw [hqW, hqV]; exact hq0)
  rw [heWd] at hM
  obtain ⟨nmM, eM, hdM, hsM, hfsM, hgM, hqM, hcM, hrM, hvM, hpM, hxM⟩ := hM
  have hcl := Record.wb_treeCorners_le r₁
  beta_reduce
  dsimp only
  refine ⟨nmM, eM, hdM, hsM, hfsM, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hgM, hgW, hgV]
  · omega
  · omega
  · rw [hrM, hrW, hrV]
  · rw [hvM, hvW, hvV]
  · unfold termProgramBound
    rw [hcV, hvV, hhV, hgV] at hpW
    rw [hcV, hvV, hhV] at hkW
    rw [hrW, hrV] at hpM
    omega
  · unfold termExprBound
    unfold mergeExprBound at hxM
    rw [hlW, hlV] at hxM
    rw [hgV, hhV] at hxW
    omega

end SymPlGH.Paper.Section14Record
