module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafOp
public import SymPlGH.Paper.Section14RecordMoveShadedLeafApplies
public import SymPlGH.Paper.Section14RecordPlusLegs

/-!
# The shaded doubled leaf on records: what is to be proved (Lemma 14.9(b), Lemma 14.22, proof of Lemma 14.23)

`ShadedLeafMove` is the statement that the operation `shadedLeafOp` is a move of the run at a shaded doubled leaf
(`MoveSpec .shadedLeaf`) and keeps the detached trees small (`MoveSpecDetached .shadedLeaf`), for a kit whose open
laws hold (`KitLaws`, `ClosedPlane`, `PassLaws`), with the operations of the kit on base-vector forms `ops` on the
banks and generated maps of the kit, closed under the rules (`MapClosure`), with bank letters among the listed ones, the
detached maps reading only the program below their trees, fixed tensors on up to six letters, a box
test of Lemma 14.22 on records (the clauses of
`DetachedSpec`) with the base vectors of the kit, and boxes that are base-vector forms of the kit (`DetachedBoxForm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- **The box test of Lemma 14.22 on records** (the clauses of `DetachedSpec`), with the base vectors of the kit: on a
tree whose readouts absorb at most as many crossings as the program has nodes, the test returns `none` exactly when
the value vanishes; a wire it returns gives the value of the tree. -/
def DetachedTestSpec (K : RecordKit) (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
    (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ) : Prop :=
  ∀ (s : Bool) (t : RTree) (r : Record) (nm : Naming), RunInv K r → t ∈ r.trees →
    (t.toCTree r.program nm).leaves = [] → (t.toCTree r.program nm).WF (Kt.strand s) letters →
    (t.toCTree r.program nm).DecsIn (decs s) → (t.toCTree r.program nm).legs.Nodup →
    ((∀ y ∈ t.readoutLeaves, y.2.2.2 ≤ r.program.length) → (test (s, t, r.program) = none ↔ ∀ ℓ : ℕ → ℕ,
      Valid Kt.dim ((t.toCTree r.program nm).word (Kt.strand s)) ((t.toCTree r.program nm).legs.map ℓ) →
      closedTreeValue Kt s r.program nm t ℓ = 0)) ∧
    ∀ N, test (s, t, r.program) = some N → ∀ ℓ : ℕ → ℕ,
      Valid Kt.dim ((t.toCTree r.program nm).word (Kt.strand s)) ((t.toCTree r.program nm).legs.map ℓ) →
      K.const (scale N) * (NVal.comp K.A.dim (K.base N) (K.detached t r.program N)).f
        (((t.toCTree r.program nm).legs).map ℓ).reverse [] = closedTreeValue Kt s r.program nm t ℓ

/-- **The box of a closed tree is a base-vector form of the kit** (Lemma 14.22, proof of Lemma 14.23, `Boxes`): for
every closed tree of a record of the run for which the test returns a wire `N`, the wire `N` lies in the bank of the
side of the tree, the map `φ_ψ` of the kit on `N` goes from the letter of `N` to the dual of the string of the items
of the tree (when its readout leaves read the strings of their nodes), and the map with its fixed scalar commutes
with the passages of both colours and is a generated map of the system. -/
def DetachedBoxForm (K : RecordKit) (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
    (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ) : Prop :=
  ∀ (s : Bool) (t : RTree) (r : Record) (nm : Naming), RunInv K r → t ∈ r.trees →
    (t.toCTree r.program nm).leaves = [] → (t.toCTree r.program nm).WF (Kt.strand s) letters →
    (t.toCTree r.program nm).DecsIn (decs s) → ∀ N, test (s, t, r.program) = some N →
      K.bank s (K.wire N) ∧ (K.detached t r.program N).src = [K.wire N] ∧
      (∀ l, t.items = some l → t.ReadoutWords (Kt.strand s) r.program nm →
        (K.detached t r.program N).tgt = itemsWord r.program (dualItems l)) ∧
      NaturalVal Kt (NVal.smul (K.const (scale N)) (K.detached t r.program N)) ∧
      K.gen (K.detached t r.program N).src (K.detached t r.program N).tgt
        (NVal.smul (K.const (scale N)) (K.detached t r.program N)).f

/-- **The shaded doubled leaf is a move of the run** (Lemma 14.9(b) with Lemma 14.22, proof of Lemma 14.23), with the
operations of the kit on base-vector forms whose bank wires are the wires of the banks of the kit and whose generated
maps are those of the kit. -/
def ShadedLeafMove {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
    (K : RecordKit) (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
    (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ) : Prop :=
  ∀ (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ),
    KitLaws Kt letters decs → ClosedPlane Kt letters decs PM → PassLaws Kt letters →
    MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f) →
    (∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) → K.DetachedLocal → 6 ≤ K.arity →
    ops.rotInv = true → DetachedTestSpec K Kt letters decs test scale →
    DetachedBoxForm K Kt letters decs test scale →
    MoveSpec D K Kt letters decs PM .shadedLeaf (shadedLeafOp ops test scale) ∧
      MoveSpecDetached D K Kt letters decs PM .shadedLeaf (shadedLeafOp ops test scale)

end SymPlGH.Paper.Section14Record
