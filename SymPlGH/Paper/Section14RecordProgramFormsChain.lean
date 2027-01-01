module

public import SymPlGH.Paper.Section14RecordProgramFormsFaces
public import SymPlGH.Paper.Section14RecordProgramScan

/-!
# The juxtaposition chain of a face with its forms, in closed form (proof of Lemma 14.21)

The form of a content written from an address has its node and map at the last two nodes and the wires of its sides
read off the tree (`FTree.wires`, `FTree.emit_form`). The content of a face, its pairs of sectors juxtaposed one after
the other, is written in closed form (`juxtsF_emit`): the further pairs, each followed by the nodes of its
juxtaposition with the content so far, whose wires are the state of the fold of the gathering over the wires of the
earlier pairs (`chainNodes`, `juxtsF_wires`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open SymPlGH.Complexity.TM2ThreadedListFold

section Chain

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (banks : List ℕ) (base₀ : ℕ) (wd : ℕ → Word)

/-- The wires of two gathered pairs of wires. -/
def gatherPair (v w : Option ℕ × Option ℕ) : Option ℕ × Option ℕ :=
  (ops.gatherR v.1 v.2 w.1 w.2, ops.gatherL v.1 v.2 w.1 w.2)

/-- **The wires of the sides of the form of a content.** -/
def FTree.wires : FTree → Option ℕ × Option ℕ
  | .box R L _ _ _ => (R, L)
  | .cup _ => (none, none)
  | .rot a p _ => (a.wires.1.map (ops.rotWire true (wd p)), a.wires.2.map (ops.rotWire false (wd p)))
  | .juxt a b => gatherPair ops a.wires b.wires
  | .close a _ _ => a.wires
  | .scalar _ a => a.wires

theorem FTree.two_le_size : ∀ t : FTree, 2 ≤ t.size
  | .box .. => le_refl _
  | .cup _ => le_refl _
  | .rot a _ _ => by simp [FTree.size]
  | .juxt a b => by simp [FTree.size]
  | .close a _ _ => by simp [FTree.size]
  | .scalar _ a => by simp [FTree.size]

/-- **The form of a written content**: its node and map are the last two nodes; its wires are read off the tree. -/
theorem FTree.emit_form : ∀ (t : FTree) (base : ℕ), (t.emit ops banks base₀ wd base).2 =
    ⟨base + t.size - 1, (t.wires ops wd).1, (t.wires ops wd).2, base + t.size - 2⟩
  | .box .., base => by simp [FTree.emit, FTree.size, FTree.wires]
  | .cup _, base => by simp [FTree.emit, FTree.size, FTree.wires]
  | .rot a p k, base => by
      simp only [FTree.emit, rotFormAt, FTree.length_emit, FTree.emit_form a base, FTree.size, FTree.wires,
        BVForm.mk.injEq]
      have := a.two_le_size; exact ⟨by omega, trivial, trivial, by omega⟩
  | .juxt a b, base => by
      simp only [FTree.emit, juxtFormAt, FTree.length_emit, FTree.emit_form a base, FTree.emit_form b,
        FTree.size, FTree.wires, gatherPair, BVForm.mk.injEq]
      have := a.two_le_size; exact ⟨by omega, trivial, trivial, by omega⟩
  | .close a i p, base => by
      simp only [FTree.emit, FTree.length_emit, FTree.emit_form a base, FTree.size, FTree.wires, BVForm.mk.injEq]
      have := a.two_le_size; exact ⟨by omega, trivial, trivial, by omega⟩
  | .scalar c a, base => by
      simp only [FTree.emit, FTree.length_emit, FTree.emit_form a base, FTree.size, FTree.wires, BVForm.mk.injEq]
      have := a.two_le_size; exact ⟨by omega, trivial, trivial, by omega⟩

/-- The form of a content of `A` nodes with the wires `W`, written from `base`. -/
def formAt (base A : ℕ) (W : Option ℕ × Option ℕ) : BVForm := ⟨base + A - 1, W.1, W.2, base + A - 2⟩

/-- **The nodes of the further pairs of a face**, juxtaposed one after the other with a content of `A` nodes and
the wires `W`, from the address `base`. -/
def chainNodes (base : ℕ) : ℕ → Option ℕ × Option ℕ → List FTree → List ENode
  | _, _, [] => []
  | A, W, u :: us =>
    (u.emit ops banks base₀ wd (base + A)).1 ++
      juxtNodesAt ops banks base₀ (base + A + u.size) (formAt base A W) (u.emit ops banks base₀ wd (base + A)).2 ++
      chainNodes base (A + u.size + 5) (gatherPair ops W (u.wires ops wd)) us

theorem juxtsF_size : ∀ (us : List FTree) (t : FTree),
    (juxtsF us t).size = t.size + (us.map fun u => u.size + 5).sum
  | [], t => by simp [juxtsF]
  | u :: us, t => by
      rw [juxtsF, juxtsF_size us]
      simp [FTree.size]; ring

theorem juxtsF_wires : ∀ (us : List FTree) (t : FTree),
    (juxtsF us t).wires ops wd = stateAfter (fun p => gatherPair ops p.1 p.2) (t.wires ops wd)
      (us.map fun u => u.wires ops wd)
  | [], t => by simp [juxtsF]
  | u :: us, t => by
      rw [juxtsF, juxtsF_wires us]
      simp [stateAfter, FTree.wires]

/-- **The nodes of the content of a face in closed form.** -/
theorem juxtsF_emit : ∀ (us : List FTree) (t : FTree) (base : ℕ),
    ((juxtsF us t).emit ops banks base₀ wd base).1 =
      (t.emit ops banks base₀ wd base).1 ++ chainNodes ops banks base₀ wd base t.size (t.wires ops wd) us
  | [], t, base => by simp [juxtsF, chainNodes]
  | u :: us, t, base => by
      rw [juxtsF, juxtsF_emit us]
      simp only [FTree.emit, FTree.length_emit, chainNodes, FTree.size, FTree.wires, List.append_assoc]
      congr 2
      rw [FTree.emit_form]
      rfl

/-- The piece of the chain at the `k`-th further pair. -/
def chainPiece (base A : ℕ) (W : Option ℕ × Option ℕ) (us : List FTree) (k : ℕ) : List ENode :=
  let Ak := A + ((us.take k).map fun u => u.size + 5).sum
  let Wk := stateAfter (fun p => gatherPair ops p.1 p.2) W ((us.take k).map fun u => u.wires ops wd)
  let u := us.getD k (.cup 0)
  (u.emit ops banks base₀ wd (base + Ak)).1 ++
    juxtNodesAt ops banks base₀ (base + Ak + u.size) (formAt base Ak Wk) (u.emit ops banks base₀ wd (base + Ak)).2

/-- **The chain in closed form.** -/
theorem chainNodes_eq (base : ℕ) : ∀ (us : List FTree) (A : ℕ) (W : Option ℕ × Option ℕ),
    chainNodes ops banks base₀ wd base A W us =
      ((List.range us.length).map (chainPiece ops banks base₀ wd base A W us)).flatten
  | [], A, W => by simp [chainNodes]
  | u :: us, A, W => by
      rw [chainNodes, chainNodes_eq base us, List.length_cons, List.range_succ_eq_map, List.map_cons,
        List.flatten_cons, List.map_map]
      have h0 : chainPiece ops banks base₀ wd base A W (u :: us) 0 =
          (u.emit ops banks base₀ wd (base + A)).1 ++ juxtNodesAt ops banks base₀ (base + A + u.size)
            (formAt base A W) (u.emit ops banks base₀ wd (base + A)).2 := by
        simp [chainPiece, stateAfter]
      have hs : (chainPiece ops banks base₀ wd base A W (u :: us)) ∘ Nat.succ =
          chainPiece ops banks base₀ wd base (A + u.size + 5) (gatherPair ops W (u.wires ops wd)) us := by
        funext k
        simp only [Function.comp_apply, chainPiece, List.take_succ_cons, List.map_cons, List.sum_cons,
          List.getD_cons_succ, stateAfter, List.foldl_cons, Nat.add_assoc]
      rw [h0, hs, List.append_assoc]

end Chain

end SymPlGH.Paper.Section14Record
