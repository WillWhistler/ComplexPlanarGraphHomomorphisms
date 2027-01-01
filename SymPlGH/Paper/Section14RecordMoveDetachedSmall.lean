module

public import SymPlGH.Paper.Section14RecordMoveWBAssembly
public import SymPlGH.Paper.Section14RecordNormRec
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitRec
public import SymPlGH.Paper.Section14RecordMoveWBTermStages

/-!
# The moves that write no detached tree keep the detached trees small (Lemma 14.23)

The detached trees of the expressions are small (`Record.DetachedSmall`: every node `detached t N` has a tree with
fewer than `8|G|` nodes, Lemma 14.23). A move whose every node `detached t N` after the move was already a node of the
expressions before it (`Record.NoNewDetached`) keeps them small (`Record.DetachedSmall.of_noNewDetached`,
`moveSpecDetached_of_noNewDetached`).

The operations on the contents of the faces with their stored forms (the cups, the rotations past items) append only
cups, rotations, transports, identities, scalars and rotated maps, so they write no detached tree; the normal form of
the trees (`normRec`) keeps the expressions. So the unshaded bigon (`ubOp`) keeps the detached trees small as soon as
its clearing and the three stages of its term write no detached tree (`ubOp_moveSpecDetached`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

/-! ## Detached nodes -/

/-- **The node is the box of a detached tree.** -/
def ENode.isDet : ENode → Bool
  | .detached _ _ => true
  | _ => false

@[simp] theorem ENode.isDet_detached (t : RTree) (N : ℕ) : (ENode.detached t N).isDet = true := rfl

/-- **The move writes no detached tree**: every node `detached t N` of the expressions of `r'` is a node of the
expressions of `r`. -/
def Record.NoNewDetached (r r' : Record) : Prop :=
  ∀ e ∈ r'.exprs, e.isDet = true → e ∈ r.exprs

namespace Record.NoNewDetached

theorem refl (r : Record) : r.NoNewDetached r := fun _ he _ => he

theorem trans {r r' r'' : Record} (h : r.NoNewDetached r') (h' : r'.NoNewDetached r'') : r.NoNewDetached r'' :=
  fun e he hd => h e (h' e he hd) hd

/-- The composite of two operations that write no detached tree, the last one first. -/
theorem back {r r' r'' : Record} (h' : r'.NoNewDetached r'') (h : r.NoNewDetached r') : r.NoNewDetached r'' :=
  h.trans h'

theorem of_exprs_eq {r r' : Record} (h : r'.exprs = r.exprs) : r.NoNewDetached r' :=
  fun _ he _ => h ▸ he

theorem of_append {r r' : Record} {new : List ENode} (h : r'.exprs = r.exprs ++ new)
    (hn : ∀ e ∈ new, e.isDet = false) : r.NoNewDetached r' := by
  intro e he hd
  rw [h] at he
  rcases List.mem_append.mp he with he | he
  · exact he
  · rw [hn e he] at hd; exact absurd hd Bool.false_ne_true

end Record.NoNewDetached

/-- **Steps that write no detached tree, one after the other**, write none. -/
theorem Record.noNewDetached_foldl {α : Type} (f : Record → α → Record)
    (hf : ∀ (s : Record) (a : α), s.NoNewDetached (f s a)) :
    ∀ (l : List α) (s : Record), s.NoNewDetached (l.foldl f s)
  | [], s => Record.NoNewDetached.refl s
  | a :: l, s => (hf s a).trans (Record.noNewDetached_foldl f hf l _)

/-- **Small detached trees are kept by a move that writes no detached tree.** -/
theorem Record.DetachedSmall.of_noNewDetached {r r' : Record} {g : ℕ} (hs : r.DetachedSmall g)
    (h : r.NoNewDetached r') : r'.DetachedSmall g := by
  intro e he t N hE
  exact hs e (h e he (by rw [hE]; rfl)) t N hE

section Spec

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
  (K : RecordKit) (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)

/-- **A move that writes no detached tree keeps the detached trees small** (Lemma 14.23). -/
theorem moveSpecDetached_of_noNewDetached (kind : MoveKind) (op : Record → ℕ → Option Record)
    (h : ∀ (r : Record) (d : ℕ) (r' : Record), op r d = some r' → r.NoNewDetached r') :
    MoveSpecDetached D K Kt letters decs PM kind op := by
  intro x r d _ _ hs r' hop
  exact hs.of_noNewDetached (h r d r' hop)

end Spec

/-! ## The operations on the contents of the faces -/

section Nodes

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

theorem rotSideNode_isDet (ops : KitFormOps K Kt letters bank Gen) (s : Bool) (Q : Word) (p : ℕ) (o : Option ℕ) :
    (rotSideNode ops s Q p o).isDet = false := by
  cases o <;> rfl

theorem rotateNodes_isDet (ops : KitFormOps K Kt letters bank Gen) (r : Record) (f : BVForm) (p k : ℕ) :
    ∀ e ∈ rotateNodes ops r f p k, e.isDet = false := by
  intro e he
  simp only [rotateNodes, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact rotSideNode_isDet ops _ _ _ _
  · exact rotSideNode_isDet ops _ _ _ _
  all_goals rfl

theorem juxtNodes_isDet (n : ℕ) (f₁ f₂ : BVForm) (g ci : ℕ) : ∀ e ∈ juxtNodes n f₁ f₂ g ci, e.isDet = false := by
  intro e he
  simp only [juxtNodes, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> rfl

end Nodes


namespace Record

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

theorem noNewDetached_pushExprs (r : Record) (es : List ENode) (hes : ∀ e ∈ es, e.isDet = false) :
    r.NoNewDetached (r.pushExprs es) := by
  induction es generalizing r with
  | nil => exact NoNewDetached.refl r
  | cons e es ih =>
    refine NoNewDetached.trans (r' := r.pushExpr e) ?_ (ih _ fun x hx => hes x (List.mem_cons_of_mem _ hx))
    exact NoNewDetached.of_append (new := [e]) rfl (by simpa using hes e List.mem_cons_self)

theorem noNewDetached_pushWord (r : Record) (w : WordNode ℕ ℕ) : r.NoNewDetached (r.pushWord w) :=
  NoNewDetached.of_exprs_eq rfl

theorem noNewDetached_setContent (r : Record) (fi c : ℕ) : r.NoNewDetached (r.setContent fi c) :=
  NoNewDetached.of_exprs_eq rfl

theorem noNewDetached_setForm (r : Record) (c : ℕ) (g : BVForm) : r.NoNewDetached (r.setForm c g) :=
  NoNewDetached.of_exprs_eq rfl

theorem noNewDetached_cupFace (r : Record) (P fi pos : ℕ) : r.NoNewDetached (r.cupFace P fi pos) := by
  unfold Record.cupFace
  split
  · exact NoNewDetached.refl r
  · refine ((noNewDetached_pushExprs r _ ?_).trans (noNewDetached_setContent _ _ _)).trans
      (noNewDetached_setForm _ _ _)
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> rfl

theorem noNewDetached_rotFace (ops : KitFormOps K Kt letters bank Gen) (r : Record) (fi p k : ℕ) :
    r.NoNewDetached (r.rotFace ops fi p k) := by
  unfold Record.rotFace
  split
  · exact NoNewDetached.refl r
  · exact ((noNewDetached_pushExprs r _ (rotateNodes_isDet ops _ _ _ _)).trans (noNewDetached_setContent _ _ _)).trans
      (noNewDetached_setForm _ _ _)

theorem noNewDetached_rotItemFace (ops : KitFormOps K Kt letters bank Gen) (r : Record) (fi : ℕ) (it : Item) :
    r.NoNewDetached (r.rotItemFace ops fi it) := by
  cases it with
  | node p b =>
    cases b
    · exact (noNewDetached_pushWord r _).trans (noNewDetached_rotFace ops _ _ _ _)
    · exact noNewDetached_rotFace ops r _ _ _
  | wire a => exact (noNewDetached_pushWord r _).trans (noNewDetached_rotFace ops _ _ _ _)

theorem noNewDetached_rotItems (ops : KitFormOps K Kt letters bank Gen) (fi : ℕ) :
    ∀ (its : List Item) (r : Record), r.NoNewDetached (Record.rotItems ops fi its r)
  | [], r => NoNewDetached.refl r
  | it :: its, r => (noNewDetached_rotItemFace ops r fi it).trans (noNewDetached_rotItems ops fi its _)

theorem noNewDetached_cupsAt (P fi : ℕ) :
    ∀ (ps : List ℕ) (r : Record), r.NoNewDetached (Record.cupsAt P fi ps r)
  | [], r => NoNewDetached.refl r
  | pos :: ps, r => (noNewDetached_cupFace r P fi pos).trans (noNewDetached_cupsAt P fi ps _)

end Record

/-! ## The normal form of the trees and the unshaded bigon -/

/-- **The normal form of the trees keeps the expressions.** -/
theorem noNewDetached_normRec (r : Record) : r.NoNewDetached (normRec r) :=
  Record.NoNewDetached.of_exprs_eq rfl

/-- **The term of the unshaded bigon writes no detached tree** when its three stages (the vacuum step, the host
visit and the merge) write none. -/
theorem noNewDetached_wbStages {vacR visitR mergeR : Record → ℕ → Record}
    (hvac : ∀ (r : Record) (i : ℕ), r.NoNewDetached (vacR r i)) (hvis : ∀ (r : Record) (i : ℕ), r.NoNewDetached (visitR r i))
    (hmer : ∀ (r : Record) (i : ℕ), r.NoNewDetached (mergeR r i)) (r : Record) (i : ℕ) :
    r.NoNewDetached (mergeR (visitR (vacR r i) i) i) :=
  ((hvac r i).trans (hvis _ i)).trans (hmer _ i)

/-- **The unshaded bigon writes no detached tree** when its clearing and its term write none. -/
theorem ubOp_noNewDetached {clear term : Record → ℕ → Record} (hclear : ∀ (r : Record) (i : ℕ), r.NoNewDetached (clear r i))
    (hterm : ∀ (r : Record) (i : ℕ), r.NoNewDetached (term r i)) (r : Record) (d : ℕ) (r' : Record)
    (h : ubOp clear term normRec r d = some r') : r.NoNewDetached r' := by
  simp only [ubOp, Option.some.injEq] at h
  subst h
  exact ((hclear r _).trans (hterm _ _)).trans (noNewDetached_normRec _)

section Spec

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
  (K : RecordKit) (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)

/-- **The unshaded bigon keeps the detached trees small** (Theorem 14.10, Lemma 14.23): its clearing, the vacuum
step, the host visit and the merge of its term write no detached tree, and the normal form of the trees keeps the
expressions. -/
theorem ubOp_moveSpecDetached {clear vacR visitR : Record → ℕ → Record} {mergeR : Bool → Record → ℕ → Record}
    (hclear : ∀ (r : Record) (i : ℕ), r.NoNewDetached (clear r i)) (hvac : ∀ (r : Record) (i : ℕ), r.NoNewDetached (vacR r i))
    (hvis : ∀ (r : Record) (i : ℕ), r.NoNewDetached (visitR r i))
    (hmer : ∀ (vis : Bool) (r : Record) (i : ℕ), r.NoNewDetached (mergeR vis r i)) :
    MoveSpecDetached D K Kt letters decs PM .unshadedBigon
      (ubOp clear (fun r₀ i => let v := vacR r₀ i; mergeR (v.hasQ i) (visitR v i) i) normRec) :=
  moveSpecDetached_of_noNewDetached D K Kt letters decs PM _ _
    (ubOp_noNewDetached hclear (fun r i => noNewDetached_wbStages hvac hvis (hmer ((vacR r i).hasQ i)) r i))

end Spec

end SymPlGH.Paper.Section14Record
