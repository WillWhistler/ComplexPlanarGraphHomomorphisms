module

public import SymPlGH.Paper.Section14RecordMoveDetachedSmall
public import SymPlGH.Paper.Section14RecordMoveWBClearPass
public import SymPlGH.Paper.Section14RecordMoveWBTermVacContentRecord
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeContent

/-!
# The stages of the unshaded bigon write no detached tree (Theorem 14.10, Lemma 14.23)

The operations of the unshaded bigon on records write cups, rotations, transports, identities, the base vectors and
emitted vectors of the disk, the gathering maps of the kit, juxtapositions and closings, and no detached tree:

* the pass of a deleted corner across a stretch of the clearing (`Record.noNewDetached_passRec`);
* the vacuum step (`Record.noNewDetached_vacFull`, `Record.noNewDetached_vacRec`);
* the host visit (`WBVisitKeys.noNewDetached_visitRecord`);
* the merge (`Record.noNewDetached_mergeOp`).

With `ubOp_moveSpecDetached` the unshaded bigon then keeps the detached trees small.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

/-! ## The clearing -/

theorem cupChain_isDet (ws : WordProgram) :
    ∀ (ps : List ℕ) (a i n : ℕ), ∀ e ∈ cupChain ws ps a i n, e.isDet = false
  | [], _, _, _, e, he => absurd he List.not_mem_nil
  | p :: ps, a, i, n, e, he => by
    rcases List.mem_cons.mp he with rfl | he
    · rfl
    · exact cupChain_isDet ws ps _ _ _ e he

namespace Record

/-- **The pass of a deleted corner writes no detached tree**: it writes two chains of cups. -/
theorem noNewDetached_passRec (r : Record) (k : ℕ) : r.NoNewDetached (r.passRec k) := by
  unfold Record.passRec
  simp only
  split
  · exact NoNewDetached.refl r
  · refine NoNewDetached.of_append (List.append_assoc _ _ _) ?_
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact cupChain_isDet _ _ _ _ _ e he
    · exact cupChain_isDet _ _ _ _ _ e he

/-! ## The vacuum step -/

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

theorem noNewDetached_vacPushWords (r : Record) (ns : List (WordNode ℕ ℕ)) : r.NoNewDetached (r.vacPushWords ns) :=
  NoNewDetached.of_exprs_eq rfl

theorem noNewDetached_vacSetContent (r : Record) (fi c : ℕ) : r.NoNewDetached (r.vacSetContent fi c) :=
  NoNewDetached.of_exprs_eq rfl

theorem noNewDetached_vacSetForm (r : Record) (c : ℕ) (g : BVForm) : r.NoNewDetached (r.vacSetForm c g) :=
  NoNewDetached.of_exprs_eq rfl

theorem noNewDetached_vacTrees (r : Record) (i : ℕ) (M : Letter) : r.NoNewDetached (r.vacTrees i M) :=
  NoNewDetached.of_exprs_eq rfl

theorem noNewDetached_vacDiskStep (ops : KitFormOps K Kt letters bank Gen) (uTag pA fi : ℕ) (fm : BVForm)
    (r : Record) : r.NoNewDetached (vacDiskStep ops uTag pA fi fm r) := by
  unfold vacDiskStep
  simp only
  refine NoNewDetached.back (noNewDetached_vacSetForm _ _ _) ?_
  refine NoNewDetached.back (noNewDetached_vacSetContent _ _ _) ?_
  refine (noNewDetached_vacPushWords r _).trans (noNewDetached_pushExprs _ _ ?_)
  intro e he
  cases h : fm.right with
  | none =>
    rw [h] at he
    simp only [vacDiskNodes, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  | some b =>
    rw [h] at he
    simp only [vacDiskNodes, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem noNewDetached_vacRotStep (ops : KitFormOps K Kt letters bank Gen) (r₀ : Record) (Y : List RItem)
    (rf : Record × BVForm) : rf.1.NoNewDetached (vacRotStep ops r₀ Y rf).1 := by
  unfold vacRotStep
  split
  · exact NoNewDetached.refl _
  · exact (noNewDetached_vacPushWords rf.1 _).trans (noNewDetached_pushExprs _ _ (rotateNodes_isDet ops _ _ _ _))

theorem noNewDetached_vacJuxtStep (ops : KitFormOps K Kt letters bank Gen) (N pA : ℕ) (rf : Record × BVForm) :
    rf.1.NoNewDetached (vacJuxtStep ops N pA rf).1 := by
  unfold vacJuxtStep
  simp only
  have h₁ := noNewDetached_pushExprs rf.1 [.fixed (ops.baseTag N) [] [pA], .fixedMap (ops.holdTag false N) [pA] [pA]]
    (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> rfl)
  refine ((h₁.trans (noNewDetached_vacPushWords _ _)).trans
    (NoNewDetached.of_append (new := [_]) rfl
      (by intro e he; simp only [List.mem_singleton] at he; subst he; rfl))).trans
    (noNewDetached_pushExprs _ _ (juxtNodes_isDet _ _ _ _ _))

theorem noNewDetached_vacBeyondStep (ops : KitFormOps K Kt letters bank Gen) (r₀ : Record) (N pA fj : ℕ)
    (fm : BVForm) (Y₁ Y₂ : List RItem) (r : Record) : r.NoNewDetached (vacBeyondStep ops r₀ N pA fj fm Y₁ Y₂ r) := by
  unfold vacBeyondStep
  simp only
  refine NoNewDetached.back (noNewDetached_vacSetForm _ _ _) ?_
  refine NoNewDetached.back (noNewDetached_vacSetContent _ _ _) ?_
  exact ((noNewDetached_vacRotStep ops r₀ Y₁ (r, fm)).trans (noNewDetached_vacJuxtStep ops N pA _)).trans
    (noNewDetached_vacRotStep ops r₀ Y₂ _)

/-- **The vacuum step writes no detached tree.** -/
theorem noNewDetached_vacFull (ops : KitFormOps K Kt letters bank Gen) (r : Record) (i : ℕ) :
    r.NoNewDetached (r.vacFull ops i) := by
  unfold Record.vacFull
  simp only
  split
  · exact NoNewDetached.refl r
  · split
    · exact NoNewDetached.refl r
    · split
      · exact (noNewDetached_vacTrees r i _).trans (noNewDetached_vacDiskStep ops _ _ _ _ _)
      · exact ((noNewDetached_vacTrees r i _).trans (noNewDetached_vacDiskStep ops _ _ _ _ _)).trans
          (noNewDetached_vacBeyondStep ops _ _ _ _ _ _ _ _)

/-- **The vacuum step on records writes no detached tree.** -/
theorem noNewDetached_vacRec
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f)) (r : Record)
    (i : ℕ) :
    r.NoNewDetached (Record.vacRec ops r i) :=
  noNewDetached_vacFull ops r i

/-! ## The merge -/

theorem noNewDetached_rotBy (ops : KitFormOps K Kt letters bank Gen) (r : Record) (fi : ℕ) (l : List (ℕ × Bool)) :
    r.NoNewDetached (r.rotBy ops fi l) := by
  unfold Record.rotBy
  split
  · exact (NoNewDetached.of_exprs_eq (r' := ({ r with program := _ } : Record)) rfl).trans
      (noNewDetached_rotFace ops _ _ _ _)
  · exact NoNewDetached.refl r

theorem noNewDetached_mgJuxt (ops : KitFormOps K Kt letters bank Gen) (r : Record) (fB fD : ℕ) :
    r.NoNewDetached (r.mgJuxt ops fB fD) := by
  unfold Record.mgJuxt
  split
  · refine NoNewDetached.trans (r' := (({ r with program := _ } : Record).pushExprs _)) ?_
      (NoNewDetached.of_exprs_eq rfl)
    refine (NoNewDetached.of_exprs_eq (r' := ({ r with program := _ } : Record)) rfl).trans
      (noNewDetached_pushExprs _ _ ?_)
    intro e he
    rcases List.mem_append.mp he with he | he
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      subst he; rfl
    · exact juxtNodes_isDet _ _ _ _ _ e he
  · exact NoNewDetached.refl r

theorem noNewDetached_mgClose (r : Record) (fi pos p : ℕ) (inv : Bool) :
    r.NoNewDetached (r.mgClose fi pos p inv) := by
  have h₀ : r.NoNewDetached (if inv then ({ r with program := r.program ++ [.dual p] } : Record) else r) := by
    split
    · exact NoNewDetached.of_exprs_eq rfl
    · exact NoNewDetached.refl r
  unfold Record.mgClose
  simp only
  split
  · refine h₀.trans (((noNewDetached_pushExprs _ _ ?_).trans (noNewDetached_setContent _ _ _)).trans
      (noNewDetached_setForm _ _ _))
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> rfl
  · exact h₀

theorem noNewDetached_mgContent (ops : KitFormOps K Kt letters bank Gen) (r : Record) (i : ℕ) (vis : Bool) :
    r.NoNewDetached (r.mgContent i vis ops) := by
  unfold Record.mgContent
  simp only
  refine NoNewDetached.back (noNewDetached_rotBy ops _ _ _) ?_
  split
  · exact (((noNewDetached_rotBy ops r _ _).trans (noNewDetached_rotBy ops _ _ _)).trans
      (noNewDetached_mgJuxt ops _ _ _)).trans (noNewDetached_mgClose _ _ _ _ _)
  · exact ((noNewDetached_rotBy ops r _ _).trans (noNewDetached_rotBy ops _ _ _)).trans
      (noNewDetached_mgJuxt ops _ _ _)

theorem noNewDetached_mgBase (r : Record) (i : ℕ) (ρ : Option (ℕ × ℕ × Bool)) : r.NoNewDetached (r.mgBase i ρ) :=
  NoNewDetached.of_exprs_eq rfl

/-- **The merge writes no detached tree.** -/
theorem noNewDetached_mergeOp (ops : KitFormOps K Kt letters bank Gen) (r : Record) (i : ℕ) (vis : Bool) :
    r.NoNewDetached (r.mergeOp i vis ops) :=
  (noNewDetached_mgContent ops r i vis).trans (noNewDetached_mgBase _ i _)

end Record

/-! ## The host visit -/

namespace WBVisitKeys

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
variable (r : Record) (V : WBVisitKeys)

theorem noNewDetached_contentStep (ops : KitFormOps K Kt letters bank Gen) (fi : ℕ) (s : Record) :
    s.NoNewDetached (V.contentStep (K := K) r ops fi s) := by
  unfold WBVisitKeys.contentStep
  simp only
  split
  · exact ((Record.noNewDetached_rotItems ops fi _ s).trans (Record.noNewDetached_cupsAt V.PQ fi _ _)).trans
      (Record.noNewDetached_rotItemFace ops _ fi _)
  · exact (Record.noNewDetached_rotItems ops fi _ s).trans (Record.noNewDetached_cupsAt V.PQ fi _ _)

theorem noNewDetached_contentSteps (ops : KitFormOps K Kt letters bank Gen) :
    ∀ (l : List ℕ) (s : Record), s.NoNewDetached (l.foldl (fun s fi => V.contentStep (K := K) r ops fi s) s)
  | [], s => Record.NoNewDetached.refl s
  | fi :: l, s => (V.noNewDetached_contentStep r ops fi s).trans (noNewDetached_contentSteps ops l _)

/-- **The host visit writes no detached tree.** -/
theorem noNewDetached_visitRecord (ops : KitFormOps K Kt letters bank Gen) :
    r.NoNewDetached (V.visitRecord r ops) :=
  (Record.NoNewDetached.of_exprs_eq rfl).trans (V.noNewDetached_contentSteps r ops _ _)

end WBVisitKeys

end SymPlGH.Paper.Section14Record
