module

public import SymPlGH.Paper.Section14RecordMoveDetachedSmall
public import SymPlGH.Paper.Section14RecordMoveShadedForms

/-!
# The shaded bigon keeps the detached trees small (Lemma 14.9(a), Lemma 14.23)

The merged content of the shaded bigon with its stored form (`Record.sbPipe`) is written by rotations past items,
cups, the juxtaposition with the gathering map of the kit and closings; none of them writes a detached tree. The
record after the move (`Record.sbF`) carries the expressions of the merged content, so the move writes no detached
tree (`Record.noNewDetached_sbF`) and keeps the detached trees small (`sbF_moveSpecDetached`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

namespace Record

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

theorem noNewDetached_sbJuxt (ops : KitFormOps K Kt letters bank Gen) (r : Record) (fB fD : ℕ) :
    r.NoNewDetached (r.sbJuxt ops fB fD) := by
  unfold Record.sbJuxt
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

theorem noNewDetached_sbClose (r : Record) (fi pos p : ℕ) (dual : Bool) :
    r.NoNewDetached (r.sbClose fi pos p dual) := by
  have h₀ : r.NoNewDetached (if dual then ({ r with program := r.program ++ [.dual p] } : Record) else r) := by
    split
    · exact NoNewDetached.of_exprs_eq rfl
    · exact NoNewDetached.refl r
  unfold Record.sbClose
  simp only
  split
  · refine h₀.trans (((noNewDetached_pushExprs _ _ ?_).trans (noNewDetached_setContent _ _ _)).trans
      (noNewDetached_setForm _ _ _))
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> rfl
  · exact h₀

theorem noNewDetached_sbCloses (ws : WordProgram) (fi : ℕ) :
    ∀ (l : List (ℕ × ℕ × Bool)) (its : List RItem) (r : Record), r.NoNewDetached (Record.sbCloses ws fi l its r)
  | [], _, r => NoNewDetached.refl r
  | (_key, p, inv) :: rest, _its, r =>
    (noNewDetached_sbClose r fi _ p (!inv)).trans (noNewDetached_sbCloses ws fi rest _ _)

theorem noNewDetached_sbWrap (ops : KitFormOps K Kt letters bank Gen) (fi : ℕ) (o : Option ℕ) (r : Record) :
    r.NoNewDetached (sbWrap ops fi o r) := by
  cases o with
  | none => exact NoNewDetached.refl r
  | some p => exact (noNewDetached_cupFace r p fi 0).trans (noNewDetached_rotItems ops fi _ _)

variable (r : Record) (d : ℕ) (ops : KitFormOps K Kt letters bank Gen)

/-- **The merged content of the shaded bigon writes no detached tree.** -/
theorem noNewDetached_sbPipe : r.NoNewDetached (r.sbPipe d ops) := by
  unfold Record.sbPipe
  simp only
  refine NoNewDetached.back (noNewDetached_sbCloses _ _ _ _ _) ?_
  refine NoNewDetached.back (noNewDetached_rotItems ops _ _ _) ?_
  refine NoNewDetached.back (NoNewDetached.of_exprs_eq rfl) ?_
  refine NoNewDetached.back (noNewDetached_sbJuxt ops _ _ _) ?_
  have hcups : ∀ (fi : ℕ) (ws : WordProgram) (l : List ℕ) (pos : ℕ) (s : Record),
      s.NoNewDetached (Record.sbCupsP fi ws l pos s) := by
    intro fi ws l
    induction l with
    | nil => intro pos s; exact NoNewDetached.refl s
    | cons x l ih => intro pos s; exact (noNewDetached_cupFace s _ fi pos).trans (ih _ _)
  have hwrap : ∀ (fi : ℕ) (l : List ℕ) (o : Option ℕ) (s : Record),
      s.NoNewDetached (Record.sbWrapF ops fi l o s) := by
    intro fi l o s
    cases o with
    | none => exact NoNewDetached.refl s
    | some p => exact (hcups fi s.program l 0 s).trans (noNewDetached_rotItems ops fi _ _)
  refine NoNewDetached.back (hwrap _ _ _ _) ?_
  refine NoNewDetached.back (hwrap _ _ _ _) ?_
  refine NoNewDetached.back (noNewDetached_rotItems ops _ _ _) ?_
  refine NoNewDetached.back (noNewDetached_rotItems ops _ _ _) ?_
  exact NoNewDetached.of_exprs_eq rfl

/-- **The shaded bigon with its stored forms writes no detached tree.** -/
theorem noNewDetached_sbF : r.NoNewDetached (r.sbF d ops) :=
  fun e he hd => noNewDetached_sbPipe r d ops e he hd

end Record

section Spec

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
  (K : RecordKit) (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)

/-- **The shaded bigon keeps the detached trees small** (Lemma 14.9(a), Lemma 14.23). -/
theorem sbF_moveSpecDetached {Kf : RecordKit} {Ktf : OpenKit} {lettersf : List ℕ} {bank : Bool → ℕ → Prop}
    {Gen : NVal → Prop} (ops : KitFormOps Kf Ktf lettersf bank Gen) :
    MoveSpecDetached D K Kt letters decs PM .shadedBigon (fun r d => some (r.sbF d ops)) :=
  moveSpecDetached_of_noNewDetached D K Kt letters decs PM _ _ fun r d r' h => by
    simp only [Option.some.injEq] at h
    subst h
    exact r.noNewDetached_sbF d ops

end Spec

end SymPlGH.Paper.Section14Record
