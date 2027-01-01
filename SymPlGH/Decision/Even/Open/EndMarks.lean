module

public import SymPlGH.Decision.Even.Open.OpenInduction
public import SymPlGH.Decision.Even.Open.MarkInv

/-!
# The shape of the end from the marks

Theorem 42.1: at the end only one or two marked trees remain, joined to old content. A state without
darts has no face piece, since the face of the outer region listed by a piece is a cycle of darts
(`OState.pieces_trees`). With the marks read once by the outer region (`OState.MarksOnce`) and a tree rooted at the
second mark bare (`OState.RootsFirst`), its pieces have the shape of the end (`OState.endShape_of_marks`): one tree
rooted at the first mark with the second as its only leaf, or two trees without leaves rooted at the two marks. Its
value is then one end term (`OState.endRep_of_marks`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {D : Type} [Fintype D] [DecidableEq D]

/-- The names read by a contour rotated from a mark are those of the contour. -/
theorem itemRights_afterMark (rd : List Item) (m : ℕ) : (itemRights (afterMark rd m)).Perm (itemRights rd) := by
  unfold itemRights afterMark
  exact (List.rotate_perm rd _).filterMap _

/-- The names read by a tree piece: its leaves, then its mark. -/
theorem itemRights_treeReading (m : ℕ) (t : CTree) :
    itemRights (t.items ++ [Sum.inr m]) = t.leaves ++ [m] := by
  rw [itemRights_append, CTree.leaves_eq_items]
  rfl

namespace OState

variable (st : OState D)

/-- **A state without darts has only tree pieces.** -/
theorem pieces_trees [IsEmpty D] {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
    {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} (inv : StateInv Kt letters decs PM st) :
    ∀ P ∈ st.pieces, ∃ m t, P = Piece.tree m t := by
  intro P hP
  cases P with
  | tree m t => exact ⟨m, t, rfl⟩
  | face ds =>
    exfalso
    have hc := (inv.records.outerCycle ds (mem_facePieces hP)).1
    cases ds with
    | nil => exact hc.1 rfl
    | cons d _ => exact (IsEmpty.false d).elim

/-- **The shape of the end** (for Theorem 42.1): a state without darts whose outer region reads each
mark once, with a bare
tree at the second mark, has one tree rooted at the first mark with the second as its only leaf, or two trees without
leaves rooted at the two marks. -/
theorem endShape_of_marks [IsEmpty D] {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
    {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} (inv : StateInv Kt letters decs PM st) (hm : st.MarksOnce)
    (hr : st.RootsFirst) : st.EndShape := by
  have htrees := st.pieces_trees inv
  unfold MarksOnce at hm
  rcases inv.pieces_shape with ⟨P, hP, -, -⟩ | ⟨P₁, P₂, hP, h₁, -⟩
  · obtain ⟨m, t, rfl⟩ := htrees P (by rw [hP]; exact List.mem_singleton_self _)
    have hread : st.frame.outerReading = afterMark (t.items ++ [Sum.inr m]) markOne := by
      simp only [Frame.outerReading, OState.frame, hP, Deco.pieceReading]
    rw [hread] at hm
    have hperm : (t.leaves ++ [m]).Perm [markOne, markTwo] := by
      rw [← itemRights_treeReading]
      exact (itemRights_afterMark _ _).symm.trans hm
    rcases (inv.piece_ok m t (by rw [hP]; exact List.mem_singleton_self _)).1 with rfl | rfl
    · refine Or.inl ⟨t, hP, ?_⟩
      have h' : (markOne :: t.leaves).Perm (markOne :: [markTwo]) :=
        (List.perm_append_singleton _ _).symm.trans hperm
      exact List.perm_singleton.mp ((List.perm_cons _).mp h')
    · have hl := hr t (by rw [hP]; exact List.mem_singleton_self _)
      rw [hl] at hperm
      have := hperm.length_eq
      simp at this
  · obtain ⟨m₁, t₁, rfl⟩ := htrees P₁ (by rw [hP]; simp)
    obtain ⟨m₂, t₂, rfl⟩ := htrees P₂ (by rw [hP]; simp)
    have hread : st.frame.outerReading =
        afterMark (t₁.items ++ [Sum.inr m₁]) markOne ++ afterMark (t₂.items ++ [Sum.inr m₂]) markTwo := by
      simp only [Frame.outerReading, OState.frame, hP, Deco.pieceReading]
    rw [hread, itemRights_append] at hm
    have hperm : ((t₁.leaves ++ [m₁]) ++ (t₂.leaves ++ [m₂])).Perm [markOne, markTwo] := by
      rw [← itemRights_treeReading, ← itemRights_treeReading]
      exact ((itemRights_afterMark _ _).append (itemRights_afterMark _ _)).symm.trans hm
    have hlen := hperm.length_eq
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    have ht₁ : t₁.leaves = [] := List.eq_nil_of_length_eq_zero (by omega)
    have ht₂ : t₂.leaves = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hm₁ : m₁ = markOne := by
      simp only [Deco.pieceReading, List.mem_append, List.mem_singleton, Sum.inr.injEq] at h₁
      rcases h₁ with h | h
      · have := inr_mem_items h
        rw [ht₁] at this
        exact absurd this List.not_mem_nil
      · exact h.symm
    subst hm₁
    rw [ht₁, ht₂] at hperm
    have hm₂ : m₂ = markTwo := by
      have h' : (markOne :: [m₂]).Perm (markOne :: [markTwo]) := by
        simpa only [List.nil_append, List.singleton_append] using hperm
      exact List.singleton_inj.mp (List.perm_singleton.mp ((List.perm_cons _).mp h'))
    subst hm₂
    exact Or.inr ⟨t₁, t₂, hP, ht₁, ht₂⟩

/-- **A state without darts is one end term** (for Theorem 42.1), from the marks. -/
theorem endRep_of_marks [IsEmpty D] {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
    {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} (inv : StateInv Kt letters decs PM st) (hm : st.MarksOnce)
    (hr : st.RootsFirst) : st.EndRep Kt PM :=
  st.endRep_of_empty inv (st.endShape_of_marks inv hm hr)

end OState

end SymPlGH.Decision.Even.Open
