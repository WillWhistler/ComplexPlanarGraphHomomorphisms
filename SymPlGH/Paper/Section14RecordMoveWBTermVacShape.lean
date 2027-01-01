module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacContentSpec
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitInvBase

/-!
# The unshaded bigon on records: what the contents of the vacuum step leave alone (Theorem 14.10)

The writing of the emitted vector into the disk and of the rotations and the juxtaposition into the face beyond
change only the program and the expressions, by appending, the forms, and the contents of two faces: the record after
the vacuum step keeps the shape of `Record.vacTrees` (`Record.ShapeKept`, `vacFull_shapeKept`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

theorem shapeKept_vacPushWords (s : Record) (ns : List (WordNode ℕ ℕ)) : s.ShapeKept (s.vacPushWords ns) :=
  ⟨rfl, rfl, rfl, rfl, rfl, ⟨ns, rfl⟩, ⟨[], by simp [Record.vacPushWords]⟩⟩

theorem shapeKept_vacSetContent (s : Record) (fi c : ℕ) : s.ShapeKept (s.vacSetContent fi c) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ⟨[], by simp [Record.vacSetContent]⟩, ⟨[], by simp [Record.vacSetContent]⟩⟩
  show (s.faces.modify fi fun f => (f.1, f.2.1, c)).map (fun f => (f.1, f.2.1)) = s.faces.map (fun f => (f.1, f.2.1))
  apply List.ext_getElem (by simp)
  intro j h₁ h₂
  simp only [List.getElem_map, List.getElem_modify]
  split <;> rfl

theorem shapeKept_vacSetForm (s : Record) (c : ℕ) (g : BVForm) : s.ShapeKept (s.vacSetForm c g) :=
  ⟨rfl, rfl, rfl, rfl, rfl, ⟨[], by simp [Record.vacSetForm]⟩, ⟨[], by simp [Record.vacSetForm]⟩⟩

theorem shapeKept_pushExpr' (s : Record) (e : ENode) : s.ShapeKept (s.pushExpr e) :=
  ⟨rfl, rfl, rfl, rfl, rfl, ⟨[], by simp [Record.pushExpr]⟩, ⟨[e], rfl⟩⟩

section Steps

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

theorem shapeKept_vacRotStep (ops : KitFormOps K Kt letters bank Gen) (r₀ : Record) (Y : List RItem)
    (rf : Record × BVForm) : rf.1.ShapeKept (vacRotStep ops r₀ Y rf).1 := by
  unfold vacRotStep
  split
  · exact Record.ShapeKept.refl _
  · exact (shapeKept_vacPushWords _ _).trans (Record.shapeKept_pushExprs _ _)

theorem shapeKept_vacJuxtStep (ops : KitFormOps K Kt letters bank Gen) (N pA : ℕ) (rf : Record × BVForm) :
    rf.1.ShapeKept (vacJuxtStep ops N pA rf).1 := by
  unfold vacJuxtStep
  exact ((((Record.shapeKept_pushExprs _ _).trans (shapeKept_vacPushWords _ _)).trans
    (shapeKept_pushExpr' _ _)).trans (Record.shapeKept_pushExprs _ _))

theorem shapeKept_vacDiskStep (ops : KitFormOps K Kt letters bank Gen) (uTag pA fi : ℕ) (fm : BVForm) (s : Record) :
    s.ShapeKept (vacDiskStep ops uTag pA fi fm s) := by
  unfold vacDiskStep
  exact (((shapeKept_vacPushWords _ _).trans (Record.shapeKept_pushExprs _ _)).trans
    (shapeKept_vacSetContent _ _ _)).trans (shapeKept_vacSetForm _ _ _)

theorem shapeKept_vacBeyondStep (ops : KitFormOps K Kt letters bank Gen) (r₀ : Record) (N pA fj : ℕ) (fm : BVForm)
    (Y₁ Y₂ : List RItem) (s : Record) : s.ShapeKept (vacBeyondStep ops r₀ N pA fj fm Y₁ Y₂ s) := by
  unfold vacBeyondStep
  exact ((((shapeKept_vacRotStep ops r₀ Y₁ (s, fm)).trans (shapeKept_vacJuxtStep ops N pA _)).trans
    (shapeKept_vacRotStep ops r₀ Y₂ _)).trans (shapeKept_vacSetContent _ _ _)).trans (shapeKept_vacSetForm _ _ _)

/-- **The record after the vacuum step keeps the shape of `Record.vacTrees`**, when the disk has a stored form with
the left wire `N` and the face beyond has a stored form. -/
theorem vacFull_shapeKept (ops : KitFormOps K Kt letters bank Gen) {r : Record} {i N : ℕ} {fm fm₂ : BVForm}
    (hfm : r.formOfNode (r.faces.getD (r.vacFaceIdx i) ([], [], 0)).2.2 = some fm) (hL : fm.left = some N)
    (hfm₂ : r.formOfNode (r.faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)).2.2 = some fm₂) :
    (r.vacTrees i (K.wire N)).ShapeKept (r.vacFull ops i) := by
  rw [vacFull_eq ops hfm hL hfm₂]
  exact (shapeKept_vacDiskStep ops _ _ _ _ _).trans (shapeKept_vacBeyondStep ops _ _ _ _ _ _ _ _)

/-- The program after the vacuum step extends that of `Record.vacTrees`. -/
theorem vacFull_word (ops : KitFormOps K Kt letters bank Gen) {r : Record} {i N : ℕ} {fm fm₂ : BVForm}
    (hfm : r.formOfNode (r.faces.getD (r.vacFaceIdx i) ([], [], 0)).2.2 = some fm) (hL : fm.left = some N)
    (hfm₂ : r.formOfNode (r.faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)).2.2 = some fm₂) :
    ∀ q < (r.vacTrees i (K.wire N)).program.length,
      (r.vacFull ops i).program.word q = (r.vacTrees i (K.wire N)).program.word q := by
  intro q hq
  obtain ⟨more, e⟩ := (vacFull_shapeKept ops hfm hL hfm₂).program
  rw [e]
  exact WordProgram.word_append _ _ hq

end Steps

end SymPlGH.Paper.Section14Record
