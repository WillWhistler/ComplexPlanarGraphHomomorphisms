module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacContentSpec
public import SymPlGH.Paper.Section14RecordMoveWBTermVacFacesSplit

/-!
# The unshaded bigon on records: the shape of the record after the vacuum step (Theorem 14.10, `The content`)

The vertex tree of `φ i` holds the corner leaf `kb` of the deleted `Q` bare or just below one crossing by the
passage, at its root or as the first subtree of the equality tensor at its root (`VisitShape`). The joined crossing
replaces that crossing, or sits on the bare leaf (`vacAt_wrap`): the tree becomes `vacWrap o (vacTop κQ pQ kb)`.
The disk step and the step of the face beyond change only the program, the expressions, the contents and the forms
(`VacSame`): the trees, the stretches, the dart code, the exponent, and the darts and entries of the faces are those
of `Record.vacTrees`.

`VacSite` collects the facts of the readings at the bigon that the vacuum step uses: the disk and the face beyond
are distinct faces; with a crossing above the leaf its near side ends the reading of the disk and its far side lies
in the reading of the face beyond; without one, `φ i` is a dart of the disk with no item in the entries before its
own, and the dart `R (L⁻¹ kb)` is a dart of the face beyond.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-! ## The tree of `φ i` -/

/-- The tree `T` at the root, alone or as the first subtree of the equality tensor at the root. -/
def vacWrap : Option RForest → RTree → RTree
  | none, T => T
  | some rest, T => .equality (.cons T rest)

/-- The joined crossing just above the corner leaf `kb`. -/
def vacTop (κQ pQ kb : ℕ) : RTree := .crossing κQ pQ false (.corner kb)

theorem vacAt_wrap (o : Option RForest) (T : RTree) (kb κQ pQ : ℕ)
    (hT : T = .corner kb ∨ ∃ κ p, T = .crossing κ p false (.corner kb)) (ho : ∀ rest ∈ o, kb ∉ rest.cornerNames) :
    (vacWrap o T).vacAt kb κQ pQ = vacWrap o (vacTop κQ pQ kb) := by
  have hT' : T.vacAt kb κQ pQ = vacTop κQ pQ kb := by
    rcases hT with rfl | ⟨κ, p, rfl⟩
    · simp [RTree.vacAt, vacTop]
    · simp [RTree.vacAt, vacTop, RTree.cornerName?]
  cases o with
  | none => exact hT'
  | some rest =>
    simp only [vacWrap, RTree.vacAt, RForest.vacAt, hT', RForest.vacAt_of_not_mem kb κQ pQ rest (ho rest rfl)]

theorem crossAt_wrap (o : Option RForest) (T : RTree) (kb : ℕ)
    (hT : T = .corner kb ∨ ∃ κ p, T = .crossing κ p false (.corner kb)) (ho : ∀ rest ∈ o, kb ∉ rest.cornerNames) :
    (vacWrap o T).crossAt kb = T.crossAt kb := by
  cases o with
  | none => rfl
  | some rest =>
    simp only [vacWrap, RTree.crossAt, RForest.crossAt]
    rcases hT with rfl | ⟨κ, p, rfl⟩
    · simp [RTree.crossAt, RForest.crossAt_of_not_mem kb rest (ho rest rfl)]
    · simp [RTree.crossAt, RTree.cornerName?]

/-- **The tree of `φ i` before the vacuum step**: the stack on the leaf `kb` at the root or as the first subtree of
the equality tensor at the root. -/
theorem vac_root_shape {r : Record} {i kb kz : ℕ} {ps : StripStack}
    (hV : VisitShape r i (r.graph.vacPhi i) kb kz ps) (hcn : (r.wbTreeAt (r.graph.vacPhi i)).cornerNames.Nodup) :
    ∃ o T, r.wbTreeAt (r.graph.vacPhi i) = vacWrap o T ∧ (∀ rest ∈ o, kb ∉ rest.cornerNames) ∧ StackTop r kb ps T ∧
      (T = .corner kb ∨ ∃ κ p, T = .crossing κ p false (.corner kb)) := by
  obtain ⟨⟨T, hR, hST⟩, -⟩ := hV
  have hTs : T = .corner kb ∨ ∃ κ p, T = .crossing κ p false (.corner kb) := by
    by_cases hps : stackWord ps = []
    · exact Or.inl (hST.1 hps)
    · obtain ⟨κ, p, h, -⟩ := hST.2 hps
      exact Or.inr ⟨κ, p, h⟩
  have hkT : T.cornerNames = [kb] := by
    rcases hTs with rfl | ⟨κ, p, rfl⟩ <;> rfl
  rcases hR with h | ⟨rest, h⟩
  · exact ⟨none, T, h, by simp, hST, hTs⟩
  · refine ⟨some rest, T, h, fun rest' hr' => ?_, hST, hTs⟩
    cases hr'
    rw [h] at hcn
    simp only [RTree.cornerNames, RForest.cornerNames, hkT, List.singleton_append, List.nodup_cons] at hcn
    exact hcn.1

/-- **The vertex trees split at the tree of `φ i`.** -/
theorem vac_vertexTrees_split {r : Record} {φ : ℕ} (hroot : φ ∈ r.vertexTrees.map Prod.fst)
    (hnd : (r.vertexTrees.map Prod.fst).Nodup) :
    ∃ P Q, r.vertexTrees = P ++ (φ, r.wbTreeAt φ) :: Q ∧ (∀ w ∈ P, w.1 ≠ φ) ∧ (∀ w ∈ Q, w.1 ≠ φ) := by
  obtain ⟨w, hw, hwφ⟩ := List.mem_map.mp hroot
  obtain ⟨P, Q, hPQ⟩ := List.append_of_mem hw
  have hw' : w = (φ, r.wbTreeAt φ) := by
    rw [← hwφ, Record.wbTreeAt_eq hnd hw]
  rw [hPQ, List.map_append, List.map_cons] at hnd
  have h₁ := List.nodup_append.mp hnd
  refine ⟨P, Q, hw' ▸ hPQ, fun x hx he => ?_, fun x hx he => ?_⟩
  · exact h₁.2.2 _ (List.mem_map_of_mem hx) _ List.mem_cons_self (by rw [he, hwφ])
  · have h₂ := (List.nodup_cons.mp h₁.2.1).1
    exact h₂ (by rw [hwφ, ← he]; exact List.mem_map_of_mem hx)

theorem vac_map_split {φ : ℕ} (g : RTree → RTree) (P Q : List (ℕ × RTree)) (T : RTree)
    (hP : ∀ w ∈ P, w.1 ≠ φ) (hQ : ∀ w ∈ Q, w.1 ≠ φ) :
    (P ++ (φ, T) :: Q).map (fun w => if w.1 = φ then (w.1, g w.2) else w) = P ++ (φ, g T) :: Q := by
  have eP : P.map (fun w => if w.1 = φ then (w.1, g w.2) else w) = P :=
    (List.map_congr_left fun w hw => by simp [hP w hw]).trans (List.map_id _)
  have eQ : Q.map (fun w => if w.1 = φ then (w.1, g w.2) else w) = Q :=
    (List.map_congr_left fun w hw => by simp [hQ w hw]).trans (List.map_id _)
  simp [eP, eQ]

/-! ## The facts of the readings at the bigon -/

/-- **The readings at the bigon** of the dart `i` (the disk holds `i`, the face beyond holds `kb = L⁻¹ (R i)`). -/
structure VacSite (r : Record) (i : ℕ) : Prop where
  fi_lt : r.vacFaceIdx i < r.faces.length
  fj_lt : r.vacFaceIdx (r.graph.vacKb i) < r.faces.length
  ne : r.vacFaceIdx i ≠ r.vacFaceIdx (r.graph.vacKb i)
  near : ∀ κ p inv, r.vacCross i = some (κ, p, inv) →
    ∃ A, Record.faceReading (r.faces.getD (r.vacFaceIdx i) ([], [], 0)) = A ++ [⟨κ, some false, p⟩]
  far : ∀ κ p inv, r.vacCross i = some (κ, p, inv) →
    ∃ A B, Record.faceReading (r.faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)) =
      A ++ ⟨κ, some true, p⟩ :: B
  phi : r.vacCross i = none → r.graph.vacPhi i ∈ (r.faces.getD (r.vacFaceIdx i) ([], [], 0)).1 ∧
    ((r.faces.getD (r.vacFaceIdx i) ([], [], 0)).2.1.take
      ((r.faces.getD (r.vacFaceIdx i) ([], [], 0)).1.idxOf (r.graph.vacPhi i))).flatten = []
  beyond : r.vacCross i = none →
    r.graph.vacBeyond i ∈ (r.faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)).1

/-! ## What the disk step and the step of the face beyond keep -/

/-- **The two records have the same trees, stretches, dart code, exponent, and darts and entries of the faces.** -/
structure VacSame (r r' : Record) : Prop where
  graph : r'.graph = r.graph
  vertexTrees : r'.vertexTrees = r.vertexTrees
  stretches : r'.stretches = r.stretches
  q : r'.q = r.q
  faces : r'.faces.map (fun f => (f.1, f.2.1)) = r.faces.map (fun f => (f.1, f.2.1))

namespace VacSame

theorem vrefl (r : Record) : VacSame r r := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem vtrans {r r' r'' : Record} (h : VacSame r r') (h' : VacSame r' r'') : VacSame r r'' :=
  ⟨h'.graph.trans h.graph, h'.vertexTrees.trans h.vertexTrees, h'.stretches.trans h.stretches, h'.q.trans h.q,
    h'.faces.trans h.faces⟩

theorem pushExprs (r : Record) : ∀ es : List ENode, VacSame r (r.pushExprs es)
  | [] => vrefl r
  | e :: es => (show VacSame r (r.pushExpr e) from ⟨rfl, rfl, rfl, rfl, rfl⟩).vtrans (pushExprs (r.pushExpr e) es)

theorem pushExpr (r : Record) (e : ENode) : VacSame r (r.pushExpr e) := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem pushWords (r : Record) (ns : List (WordNode ℕ ℕ)) : VacSame r (r.vacPushWords ns) := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem vsetForm (r : Record) (c : ℕ) (g : BVForm) : VacSame r (r.vacSetForm c g) := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem vsetContent (r : Record) (fi c : ℕ) : VacSame r (r.vacSetContent fi c) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  show (r.faces.modify fi fun f => (f.1, f.2.1, c)).map (fun f => (f.1, f.2.1)) = _
  apply List.ext_getElem (by simp)
  intro n h₁ h₂
  simp only [List.getElem_map, List.getElem_modify]
  split <;> rfl

end VacSame

section Steps

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

theorem vacSame_rotStep (ops : KitFormOps K Kt letters bank Gen) (r₀ : Record) (Y : List RItem)
    (rf : Record × BVForm) : VacSame rf.1 (vacRotStep ops r₀ Y rf).1 := by
  unfold vacRotStep
  split
  · exact VacSame.vrefl _
  · exact (VacSame.pushWords _ _).vtrans (VacSame.pushExprs _ _)

theorem vacSame_juxtStep (ops : KitFormOps K Kt letters bank Gen) (N pA : ℕ) (rf : Record × BVForm) :
    VacSame rf.1 (vacJuxtStep ops N pA rf).1 :=
  (((VacSame.pushExprs _ _).vtrans (VacSame.pushWords _ _)).vtrans (VacSame.pushExpr _ _)).vtrans (VacSame.pushExprs _ _)

theorem vacSame_diskStep (ops : KitFormOps K Kt letters bank Gen) (uTag pA fi : ℕ) (fm : BVForm) (r : Record) :
    VacSame r (vacDiskStep ops uTag pA fi fm r) :=
  (((VacSame.pushWords _ _).vtrans (VacSame.pushExprs _ _)).vtrans (VacSame.vsetContent _ _ _)).vtrans
    (VacSame.vsetForm _ _ _)

theorem vacSame_beyondStep (ops : KitFormOps K Kt letters bank Gen) (r₀ : Record) (N pA fj : ℕ) (fm : BVForm)
    (Y₁ Y₂ : List RItem) (r : Record) : VacSame r (vacBeyondStep ops r₀ N pA fj fm Y₁ Y₂ r) :=
  ((((vacSame_rotStep ops r₀ Y₁ (r, fm)).vtrans (vacSame_juxtStep ops N pA _)).vtrans
    (vacSame_rotStep ops r₀ Y₂ _)).vtrans (VacSame.vsetContent _ _ _)).vtrans (VacSame.vsetForm _ _ _)

/-- **The record after the vacuum step has the trees and entries of `Record.vacTrees`**, when the form of the disk
has the left wire `N`. -/
theorem vacSame_full (ops : KitFormOps K Kt letters bank Gen) {r : Record} {i N : ℕ} {fm : BVForm}
    (hfm : r.formOfNode (r.faces.getD (r.vacFaceIdx i) ([], [], 0)).2.2 = some fm) (hL : fm.left = some N) :
    VacSame (r.vacTrees i (K.wire N)) (r.vacFull ops i) := by
  have hd := vacSame_diskStep ops ops.unitTag r.program.length (r.vacFaceIdx i) fm (r.vacTrees i (K.wire N))
  unfold Record.vacFull
  simp only [hfm, hL]
  split
  · exact hd
  · exact hd.vtrans (vacSame_beyondStep ops _ _ _ _ _ _ _ _)

end Steps

end SymPlGH.Paper.Section14Record
