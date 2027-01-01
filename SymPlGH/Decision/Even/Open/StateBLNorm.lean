module

public import SymPlGH.Decision.Even.Open.StateBLOuterInv
public import SymPlGH.Decision.Even.Open.StateBBAbsNorm

/-!
# The normal form of a state for a black leaf petal

Lemma 14.5, Theorem 42.1 and Section 14: before a black leaf petal at the dart `d` of `u` (on
the shore `s`) in its bigon `B`, the records are re-rooted and reordered so that the move reads them in the form of
the black bigon layer (`OState.blNorm`): the vertices re-rooted at the black corners after their white corners in the
faces of the bigon (`bbRerooted` at the dart `blE` of `B` on the shore `L`), the record of the end `x` of `blE` and
that
of the other end `y` first, `B` first among the black faces and listed from `blE`, the face `W` of `right d` first
among the inner white faces when it is inner, and every face listed from `right d` when it holds it (inner faces and
outer pieces). The normal form keeps the value, the invariant, the marks, the outer and marked darts and the number of
black faces (`OState.value_blNorm`, `StateInv.blNorm`, `OState.MarksOnce.blNorm`, `OState.RootsFirst.blNorm`,
`OState.outerP_blNorm`, `OState.markedP_blNorm`), so the petal is a move of the normal form (`LeafAt.blNorm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

/-- **The dart of the bigon of a black leaf petal at `d` on the shore `L`**: the hub's dart `right (left d)` when `u`
lies on `R`, `d` when on `L`. -/
def blE (S : PermutationSystem D) (d : D) (s : Bool) : D := if s then S.right (S.left d) else d

/-- The amount by which a face list is rotated to start at `a`. -/
def blTurn (a : D) (L : List D) : ℕ := if a ∈ L then L.idxOf a else 0

namespace OState

variable (st : OState D) (d : D) (s : Bool)

/-- The inner white faces of the re-rooted state, each holding `right d` listed from it. -/
def blWs : List (WRec D) :=
  (st.bbRerooted (blE st.S d s)).whites.map fun w =>
    w.rotate (st.bbRerooted (blE st.S d s)).deco (blTurn (st.S.right d) w.ds)

/-- The records of the normal form for a black leaf petal at `d`. -/
def blMid : OState D :=
  (st.bbRerooted (blE st.S d s)).withRecords
    (st.bbVX (blE st.S d s) :: st.bbVY (blE st.S d s) :: st.bbVRest₂ (blE st.S d s)) (st.bbBlacksN (blE st.S d s))
    ((st.blWs d s).filter (fun w => listHas (st.S.right d) w.ds) ++
      (st.blWs d s).filter (fun w => !listHas (st.S.right d) w.ds))

/-- **The normal form of a state for a black leaf petal at `d`**, `u` on the shore `s`: the records of `blMid`, the
outer faces listed from `right d` when they hold it. -/
def blNorm : OState D :=
  (st.blMid d s).withPieces ((st.blMid d s).pieces.map (Piece.rotateBy (blTurn (st.S.right d))))

end OState

/-! ### The bigon of the petal -/

section Bigon

variable {S : PermutationSystem D} {outer marked : D → Prop} {d : D} (move : LeafAt S outer marked d)

omit [Fintype D] [DecidableEq D] in
include move in
/-- The face walk turns the dart of `u` in the bigon into the hub's dart in it. -/
theorem LeafAt.phi_d : facePerm S d = S.right (S.left d) := move.2.2.1

omit [Fintype D] [DecidableEq D] in
include move in
/-- The face walk turns the hub's dart in the bigon back into the dart of `u`. -/
theorem LeafAt.phi_phi_d (C : S.CheckerboardColouring) : facePerm S (S.right (S.left d)) = d := by
  show S.left (S.right (S.right (S.left d))) = d
  rw [C.pairInvolutive]
  exact move.1.second_to_first

omit [DecidableEq D] in
include move in
/-- The hub's dart in the bigon is not the dart of `u`. -/
theorem LeafAt.hub_dart_ne (C : S.CheckerboardColouring) : S.right (S.left d) ≠ d := fun e =>
  C.mate_at_differentVertex (S.left d) (by rw [e]; exact ⟨1, by simp [move.1.second_to_first]⟩)

omit [DecidableEq D] in
include move in
/-- **The bigon of the petal is a face of two darts.** -/
theorem LeafAt.bigon_two (C : S.CheckerboardColouring) (s : Bool) : TwoDartCycle (facePerm S) (blE S d s) := by
  have ne := move.hub_dart_ne C
  cases s
  · refine ⟨fun h => ne ?_, rfl, ?_⟩
    · show S.right (S.left d) = d
      rw [← move.phi_d]
      exact h.symm
    · show facePerm S (facePerm S d) = d
      rw [move.phi_d, move.phi_phi_d C]
  · refine ⟨fun h => ne (h.trans (move.phi_phi_d C)), rfl, ?_⟩
    · show facePerm S (facePerm S (S.right (S.left d))) = S.right (S.left d)
      rw [move.phi_phi_d C, move.phi_d]

omit [Fintype D] [DecidableEq D] in
include move in
/-- The face walk at the dart of the bigon on the shore `L`. -/
theorem LeafAt.phi_blE (C : S.CheckerboardColouring) (s : Bool) :
    facePerm S (blE S d s) = if s then d else S.right (S.left d) := by
  cases s
  · exact move.phi_d
  · exact move.phi_phi_d C

omit [Fintype D] [DecidableEq D] in
include move in
/-- The dart of the bigon on the shore `L` has the colour of the bigon. -/
theorem LeafAt.colour_blE (C : S.CheckerboardColouring) (s : Bool) : C.faceColour (blE S d s) = C.faceColour d := by
  cases s
  · rfl
  · show C.faceColour (S.right (S.left d)) = C.faceColour d
    rw [← move.phi_d, C.colourAtFace]

end Bigon

/-! ### The normal form keeps the state -/

section Norm

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {d : D} {s : Bool}
  (hb : st.C.faceColour (blE st.S d s) = true)

/-- The inner white faces of the normal form are the rotated inner white faces, reordered. -/
theorem OState.bl_whitesPerm (st : OState D) (d : D) (s : Bool) :
    ((st.blWs d s).filter (fun w => listHas (st.S.right d) w.ds) ++
      (st.blWs d s).filter (fun w => !listHas (st.S.right d) w.ds)).Perm
      ((st.bbRerooted (blE st.S d s)).whites.map fun w =>
        w.rotate (st.bbRerooted (blE st.S d s)).deco (blTurn (st.S.right d) w.ds)) :=
  List.filter_append_perm _ _

include inv hb in
/-- The middle state of a black leaf petal satisfies the state invariant. -/
theorem StateInv.blMid : StateInv Kt letters decs PM (st.blMid d s) :=
  (inv.bbRerooted hb).withRecords (inv.bb_vertsPerm hb) (bbBlackTurn (blE st.S d s)) (inv.bb_blacksPerm hb)
    (fun w => blTurn (st.S.right d) w.ds) (st.bl_whitesPerm d s)

include inv hb in
/-- **The normal form for a black leaf petal keeps the invariant.** -/
theorem StateInv.blNorm : StateInv Kt letters decs PM (st.blNorm d s) :=
  (inv.blMid hb).rotatePieces (blTurn (st.S.right d))

include inv hb in
/-- **The normal form for a black leaf petal keeps the value.** -/
theorem OState.value_blNorm (laws : KitLaws Kt letters decs) (m₁ m₂ : ℕ) :
    (st.blNorm d s).value Kt m₁ m₂ = st.value Kt m₁ m₂ := by
  unfold OState.blNorm
  rw [OState.value_rotatePieces (inv.blMid hb), OState.blMid,
    OState.value_withRecords _ Kt (inv.bb_vertsPerm hb) (bbBlackTurn (blE st.S d s)) (inv.bb_blacksPerm hb)
      (fun w => blTurn (st.S.right d) w.ds) (st.bl_whitesPerm d s),
    OState.value_bbRerooted inv hb laws]

include inv hb in
/-- The normal form keeps each mark read once. -/
theorem OState.MarksOnce.blNorm (h : st.MarksOnce) : (st.blNorm d s).MarksOnce :=
  ((h.reroot _).withRecords _ _ _).rotatePieces (inv.blMid hb) _

/-- The normal form keeps the tree pieces. -/
theorem OState.RootsFirst.blNorm {st : OState D} {d : D} {s : Bool} (h : st.RootsFirst) :
    (st.blNorm d s).RootsFirst :=
  ((h.reroot _).withRecords _ _ _).rotatePieces _

/-- The normal form keeps the outer darts. -/
theorem OState.outerP_blNorm (st : OState D) (d : D) (s : Bool) : (st.blNorm d s).OuterP = st.OuterP :=
  OState.outerP_rotatePieces (st.blMid d s) (blTurn (st.S.right d))

include inv hb in
/-- The normal form keeps the number of black faces. -/
theorem StateInv.blNorm_blacks_length : (st.blNorm d s).blacks.length = st.blacks.length := by
  show (st.bbBlacksN (blE st.S d s)).length = _
  rw [(inv.bb_blacksPerm hb).length_eq, List.length_map]
  rfl

include inv hb in
/-- **The marked darts of the normal form** are those of the state: re-rooting keeps the darts and the marks of every
record, and the records are only reordered. -/
theorem OState.markedP_blNorm : (st.blNorm d s).markedP = st.markedP := by
  have hr := inv.bb_roots_ok hb
  have darts : ∀ v ∈ st.verts, ∀ x, (x = (v.reroot st.cname (bbRoots st.S (blE st.S d s) v)).root ∨
      x ∈ (v.reroot st.cname (bbRoots st.S (blE st.S d s) v)).ds) ↔ (x = v.root ∨ x ∈ v.ds) := by
    intro v _ x
    obtain ⟨j, h⟩ := v.reroot_list st.cname (bbRoots st.S (blE st.S d s) v)
    have := congrArg (x ∈ ·) h
    simp only [List.mem_cons, List.mem_rotate] at this
    exact Iff.of_eq this
  have marks : ∀ v ∈ st.verts, ∀ m, (m = markOne ∨ m = markTwo) →
      (Sum.inr m ∈ (v.reroot st.cname (bbRoots st.S (blE st.S d s) v)).tree.items ↔ Sum.inr m ∈ v.tree.items) := by
    intro v hv m hm
    by_cases hmem : bbRoots st.S (blE st.S d s) v ∈ v.ds
    · refine (inv.reroot_record hv hmem (hr v hv hmem)).2.2.2 m ?_ ?_
      · rcases hm with rfl | rfl
        · exact fun h => (inv.cname_mark _ (hr v hv hmem)).1 h.symm
        · exact fun h => (inv.cname_mark _ (hr v hv hmem)).2 h.symm
      · rcases hm with rfl | rfl
        · exact fun h => (inv.cname_mark _ (inv.root_black hv)).1 h.symm
        · exact fun h => (inv.cname_mark _ (inv.root_black hv)).2 h.symm
    · rw [v.reroot_of_not_mem st.cname _ hmem]
  have hv := inv.bb_vertsPerm hb
  funext x
  apply propext
  constructor
  · rintro ⟨w, hw, hx, hm⟩
    obtain ⟨v, hv', rfl⟩ := List.mem_map.mp (hv.mem_iff.mp hw)
    exact ⟨v, hv', (darts v hv' x).mp hx, hm.imp ((marks v hv' _ (Or.inl rfl)).mp)
      ((marks v hv' _ (Or.inr rfl)).mp)⟩
  · rintro ⟨v, hv', hx, hm⟩
    refine ⟨v.reroot st.cname (bbRoots st.S (blE st.S d s) v), hv.mem_iff.mpr (List.mem_map.mpr ⟨v, hv', rfl⟩),
      (darts v hv' x).mpr hx, hm.imp ((marks v hv' _ (Or.inl rfl)).mpr) ((marks v hv' _ (Or.inr rfl)).mpr)⟩

include inv hb in
/-- **The petal is a move of the normal form.** -/
theorem LeafAt.blNorm (move : LeafAt st.S st.OuterP st.markedP d) :
    LeafAt (st.blNorm d s).S (st.blNorm d s).OuterP (st.blNorm d s).markedP d := by
  rw [OState.outerP_blNorm, OState.markedP_blNorm inv hb]
  exact move

end Norm

end SymPlGH.Decision.Even.Open
