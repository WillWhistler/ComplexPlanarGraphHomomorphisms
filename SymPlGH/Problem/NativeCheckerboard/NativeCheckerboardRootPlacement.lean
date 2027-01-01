module

public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardRootRoster
public import SymPlGH.Problem.Fielded.FieldedTurnChart
public import SymPlGH.Problem.BoundarySeamAddressing

/-!
# Place the root at the actual two-wire cut

The two root outputs meet precisely the two body inputs.
The root colour and every output of the body stay on the
exterior in their original order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record.CheckerboardSiteCoupon

open SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Record.CheckerboardBodyWire

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
    {grade leaf : R.PortCurrent} (D : CheckerboardSiteCouponMenu R side false grade leaf)
    {n : ℕ} (C : BodyIncidenceChart D n)

local notation "out" => checkerboardSiteArity n

/-- The body turned at its cut. -/
abbrev turnedBody (n : ℕ) :=
  (actualBody D n).gadget.turnOperatorCut (a := 2) (b := checkerboardSiteArity n)

/-- The occurrence chart of the turned body. -/
def turnedBodyChart :
    FieldedOccurrenceChart (turnedBody D n).input (bodyGraph D n) (bodyTag D n)
      (bodyLeftWord D n) (bodyRightWord D n) :=
  (actualBody D n).gadget.turnOccurrenceChart C.marked

private theorem turned_at (i : Fin (out+2)) :
    (turnedBodyChart D C).incidence.vertex ((turnedBody D n).ports i) =
      C.marked.incidence.vertex ((actualBody D n).gadget.ports
        (Fin.cast (Nat.add_comm out 2) i).rev) :=
  (actualBody D n).gadget.turnOccurrenceChart_port C.marked i

/-- The kept ports of the turned body are the reversed outputs. -/
theorem turnedBody_kept (i : Fin out) :
    (turnedBodyChart D C).incidence.vertex ((turnedBody D n).ports (Fin.castAdd 2 i)) =
      .inl (outputs n i.rev) := by
  have read : (Fin.cast (Nat.add_comm out 2) (Fin.castAdd 2 i)).rev = Fin.natAdd 2 i.rev := by
    apply Fin.ext
    simp only [Fin.val_cast,Fin.val_castAdd,Fin.val_rev,Fin.val_natAdd]
    omega
  rw [turned_at,read,C.exterior,operatorContour,Fin.append_right]

/-- The shared ports of the turned body are the work wires. -/
theorem turnedBody_shared (i : Fin 2) :
    (turnedBodyChart D C).incidence.vertex ((turnedBody D n).ports (Fin.natAdd out i)) =
      .inl (work 0 i) := by
  have read : (Fin.cast (Nat.add_comm out 2) (Fin.natAdd out i)).rev = Fin.castAdd out i.rev := by
    apply Fin.ext
    simp only [Fin.val_cast,Fin.val_castAdd,Fin.val_rev,Fin.val_natAdd]
    omega
  rw [turned_at,read,C.exterior,operatorContour,Fin.append_left,Function.comp_apply,Fin.rev_rev]

/-- The vertices of the turned body. -/
abbrev TurnedBodyVertex (n : ℕ) :=
  (turnedBody D n).SeamPieceVertex (a := checkerboardSiteArity n) (b := 2)

/-- The vertices of the turned body are the body vertices. -/
def rootRightNumber : TurnedBodyVertex D n ≃ BodyVertex D n :=
  ((turnedBody D n).seamPieceNumber (a := out) (b := 2)).trans (turnedBodyChart D C).incidence.vertex

/-- The address of a turned body vertex in the site. -/
def bodyAddressAtRoot : TurnedBodyVertex D n ↪ (siteNative D n).Vertex :=
  (rootRightNumber D C).toEmbedding.trans (rootedBodyAddress D n)

private theorem bodyAddress_shared (j : Fin 2) :
    bodyAddressAtRoot D C (.inr (.inl j)) = .inl (some (work 0 j)) := by
  change rootedBodyAddress D n ((turnedBodyChart D C).incidence.vertex
    ((turnedBody D n).seamPieceNumber (.inr (.inl j)))) = _
  rw [(turnedBody D n).seamPieceNumber_shared (a := out) (b := 2),turnedBody_shared]
  rfl

theorem root_meets (x : RootVertex D n) (y : TurnedBodyVertex D n) :
    rootAddress D n x = bodyAddressAtRoot D C y ↔
      ∃ j : Fin 2, x = .inr (.inl j) ∧ y = .inr (.inl j) := by
  constructor
  · intro hit
    rcases x with i | (j | p)
    · change Sum.inl none = rootedBodyAddress D n (rootRightNumber D C y) at hit
      rcases read : rootRightNumber D C y with ws | ⟨c,v⟩ <;> rw [read] at hit <;> cases hit
    · refine ⟨j,rfl,(bodyAddressAtRoot D C).injective ?_⟩
      exact hit.symm.trans ((bodyAddress_shared D C j).symm)
    · change Sum.inr ⟨rootCoupon n,rootPrivate D n p⟩ =
        rootedBodyAddress D n (rootRightNumber D C y) at hit
      rcases read : rootRightNumber D C y with ws | ⟨c,v⟩ <;> rw [read] at hit
      · cases hit
      · have index : rootCoupon n = .inr c := congrArg Sigma.fst (Sum.inr.inj hit)
        exact (Sum.inl_ne_inr index).elim
  · rintro ⟨j,rfl,rfl⟩
    exact (bodyAddress_shared D C j).symm

theorem root_covers (v : (siteNative D n).Vertex) :
    (∃ p, rootAddress D n p = v) ∨ (∃ q, bodyAddressAtRoot D C q = v) := by
  rcases v with (_|w) | ⟨(c|c),p⟩
  · exact Or.inl ⟨.inl 0,rfl⟩
  · obtain ⟨x,read⟩ := (rootRightNumber D C).surjective (.inl w)
    exact Or.inr ⟨x,congrArg (rootedBodyAddress D n) read⟩
  · have same : c = 0 := Subsingleton.elim _ _
    subst c
    exact Or.inl ⟨.inr (.inr ((rootPrivate D n).symm p)),
      congrArg (fun v : (siteNative D n).Private (rootCoupon n) =>
        (Sum.inr ⟨rootCoupon n,v⟩ : (siteNative D n).Vertex)) ((rootPrivate D n).apply_symm_apply p)⟩
  · obtain ⟨x,read⟩ := (rootRightNumber D C).surjective (.inr ⟨c,p⟩)
    exact Or.inr ⟨x,congrArg (rootedBodyAddress D n) read⟩

/-- The seam placement of the root and the turned body. -/
def placedRoot :
    BoundarySeamPlacement 1 2 out (rootAtom D n).PrivateVertex (turnedBody D n).PrivateVertex
      (siteNative D n).Vertex where
  left := rootAddress D n
  right := bodyAddressAtRoot D C
  meets := root_meets D C
  covers := root_covers D C

/-- The `i`-th exterior vertex of the placed root is the `i`-th exterior wire of the site. -/
theorem placedRoot_exterior (i : Fin (1+out)) :
    (placedRoot D C).vertices (.inl i) = .inl (exteriorWire n i) := by
  refine Fin.addCases (m := 1) (n := out) (fun j => ?_) (fun j => ?_) i
  · change (placedRoot D C).address (seamLeft (.inl j)) = _
    rw [BoundarySeamPlacement.address_left,exteriorWire_root]
    rfl
  · have atRight : (Sum.inl (Fin.natAdd 1 j) : (rootAtom D n).MarkedSeamVertex (turnedBody D n)) =
        seamRight (.inl j.rev) := by rw [seamRight,Fin.rev_rev]
    change (placedRoot D C).address (.inl (Fin.natAdd 1 j)) = _
    rw [atRight,BoundarySeamPlacement.address_right]
    change rootedBodyAddress D n ((turnedBodyChart D C).incidence.vertex
      ((turnedBody D n).seamPieceNumber (.inl j.rev))) = _
    rw [(turnedBody D n).seamPieceNumber_kept (a := out) (b := 2),turnedBody_kept,Fin.rev_rev,
      exteriorWire_contour,operatorContour,Fin.append_right]
    rfl

end SymPlGH.Record.CheckerboardSiteCoupon
