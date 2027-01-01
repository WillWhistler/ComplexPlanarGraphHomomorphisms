module

public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryRightEnded
public import SymPlGH.Problem.Nonplanar.NonplanarOpenCSP
public import SymPlGH.Bridge.Challenge.ChallengeSemantics

/-!
# Structural open-CSP witness of an all-negative palette gadget

The positive vertex ports of an all-negative boundary are right
constraint ports; its negative internal vertices serve as CSP
variables. A separate internal variable for each free closed circle
accounts for that circle's colour sum. This module constructs the
open-CSP witness and records its exact physical port ownership.
The value equality additionally needs copy tensors on the left and
is stated in a later semantic bridge.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Problem
open scoped Classical

variable {F : Type} [Field F] {d n : ℕ}

theorem PaletteFormalBoundary.rightLabel_exists
    {palette : Palette F d}
    (diagram : PaletteFormalBoundary palette
      (fun _ : Fin n => false))
    (right : {vertex : Fin diagram.gadget.shape.vertexCount //
      (diagram.cert.labels vertex).1 = true}) :
    ∃ label : Fin palette.right.length,
      label.val = (diagram.cert.labels right.1).2 ∧
        (palette.right.get label).arity =
          diagram.gadget.shape.arity right.1 := by
  have hvalid := diagram.cert.supported right.1
  dsimp only [PaletteLabelValid] at hvalid
  rw [right.2] at hvalid
  simpa [paletteSide] using hvalid

/-- The original right-palette label of an internal right vertex. -/
noncomputable def PaletteFormalBoundary.rightCSPLabel
    {palette : Palette F d}
    (diagram : PaletteFormalBoundary palette
      (fun _ : Fin n => false))
    (right : {vertex : Fin diagram.gadget.shape.vertexCount //
      (diagram.cert.labels vertex).1 = true}) :
    Fin palette.right.length :=
  Classical.choose (diagram.rightLabel_exists right)

/-- The CSP label of a right vertex of an all-negative boundary is its palette label. -/
theorem PaletteFormalBoundary.rightCSPLabel_val
    {palette : Palette F d}
    (diagram : PaletteFormalBoundary palette
      (fun _ : Fin n => false))
    (right : {vertex : Fin diagram.gadget.shape.vertexCount //
      (diagram.cert.labels vertex).1 = true}) :
    (diagram.rightCSPLabel right).val =
      (diagram.cert.labels right.1).2 :=
  (Classical.choose_spec (diagram.rightLabel_exists right)).1

/-- The CSP label of a right vertex of an all-negative boundary has the vertex's arity. -/
theorem PaletteFormalBoundary.rightCSPLabel_arity
    {palette : Palette F d}
    (diagram : PaletteFormalBoundary palette
      (fun _ : Fin n => false))
    (right : {vertex : Fin diagram.gadget.shape.vertexCount //
      (diagram.cert.labels vertex).1 = true}) :
    (palette.right.get (diagram.rightCSPLabel right)).arity =
      diagram.gadget.shape.arity right.1 :=
  (Classical.choose_spec (diagram.rightLabel_exists right)).2

/-- An open CSP witness has one internal variable per left vertex and
one further isolated variable per free closed wire. -/
def PaletteFormalBoundary.cspInternal
    {palette : Palette F d}
    (diagram : PaletteFormalBoundary palette
      (fun _ : Fin n => false)) : Type :=
  {vertex : Fin diagram.gadget.shape.vertexCount //
    (diagram.cert.labels vertex).1 = false} ⊕
      Fin diagram.gadget.shape.circles

/-- A scope owner is either an external boundary variable or an
internal left vertex. Circle variables are deliberately never used
by a constraint port. -/
def PaletteFormalBoundary.RightPortOwnerValid
    {palette : Palette F d}
    (diagram : PaletteFormalBoundary palette
      (fun _ : Fin n => false))
    (right : {vertex : Fin diagram.gadget.shape.vertexCount //
      (diagram.cert.labels vertex).1 = true})
    (port : Fin (diagram.gadget.shape.arity right.1))
    (owner : Fin n ⊕ diagram.cspInternal) : Prop :=
  match owner with
  | .inl boundary =>
      diagram.gadget.shape.pairing
          (diagram.gadget.shape.portFlag right.1 port) =
        diagram.gadget.shape.boundaryFlag
          (diagram.gadget.boundaryEquiv.symm boundary)
  | .inr (.inl left) =>
      ∃ leftPort : Fin (diagram.gadget.shape.arity left.1),
        diagram.gadget.shape.pairing
            (diagram.gadget.shape.portFlag right.1 port) =
          diagram.gadget.shape.portFlag left.1 leftPort
  | .inr (.inr _) => False

/-- Every right port has a valid owner. -/
theorem PaletteFormalBoundary.rightPortOwner_exists
    {palette : Palette F d}
    (diagram : PaletteFormalBoundary palette
      (fun _ : Fin n => false))
    (right : {vertex : Fin diagram.gadget.shape.vertexCount //
      (diagram.cert.labels vertex).1 = true})
    (port : Fin (diagram.gadget.shape.arity right.1)) :
    ∃ owner : Fin n ⊕ diagram.cspInternal,
      diagram.RightPortOwnerValid right port owner := by
  rcases diagram.allNegative_rightPortEndpoint
      right.1 right.2 port with
    ⟨left, leftPort, hleft, hpair⟩ |
      ⟨boundary, hpair⟩
  · exact ⟨Sum.inr (Sum.inl ⟨left, hleft⟩),
      ⟨leftPort, hpair⟩⟩
  · refine ⟨Sum.inl (diagram.gadget.boundaryEquiv boundary), ?_⟩
    simpa [PaletteFormalBoundary.RightPortOwnerValid] using hpair

/-- The physical owner of a right vertex port. -/
noncomputable def PaletteFormalBoundary.rightPortOwner
    {palette : Palette F d}
    (diagram : PaletteFormalBoundary palette
      (fun _ : Fin n => false))
    (right : {vertex : Fin diagram.gadget.shape.vertexCount //
      (diagram.cert.labels vertex).1 = true})
    (port : Fin (diagram.gadget.shape.arity right.1)) :
    Fin n ⊕ diagram.cspInternal :=
  Classical.choose (diagram.rightPortOwner_exists right port)

/-- Every port of a right vertex of an all-negative boundary is owned by a valid CSP variable. -/
theorem PaletteFormalBoundary.rightPortOwner_valid
    {palette : Palette F d}
    (diagram : PaletteFormalBoundary palette
      (fun _ : Fin n => false))
    (right : {vertex : Fin diagram.gadget.shape.vertexCount //
      (diagram.cert.labels vertex).1 = true})
    (port : Fin (diagram.gadget.shape.arity right.1)) :
    diagram.RightPortOwnerValid right port
      (diagram.rightPortOwner right port) :=
  Classical.choose_spec (diagram.rightPortOwner_exists right port)

/-- When a right port is the mate of a specific external boundary,
its chosen CSP scope is exactly that boundary variable. -/
theorem PaletteFormalBoundary.rightPortOwner_of_boundary
    {palette : Palette F d}
    (diagram : PaletteFormalBoundary palette
      (fun _ : Fin n => false))
    (right : {vertex : Fin diagram.gadget.shape.vertexCount //
      (diagram.cert.labels vertex).1 = true})
    (port : Fin (diagram.gadget.shape.arity right.1))
    (boundary : Fin diagram.gadget.shape.boundaryCount)
    (hpair : diagram.gadget.shape.pairing
        (diagram.gadget.shape.boundaryFlag boundary) =
      diagram.gadget.shape.portFlag right.1 port) :
    diagram.rightPortOwner right port =
      Sum.inl (diagram.gadget.boundaryEquiv boundary) := by
  have hback : diagram.gadget.shape.pairing
      (diagram.gadget.shape.portFlag right.1 port) =
        diagram.gadget.shape.boundaryFlag boundary := by
    have h := congrArg diagram.gadget.shape.pairing hpair
    rw [diagram.gadget.wellFormed.pairing_involutive] at h
    exact h.symm
  cases howner : diagram.rightPortOwner right port with
  | inl other =>
      have hvalid := diagram.rightPortOwner_valid right port
      rw [howner] at hvalid
      change diagram.gadget.shape.pairing
        (diagram.gadget.shape.portFlag right.1 port) =
          diagram.gadget.shape.boundaryFlag
            (diagram.gadget.boundaryEquiv.symm other) at hvalid
      have hboundary :
          boundary = diagram.gadget.boundaryEquiv.symm other := by
        apply diagram.gadget.shape.boundaryFlag_injective
          diagram.gadget.wellFormed
        exact hback.symm.trans hvalid
      have hindex : other = diagram.gadget.boundaryEquiv boundary := by
        rw [hboundary]
        simp
      simp [hindex]
  | inr internal =>
      cases internal with
      | inl left =>
          have hvalid := diagram.rightPortOwner_valid right port
          rw [howner] at hvalid
          obtain ⟨leftPort, hleftPair⟩ := hvalid
          have hattach := congrArg diagram.gadget.shape.attach
            (hback.symm.trans hleftPair)
          rw [diagram.gadget.wellFormed.attach_boundaryFlag,
            diagram.gadget.wellFormed.attach_portFlag] at hattach
          exact (Sum.inr_ne_inl hattach).elim
      | inr circle =>
          have hvalid := diagram.rightPortOwner_valid right port
          rw [howner] at hvalid
          exact False.elim hvalid

/-- When a right port is paired with a specified left vertex port,
its chosen CSP scope is exactly that internal left variable. -/
theorem PaletteFormalBoundary.rightPortOwner_of_left
    {palette : Palette F d}
    (diagram : PaletteFormalBoundary palette
      (fun _ : Fin n => false))
    (right : {vertex : Fin diagram.gadget.shape.vertexCount //
      (diagram.cert.labels vertex).1 = true})
    (port : Fin (diagram.gadget.shape.arity right.1))
    (left : {vertex : Fin diagram.gadget.shape.vertexCount //
      (diagram.cert.labels vertex).1 = false})
    (leftPort : Fin (diagram.gadget.shape.arity left.1))
    (hpair : diagram.gadget.shape.pairing
        (diagram.gadget.shape.portFlag right.1 port) =
      diagram.gadget.shape.portFlag left.1 leftPort) :
    diagram.rightPortOwner right port =
      Sum.inr (Sum.inl left) := by
  cases howner : diagram.rightPortOwner right port with
  | inl boundary =>
      have hvalid := diagram.rightPortOwner_valid right port
      rw [howner] at hvalid
      change diagram.gadget.shape.pairing
        (diagram.gadget.shape.portFlag right.1 port) =
          diagram.gadget.shape.boundaryFlag
            (diagram.gadget.boundaryEquiv.symm boundary) at hvalid
      have hattach := congrArg diagram.gadget.shape.attach
        (hpair.symm.trans hvalid)
      rw [diagram.gadget.wellFormed.attach_portFlag,
        diagram.gadget.wellFormed.attach_boundaryFlag] at hattach
      exact (Sum.inl_ne_inr hattach).elim
  | inr internal =>
      cases internal with
      | inl otherLeft =>
          have hvalid := diagram.rightPortOwner_valid right port
          rw [howner] at hvalid
          obtain ⟨otherPort, hotherPair⟩ := hvalid
          have hattach := congrArg diagram.gadget.shape.attach
            (hpair.symm.trans hotherPair)
          rw [diagram.gadget.wellFormed.attach_portFlag,
            diagram.gadget.wellFormed.attach_portFlag] at hattach
          have hvertex : left.1 = otherLeft.1 :=
            Sum.inl.inj hattach
          have hleft : otherLeft = left :=
            Subtype.ext hvertex.symm
          rw [hleft]
          rfl
      | inr circle =>
          have hvalid := diagram.rightPortOwner_valid right port
          rw [howner] at hvalid
          exact False.elim hvalid

/-- The fixed open-CSP witness printed by an all-negative gadget.
The decoder reverses each physical right row's ordered port table,
matching `closedPaletteSignature`'s port convention. -/
noncomputable def PaletteFormalBoundary.toOpenCSPWitness
    {palette : Palette F d}
    (diagram : PaletteFormalBoundary palette
      (fun _ : Fin n => false)) :
    OpenCSPWitness (languageOfList palette.right) n := by
  classical
  letI : Fintype diagram.cspInternal := by
    unfold PaletteFormalBoundary.cspInternal
    infer_instance
  refine {
    Internal := diagram.cspInternal
    Constraint := {vertex : Fin diagram.gadget.shape.vertexCount //
      (diagram.cert.labels vertex).1 = true}
    label := diagram.rightCSPLabel
    variableAt := fun right port =>
      diagram.rightPortOwner right
        (Fin.rev (Fin.cast (diagram.rightCSPLabel_arity right) port)) }

end SymPlGH.Bridge
