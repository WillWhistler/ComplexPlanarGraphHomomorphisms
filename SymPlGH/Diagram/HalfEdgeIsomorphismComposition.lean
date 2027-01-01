module

public import SymPlGH.Diagram.HalfEdgeIsomorphismDisjoint

/-!
# Composition of ordered half-edge isomorphisms

Diagram comparisons can be chained while retaining their exact
ordered-port, signature and boundary data.
-/

@[expose] public section

namespace SymPlGH.Diagram.HalfEdge.Isomorphism

universe u

variable {R : Type u} {d : ℕ}
variable {B C D : Type}
variable [Fintype B] [DecidableEq B]
variable [Fintype C] [DecidableEq C]
variable [Fintype D] [DecidableEq D]
variable {first : HalfEdge R d B} {second : HalfEdge R d C}
variable {third : HalfEdge R d D}

theorem cast_comp {a b c : ℕ}
    (hab : a = b) (hbc : b = c) (port : Fin a) :
    Fin.cast hbc (Fin.cast hab port) =
      Fin.cast (hab.trans hbc) port :=
  Fin.cast_cast ..

theorem signature_cast_vertex
    (diagram : HalfEdge R d B)
    {v w : diagram.Vertex} (h : v = w)
    (assignment : Fin (diagram.arity w) → Fin d) :
    diagram.signature v
      (fun port => assignment (Fin.cast (congrArg diagram.arity h) port)) =
    diagram.signature w assignment := by
  cases h
  rfl

theorem HalfEdgeIsomorphismComposition.portFlag_cast_vertex
    (diagram : HalfEdge R d B)
    {v w : diagram.Vertex} (h : v = w)
    (port : Fin (diagram.arity v)) :
    diagram.portFlag v port =
      diagram.portFlag w
        (Fin.cast (congrArg diagram.arity h) port) := by
  cases h
  rfl
open HalfEdgeIsomorphismComposition

/-- Chain two ordered diagram isomorphisms. -/
noncomputable def trans
    (left : Isomorphism first second)
    (right : Isomorphism second third) :
    Isomorphism first third where
  flagEquiv := left.flagEquiv.trans right.flagEquiv
  vertexEquiv := left.vertexEquiv.trans right.vertexEquiv
  boundaryEquiv := left.boundaryEquiv.trans right.boundaryEquiv
  attach_commutes := by
    intro flag
    rw [Equiv.trans_apply, right.attach_commutes,
      left.attach_commutes]
    cases first.attach flag <;> rfl
  pairing_commutes := by
    intro flag
    rw [Equiv.trans_apply, right.pairing_commutes,
      left.pairing_commutes]
    rfl
  arity_eq := by
    intro vertex
    exact (right.arity_eq (left.vertexEquiv vertex)).trans
      (left.arity_eq vertex)
  signature_eq := by
    intro vertex assignment
    have hright := right.signature_eq (left.vertexEquiv vertex)
      (fun port => assignment (Fin.cast (left.arity_eq vertex) port))
    have hleft := left.signature_eq vertex assignment
    simpa only [Equiv.trans_apply, cast_comp] using
      hright.trans hleft
  portFlag_commutes := by
    intro vertex port
    have hright := right.portFlag_commutes
      (left.vertexEquiv vertex) port
    have hleft := left.portFlag_commutes vertex
      (Fin.cast (right.arity_eq (left.vertexEquiv vertex)) port)
    simpa [Equiv.trans_apply, Fin.cast] using
      hright.trans (congrArg right.flagEquiv hleft)
  boundaryFlag_commutes := by
    intro boundary
    rw [Equiv.trans_apply, right.boundaryFlag_commutes,
      left.boundaryFlag_commutes]
    rfl
  circles_eq := right.circles_eq.trans left.circles_eq

/-- Reverse an ordered diagram isomorphism. -/
noncomputable def symm
    (iso : Isomorphism first second) :
    Isomorphism second first where
  flagEquiv := iso.flagEquiv.symm
  vertexEquiv := iso.vertexEquiv.symm
  boundaryEquiv := iso.boundaryEquiv.symm
  attach_commutes := by
    intro flag
    have h := iso.attach_commutes (iso.flagEquiv.symm flag)
    rw [iso.flagEquiv.apply_symm_apply] at h
    rw [h]
    cases first.attach (iso.flagEquiv.symm flag) <;> simp
  pairing_commutes := by
    intro flag
    apply iso.flagEquiv.injective
    simpa only [iso.flagEquiv.apply_symm_apply] using
      (iso.pairing_commutes (iso.flagEquiv.symm flag)).symm
  arity_eq := by
    intro vertex
    simpa only [iso.vertexEquiv.apply_symm_apply] using
      (iso.arity_eq (iso.vertexEquiv.symm vertex)).symm
  signature_eq := by
    intro vertex assignment
    obtain ⟨oldVertex, rfl⟩ := iso.vertexEquiv.surjective vertex
    have hv : iso.vertexEquiv.symm (iso.vertexEquiv oldVertex) =
        oldVertex := iso.vertexEquiv.symm_apply_apply oldVertex
    let oldAssignment : Fin (first.arity oldVertex) → Fin d :=
      fun port => assignment (Fin.cast (iso.arity_eq oldVertex).symm port)
    have h := iso.signature_eq oldVertex oldAssignment
    calc
      first.signature (iso.vertexEquiv.symm (iso.vertexEquiv oldVertex))
          (fun port => assignment (Fin.cast (by
            simpa only [iso.vertexEquiv.apply_symm_apply] using
              (iso.arity_eq (iso.vertexEquiv.symm
                (iso.vertexEquiv oldVertex))).symm) port)) =
        first.signature oldVertex oldAssignment := by
          simpa [oldAssignment, Fin.cast] using
            signature_cast_vertex first hv oldAssignment
      _ = second.signature (iso.vertexEquiv oldVertex) assignment := by
          simpa [oldAssignment, Fin.cast] using h.symm
  portFlag_commutes := by
    intro vertex port
    obtain ⟨oldVertex, rfl⟩ := iso.vertexEquiv.surjective vertex
    have hv : iso.vertexEquiv.symm (iso.vertexEquiv oldVertex) =
        oldVertex := iso.vertexEquiv.symm_apply_apply oldVertex
    let oldPort : Fin (first.arity oldVertex) :=
      Fin.cast (congrArg first.arity hv) port
    let secondPort : Fin (second.arity (iso.vertexEquiv oldVertex)) :=
      Fin.cast (iso.arity_eq oldVertex).symm oldPort
    have h := iso.portFlag_commutes oldVertex secondPort
    have hs := congrArg iso.flagEquiv.symm h
    calc
      first.portFlag (iso.vertexEquiv.symm (iso.vertexEquiv oldVertex)) port =
        first.portFlag oldVertex oldPort :=
          portFlag_cast_vertex first hv port
      _ = iso.flagEquiv.symm
          (second.portFlag (iso.vertexEquiv oldVertex) secondPort) := by
          simpa [oldPort, secondPort, Fin.cast] using hs.symm
      _ = _ := by
          congr 2
  boundaryFlag_commutes := by
    intro boundary
    have h := iso.boundaryFlag_commutes
      (iso.boundaryEquiv.symm boundary)
    have hs := congrArg iso.flagEquiv.symm h
    simpa only [iso.boundaryEquiv.apply_symm_apply,
      iso.flagEquiv.symm_apply_apply] using hs.symm
  circles_eq := iso.circles_eq.symm

end SymPlGH.Diagram.HalfEdge.Isomorphism
