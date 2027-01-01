module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualFixedCap
public import SymPlGH.Bridge.ActualBoundarySubstitution
public import SymPlGH.Bridge.ReversedPortPaletteDecoder
public import SymPlGH.Bridge.Gadget.GadgetFiniteQuery
public import SymPlGH.Reduction.StructuredFiniteQuery

/-!
# Scalar-aware substitution certificate for Cai–Fu's unary gadget

The physical Lemma 3.1 gadget has table `a·[1,w]`, not literally
`[1,w]`. The ordinary palette substitution compiler already tracks
nonzero local scalars. This file bridges an actual boundary with an
exact scaled table law to that compiler's local certificate.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram
open SymPlGH.Core.CaiFu

variable {d : ℕ}

/-- Turn an actual planar boundary with a nonzero scalar table law
into the local certified replacement expected by the fixed-palette
gadget substitution machine. -/
noncomputable def AdjoinedGadgetRealization.ofScaledActualBoundary
    (Q : Presentation d)
    (newLeft newRight : List (Statement.Signature Q.K d))
    (arity : ℕ) (label : Bool × ℕ)
    (actual : PaletteFormalBoundary Q.palette
      (fun _ : Fin arity => !label.1))
    (scalar : Q.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin arity → Fin d,
      actual.sourceValue ports = scalar *
        closedPaletteSignature
          (Q.palette.extend newLeft newRight)
          arity label (ports ∘ Fin.revPerm)) :
    AdjoinedGadgetRealization Q newLeft newRight arity label where
  gadget := actual.cert.labelledCode
  plane := actual.cert.palette_plane_code actual.planar
  interfaceEq := actual.gadget.boundaryCount_eq
  boundary := by
    apply actual.cert.boundaryMeetsSide_of_uniformTypedColour label.1
    intro port
    exact congrFun actual.word port
  scalar := scalar
  scalar_ne_zero := hscalar
  realizes := by
    intro ports
    have hdouble : ((ports ∘ Fin.revPerm) ∘ Fin.revPerm) =
        ports := by
      funext port
      simp [Function.comp_def]
    calc
      _ = actual.sourceValue (ports ∘ Fin.revPerm) :=
        actual.denote_reversedSourceValue ports
      _ = scalar * closedPaletteSignature
          (Q.palette.extend newLeft newRight)
          arity label ports := by
        rw [htable (ports ∘ Fin.revPerm), hdouble]

variable {F : Type} [Field F]

/-- The normalized left unary `[1,w]` to adjoin after the physical
Lemma 3.1 construction. -/
def caiFuProjectiveUnarySignature (w : F) :
    Statement.Signature F 2 where
  arity := 1
  table bits := if bits 0 = 0 then 1 else w

end SymPlGH.Bridge
