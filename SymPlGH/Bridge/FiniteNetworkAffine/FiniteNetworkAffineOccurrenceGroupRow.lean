module

public import SymPlGH.Bridge.FiniteNetworkAffine.FiniteNetworkAffineOccurrenceEquationRowProgram
public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkPalettePairTemplate

/-!
# Fixed finite-group homomorphism rows for affine coupons

A finite-abelian label presentation supplies the group of physical
labels and its basis order. One cyclic equation row has a fixed table
of homomorphisms to `ZMod modulus`. Its numeric term payload selects a
homomorphism; the row printer maps only the ordered physical port to an
official edge. The support certificate for a whole palette and the
solver for the resulting system are separate resources.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram
open FiniteNetworkPalettePairTemplate

/-- A fixed cyclic equation template over a supplied finite-abelian
label group. Each payload names one fixed homomorphism to the cyclic
target. Both the physical port index and homomorphism index have
checked bounds. -/
structure FixedAffineCyclicEquation
    (G : Type*) [AddCommGroup G] (arity : ℕ) where
  modulus : ℕ
  positive : 0 < modulus
  homs : List (G →+ ZMod modulus)
  target : ZMod modulus
  terms : List (ℕ × ℕ)
  portBound : ∀ term ∈ terms, term.1 < arity
  homBound : ∀ term ∈ terms, term.2 < homs.length

namespace FixedAffineCyclicEquation

variable {G : Type*} [AddCommGroup G] {arity : ℕ}
variable (row : FixedAffineCyclicEquation G arity)

/-- The typed local equation at one coupon, before its ordered ports
are connected to an official input. -/
def LocalSatisfied {d : ℕ}
    (basis : Fin d ≃ G)
    (labels : Fin arity → Fin d) : Prop :=
  (row.terms.attach.map fun term =>
      (row.homs.get ⟨term.val.2,
          row.homBound term.val term.property⟩)
        (basis (labels ⟨term.val.1,
          row.portBound term.val term.property⟩))).sum = row.target

end FixedAffineCyclicEquation

/-- A fixed finite-abelian group basis and a complete cyclic-equation
certificate for the affine coupons of one palette. For each coupon
classified affine, `supportIff` gives the exact physical-order support
relation. This is the explicit finite-table resource consumed by the
affine system construction; no costed Smith solver is included. -/
structure FixedAffinePaletteEquationCertificate
    {d : ℕ} (P : Presentation d)
    (G : Type*) [AddCommGroup G] [Fintype G]
    (nonAffine : Coupon P → Prop) where
  basis : Fin d ≃ G
  rows : (coupon : Coupon P) →
    List (FixedAffineCyclicEquation G coupon.arity)
  supportIff : ∀ coupon : Coupon P,
    ¬ nonAffine coupon →
    ∀ labels : Fin coupon.arity → Fin d,
      closedPaletteSignature P.palette coupon.arity
          coupon.sideLabel labels ≠ 0 ↔
        ∀ row ∈ rows coupon, row.LocalSatisfied basis labels

end SymPlGH.Bridge
