module

public import SymPlGH.Problem.Medial.MedialCrossingSiteProgram
public import SymPlGH.Problem.Medial.MedialEvenCrossings
/-!
# Crossing-site semantics of numeric strand names

Each numeric root is a canonical name for a proof-side strand. At the
lower dart of a physical edge, the two printed names represent exactly
the two strands of that edge's unordered crossing pair.
-/

@[expose] public section

namespace SymPlGH.Medial

open SymPlGH.Source
open SymPlGH.Algorithm.Pfaffian
open PlanarHom.RadialPotts.Assembly
open scoped Classical

/-- The least numbered port in a strand component, viewed as a
function on the quotient of ports. -/
noncomputable def strandRootName
    (code : MapCode) (hwell : code.WellFormed) :
    Strand code hwell → ℕ :=
  Quotient.lift
    (fun port : Fin code.dartCount × Bool =>
      numericStrandRootProgram.run
        ((numericSuccessorTable code.rotation,
          numericSuccessorTable code.pairing),
          (dartIndexEquiv code.dartCount port).val))
    (by
      intro first second h
      exact (numericStrandRootProgram_eq_iff
        code hwell first second).mpr (Quotient.sound h))

/-- The root name of the strand through a port is the output of the numeric strand root program on
    the successor tables of the rotation and pairing and the port's dart index. -/
@[simp] theorem strandRootName_mk
    (code : MapCode) (hwell : code.WellFormed)
    (port : Fin code.dartCount × Bool) :
    strandRootName code hwell (⟦port⟧ : Strand code hwell) =
      numericStrandRootProgram.run
        ((numericSuccessorTable code.rotation,
          numericSuccessorTable code.pairing),
          (dartIndexEquiv code.dartCount port).val) := rfl

end SymPlGH.Medial
