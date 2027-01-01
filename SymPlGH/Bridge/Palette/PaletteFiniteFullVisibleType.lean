module

public import SymPlGH.Bridge.Palette.PaletteFullClosingFaithful
public import SymPlGH.Core.ProjectiveFrame

/-!
# Finite full-visible type and faithful closing

Full-visible type counts rays of actual marked diagrams in the
quotient by all legal closing contexts. Raw planar type counts their
actual boundary tensors. Faithful closing makes the quotient map
injective, so finite visible type then implies finite raw type.
This implication uses no claim that an arbitrary span vector is an
actual gadget.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {F : Type} [Field F] {d : ℕ}

/-- Finiteness of the actual marks in the full-visible quotient at
every ordered palette boundary word. -/
def PaletteFiniteFullVisibleType
    (palette : Palette F d) : Prop :=
  ∀ (ports : ℕ) (colour : Fin ports → Bool),
    (projectiveRay F '' Set.range
      (fun diagram : PaletteFormalBoundary palette colour =>
        (Submodule.Quotient.mk
          (formalSourceEval palette colour
            (Finsupp.single diagram (1 : F))) :
          evaluatedVisible
            (formalSourceClosure palette colour)))).Finite

end SymPlGH.Bridge
