module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualUnaryMenu

/-!
# Named right unary signatures as actual negative boundaries

The three unary signatures in Cai–Fu's theorem are source symbols.
Their one-vertex radial corollas provide the right unary boundaries
used by the physical equality turn.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

/-- The exact one-port negative boundary of a named right unary
source symbol. -/
def caiFuNamedRightUnaryBoundary
    (P : Presentation 2)
    (index : Fin P.palette.right.length)
    (harity : (P.palette.right.get index).arity = 1) :
    PaletteFormalBoundary P.palette
      (fun _ : Fin 1 => false) :=
  let corolla :=
    (PaletteFormalBoundary.paletteCorollaBoundary
      P.palette true index).castPortCount harity
  corolla.relabelColour (by
    funext port
    rfl)

/-- The named unary corolla reads its source signature table with
no coefficient change. -/
theorem caiFuNamedRightUnaryBoundary_value
    (P : Presentation 2)
    (index : Fin P.palette.right.length)
    (harity : (P.palette.right.get index).arity = 1)
    (bits : Fin 1 → Fin 2) :
    (caiFuNamedRightUnaryBoundary P index harity).sourceValue
        bits =
      (P.palette.right.get index).table
        (bits ∘ Fin.cast harity) := by
  unfold caiFuNamedRightUnaryBoundary
  rw [PaletteFormalBoundary.sourceValue_relabelColour]
  calc
    _ = (PaletteFormalBoundary.paletteCorollaBoundary
          P.palette true index).sourceValue
            (bits ∘ Fin.cast harity) :=
      congrFun (PaletteFormalBoundary.sourceValue_castPortCount
        harity (PaletteFormalBoundary.paletteCorollaBoundary
          P.palette true index)) bits
    _ = _ := by
      exact congrFun
        (PaletteFormalBoundary.paletteCorollaBoundary_sourceValue
          P.palette true index) _

/-- A named right unary row with projective table `s·[1,w]`
supplies the actual negative unary needed for the equality turn. -/
theorem caiFuNamedRightUnaryBoundary_projective
    (P : Presentation 2)
    (index : Fin P.palette.right.length)
    (harity : (P.palette.right.get index).arity = 1)
    (scalar weight : P.K)
    (htable : ∀ state : Fin 2,
      (P.palette.right.get index).table
        (![state] ∘ Fin.cast harity) =
          scalar * (if state = 0 then 1 else weight))
    (state : Fin 2) :
    (caiFuNamedRightUnaryBoundary P index harity).sourceValue
        ![state] =
      scalar * (if state = 0 then 1 else weight) := by
  rw [caiFuNamedRightUnaryBoundary_value]
  exact htable state

end SymPlGH.Bridge
