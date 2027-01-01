module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMiddleStarAnchorSplit
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBinaryCoreSubstitution
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBinaryCoreProbeMenu
/-!
# The compatible-type branch yields an actual nonproduct binary

Cai–Fu's compatible primitive-factor obstruction supplies a
nonproduct binary core. The arbitrary-anchor physical collar and a
four-weight unary menu realize a nonzero multiple of that core as
an actual planar two-port right boundary.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical

/-- The canonical first-then-tail port order is the ordinary
`finSuccEquiv` presentation used by the compatible-type theorem. -/
theorem caiFuFinSucc_sourceTable
    {K : Type} {n : ℕ}
    (original : Fin 2 → (Fin n → Fin 2) → K) :
    (fun bits : Fin (n + 1) → Fin 2 =>
      original (bits ((finSuccEquiv n).symm none))
        (fun port => bits
          ((finSuccEquiv n).symm (some port)))) =
      (fun bits => original (bits 0)
        (fun port => bits port.succ)) := by
  funext bits
  simp [finSuccEquiv_symm_none,
    finSuccEquiv_symm_some]

end SymPlGH.Bridge
