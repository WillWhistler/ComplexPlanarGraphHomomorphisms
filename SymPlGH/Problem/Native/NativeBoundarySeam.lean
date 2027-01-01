module

public import SymPlGH.Problem.Ordered.OrderedBoundarySeamValue
public import SymPlGH.Problem.Native.NativeOrientedBoundary
public import SymPlGH.Problem.BoundaryFrameCoefficientExtension
public import SymPlGH.Problem.OrientedBinaryFrame
public import SymPlGH.Problem.ClosedBoundaryPairValue
public import SymPlGH.Problem.TypedBoundaryPadding
/-!
# Native interval gathering

A pair of native boundary graphs sharing the same final sort word
can be gathered along that interval. The witness keeps their
primitive occurrences and the two surviving port lists. The exact
value is the finite sum over their shared colours.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom
open scoped Classical BigOperators

variable {a b c : ℕ} {S C K : Type}

/-- The gathered word keeps the first piece in order and the
reflected second piece in reverse order. -/
def boundarySeamWord (u : Fin (a+b) → S) (v : Fin (c+b) → S) : Fin (a+c) → S :=
  Fin.append (fun i : Fin a => u (Fin.castAdd b i))
    (fun j : Fin c => v (Fin.castAdd b j.rev))

/-- Contract the corresponding final intervals once and keep the
other colours as specified by the gathered word. -/
def boundarySeamContraction [Fintype C] [CommSemiring K]
    (f : (Fin (a+b) → C) → K) (g : (Fin (c+b) → C) → K) (pins : Fin (a+c) → C) : K :=
  ∑ z : Fin b → C, f (Fin.append (fun i : Fin a => pins (Fin.castAdd c i)) z) *
    g (Fin.append (fun j : Fin c => pins (Fin.natAdd a j.rev)) z)

namespace TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement

variable {F : ExactFieldPresentation} {l r p q : ℕ} (D : TwinPhaseCompletionData F l r p q)

end TwoSorted.TwinPhaseCompletionData

end SymPlGH
