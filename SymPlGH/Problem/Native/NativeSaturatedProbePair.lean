module

public import SymPlGH.Problem.Native.NativeMatrixProbeHalfBraid
public import SymPlGH.Problem.Native.NativeCarriedAtomProjector
public import SymPlGH.Problem.Native.NativeRestrictedMatrixProbe

/-!
# Two native probes on the same saturated atom chart

The original probe placements and the common native Choi
projector give actual restrictions with explicit field
scalars. The ambient five-rail braid then restricts to
exactly the atom lines of the two-sided reader.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeUniformCodeModel

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Classical

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I A B : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)}
  {p : Fin a → Bool} {q : Fin b → Bool}
  {J : Matrix (Fin a → Fin l ⊕ Fin r) A ℂ} {K : Matrix (Fin b → Fin l ⊕ Fin r) B ℂ}

local notation "host" => neutralChannelWord side
local notation "site" => (fun _ : Fin 1 => side)
local notation "pins" => physicalChannelNumbering colour
local notation "pin" => singleHostNumbering colour

variable {embed : P.field.K →+* ℂ}

/-- The simultaneous pair of actual restricted probes on the
carried atom chart. Both use its single placed projector. -/
structure NativeSaturatedProbePair
    (C : NativeUniformCodeModel R side colour embed)
    (vacuum : Fin C.split.blockCount) (W : Matrix I I ℂ)
    (U : NativeProbePlacement R colour embed side p J)
    (V : NativeProbePlacement R colour embed side q K)
    (X : NativeProbeExchange R embed p q J K) (t : P.field.K) : Prop where
  placements : ∃ Q : MarkedRectangularOperator R host host 0 0, ∃ s : P.field.K,
    s ≠ 0 ∧ Q.table.map embed = embed s •
      (C.physicalCarriedAtomChart W vacuum * (C.physicalCarriedAtomChart W vacuum)ᴴ) ∧
    NativeRestrictedProbe R embed host p (C.physicalCarriedAtomChart W vacuum) J
      (U.matrixPlacementScale t*(U.identityScale*s))
      (restrictProbePassage (C.carriedAtomProbeChart W vacuum) U.matrixPassage) ∧
    NativeRestrictedProbe R embed host q (C.physicalCarriedAtomChart W vacuum) K
      (V.matrixPlacementScale t*(V.identityScale*s))
      (restrictProbePassage (C.carriedAtomProbeChart W vacuum) V.matrixPassage)
  braid : ProbeHalfBraid X.exchange
    (restrictProbePassage (C.carriedAtomProbeChart W vacuum) U.matrixPassage)
    (restrictProbePassage (C.carriedAtomProbeChart W vacuum) V.matrixPassage)

variable (D : FramedProductData P R)
  (C : NativeUniformCodeModel D.residuePalette side colour D.presentation.field.complexEmbedding)
  [Nonempty I] [Nonempty A] [Nonempty B] {Z : Type} [Fintype Z]

local notation "read" => D.presentation.field.complexEmbedding
local notation "palette" => D.residuePalette
local notation "Atom" => Fin C.split.blockCount
local notation "P₀" => C.split.codeAtom

end SymPlGH.TwoSorted.NativeUniformCodeModel
