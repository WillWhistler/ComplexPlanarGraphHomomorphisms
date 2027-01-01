module

public import SymPlGH.Problem.Balanced.BalancedClassFiniteQuery
public import SymPlGH.Problem.Ising.IsingBinaryFourier
public import SymPlGH.Problem.Public.PublicFiniteQueryDescent

/-!
# Paid access to a binary palette on the cube

Theorem 28.6 and: balanced plane graphs over a finite
palette of binary labels on the cube `Fin d → Bool` (with integer charges)
are evaluated by one costed finite query of a public host problem. This is
the form of the `access` hypothesis of `frame_of_strictClosurePoint`; the
uncompressed network of Theorem 28.6 supplies it for the compressed palette of a
sorted sheet, and the networks of Lemma 27.12 are balanced plane graphs over
such a palette.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted

open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.IsingProbes
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open SymPlGH.Reduction.Exact

/-- Balanced plane graphs over the binary palette `M` on the cube, with
charges `charge`, are evaluated by one costed finite query of the public
problem `host`. -/
def PaletteAccess {h d b : ℕ} (host : Presentation h) (F : ExactFieldPresentation)
    (M : Fin b → CubeMatrix d F.K) (charge : Fin b → ℤ) : Prop :=
  Nonempty (StructuredFiniteQuery
    (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (BalancedPlaneValid charge))
    publicInputBits.toFinEncoding (numberFieldEncoding F.planarHomBasis).toFinEncoding
    (numberFieldEncoding host.field.planarHomBasis).toFinEncoding
    (fun g : {g // BalancedPlaneValid charge g} =>
      totalEvaluation M (fun l : Fin 0 => l.elim0) (fun _ => 1) g.val)
    (value host))

end SymPlGH.Hardness.Sorted
