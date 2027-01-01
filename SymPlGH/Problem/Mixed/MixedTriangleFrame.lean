module

public import SymPlGH.Problem.AnnularTriangleFan
public import SymPlGH.Problem.AnnularFanRigidity
public import SymPlGH.Problem.Binary.BinaryGraphFrameClosure
public import SymPlGH.Problem.Ising.IsingFanStateValue
public import SymPlGH.Problem.Ising.IsingBinaryFrame
public import Mathlib.Algebra.MvPolynomial.Funext
public import SymPlGH.Problem.Ising.IsingFanFourier
public import SymPlGH.Problem.Ising.IsingFactorFourierSupport
public import Mathlib.Algebra.MvPolynomial.Polynomial
/-!
# Binary frame tests with a central ternary label

A two-terminal code has both exposed variables on its outer face.
The ternary menu participates in this definition through its actual
incidence occurrences. The fan can thus test an atomic triangle in
a frame built from mixed diagrams.
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace SymPlGH.MixedTriangles

open PlanarHom PlanarHom.MultiGraph

variable {C K : Type} [Fintype C] [Field K]

/-- A projectively scaled, cofacial value over the two prescribed
menus. The first menu is reserved for permitted neutral binaries. -/
def PlacedBinaryValue (neutral : Set (Matrix C C K))
    (ternary : Set ((Fin 3 → C) → K)) (B : Matrix C C K) : Prop :=
  ∃ (b t : ℕ) (M : Fin b → Matrix C C K) (A : Fin t → (Fin 3 → C) → K),
    (∀ j, M j ∈ neutral) ∧ (∀ j, A j ∈ ternary) ∧
      ∃ (g : Code) (pin : Bool ↪ Fin g.vertices) (valid : g.Valid b t)
        (D : PlaneDrawing (incidenceGraph (g.src valid) (g.dst valid) (g.ports valid)))
        (scale : Kˣ),
        D.OuterCofacial (.inl (pin false)) (.inl (pin true)) ∧
          B = scale.val • (Matrix.of fun x y =>
            g.pinnedValue M A pin (fun side => if side then y else x))

end SymPlGH.MixedTriangles

namespace SymPlGH.IsingProbes.AnnularFan

open PlanarHom.Boolean (Cube)
open SymPlGH.MixedTriangles
open SymPlGH SymPlGH.Core SymPlGH.Bridge SymPlGH.Core.CaiFu

variable {K : Type} [Field K] [CharZero K] {d : ℕ}

end SymPlGH.IsingProbes.AnnularFan
