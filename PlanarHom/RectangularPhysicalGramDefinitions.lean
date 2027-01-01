/-
Adapted from `planar-homomorphisms-lean/PlanarHom/RectangularPhysicalGramDefinitions.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.RectangularWalshCoordinates

/-! The squared rectangular noise matrix and its physical Gram form. -/

@[expose] public section

noncomputable section
namespace PlanarHom.RectangularWalshConvolution

/-- Matrix form of the Boolean tensor. -/
def tensorMatrix {d:ℕ} (ρ:Fin d→ℝ):Matrix (Boolean.Cube d) (Boolean.Cube d) ℝ:=Boolean.tensor ρ

def parallelSquare {a b:ℕ} (B:Matrix (Boolean.Cube a) (Boolean.Cube b) ℝ) (t:ℝ):
    Matrix (Boolean.Cube a) (Boolean.Cube b) ℝ:=
  fun x y=>((noiseMatrix (d:=a) t*B:Matrix (Boolean.Cube a) (Boolean.Cube b) ℝ)) x y*
    ((noiseMatrix (d:=a) t*B:Matrix (Boolean.Cube a) (Boolean.Cube b) ℝ)) x y

def parallelSquareGram {a b:ℕ} (B:Matrix (Boolean.Cube a) (Boolean.Cube b) ℝ) (t:ℝ):
    Matrix (Boolean.Cube a) (Boolean.Cube a) ℝ:=parallelSquare B t*(parallelSquare B t).transpose

theorem physicalGram_source {d:ℕ} (B:Matrix (Boolean.Cube d) (Boolean.Cube d) ℝ) (t:ℝ):
    physicalGram (sourceCoefficients B) t=((2:ℝ)^d)⁻¹^2 • parallelSquareGram B t:=by
  have h:squaredNoise (sourceCoefficients B) t=parallelSquare B t:=by
    funext x y
    change noiseValues (sourceCoefficients B) t x y*noiseValues (sourceCoefficients B) t x y=_
    rw [source_noise_matrix]
    rfl
  rw [physicalGram,h,parallelSquareGram]

end PlanarHom.RectangularWalshConvolution
