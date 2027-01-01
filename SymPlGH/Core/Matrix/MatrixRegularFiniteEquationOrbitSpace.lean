module

public import SymPlGH.Core.Matrix.MatrixRegularAffinePresentation
public import SymPlGH.Core.Matrix.MatrixUnitPolynomialTopology
public import Mathlib.RingTheory.Noetherian.Defs
/-!
# Finite orbit spaces for finite regular equation families

A finite family of determinant-localized regular equations has a
finite-dimensional right-translation-stable span. This is the
first algebraic step toward Chevalley's stabilizer construction for
a closed matrix subgroup; it does not invoke a quotient theorem.
-/

@[expose] public section

namespace SymPlGH

variable {K X : Type*} [Field K] [Infinite K]
  [Fintype X] [DecidableEq X]

/-- The linear span of all right translates of one regular
function. -/
noncomputable def matrixRegularFunctionOrbitSpace
    (G : Subgroup (Matrix X X K)ˣ)
    (function : matrixDetLocalizedRegularAlgebra G) :
    Submodule K (G → K) :=
  Submodule.span K
    (Set.range (fun right : G =>
      matrixFunctionRightTranslate G right function.1))

omit [Infinite K] in
/-- The orbit space of a regular function is finite dimensional. -/
theorem matrixRegularFunctionOrbitSpace_finiteDimensional
    (G : Subgroup (Matrix X X K)ˣ)
    (function : matrixDetLocalizedRegularAlgebra G) :
    FiniteDimensional K (matrixRegularFunctionOrbitSpace G function) := by
  obtain ⟨space, hfinite, hcontain⟩ :=
    function.2.finite_right_orbit G
  letI : FiniteDimensional K space := hfinite
  apply Submodule.finiteDimensional_of_le (S₂ := space)
  apply Submodule.span_le.mpr
  rintro _ ⟨right, rfl⟩
  exact hcontain right

/-- The translation orbit space of a regular function is finite-dimensional. -/
noncomputable instance matrixRegularFunctionOrbitSpace_fd
    (G : Subgroup (Matrix X X K)ˣ)
    (function : matrixDetLocalizedRegularAlgebra G) :
    FiniteDimensional K (matrixRegularFunctionOrbitSpace G function) :=
  matrixRegularFunctionOrbitSpace_finiteDimensional G function

/-- The span of right translates of a finite family of regular
functions. -/
noncomputable def matrixRegularFiniteEquationOrbitSpace
    (G : Subgroup (Matrix X X K)ˣ)
    (equations : Finset (matrixDetLocalizedRegularAlgebra G)) :
    Submodule K (G → K) :=
  Submodule.span K
    {f | ∃ equation ∈ equations, ∃ right : G,
      f = matrixFunctionRightTranslate G right equation.1}

omit [Infinite K] in
/-- The orbit space of finitely many equations is finite dimensional. -/
theorem matrixRegularFiniteEquationOrbitSpace_finiteDimensional
    (G : Subgroup (Matrix X X K)ˣ)
    (equations : Finset (matrixDetLocalizedRegularAlgebra G)) :
    FiniteDimensional K
      (matrixRegularFiniteEquationOrbitSpace G equations) := by
  let bound : Submodule K (G → K) :=
    equations.sup (matrixRegularFunctionOrbitSpace G)
  letI : FiniteDimensional K bound := inferInstance
  apply Submodule.finiteDimensional_of_le (S₂ := bound)
  apply Submodule.span_le.mpr
  rintro f ⟨equation, hequation, right, rfl⟩
  have hle : matrixRegularFunctionOrbitSpace G equation ≤ bound :=
    Finset.le_sup (f := matrixRegularFunctionOrbitSpace G) hequation
  exact hle (Submodule.subset_span ⟨right, rfl⟩)

/-- The orbit space of a finite family of regular equations is finite-dimensional. -/
noncomputable instance matrixRegularFiniteEquationOrbitSpace_fd
    (G : Subgroup (Matrix X X K)ˣ)
    (equations : Finset (matrixDetLocalizedRegularAlgebra G)) :
    FiniteDimensional K
      (matrixRegularFiniteEquationOrbitSpace G equations) :=
  matrixRegularFiniteEquationOrbitSpace_finiteDimensional G equations

/-- Restriction of an arbitrary scalar function to an internal
subgroup, as a linear map. -/
def matrixFunctionSubgroupRestriction
    (G : Subgroup (Matrix X X K)ˣ) (N : Subgroup G) :
    (G → K) →ₗ[K] (N → K) where
  toFun function n := function n.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The finite-dimensional space of orbit functions that vanish on
the specified subgroup. -/
noncomputable def matrixRegularFiniteEquationVanishingSpace
    (G : Subgroup (Matrix X X K)ˣ) (N : Subgroup G)
    (equations : Finset (matrixDetLocalizedRegularAlgebra G)) :
    Submodule K (G → K) :=
  matrixRegularFiniteEquationOrbitSpace G equations ⊓
    LinearMap.ker (matrixFunctionSubgroupRestriction G N)

omit [Infinite K] in
/-- The vanishing space is finite dimensional. -/
theorem matrixRegularFiniteEquationVanishingSpace_finiteDimensional
    (G : Subgroup (Matrix X X K)ˣ) (N : Subgroup G)
    (equations : Finset (matrixDetLocalizedRegularAlgebra G)) :
    FiniteDimensional K
      (matrixRegularFiniteEquationVanishingSpace G N equations) :=
  Submodule.finiteDimensional_inf_left _ _

/-- The vanishing space of a finite family of regular equations is finite-dimensional. -/
noncomputable instance matrixRegularFiniteEquationVanishingSpace_fd
    (G : Subgroup (Matrix X X K)ˣ) (N : Subgroup G)
    (equations : Finset (matrixDetLocalizedRegularAlgebra G)) :
    FiniteDimensional K
      (matrixRegularFiniteEquationVanishingSpace G N equations) :=
  matrixRegularFiniteEquationVanishingSpace_finiteDimensional G N equations

end SymPlGH
