module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPlanarTablewiseScale
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuCubeFixedCopyMenu
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualUnaryPowers
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuNamedFourWeightMenu
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuCor710PlanarQuery

/-!
# Named projective resources for the zero/sign menu

The three original right unary rows may be nonzero scalar multiples of
`[1,0]`, `[1,1]`, and `[1,-1]`. Their label-dependent scalars can be
read and divided out on the complete encoded planar CSP source.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

/-- The actual three named source rows in the small orbit branch. -/
structure CaiFuCor710NamedProjectiveMenu (P : Presentation 2) where
  zero : CaiFuNamedRightProjectiveUnary P 0
  one : CaiFuNamedRightProjectiveUnary P 1
  minus : CaiFuNamedRightProjectiveUnary P (-1)

/-- The first label is the ternary and the remaining labels have the
projective scalar of the selected original right unary. The fifth
label deliberately duplicates the zero row. -/
def CaiFuCor710NamedProjectiveMenu.scale
    {P : Presentation 2} (menu : CaiFuCor710NamedProjectiveMenu P) :
    Fin 5 → P.K :=
  ![1, menu.one.scalar, menu.minus.scalar,
    menu.zero.scalar, menu.zero.scalar]

/-- Every scalar of the projective unary menu is nonzero. -/
theorem CaiFuCor710NamedProjectiveMenu.scale_ne_zero
    {P : Presentation 2} (menu : CaiFuCor710NamedProjectiveMenu P) :
    ∀ label, menu.scale label ≠ 0 := by
  intro label
  fin_cases label <;>
    simp [CaiFuCor710NamedProjectiveMenu.scale,
      menu.one.scalar_ne_zero, menu.minus.scalar_ne_zero,
      menu.zero.scalar_ne_zero]

/-- The fixed five-label query target with its actual source-row
projective scales. -/
def CaiFuCor710NamedProjectiveMenu.targetLanguage
    {P : Presentation 2} (menu : CaiFuCor710NamedProjectiveMenu P)
    (table : (Fin 3 → Fin 2) → P.K) : WeightedLanguage P.K 2 :=
  (caiFuCor76TargetLanguage table 0).scaleByLabel menu.scale

/-- The target language of the projective menu has signature `0` equal to the given ternary table. -/
@[simp] theorem CaiFuCor710NamedProjectiveMenu.target_signature_zero
    {P : Presentation 2} (menu : CaiFuCor710NamedProjectiveMenu P)
    (table : (Fin 3 → Fin 2) → P.K)
    (bits : Fin 3 → Fin 2) :
    (menu.targetLanguage table).signature (0 : Fin 5) bits =
      table bits := by
  simp [CaiFuCor710NamedProjectiveMenu.targetLanguage,
    CaiFuCor710NamedProjectiveMenu.scale,
    WeightedLanguage.scaleByLabel]

end SymPlGH.Bridge
