module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuNamedLeftCopyCorollas
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPBinaryProductTypeCriterion
public import SymPlGH.Bridge.PaletteActual.PaletteActualAdjacentTwoPortBoxFirst

/-!
# A physical two-copy binary Gram wire

Two right binary boundaries joined through one literal left EQ₂
form a symmetric right binary Gram. Its determinant is the square
of the source determinant. A source outside Boolean product type
therefore gives a nonsingular physical Gram, but this alone does
not supply the spectral separation needed for equality interpolation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.GraphMatrix
open scoped BigOperators

/-- Ordered two-copy Gram table, with the shared index at the
first port of each source binary. -/
def caiFuBinaryLeftGram {K : Type} [Field K]
    (binary : Fin 2 → Fin 2 → K) (u v : Fin 2) : K :=
  ∑ t : Fin 2, binary t u * binary t v

/-- The physical word is right, left, then right before the final
relabel; both surviving ports are on the right shore. -/
def caiFuActualBinaryLeftGramBoundary
    {K : Type} [Field K] {palette : Palette K 2}
    (copy : CaiFuNamedLeftCopyTwo palette)
    (right : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false)) :
    PaletteFormalBoundary palette (fun _ : Fin 2 => false) :=
  ((right.attachTwoPortAtFirst copy.boundary (by decide)).attachTwoPortAtFirst
      right (by decide)).relabelColour (by
        funext port
        fin_cases port <;> rfl)

/-- The two ordered exposed ports have exactly the Gram table;
there is no hidden scalar or transposition assumption. -/
theorem caiFuActualBinaryLeftGramBoundary_value
    {K : Type} [Field K] {palette : Palette K 2}
    (copy : CaiFuNamedLeftCopyTwo palette)
    (right : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false))
    (binary : Fin 2 → Fin 2 → K)
    (htable : ∀ u v : Fin 2,
      right.sourceValue ![u, v] = binary u v)
    (u v : Fin 2) :
    (caiFuActualBinaryLeftGramBoundary copy right).sourceValue ![u,v] =
      caiFuBinaryLeftGram binary u v := by
  simp only [caiFuActualBinaryLeftGramBoundary,
    PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_attachTwoPortAtFirst]
  simp only [Fin.tail_cons]
  have htail : Fin.tail ![u,v] = (fun _ : Fin 1 => v) := by
    funext port
    fin_cases port
    rfl
  have hpair (a b : Fin 2) :
      Fin.cons a (fun _ : Fin 1 => b) = ![a,b] := by
    funext port
    fin_cases port <;> rfl
  simp only [htail, Fin.cons_zero, hpair]
  change (∑ x : Fin 2, (∑ y : Fin 2,
    right.sourceValue ![y,v] * copy.boundary.sourceValue ![y,x]) *
      right.sourceValue ![x,u]) = _
  simp only [Fin.sum_univ_two]
  simp only [htable, copy.boundary_table]
  simp [caiFuBinaryLeftGram, Fin.sum_univ_two]
  ring

/-- The physical Gram is symmetric even when the source binary is
ordered and asymmetric. -/
theorem caiFuBinaryLeftGram_symmetric
    {K : Type} [Field K]
    (binary : Fin 2 → Fin 2 → K) (u v : Fin 2) :
    caiFuBinaryLeftGram binary u v =
      caiFuBinaryLeftGram binary v u := by
  simp [caiFuBinaryLeftGram, Fin.sum_univ_two]
  ring

/-- The determinant of the two-copy Gram is the square of the
ordered binary determinant, including all zero-entry cases. -/
theorem caiFuBinaryLeftGram_determinant
    {K : Type} [Field K]
    (binary : Fin 2 → Fin 2 → K) :
    caiFuBinaryLeftGram binary 0 0 *
        caiFuBinaryLeftGram binary 1 1 -
      caiFuBinaryLeftGram binary 0 1 *
        caiFuBinaryLeftGram binary 1 0 =
      (binary 0 0 * binary 1 1 -
        binary 0 1 * binary 1 0) ^ 2 := by
  simp [caiFuBinaryLeftGram, Fin.sum_univ_two]
  ring

end SymPlGH.Bridge
