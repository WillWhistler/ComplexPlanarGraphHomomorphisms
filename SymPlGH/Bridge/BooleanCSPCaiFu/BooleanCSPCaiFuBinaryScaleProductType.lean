module

public import SymPlGH.Bridge.Palette.PaletteUnaryTailTwo
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBinaryStarOpenWitness
public import SymPlGH.Bridge.PaletteActual.PaletteActualCorollaBoundary
/-!
# Nonzero physical scalars preserve binary product type

Projective unary gadgets multiply the recovered binary core by a
nonzero scalar. The official fixed-language product-type predicate is
invariant under that scaling, so the scalar-aware physical boundary
still witnesses the compatible-case obstruction.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.GraphMatrix
open scoped Classical BigOperators

/-- A binary matrix is in the official product-type class exactly
when any nonzero scalar multiple is in that class. -/
theorem caiFuBinaryProductType_scale_iff
    (P : Presentation 2)
    (matrix : Fin 2 → Fin 2 → P.K)
    (scale : P.K) (hscale : scale ≠ 0) :
    FixedLanguageProductType P (matrixLanguage
      (fun x y => scale * matrix x y)) ↔
      FixedLanguageProductType P (matrixLanguage matrix) := by
  constructor
  · intro hscaled label
    obtain ⟨coefficient, unary, relations, htable⟩ :=
      hscaled label
    refine ⟨scale⁻¹ * coefficient, unary, relations, ?_⟩
    intro assignment
    let bits : Fin 2 → Fin 2 := assignment
    have hrow := htable assignment
    change scale * matrix (bits 0) (bits 1) =
      coefficient *
        (∏ port, unary port (bits port)) *
        (if ∀ relation ∈ relations,
          relation.Holds bits then 1 else 0) at hrow
    change matrix (bits 0) (bits 1) =
      (scale⁻¹ * coefficient) *
        (∏ port, unary port (bits port)) *
        (if ∀ relation ∈ relations,
          relation.Holds bits then 1 else 0)
    calc
      matrix (bits 0) (bits 1) =
          scale⁻¹ *
            (scale * matrix (bits 0) (bits 1)) := by
        simp [hscale]
      _ = _ := by rw [hrow]; ring
  · intro hbase label
    obtain ⟨coefficient, unary, relations, htable⟩ :=
      hbase label
    refine ⟨scale * coefficient, unary, relations, ?_⟩
    intro assignment
    let bits : Fin 2 → Fin 2 := assignment
    have hrow := htable assignment
    change matrix (bits 0) (bits 1) =
      coefficient *
        (∏ port, unary port (bits port)) *
        (if ∀ relation ∈ relations,
          relation.Holds bits then 1 else 0) at hrow
    change scale * matrix (bits 0) (bits 1) =
      (scale * coefficient) *
        (∏ port, unary port (bits port)) *
        (if ∀ relation ∈ relations,
          relation.Holds bits then 1 else 0)
    rw [hrow]
    ring

end SymPlGH.Bridge
