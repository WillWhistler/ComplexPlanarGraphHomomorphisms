module

public import SymPlGH.Problem.CommonPresentationField
public import SymPlGH.Problem.RankOneTensorRelabel
public import SymPlGH.Problem.CrossMinorTwinClasses

/-!
# Exact oracle transport across fields and colour numberings

Embed the two presentations into their common finite number field.
Colour relabelling gives the same values there. Polynomial-time
coordinate conversion in both directions preserves the public graph.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open SymPlGH.Reduction.Exact

/-- A colour equivalence preserving the algebraic entries gives a
costed query between the presentations, with their own exact bases. -/
theorem Presentation.nonempty_fieldRelabelFiniteQuery {q r : ℕ}
    (P : Presentation q) (Q : Presentation r) (rename : Fin q ≃ Fin r)
    (entry : ∀ i j, P.field.intoQbar (P.interaction.table i j) =
      Q.field.intoQbar (Q.interaction.table (rename i) (rename j))) :
    Nonempty (StructuredFiniteQuery
      publicInputBits.toFinEncoding publicInputBits.toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (numberFieldEncoding Q.field.planarHomBasis).toFinEncoding
      (value P) (value Q)) := by
  let H := P.field.commonField Q.field
  let f := P.field.intoCommonLeft Q.field
  let g := P.field.intoCommonRight Q.field
  obtain ⟨ret,left,fp⟩ := PlanarHom.FixedFieldEncodingTransport.exists_fp_leftInverse
    P.field.planarHomBasis H.planarHomBasis f.toLinearMap f.injective
  have table (i j : Fin q) : (P.mapField H f).interaction.table i j =
      (Q.mapField H g).interaction.table (rename i) (rename j) := by
    apply H.intoQbar.injective
    exact entry i j
  have same : value (P.mapField H f) = value (Q.mapField H g) :=
    funext (value_eq_of_matrix_relabel (P.mapField H f) (Q.mapField H g).interaction rename table)
  have source := P.originalToMapFieldFiniteQuery H f ret left fp
  rw [same] at source
  exact ⟨(Q.mapFieldToOriginalFiniteQuery H g).comp source⟩

end SymPlGH.GHStatement
