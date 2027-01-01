module

public import SymPlGH.Statement.CoefficientFieldChange

/-!
# Polynomial-time conversion through finite coefficient-field embeddings

An algebra embedding between two presented fields has a fixed rational
matrix. Injectivity gives a rational-linear retraction; this retraction
need not preserve products, but it recovers every value in the image.
Both maps compile to exact polynomial-time coordinate programs.
-/

@[expose] public section

namespace SymPlGH.Statement

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {d : ℕ}

/-- A fixed rational-linear map, represented by its matrix in the two
presentations' chosen bases. -/
noncomputable def rationalLinearEntry
    (P Q : Presentation d)
    (f : P.K →ₗ[ℚ] Q.K)
    (row : Fin Q.dimension)
    (column : Fin P.dimension) : ℚ :=
  Q.coordinates (f (P.basisVector column)) row

/-- The coordinates of an embedded value are a rational linear combination of the original
    coordinates. -/
theorem coordinates_rationalLinear
    (P Q : Presentation d)
    (f : P.K →ₗ[ℚ] Q.K)
    (value : P.K)
    (row : Fin Q.dimension) :
    Q.coordinates (f value) row =
      ∑ column : Fin P.dimension,
        P.coordinates value column *
          rationalLinearEntry P Q f row column := by
  let basis := Module.Basis.ofEquivFun P.coordinates
  have hdecomp :
      value = ∑ column : Fin P.dimension,
        P.coordinates value column • P.basisVector column := by
    simpa [basis, Presentation.basisVector] using
      (basis.sum_repr value).symm
  conv_lhs => rw [hdecomp]
  simp [rationalLinearEntry, map_sum, map_smul,
    Finset.sum_apply, smul_eq_mul]

/-- The program computing one term `f_{row,column} x_column` of a rational coordinate of a
    `ℚ`-linear map. -/
noncomputable def rationalLinearTermProgram
    (P Q : Presentation d)
    (f : P.K →ₗ[ℚ] Q.K)
    (row : Fin Q.dimension)
    (column : Fin P.dimension) :
    Program P.K ℚ P.bitEncoding ratBitEncoding :=
  (rationalMultiplication.comp
    ((P.coordinateReadProgram column).fanout
      (constant P.bitEncoding ratBitEncoding
        (rationalLinearEntry P Q f row column)))).transport
      (fun value =>
        P.coordinates value column *
          rationalLinearEntry P Q f row column)
      (by intro value; rfl)

/-- Running `rationalLinearTermProgram` on `value` returns `P.coordinates value column *
    rationalLinearEntry P Q f row column`. -/
@[simp] theorem rationalLinearTermProgram_run
    (P Q : Presentation d)
    (f : P.K →ₗ[ℚ] Q.K)
    (row : Fin Q.dimension)
    (column : Fin P.dimension)
    (value : P.K) :
    (rationalLinearTermProgram P Q f row column).run value =
      P.coordinates value column *
        rationalLinearEntry P Q f row column :=
  rfl

/-- The program computing one rational coordinate of the image under a `ℚ`-linear map between
    presented fields. -/
noncomputable def rationalLinearCoordinateProgram
    (P Q : Presentation d)
    (f : P.K →ₗ[ℚ] Q.K)
    (row : Fin Q.dimension) :
    Program P.K ℚ P.bitEncoding ratBitEncoding :=
  (sumFixedFinsetPrograms P.bitEncoding Finset.univ
    (rationalLinearTermProgram P Q f row)).transport
      (fun value => Q.coordinates (f value) row)
      (by
        intro value
        simp only [sumFixedFinsetPrograms_run,
          rationalLinearTermProgram_run]
        exact (coordinates_rationalLinear P Q f value row).symm)

/-- Running `rationalLinearCoordinateProgram` on `value` returns `Q.coordinates (f value) row`. -/
@[simp] theorem rationalLinearCoordinateProgram_run
    (P Q : Presentation d)
    (f : P.K →ₗ[ℚ] Q.K)
    (row : Fin Q.dimension)
    (value : P.K) :
    (rationalLinearCoordinateProgram P Q f row).run value =
      Q.coordinates (f value) row :=
  rfl

/-- A fixed rational-linear map between presented fields is an exact
polynomial-time coordinate converter. -/
noncomputable def rationalLinearProgram
    (P Q : Presentation d)
    (f : P.K →ₗ[ℚ] Q.K) :
    Program P.K Q.K P.bitEncoding Q.bitEncoding := by
  let raw := vectorFixedRationalPrograms
    P.bitEncoding Q.dimension
      (rationalLinearCoordinateProgram P Q f)
  exact {
    run := f
    outputSize := PolynomialOutputSize.transport_encoding
      (id : P.K → P.K) f
      (by intro value; rfl)
      (by
        intro value
        change
          (rationalVectorEncoding Q.dimension).encode
            (raw.run value) =
          (rationalVectorEncoding Q.dimension).encode
            (Q.coordinates (f value))
        congr 1)
      raw.outputSize
    polytime := PolytimeComputable.transport_encoding
      (id : P.K → P.K) f
      (by intro value; rfl)
      (by
        intro value
        change
          (rationalVectorEncoding Q.dimension).encode
            (raw.run value) =
          (rationalVectorEncoding Q.dimension).encode
            (Q.coordinates (f value))
        congr 1)
      raw.polytime
  }

/-- The program applies the rational linear map. -/
@[simp] theorem rationalLinearProgram_run
    (P Q : Presentation d)
    (f : P.K →ₗ[ℚ] Q.K)
    (value : P.K) :
    (rationalLinearProgram P Q f).run value = f value :=
  rfl

/-- A linear left inverse exists for every coefficient-field embedding.
Its values outside the embedded subfield are irrelevant to correctness. -/
noncomputable def fieldEmbeddingRetraction
    (P Q : Presentation d)
    (embedding : P.K →ₐ[ℚ] Q.K) : Q.K →ₗ[ℚ] P.K :=
  (embedding.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr embedding.toRingHom.injective)).choose

/-- The field embedding retraction sends `embedding value` back to `value`. -/
@[simp] theorem fieldEmbeddingRetraction_apply
    (P Q : Presentation d)
    (embedding : P.K →ₐ[ℚ] Q.K)
    (value : P.K) :
    fieldEmbeddingRetraction P Q embedding (embedding value) = value := by
  have h := (embedding.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr embedding.toRingHom.injective)).choose_spec
  exact DFunLike.congr_fun h value

/-- The same raw planar code represents an input for the palette mapped
through a field embedding. -/
noncomputable def fieldEmbeddingPlaneInputEquiv
    (P Q : Presentation d)
    (embedding : P.K →ₐ[ℚ] Q.K)
    (hpalette : Q.palette = P.palette.map embedding.toRingHom) :
    PlaneInput P ≃ PlaneInput Q where
  toFun input :=
    ⟨input.val,
      (by
        rw [hpalette]
        exact (wellFormed_map_iff embedding.toRingHom
          P.palette input.val).mpr input.property.1),
      input.property.2⟩
  invFun input :=
    ⟨input.val,
      (by
        have hwell : input.val.WellFormed
            (P.palette.map embedding.toRingHom) := by
          simpa only [hpalette] using input.property.1
        exact (wellFormed_map_iff embedding.toRingHom
          P.palette input.val).mp hwell),
      input.property.2⟩
  left_inv input := by apply Subtype.ext; rfl
  right_inv input := by apply Subtype.ext; rfl

/-- Embedding the coefficient field of the palette maps planar Holant values by the embedding. -/
theorem holant_fieldEmbedding
    (P Q : Presentation d)
    (embedding : P.K →ₐ[ℚ] Q.K)
    (hpalette : Q.palette = P.palette.map embedding.toRingHom)
    (code : RawCode) :
    holant Q.palette code = embedding (holant P.palette code) := by
  rw [hpalette]
  exact holant_map embedding.toRingHom P.palette code

/-- A coefficient extension represents the same algebraic palette when
its map to `Qbar` agrees with the original presentation on the embedded
subfield. -/
theorem denotation_fieldEmbedding
    (P Q : Presentation d)
    (embedding : P.K →ₐ[ℚ] Q.K)
    (hpalette : Q.palette = P.palette.map embedding.toRingHom)
    (hQbar : ∀ value : P.K,
      Q.intoQbar (embedding value) = P.intoQbar value) :
    Q.denotation = P.denotation := by
  simp [Presentation.denotation, hpalette, Palette.map,
    Signature.map, List.map_map, Function.comp_def, hQbar]

/-- Field embedding keeps the input encoding. -/
@[simp] theorem encodePlaneInput_fieldEmbedding
    (P Q : Presentation d)
    (embedding : P.K →ₐ[ℚ] Q.K)
    (hpalette : Q.palette = P.palette.map embedding.toRingHom)
    (input : PlaneInput P) :
    encodePlaneInput Q
        (fieldEmbeddingPlaneInputEquiv P Q embedding hpalette input) =
      encodePlaneInput P input :=
  rfl

end SymPlGH.Statement
