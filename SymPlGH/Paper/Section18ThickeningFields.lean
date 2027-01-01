module

public import SymPlGH.Paper.Classification.ReductionsPrintedThickening
public import SymPlGH.Paper.Classification.ReductionTransfers
public import SymPlGH.Paper.Classification.ReductionComposition
public import SymPlGH.Problem.Field.FieldRelabelFiniteQuery
public import SymPlGH.Structure.Rectangular.PaidLabels
public import SymPlGH.Reduction.StructuredFiniteQueryPostprocess
public import SymPlGH.Reduction.StructuredFiniteQueryChangeSemantics
public import PlanarHom.MixedEvaluationFieldMap
public import PlanarHom.FixedFieldEncodingTransport

/-!
# Lemma 18.2 across number fields

Lemma 18.2 for matrices obtained multiplicatively whose entries lie in different number fields:
the two presentations are compared in a common number field.

* `thickening_reduces_fields`: the assertion for the edge itself: if `M'` is obtained from `M`
  multiplicatively, then `PlGH(M')` reduces to `PlGH(M)`, for presentations of `M` and `M'` over
  any two number fields.
* `thickening_reduces_bipartite_fields`: the same for the bipartite problems of two blocks.
* `PaidLabels.mapField`: an insertable list read in a larger number field.
* `PaidLabels.exists_spec_fields`, `PaidLabels.exists_specU_fields`: the assertion for the lists:
  a binary or a unary obtained multiplicatively from a member of an insertable list, with entries
  in any number field, is added to the list, the list read in a common number field.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.ThickeningFields

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Classification
open SymPlGH.Structure.Tools SymPlGH.Reduction.Exact
open PlanarHom.Complexity (numberFieldEncoding)

/-- **Lemma 18.2, the edge itself, over any two number fields.** If `M'` (presented by `P'`) is
obtained from `M` (presented by `P`) multiplicatively, read on the matrices of algebraic numbers,
then `PlGH(M')` reduces to `PlGH(M)`; in particular `PlGH(M')` is in FP if `PlGH(M)` is, and
`PlGH(M)` is `#P`-hard if `PlGH(M')` is. -/
theorem thickening_reduces_fields {q : ℕ} (P P' : Presentation q)
    (special : IsZeroPreservingSpecialization
      (fun p : Fin q × Fin q => P.denotation.table p.1 p.2)
      (fun p : Fin q × Fin q => P'.denotation.table p.1 p.2)) :
    Reduces P' P ∧ (HasPolynomialTimeAlgorithm P → HasPolynomialTimeAlgorithm P') ∧
      (IsTuringHard P' → IsTuringHard P) := by
  let H := P.field.commonField P'.field
  let φ := P.field.intoCommonLeft P'.field
  let ψ := P.field.intoCommonRight P'.field
  let P0 := P.mapField H φ
  let N : SymmetricInteraction H.K q := P'.interaction.map ψ.toRingHom
  let Q : Presentation q := { P0 with interaction := N }
  have readP0 (i j : Fin q) : P0.denotation.table i j = P.denotation.table i j := by
    change H.intoQbar (φ (P.interaction.table i j)) = P.field.intoQbar (P.interaction.table i j)
    exact P.field.intoCommonLeft_intoQbar P'.field _
  have readQ (i j : Fin q) : Q.denotation.table i j = P'.denotation.table i j := by
    change H.intoQbar (ψ (P'.interaction.table i j)) = P'.field.intoQbar (P'.interaction.table i j)
    exact P.field.intoCommonRight_intoQbar P'.field _
  have special0 : IsZeroPreservingSpecialization
      (fun p : Fin q × Fin q => P0.denotation.table p.1 p.2)
      (fun p : Fin q × Fin q => Q.denotation.table p.1 p.2) := by
    simpa only [readP0, readQ] using special
  have first : Reduces P' Q := reduces_of_nonempty
    (Presentation.nonempty_fieldRelabelFiniteQuery P' Q (Equiv.refl _) fun i j => (readQ i j).symm)
  have second : Reduces Q P0 := (thickening_reduces P0 N special0).1
  have third : Reduces P0 P := reduces_of_nonempty
    (Presentation.nonempty_fieldRelabelFiniteQuery P0 P (Equiv.refl _) fun i j => readP0 i j)
  have all : Reduces P' P := Reduces.trans (Reduces.trans first second) third
  exact ⟨all, fun h => Reduces.hasPolynomialTimeAlgorithm all h, fun h => Reduces.isTuringHard all h⟩

/-- A ring map commutes with the symmetric matrix of a block. -/
theorem symmetricBlock_map {K L : Type} [Field K] [Field L] (f : K →+* L) {l r : ℕ}
    (B : Fin l → Fin r → K) (i j : Fin (l + r)) :
    f (SymPlGH.TwoSorted.symmetricBlock B i j) =
      SymPlGH.TwoSorted.symmetricBlock (fun x y => f (B x y)) i j := by
  unfold SymPlGH.TwoSorted.symmetricBlock
  generalize finSumFinEquiv.symm i = x
  generalize finSumFinEquiv.symm j = y
  rcases x with a | b <;> rcases y with a' | b' <;> simp

/-- **Lemma 18.2, the bipartite form, over any two number fields.** If `B'` (with entries in the
number field of `F'`) is obtained from `B` (with entries in the number field of `F`)
multiplicatively, read on the blocks of algebraic numbers, then the bipartite problem of `B'`
reduces to that of `B`. -/
theorem thickening_reduces_bipartite_fields {l r : ℕ} (F F' : ExactFieldPresentation)
    (B : Fin l → Fin r → F.K) (B' : Fin l → Fin r → F'.K)
    (special : IsZeroPreservingSpecialization (fun p : Fin l × Fin r => F.intoQbar (B p.1 p.2))
      (fun p : Fin l × Fin r => F'.intoQbar (B' p.1 p.2))) :
    Nonempty (OracleReduction SymPlGH.TwoSorted.encodePlaneInput (encodeValue F')
      SymPlGH.TwoSorted.encodePlaneInput (encodeValue F)
      (SymPlGH.TwoSorted.bareValue (SymPlGH.TwoSorted.unmarkedPresentation F B))
      (SymPlGH.TwoSorted.bareValue (SymPlGH.TwoSorted.unmarkedPresentation F' B'))) := by
  let H := F.commonField F'
  let φ := F.intoCommonLeft F'
  let ψ := F.intoCommonRight F'
  let B0 : Fin l → Fin r → H.K := fun x y => φ (B x y)
  let B0' : Fin l → Fin r → H.K := fun x y => ψ (B' x y)
  let S := SymPlGH.TwoSorted.unmarkedPresentation F B
  let S' := SymPlGH.TwoSorted.unmarkedPresentation F' B'
  let S0 := SymPlGH.TwoSorted.unmarkedPresentation H B0
  let S0' := SymPlGH.TwoSorted.unmarkedPresentation H B0'
  have readB0 (x : Fin l) (y : Fin r) : H.intoQbar (B0 x y) = F.intoQbar (B x y) :=
    F.intoCommonLeft_intoQbar F' _
  have readB0' (x : Fin l) (y : Fin r) : H.intoQbar (B0' x y) = F'.intoQbar (B' x y) :=
    F.intoCommonRight_intoQbar F' _
  have special0 : IsZeroPreservingSpecialization (fun p : Fin l × Fin r => H.intoQbar (B0 p.1 p.2))
      (fun p : Fin l × Fin r => H.intoQbar (B0' p.1 p.2)) := by
    simpa only [readB0, readB0'] using special
  have special' := symmetricBlock_specialization B0 B0'
    ((isZeroPreservingSpecialization_map_iff H.intoQbar
      (fun p : Fin l × Fin r => B0 p.1 p.2) (fun p => B0' p.1 p.2)).mp special0)
  have hzero : ∀ i j, S0.symmetricBlockPresentation.interaction.table i j = 0 →
      S0'.symmetricBlockPresentation.interaction.table i j = 0 :=
    fun i j h => special'.1 (i, j) h
  let thick : PublicFiniteQuery S0'.symmetricBlockPresentation S0.symmetricBlockPresentation :=
    publicBinaryInterpolationFiniteQuery S0.symmetricBlockPresentation
      S0'.symmetricBlockPresentation.interaction hzero
      (hasProductMaps_of_specialization _ _ special')
  have e1 (i j : Fin (l + r)) : F'.intoQbar (S'.symmetricBlockPresentation.interaction.table i j) =
      H.intoQbar (S0'.symmetricBlockPresentation.interaction.table i j) := by
    change F'.intoQbar (SymPlGH.TwoSorted.symmetricBlock B' i j) =
      H.intoQbar (SymPlGH.TwoSorted.symmetricBlock B0' i j)
    rw [show SymPlGH.TwoSorted.symmetricBlock B0' i j = ψ (SymPlGH.TwoSorted.symmetricBlock B' i j) from
      (symmetricBlock_map ψ.toRingHom B' i j).symm]
    exact (F.intoCommonRight_intoQbar F' _).symm
  have e3 (i j : Fin (l + r)) : H.intoQbar (S0.symmetricBlockPresentation.interaction.table i j) =
      F.intoQbar (S.symmetricBlockPresentation.interaction.table i j) := by
    change H.intoQbar (SymPlGH.TwoSorted.symmetricBlock B0 i j) =
      F.intoQbar (SymPlGH.TwoSorted.symmetricBlock B i j)
    rw [show SymPlGH.TwoSorted.symmetricBlock B0 i j = φ (SymPlGH.TwoSorted.symmetricBlock B i j) from
      (symmetricBlock_map φ.toRingHom B i j).symm]
    exact F.intoCommonLeft_intoQbar F' _
  obtain ⟨r1⟩ := Presentation.nonempty_fieldRelabelFiniteQuery S'.symmetricBlockPresentation
    S0'.symmetricBlockPresentation (Equiv.refl _) e1
  obtain ⟨r3⟩ := Presentation.nonempty_fieldRelabelFiniteQuery S0.symmetricBlockPresentation
    S.symmetricBlockPresentation (Equiv.refl _) e3
  let R := (SymPlGH.TwoSorted.publicBlockToBareFieldFiniteQuery S).comp
    (r3.comp (thick.comp (r1.comp (SymPlGH.TwoSorted.bareToPublicBlockFieldFiniteQuery S'))))
  exact ⟨wordQueryOracleReduction SymPlGH.TwoSorted.encodePlaneInput
    SymPlGH.TwoSorted.encodePlaneInput_injective
    SymPlGH.TwoSorted.wrapped_encodeTwoSortedPlaneInput
    SymPlGH.TwoSorted.encodePlaneInput SymPlGH.TwoSorted.encodePlaneInput_injective R
    (SymPlGH.TwoSorted.bareValue_polynomialOutputSize S)⟩

namespace PaidLabels

open SymPlGH.Structure.Rectangular PlanarHom.Complexity.MixedCode PlanarHom.PrescribedDomains
open PlanarHom.FixedFieldEncodingTransport

variable {hostColours q dt : ℕ} {P : Presentation hostColours} {F : ExactFieldPresentation}
  {D : Fin dt → Set (Fin q)}

/-- A field map commutes with the total evaluation of a mixed code. -/
theorem map_totalEvaluation {K L C : Type} [Field K] [Field L] [Fintype C] [DecidableEq C]
    {b u : ℕ} (φ : K →+* L) (M : Fin b → Matrix C C K) (U : Fin u → C → K) (w : C → K)
    (g : PlanarHom.Complexity.MixedCode) :
    φ (totalEvaluation M U w g) =
      totalEvaluation (fun l => (M l).map φ) (fun l c => φ (U l c)) (fun c => φ (w c)) g := by
  unfold totalEvaluation
  split_ifs with hg
  · exact map_evaluate φ g hg M U w
  · exact map_zero φ

/-- **An insertable list read in a larger number field**: the labels mapped by a field embedding,
with the same placements, and the paid query followed by the embedding of the answer. -/
def mapField (L : PaidLabels P F D) (G : ExactFieldPresentation) (φ : F.K →ₐ[ℚ] G.K) :
    PaidLabels P G D where
  b := L.b
  M l := (L.M l).map φ
  Bp := L.Bp
  u := L.u
  U l c := φ (L.U l c)
  T := L.T
  query := (L.query.postprocessSource (SymPlGH.Complexity.Structured.Program.ofPolytime
    (numberFieldEncoding F.planarHomBasis).toFinEncoding (numberFieldEncoding G.planarHomBasis).toFinEncoding
    φ (fp_fieldEmbedding F.planarHomBasis G.planarHomBasis φ))).changeSemantics (by
      funext g
      change φ (totalEvaluation L.M (extendedUnaries L.U D) (fun _ => 1) g.val) = _
      rw [show (φ : F.K → G.K) = (φ.toRingHom : F.K → G.K) from rfl, map_totalEvaluation,
        map_extendedUnaries]
      simp only [map_one]) rfl

theorem holds_mapField (L : PaidLabels P F D) (G : ExactFieldPresentation) (φ : F.K →ₐ[ℚ] G.K)
    {N : Matrix (Fin q) (Fin q) F.K} {s t : Fin dt} (h : L.Holds N s t) :
    (mapField L G φ).Holds (N.map φ) s t := by
  obtain ⟨i, rfl, hp⟩ := h
  exact ⟨i, rfl, hp⟩

theorem holdsU_mapField (L : PaidLabels P F D) (G : ExactFieldPresentation) (φ : F.K →ₐ[ℚ] G.K)
    {f : Fin q → F.K} {s : Fin dt} (h : L.HoldsU f s) :
    (mapField L G φ).HoldsU (fun c => φ (f c)) s := by
  obtain ⟨j, rfl, hp⟩ := h
  exact ⟨j, rfl, hp⟩

/-- **Lemma 18.2 for a binary of an insertable list, over any number fields.** If `N` is a
binary of the insertable list `L` (placed from `s` to `t`) and `N'`, with entries in the number
field of `F'`, is obtained from `N` multiplicatively, read on the matrices of algebraic numbers,
then in a common number field the list `L` extends to an insertable list holding `N'` at the same
placement. -/
theorem exists_spec_fields (L : PaidLabels P F D) {N : Matrix (Fin q) (Fin q) F.K} {s t : Fin dt}
    (h : L.Holds N s t) (F' : ExactFieldPresentation) (N' : Matrix (Fin q) (Fin q) F'.K)
    (special : IsZeroPreservingSpecialization (fun p : Fin q × Fin q => F.intoQbar (N p.1 p.2))
      (fun p : Fin q × Fin q => F'.intoQbar (N' p.1 p.2))) :
    ∃ (G : ExactFieldPresentation) (φ : F.K →ₐ[ℚ] G.K) (ψ : F'.K →ₐ[ℚ] G.K) (L' : PaidLabels P G D),
      (∀ x, G.intoQbar (φ x) = F.intoQbar x) ∧ (∀ x, G.intoQbar (ψ x) = F'.intoQbar x) ∧
      (mapField L G φ).Extends L' ∧ L'.Holds (N'.map ψ) s t := by
  let G := F.commonField F'
  let φ := F.intoCommonLeft F'
  let ψ := F.intoCommonRight F'
  have special' : IsZeroPreservingSpecialization (fun p : Fin q × Fin q => (N.map φ) p.1 p.2)
      (fun p : Fin q × Fin q => (N'.map ψ) p.1 p.2) := by
    apply (isZeroPreservingSpecialization_map_iff G.intoQbar _ _).mp
    have e1 : ∀ x, G.intoQbar (φ x) = F.intoQbar x := F.intoCommonLeft_intoQbar F'
    have e2 : ∀ x, G.intoQbar (ψ x) = F'.intoQbar x := F.intoCommonRight_intoQbar F'
    simpa only [Matrix.map_apply, e1, e2] using special
  obtain ⟨L', ext, holds⟩ := (mapField L G φ).exists_spec (holds_mapField L G φ h) (N'.map ψ) special'
  exact ⟨G, φ, ψ, L', F.intoCommonLeft_intoQbar F', F.intoCommonRight_intoQbar F', ext, holds⟩

/-- **Lemma 18.2 for a unary of an insertable list, over any number fields.** -/
theorem exists_specU_fields (L : PaidLabels P F D) {f : Fin q → F.K} {s : Fin dt}
    (h : L.HoldsU f s) (F' : ExactFieldPresentation) (f' : Fin q → F'.K)
    (special : IsZeroPreservingSpecialization (fun c => F.intoQbar (f c)) (fun c => F'.intoQbar (f' c))) :
    ∃ (G : ExactFieldPresentation) (φ : F.K →ₐ[ℚ] G.K) (ψ : F'.K →ₐ[ℚ] G.K) (L' : PaidLabels P G D),
      (∀ x, G.intoQbar (φ x) = F.intoQbar x) ∧ (∀ x, G.intoQbar (ψ x) = F'.intoQbar x) ∧
      (mapField L G φ).Extends L' ∧ L'.HoldsU (fun c => ψ (f' c)) s := by
  let G := F.commonField F'
  let φ := F.intoCommonLeft F'
  let ψ := F.intoCommonRight F'
  have special' : IsZeroPreservingSpecialization (fun c => φ (f c)) (fun c => ψ (f' c)) := by
    apply (isZeroPreservingSpecialization_map_iff G.intoQbar _ _).mp
    have e1 : ∀ x, G.intoQbar (φ x) = F.intoQbar x := F.intoCommonLeft_intoQbar F'
    have e2 : ∀ x, G.intoQbar (ψ x) = F'.intoQbar x := F.intoCommonRight_intoQbar F'
    simpa only [e1, e2] using special
  obtain ⟨L', ext, holds⟩ := (mapField L G φ).exists_specU (holdsU_mapField L G φ h) _ special'
  exact ⟨G, φ, ψ, L', F.intoCommonLeft_intoQbar F', F.intoCommonRight_intoQbar F', ext, holds⟩

end PaidLabels

end SymPlGH.Paper.ThickeningFields
