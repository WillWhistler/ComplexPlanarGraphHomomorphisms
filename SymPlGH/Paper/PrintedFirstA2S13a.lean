module

public import SymPlGH.Evaluation.Frames.Transport
public import SymPlGH.Paper.Section13RangeLemmaMirror
public import SymPlGH.Core.Checkerboard.CheckerboardReverseChart
public import SymPlGH.Core.Checkerboard.CheckerboardRankOnePassages
public import SymPlGH.Evaluation.Odd.Structure.GaloisHadamard
public import SymPlGH.Paper.Section13MagicUnitary
public import SymPlGH.Paper.Section13CarriedPassage
public import SymPlGH.Paper.Section13StepsFamilyTree
public import SymPlGH.Paper.Section13TreeProductActions
public import SymPlGH.Paper.Section13StepsFamilySingle
public import SymPlGH.Evaluation.Frames.Numerical
public import SymPlGH.Paper.Section13LabelTables
public import SymPlGH.Paper.Section13LabelTablesInstancesFibreMean
public import SymPlGH.Tensor.Symmetry.SuperFibreProof
public import SymPlGH.Tensor.Symmetry.ComparisonProof
public import SymPlGH.Tensor.Symmetry.FixedTensorsProof
public import SymPlGH.Paper.AlgebraicCoordinates
public import SymPlGH.Paper.Section13FamilyOfLabelWires
public import SymPlGH.Paper.Section13PrintedFullFamilyClosure

/-!
# Printed statements of Section 13, each as one theorem (first part)

* `lemma_13_3_printed`: Lemma 13.3 (the range lemma).
* `lemma_13_5_printed`: Lemma 13.5 (the passage of `C^{∘j}`).
* `lemma_13_11_printed`: Lemma 13.11 (passing through).
* `lemma_13_25_printed`: Lemma 13.25 (the renumbering tree).
* `theorem_13_30_printed`: Theorem 13.30 (schemes of label tables).
* `lemma_13_29_printed`: Lemma 13.29 (a family of label wires).
* `theorem_13_32_printed`: Theorem 13.32 (signed coordinates).
-/

@[expose] public section

noncomputable section

universe u v w

namespace SymPlGH.Paper

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
open scoped Matrix Kronecker BigOperators

private theorem trace_eq_rank_of_idem_13 {n : Type} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (h : A * A = A) : A.trace = (A.rank : ℂ) := by
  have he : IsIdempotentElem A.mulVecLin := by
    unfold IsIdempotentElem
    rw [Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul, h]
  have h2 := LinearMap.IsProj.trace ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr he)
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ n), LinearMap.toMatrix_eq_toMatrix',
    ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin'] at h2
  rw [h2, ← Matrix.finrank_range_mulVecLin, Matrix.toLin'_apply']

/-- **Lemma 13.3** (the range lemma). Let `U : X ⊗ Y → Y' ⊗ X` be a unitary with
`U (x ⊗ 𝟙_Y) = 𝟙_{Y'} ⊗ x`, `𝟙_{Y'} ≠ 0`, let `P` be a projection on `Y` fixing `𝟙_Y`, and let
`P'` be the normalised partial trace over `X` of `U (1 ⊗ P) U^*`. If the powers of `P'` lie on
finitely many lines, then `P'` is a projection of the rank of `P` that fixes `𝟙_{Y'}`, and
`U (1 ⊗ P) U^* = P' ⊗ 1`. If moreover `Y' = Y` and `U (ξ ⊗ y) = y ⊗ ξ` for one nonzero `ξ` and all
`y`, then `P' = P`. -/
theorem lemma_13_3_printed {X A B : Type} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Nonempty X] :
    (∀ {h : Matrix (B × X) (X × A) ℂ} {ηA : A → ℂ} {ηB : B → ℂ} {P : Matrix A A ℂ},
      RangeTransport h ηA ηB P → ηB ≠ 0 → FinitePowerRays (transportedProjection h P) →
      IsOrthProjection (transportedProjection h P) ∧
        (transportedProjection h P).rank = P.rank ∧
        transportedProjection h P *ᵥ ηB = ηB ∧
        transportedRange h P = transportedProjection h P ⊗ₖ (1 : Matrix X X ℂ)) ∧
    (∀ {h : Matrix (A × X) (X × A) ℂ} {ηA ηB : A → ℂ} {P : Matrix A A ℂ},
      RangeTransport h ηA ηB P → ηB ≠ 0 → FinitePowerRays (transportedProjection h P) →
      ∀ {ξ : X → ℂ}, ξ ≠ 0 → (∀ a : A → ℂ, h *ᵥ tensorVec ξ a = tensorVec a ξ) →
        transportedProjection h P = P) := by
  refine ⟨fun {h ηA ηB P} T hη finite => ?_, fun T hη finite _ hξ second =>
    T.projection_eq_of_anchor hη finite hξ second⟩
  have hproj := T.projection_isOrthProjection hη finite
  refine ⟨hproj, ?_, T.projection_fixes, T.range_eq_kronecker hη finite⟩
  have e1 := trace_eq_rank_of_idem_13 hproj.idempotent
  have e2 := trace_eq_rank_of_idem_13 T.projection.idempotent
  rw [T.trace_projection_eq, e2] at e1
  exact_mod_cast e1.symm

/-- **Lemma 13.5** (the passage of `C^{∘j}`). The matrix `C^{∘j}` is a Hadamard matrix for every
`j` prime to the period; and for a Hadamard matrix `H` (for instance `C^{∘j}`) its four-cycle
divided by `n`, `checkerboardSourceCrossing H`, is a passage of the colour wire of the rows
through that of the columns (a unitary carrying the unit across and natural for the copying
tensor), and the four-cycle of `Hᵀ` is the passage of the colour wire of the columns through that
of the rows. -/
theorem lemma_13_5_printed :
    (∀ {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}, H.IsHadamard →
      ∀ (N : ℕ), 0 < N → (∀ i j, H i j ^ N = 1) → ∀ (s : ℕ), s.Coprime N →
        (H.map (· ^ s)).IsHadamard) ∧
    (∀ {C : Type} [Fintype C] [DecidableEq C] [Nonempty C] {H : Matrix C C ℂ}, H.IsHadamard →
      ((checkerboardSourceCrossing H)ᴴ * checkerboardSourceCrossing H = 1 ∧
        checkerboardSourceCrossing H * (checkerboardSourceCrossing H)ᴴ = 1 ∧
        MatrixPassNatural (successiveCablePassage (checkerboardSourceCrossing H)
          (checkerboardSourceCrossing H)) (checkerboardSourceCrossing H)
          (coordinateCopy (C := C))ᴴ ∧
        ∀ a, ∑ x, passageBlock (checkerboardSourceCrossing H) a x = 1) ∧
      ((checkerboardSourceCrossing Hᵀ)ᴴ * checkerboardSourceCrossing Hᵀ = 1 ∧
        checkerboardSourceCrossing Hᵀ * (checkerboardSourceCrossing Hᵀ)ᴴ = 1 ∧
        MatrixPassNatural (successiveCablePassage (checkerboardSourceCrossing Hᵀ)
          (checkerboardSourceCrossing Hᵀ)) (checkerboardSourceCrossing Hᵀ)
          (coordinateCopy (C := C))ᴴ ∧
        ∀ a, ∑ x, passageBlock (checkerboardSourceCrossing Hᵀ) a x = 1)) := by
  refine ⟨fun hadamard N hN roots s cop =>
      Evaluation.Odd.Structure.isHadamard_map_pow_coprime hadamard N hN roots s cop, ?_⟩
  intro C _ _ _ H hadamard
  have passage (K : Matrix C C ℂ) (hK : K.IsHadamard) :
      (checkerboardSourceCrossing K)ᴴ * checkerboardSourceCrossing K = 1 ∧
        checkerboardSourceCrossing K * (checkerboardSourceCrossing K)ᴴ = 1 ∧
        MatrixPassNatural (successiveCablePassage (checkerboardSourceCrossing K)
          (checkerboardSourceCrossing K)) (checkerboardSourceCrossing K)
          (coordinateCopy (C := C))ᴴ ∧
        ∀ a, ∑ x, passageBlock (checkerboardSourceCrossing K) a x = 1 := by
    have hb := checkerboardSourceCrossing_blocks hK
    refine (MagicUnitary.passage_iff_magicEntries _).mpr ⟨hb.hermitian, fun a x => ?_, hb.rowSum,
      hb.columnSum⟩
    have := hb.rowProduct a x x
    exact (by simpa using this : passageBlock (checkerboardSourceCrossing K) a x * passageBlock (checkerboardSourceCrossing K) a x = passageBlock (checkerboardSourceCrossing K) a x)
  exact ⟨passage H hadamard, passage Hᵀ hadamard.transpose⟩

namespace CarriedPassage

/-- **Lemma 13.11** (through a wire). Let label wires `A` and `B` pass a wire `X` by passages
`f` and `g`, and let `C` be a passage of `A` through `B`. (a) A unitary `T` with
`F_{BA}(C ⊗ 1) = (1 ⊗ T) F_{AB}` is a passage of `A` through `B`. (b) If the powers of the
operator `QQ'Q` (for `C^{-1}` and the induced passages) lie on finitely many lines, then the
normalised partial trace `T` is such a unitary, and hence a passage of `A` through `B`. -/
theorem lemma_13_11_printed {A B X : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype X] [DecidableEq X] [Nonempty X]
    {f : Matrix (X × A) (A × X) ℂ} {g : Matrix (X × B) (B × X) ℂ} {C : Matrix (B × A) (A × B) ℂ}
    (hf : CheckerboardBlockProjections f) (hg : CheckerboardBlockProjections g)
    (hC : IsLabelPassage C) :
    (∀ {T : Matrix (B × A) (A × B) ℂ}, Tᴴ * T = 1 → T * Tᴴ = 1 →
      TypedReferenceNatural (successiveCablePassage f g) (successiveCablePassage g f) C T →
      IsLabelPassage T) ∧
    ([Nonempty A] → [Nonempty B] → CarriedFinite f g C →
      IsLabelPassage (carriedPassage f g C) ∧
        TypedReferenceNatural (successiveCablePassage f g) (successiveCablePassage g f) C
          (carriedPassage f g C)) :=
  ⟨fun iso coiso slide => isLabelPassage_of_slide hf hg hC iso coiso slide,
    fun finite => carriedPassage_isLabelPassage hf hg hC finite⟩

end CarriedPassage

namespace StepsFamilyTree

open SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Record

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k)

/-- **Lemma 13.25** (the renumbering tree computes the diagram), for the label wires of a family (one label wire is the
family with one member), over the algebra `𝒩` of numberings. (a) `f̂` commutes with both actions,
is the only such map with `f̂(1 ⊗ 1 ⊗ y) = 1 ⊗ f(y)`, and is `η ⊗ η' ⊗ y ↦ η η' ⊗ f(y)` when `f`
commutes with the passages; (b) `(q f)^` is the composition node of `q̂` and `f̂`; (c) the
completion of `f ⊗ f'` is the tensor node of `f̂` and `f̂'`; (d) a number `z` has
`ẑ(η ⊗ η') = z η η'`; (e) the product `⊗_𝒩` respects the two actions. -/
theorem lemma_13_25_printed {Y V Y'' X X' : Type} [Fintype Y] [DecidableEq Y] [Fintype V]
    [DecidableEq V] [Fintype Y''] [DecidableEq Y''] [Fintype X] [DecidableEq X] [Fintype X']
    [DecidableEq X'] (P : F.Carrier Y) (Q : F.Carrier V) (Q'' : F.Carrier Y'') (PX : F.Carrier X)
    (PX' : F.Carrier X') (f : Matrix V Y ℂ) (q : Matrix Y'' V ℂ) (f' : Matrix X' X ℂ) :
    -- (a)
    ((∀ x : Fin k → ℂ, completion (famRegAlg R) (famRefPass R P) (famRefPass R Q) f *
          edgeLeftAct (famRegAlg R) x =
        (leftMulR (famRegAlg R) x ⊗ₖ (1 : Matrix V V ℂ)) *
          completion (famRegAlg R) (famRefPass R P) (famRefPass R Q) f) ∧
      (∀ z : Fin k → ℂ, completion (famRegAlg R) (famRefPass R P) (famRefPass R Q) f *
          edgeRightAct (famRegAlg R) (famRefPass R P) z =
        numberedRightAct (famRegAlg R) (famRefPass R Q) z *
          completion (famRegAlg R) (famRefPass R P) (famRefPass R Q) f) ∧
      completion (famRegAlg R) (famRefPass R P) (famRefPass R Q) f * edgeUnits (famRegAlg R) =
        unitCols (famRegAlg R) * f ∧
      (∀ T : Matrix (Fin k × V) ((Fin k × Fin k) × Y) ℂ,
        (∀ x : Fin k → ℂ, T * edgeLeftAct (famRegAlg R) x =
          (leftMulR (famRegAlg R) x ⊗ₖ (1 : Matrix V V ℂ)) * T) →
        (∀ z : Fin k → ℂ, T * edgeRightAct (famRegAlg R) (famRefPass R P) z =
          numberedRightAct (famRegAlg R) (famRefPass R Q) z * T) →
        T * edgeUnits (famRegAlg R) = unitCols (famRegAlg R) * f →
        T = completion (famRegAlg R) (famRefPass R P) (famRefPass R Q) f) ∧
      ((famRefPass R Q).c * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ f) =
          (f ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * (famRefPass R P).c →
        completion (famRegAlg R) (famRefPass R P) (famRefPass R Q) f =
          Matrix.of fun p r => (famRegAlg R).mul p.1 r.1 * f p.2 r.2)) ∧
    -- (b)
    (completion (famRegAlg R) (famRefPass R P) (famRefPass R Q'') (q * f) =
        compNode (famRegAlg R) (completion (famRegAlg R) (famRefPass R Q) (famRefPass R Q'') q)
          (completion (famRegAlg R) (famRefPass R P) (famRefPass R Q) f) ∧
      ∀ (i : Fin k) (y'' : Y'') (a b : Fin k) (y : Y),
        completion (famRegAlg R) (famRefPass R P) (famRefPass R Q'') (q * f) (i, y'') ((a, b), y) =
          ∑ t, ∑ v : V, completion (famRegAlg R) (famRefPass R Q) (famRefPass R Q'') q
              (i, y'') ((a, t), v) *
            ∑ u, (famRegAlg R).unit u *
              completion (famRegAlg R) (famRefPass R P) (famRefPass R Q) f (t, v) ((u, b), y)) ∧
    -- (c)
    completion (famRegAlg R) (famRefPass R (P.tensor PX)) (famRefPass R (Q.tensor PX')) (f ⊗ₖ f') =
      tensorNode (famRegAlg R) (famRefPass R P)
        (completion (famRegAlg R) (famRefPass R P) (famRefPass R Q) f)
        (completion (famRegAlg R) (famRefPass R PX) (famRefPass R PX') f') ∧
    -- (d)
    (∀ (z : Matrix Unit Unit ℂ) (i a b : Fin k),
      completion (famRegAlg R) (RefPassage.trivial (Fin k) ℂ) (RefPassage.trivial (Fin k) ℂ) z
          (i, ()) ((a, b), ()) =
        z () () * (famRegAlg R).mul i (a, b)) ∧
    -- (e)
    (∀ (w : Fin k × Y → ℂ) (v : Fin k × X → ℂ) (η : Fin k → ℂ),
      passRightAct (famRegAlg R) ((famRefPass R P).cable (famRefPass R PX)) η *ᵥ
          tensorOverN (famRegAlg R) (famRefPass R P) w v =
        tensorOverN (famRegAlg R) (famRefPass R P) w
          (passRightAct (famRegAlg R) (famRefPass R PX) η *ᵥ v) ∧
      numberedRightAct (famRegAlg R) ((famRefPass R P).cable (famRefPass R PX)) η *ᵥ
          tensorOverN (famRegAlg R) (famRefPass R P) w v =
        tensorOverN (famRegAlg R) (famRefPass R P) w
          (numberedRightAct (famRegAlg R) (famRefPass R PX) η *ᵥ v) ∧
      tensorOverN (famRegAlg R) (famRefPass R P)
          ((leftMulR (famRegAlg R) η ⊗ₖ (1 : Matrix Y Y ℂ)) *ᵥ w) v =
        (leftMulR (famRegAlg R) η ⊗ₖ (1 : Matrix (Y × X) (Y × X) ℂ)) *ᵥ
          tensorOverN (famRegAlg R) (famRefPass R P) w v) := by
  obtain ⟨a, b, c, d⟩ := fam_tree R P Q Q'' PX PX' f q f'
  exact ⟨a, b, c, d, fun w v η => tensorN_actions (famRegAlg R) (famRegAlg_assoc R)
    (famRegAlg_mul_unit R) (famRefPass R P) (famRefPass R PX)
    (passLeft_of_passMul (famRegAlg R) (famRefPass R P) (famRefPass_productLaw R P))
    (passLeft_of_passMul (famRegAlg R) (famRefPass R PX) (famRefPass_productLaw R PX))
    (famRefPass_unit R P) (famRefPass_unit R PX) w v η⟩

end StepsFamilyTree

namespace LabelTables.LabelTableScheme

open SymPlGH.Problem.CaiChen

/-- **Theorem 13.30** (linear images of finitely many lines). (a) Finitely many fixed linear maps carry sets
of vectors lying on finitely many lines to a set lying on finitely many lines. (b) The tables of a
scheme form a closed family (`S.family`) whose members with `k` positions lie on finitely many
lines, for every `k`. (c) If for every diagram a diagram of the scheme has the mean table of it as
its table, then the closed family generated by the mean tables is contained in the family of the
scheme, and its members with `k` positions lie on finitely many lines. -/
theorem theorem_13_30_printed :
    (∀ {V W : Type u} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] {ι : Type v}
      [Finite ι] {S : ι → Set V} (reading : ι → V →ₗ[ℂ] W),
      (∀ i, (projectiveRay ℂ '' S i).Finite) → ∀ {T : Set W},
      (∀ t ∈ T, ∃ i, ∃ x ∈ S i, reading i x = t) → (projectiveRay ℂ '' T).Finite) ∧
    (∀ {d : ℕ} (S : LabelTableScheme d) (P : SymPlGH.Statement.Presentation d) (κ : P.K →+* ℂ)
      (n : ℕ), (projectiveRay P.K '' (S.family P κ).functions n).Finite) ∧
    (∀ {d : ℕ} {S : LabelTableScheme d} (P : SymPlGH.Statement.Presentation d) (κ : P.K →+* ℂ)
      {B : Type} [Fintype B] {readAt : B → ∀ n, S.V n →ₗ[ℂ] ((Fin n → Fin d) → ℂ)},
      (∀ n (D : S.Diagram n) (f : (Fin n → Fin d) → P.K),
        (∀ t, κ (f t) = S.meanTable readAt n D t) → ∃ D' : S.Diagram n, ∀ t,
          S.tableC n D' t = κ (f t)) →
      ∀ n : ℕ, (generated P (S.meanTables P κ readAt)).functions n ⊆ (S.family P κ).functions n ∧
        (projectiveRay P.K '' (generated P (S.meanTables P κ readAt)).functions n).Finite) := by
  refine ⟨?_, fun S P κ n => S.family_rays_finite P κ n, ?_⟩
  · intro V W _ _ _ _ ι _ S reading finite T read
    exact finite_rays_of_readings reading finite read
  · intro d S P κ B _ readAt hmean n
    exact ⟨meanFamily_le_of_tables P κ hmean n, meanFamily_rays_finite_of_tables P κ hmean n⟩

end LabelTables.LabelTableScheme

/-- **Theorem 13.32** (signed coordinates). (a) A scalar calculus has signed coordinates: a
faithful unitary symmetric functor into super Hilbert spaces whose positive bends are the ordinary
cups (`UnitarySuperFibreStatement`), with (iv) algebraic coordinates for finitely many generators
whose Gram traces are algebraic (`exists_algebraicCoordinates`); (b) two systems of ordinary
coordinates with the same closed values are carried to each other by a unitary
(`UnitaryComparisonStatement`); (c) a vector fixed by every unitary carrying the coordinates to
themselves is a linear combination of tensors of the calculus (`FixedTensorsStatement`). -/
theorem theorem_13_32_printed_core :
    Evaluation.Symmetric.UnitarySuperFibreStatement.{u, v} ∧
    (∀ {S : Evaluation.Odd.Overlap.SiteAlphabet} {G : AlgebraicCoordinates.GradedGenerators S}
      (L : PlanarCounting.Statement.ExactFieldPresentation),
      (∀ (U V : List (Fin S.types)) (d d' : AlgebraicCoordinates.Diagram G U V),
        IsAlgebraic ℚ (((d.omega)ᴴ * d'.omega).trace)) →
      ∃ (L' : PlanarCounting.Statement.ExactFieldPresentation) (ι : L.K →+* L'.K)
        (conj' : L'.K →+* L'.K)
        (wv : ∀ k, Evaluation.Odd.Overlap.SiteMatrix L'.K S (G.src k) (G.tgt k)),
        (∀ c, L'.complexEmbedding (ι c) = L.complexEmbedding c) ∧
        (∀ c, L'.complexEmbedding (conj' c) = starRingEnd ℂ (L'.complexEmbedding c)) ∧
        (∀ (U V : List (Fin S.types)) (d d' : AlgebraicCoordinates.Diagram G U V),
          (((d.read conj' wv).map L'.complexEmbedding)ᴴ * (d'.read conj' wv).map
            L'.complexEmbedding).trace =
            ((d.omega)ᴴ * d'.omega).trace) ∧
        ∀ (U V : List (Fin S.types)) (s : Finset (AlgebraicCoordinates.Diagram G U V))
          (c : AlgebraicCoordinates.Diagram G U V → ℂ),
          ∑ d ∈ s, c d • d.omega = 0 ↔ ∑ d ∈ s,
            c d • (d.read conj' wv).map L'.complexEmbedding = 0) ∧
    Decision.Spaces.UnitaryComparisonStatement ∧ Decision.Spaces.FixedTensorsStatement :=
  ⟨Tensor.Symmetry.unitarySuperFibreStatement, fun L hgram =>
    AlgebraicCoordinates.exists_algebraicCoordinates L hgram,
    Tensor.Symmetry.unitaryComparisonStatement, Tensor.Symmetry.fixedTensorsStatement⟩

namespace FamilyOfLabelWires

open SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Evaluation.Odd.Opened SymPlGH.Paper.StepsNumberedAlgebra
open SymPlGH.Paper.StepsFamilyNumbering SymPlGH.Paper.StepsFamilyClosure
open scoped ComplexOrder

/-- **Lemma 13.29** (a family of label wires). For label wires `L_s` with passages as in Lemma
13.17 and `|ℒ_s| ≥ 2` labels each (as many numbers as labels), everything proved for one label wire
holds for the family, clauses (a)–(f) (`FamilyNumbering`); and the closure clause (e) holds at
every label wire `Y` that the family passes: the closure of a map that commutes with both actions
is central, with the trace formula and the positivity. -/
theorem lemma_13_29_printed_core {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ}
    {sort : Fin (n + 2) → σ} {k : ℕ} (R : F.SlotResolution sort k)
    (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) :
    FamilyNumbering R full ∧
    ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y),
      (∀ s, CarriedPassage.IsLabelPassage (P.pass s)) →
      ∀ (T : Matrix (Fin k × Y) (Fin k × Y) ℂ),
      (famAlg R).Commutes (F.compPass P sort R.ι) (F.compPass P sort R.ι) T →
      (famAlg R).IsCentralNum (closedN T *ᵥ (famAlg R).u) ∧
        closedN T = leftMulM (famAlg R).m (closedN T *ᵥ (famAlg R).u) * (famAlg R).O ∧
        (∀ k', (famAlg R).IsCentralNum k' →
          (T * (famAlg R).lact k').trace =
            (leftMulM (famAlg R).m ((famAlg R).mul k' (closedN T *ᵥ (famAlg R).u)) *
              (famAlg R).O).trace) ∧
        (T.PosSemidef → ∀ k', IsCentralProjN (famAlg R) k' →
          0 ≤ (leftMulM (famAlg R).m ((famAlg R).mul k' (closedN T *ᵥ (famAlg R).u)) *
            (famAlg R).O).trace ∧
          ((leftMulM (famAlg R).m ((famAlg R).mul k' (closedN T *ᵥ (famAlg R).u)) *
            (famAlg R).O).trace = 0 → T * (famAlg R).lact k' = 0)) := by
  refine ⟨family_numbering R full, ?_⟩
  intro Y _ _ P hP T hT
  exact e_closure_printed R P hP T hT

end FamilyOfLabelWires

end SymPlGH.Paper
