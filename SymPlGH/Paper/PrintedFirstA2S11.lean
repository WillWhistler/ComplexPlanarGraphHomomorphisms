module

public import SymPlGH.Paper.ReductionValuePrinted
public import SymPlGH.Paper.Section11FiniteTypeReductionPrinted
public import SymPlGH.Paper.ReductionQueryPrinted
public import SymPlGH.Decision.Primary.EasyOdd
public import SymPlGH.Paper.PrintedForms.QuadraticTypeClosed
public import SymPlGH.Paper.QuadraticPhaseTypeSymmetric
public import SymPlGH.Paper.QuadraticTwinsFiniteTypePrinted
public import SymPlGH.Problem.TwoPrimary.TwoPrimaryOpenTensor
public import SymPlGH.Problem.TwoPrimary.TwoPrimaryOpenScalars
public import SymPlGH.Paper.FiniteType.Evaluators
public import SymPlGH.Paper.BipartiteTransfer

/-!
# Printed statements of Section 11, each as one theorem

* `theorem_11_1_printed`: Theorem 11.1 (the reduction).
* `lemma_11_3_printed`: Lemma 11.3 (quadratic type).
* `lemma_11_5_printed`: Lemma 11.5 (lifting).
* `corollary_11_6_printed`: Corollary 11.6 (finite type gives FP).
-/

@[expose] public section

noncomputable section

universe u v

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH SymPlGH.TwoSorted SymPlGH.Paper.QuadraticPhase
open SymPlGH.Bridge SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open ReductionQueryPrinted
open scoped BigOperators Classical

namespace TwinnedHadamardBlock

open SymPlGH.TwoSorted.TwinPhaseCompletionData

variable {l r : ℕ} {Ψ : Fin l → Fin r → Qbar} (T : TwinnedHadamardBlock Ψ)

/-- **Theorem 11.1** (the reduction to `𝒲`). Let `Ψ` be a bipartite twinned Hadamard matrix with scalar
`1` and an even period `N = N_odd 2^t`, `N_odd` odd, with Hadamard factor `χ ⊗ C` for the
character table `χ` of an abelian group `Ξ` of odd order and a Hadamard matrix `C` with
`2^t`th roots of unity as entries, and for every degree `d`
`μ_{(α,x)}(d) = c_d g_d(α) f_d(x)`, `μ'_{(β,y)}(d) = c'_d g'_d(β) f'_d(y)`, with `g_d`, `g'_d`
of the form (Q), `f_d`, `f'_d` with the values `0` and `2^t`th roots of unity, and `f_d = 0`
(`f'_d = 0`) whenever the moment is the zero function. (a) For every bipartite graph with
named sides, planar or not, the value of `Ψ` is `∏_v c_{deg v}` times the value of `𝒲_odd`
with the weights `g` times the value of `𝒲` with the weights `f`. (b) `Ψ` has finite type if
and only if `𝒲` has. (c) For a planar bipartite graph with named sides, the value of `Ψ` is
computed in polynomial time with one call to an oracle for `𝒲`, on the same graph. -/
theorem theorem_11_1_printed (scaleOne : T.scale = 1) {N : ℕ} (hN : T.IsPeriod N)
    {oddPeriod t : ℕ} (oddPeriodOdd : Odd oddPeriod) (period : N = oddPeriod * 2 ^ t)
    {m n : ℕ} (χ : Matrix (Fin m) (Fin m) Qbar) (Cm : Matrix (Fin n) (Fin n) Qbar)
    (row column : Fin T.order ≃ Fin m × Fin n) {G : Type} [CommGroup G] [Fintype G]
    (oddRows : Fin m ≃ G) (oddColumns : Fin m ≃ (G →* ℂˣ)) (oddG : Odd (Nat.card G))
    (read : ∀ i j, SymPlGH.Bridge.qbarComplexEmbedding (χ i j) = (oddColumns j (oddRows i) : ℂ))
    (hadC : IsButsonHadamard Cm) (innerRoots : ∀ i j, Cm i j ^ (2 ^ t : ℕ) = 1)
    (tensor : ∀ i j, T.core i j = χ (row i).1 (column j).1 * Cm (row i).2 (column j).2)
    (c c' : ℕ → Qbar) (g g' : ℕ → Fin m → Qbar) (f : Fin 2 → ℕ → Fin n → Qbar)
    (left : ∀ d a b, T.sideMoment 0 (row.symm (a, b)) d = c d * g d a * f 0 d b)
    (right : ∀ d a b, T.sideMoment 1 (column.symm (a, b)) d = c' d * g' d a * f 1 d b)
    (gq : ∀ d, IsQuadraticMark (fun a : Additive G =>
      SymPlGH.Bridge.qbarComplexEmbedding (g d (oddRows.symm a.toMul))))
    (gq' : ∀ d, IsQuadraticMark (fun b : Additive (G →* ℂˣ) =>
      SymPlGH.Bridge.qbarComplexEmbedding (g' d (oddColumns.symm b.toMul))))
    (froot : ∀ s d x, f s d x = 0 ∨ f s d x ^ (2 ^ t : ℕ) = 1)
    (zeroL : ∀ d, (∀ i, T.sideMoment 0 i d = 0) → ∀ x, f 0 d x = 0)
    (zeroR : ∀ d, (∀ i, T.sideMoment 1 i d = 0) → ∀ x, f 1 d x = 0) :
    (∀ {V E : Type} [Fintype V] [Fintype E] (Gr : MultiGraph (Fin 0 ⊕ V) E)
        (sort : Fin 0 ⊕ V → Fin 2),
      blockGadgetValue (Matrix.of Ψ) Gr sort Fin.elim0 =
        (∏ v, if sort (.inr v) = 0 then c (vertexDegree Gr (.inr v))
          else c' (vertexDegree Gr (.inr v))) *
          instanceValue χ Gr sort (fun v =>
            if sort (.inr v) = 0 then g (vertexDegree Gr (.inr v))
            else g' (vertexDegree Gr (.inr v))) *
          instanceValue Cm Gr sort (fun v =>
            if sort (.inr v) = 0 then f 0 (vertexDegree Gr (.inr v))
            else f 1 (vertexDegree Gr (.inr v)))) ∧
    (FiniteTypeBlock (Matrix.of Ψ) ↔
      (twoPart Cm (T.twoExp_pos hN oddPeriodOdd period) hadC innerRoots f froot).FiniteType) ∧
    (∃ (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
      (Cf : Matrix (Fin n) (Fin n) F.K) (fK : Fin 2 → Fin N → Fin n → F.K),
      (∀ x y, F.intoQbar (B x y) = Ψ x y) ∧ (∀ a b, F.intoQbar (Cf a b) = Cm a b) ∧
      (∀ s d x, F.intoQbar (fK s d x) = f s d x) ∧
      ∃ Q : StructuredFiniteQuery publicInputBits (residueInputBits (twoPartPalette F Cf fK t))
          (ValueBits F) (ValueBits F) (bareValue (unmarkedPresentation F B))
          (residueValue (twoPartPalette F Cf fK t)),
        ∀ input, ∃ w, Q.queries input = [w] ∧
          w.val = degreeMarksInput (twoPartPresentation F Cf fK) hN.pos List.length_ofFn
            List.length_ofFn input) :=
  ⟨fun Gr sort => T.value_factor scaleOne χ Cm row column tensor c c' g g' (f 0) (f 1) left right
      Gr sort,
    T.theorem_11_1_b hN oddPeriodOdd period χ Cm row column oddRows oddColumns oddG read hadC
      innerRoots tensor c c' g g' f left right gq gq' froot zeroL zeroR,
    T.twoPart_query scaleOne hN period χ Cm row column oddRows oddColumns read tensor c c' g g' f
      left right gq gq'⟩

end TwinnedHadamardBlock

/-- **Lemma 11.3** (quadratic type gives torsion). (i) In the setting of Theorem 11.1 (the moment laws and
the quadratic odd parts), the value of every gadget of `𝒲_odd` is torsion. (ii) For a weighted
Hadamard matrix of quadratic type on a finite abelian group of exponent `k`, closed or not,
the value of every gadget with sides, plane or not, is of the form (Q), any two of its nonzero
entries differ by a root of unity of order dividing `2k`, and the matrix has finite type; the
first and the third assertion hold for every matrix on `Ξ × Ξ'` of absolute value one that
is a character in each variable. (iii) For `Φ` of the form (Q) on `Ξ × Ξ` (every
`c w(u) w(v) β(u, v)` is one), the values of the multigraphs with terminals whose inner
vertices carry weights of the form (Q) are of the form (Q), with nonzero entries differing by
roots of unity of order dividing `2k`, lie at each number of terminals on finitely many lines,
and `Φ` has finite type; and the same with twins. -/
theorem lemma_11_3_printed_core {F : ExactFieldPresentation} {l r q m n : ℕ}
    {D : TwinPhaseCompletionData F l r q q}
    {L : TwoPrimaryMarkLift (m := m) (n := n) D.normalizedCompletedPresentation
      D.normalizedCompletedPalette}
    {A : Matrix (Fin m) (Fin m) F.K} {row column : Fin q ≃ Fin m × Fin n} {oddPeriod t : ℕ}
    {G₀ : Type} [CommGroup G₀] {oddRows : Fin m ≃ G₀} {oddColumns : Fin m ≃ (G₀ →* ℂˣ)}
    [Fintype G₀] [Fintype (G₀ →* ℂˣ)]
    (two : L.period.twoExponent = t) (oddEq : L.period.oddPart = oddPeriod)
    (laws : D.MomentLaws row column oddRows oddColumns oddPeriod t)
    (quadraticLeft : ∀ (d : ℕ) (b : Fin n), SymPlGH.Core.GroupCopyEasyMark (fun a : Additive G₀ =>
      F.complexEmbedding (D.normalizedMomentAt false d (row.symm (oddRows.symm a.toMul, b))) ^ (2 ^ t)))
    (quadraticRight : ∀ (d : ℕ) (b : Fin n),
      SymPlGH.Core.GroupCopyEasyMark (fun a : Additive (G₀ →* ℂˣ) =>
        F.complexEmbedding (D.normalizedMomentAt true d
          (column.symm (oddColumns.symm a.toMul, b))) ^ (2 ^ t)))
    (read : ∀ a b, F.complexEmbedding (A a b) = (oddColumns b (oddRows a) : ℂ)) :
    (∀ {n' : ℕ} {word : Fin n' → Bool}
        (G : ResidueBoundaryGadget D.normalizedCompletedPalette word)
        {I : Type} (φ : I → (Fin n' → Fin m ⊕ Fin m)), (∀ i j, shoreSide (φ i j) = word j) →
      SymPlGH.HasTorsionRatios
        (fun i => Decision.Primary.oddValue D L A row column oddPeriod t G (φ i))) ∧
    (∀ {A' : Type u} [AddCommGroup A'] [Fintype A'] [DecidableEq A'],
      (∀ (W : OpenWeightedHadamard A' (AddChar A' ℂ)), IsQuadraticTypeOpen W →
        (∀ {p q p' q' : ℕ} (occL : Fin p' → Fin p) (occR : Fin q' → Fin q)
          {T : (Fin p → A') × (Fin q → AddChar A' ℂ) → ℂ}, T ∈ openGadgetValues W p q →
            IsQuadraticMark (identifySlots occL occR T) ∧
            ∀ xy xy', identifySlots occL occR T xy ≠ 0 → identifySlots occL occR T xy' ≠ 0 →
              (identifySlots occL occR T xy / identifySlots occL occR T xy') ^
                (2 * AddMonoid.exponent A') = 1) ∧ W.FiniteType) ∧
      ∀ {B : Type v} [AddCommGroup B] [Fintype B] [DecidableEq B]
        (W : OpenWeightedHadamard A' B) (e : A' → B → ℂ), IsUnitBichar e → W.matrix = Matrix.of e →
        (∀ r f, f ∈ W.left r → IsQuadraticMark f) → (∀ r f, f ∈ W.right r → IsQuadraticMark f) →
        (∀ {p q p' q' : ℕ} (occL : Fin p' → Fin p) (occR : Fin q' → Fin q)
          {T : (Fin p → A') × (Fin q → B) → ℂ}, T ∈ openGadgetValues W p q →
            IsQuadraticMark (identifySlots occL occR T)) ∧ W.FiniteType) ∧
    (∀ {Γ : Type} [AddCommGroup Γ] [Fintype Γ],
      (∀ {β : Γ → Γ → ℂ}, IsUnitBichar β → ∀ {w : Γ → ℂ}, IsQuadraticMark w → ∀ c : ℂ,
        IsQuadraticMark (fun u : Γ × Γ => c * w u.1 * w u.2 * β u.1 u.2)) ∧
      (∀ {M : Γ → Γ → ℂ}, IsQuadraticMark (fun u : Γ × Γ => M u.1 u.2) →
        ∀ {W : Set (Γ → ℂ)}, (∀ f ∈ W, IsQuadraticMark f) →
        (∀ {n m : ℕ} (occ : Fin n → Fin m) {T : (Fin m → Γ) → ℂ},
          T ∈ weightedGadgetValuesAll M W m →
          IsQuadraticMark (identifyTerminals occ T) ∧
            ∀ x x', identifyTerminals occ T x ≠ 0 → identifyTerminals occ T x' ≠ 0 →
              (identifyTerminals occ T x / identifyTerminals occ T x') ^
                (2 * AddMonoid.exponent Γ) = 1) ∧
        (∀ (n m : ℕ) (occ : Fin n → Fin m),
          ((fun T => Submodule.span ℂ {T}) ''
            (identifyTerminals occ '' weightedGadgetValuesAll M W m)).Finite) ∧
        FiniteType (M : Matrix Γ Γ ℂ)) ∧
      ∀ {C : Type} [Fintype C] {a : C → Γ} {θ : C → ℂ}, (∀ y, ∃ k : ℕ, 0 < k ∧ θ y ^ k = 1) →
        ∀ {β : Γ → Γ → ℂ}, IsUnitBichar β → (∀ d, IsQuadraticMark (twinMoment a θ d)) →
        ∀ c : ℂ,
        (∀ (n m : ℕ) (occ : Fin n → Fin m),
          ((fun T => Submodule.span ℂ {T}) '' (identifyTerminals occ ''
            weightedGadgetValuesAll (fun y z => c * θ y * θ z * β (a y) (a z))
              {f | ∃ w : Γ → ℂ, IsQuadraticMark w ∧ f = w ∘ a} m)).Finite) ∧
        FiniteType (Matrix.of fun y z => c * θ y * θ z * β (a y) (a z))) := by
  refine ⟨fun G I φ typed => Decision.Primary.oddValue_hasTorsionRatios (A := A) two oddEq laws
      quadraticLeft quadraticRight read G φ typed, ?_, ?_⟩
  · intro A' _ _ _
    exact quadraticType_open
  intro Γ _ _
  refine ⟨?_, ?_, ?_⟩
  · intro β hβ w hw c
    exact isQuadraticMark_scale_phase_bichar hβ hw c
  · intro M hM W hW
    exact ⟨fun occ _ hT => weightedGadgetValue_torsion hM hW occ hT,
      fun n m occ => finite_lines_weightedGadgetValuesAll hM hW n m occ,
      finiteType_of_isQuadraticMark hM⟩
  · intro C _ a θ hθ β hβ hμ c
    exact lemma_11_quadType_iii_twins_printed hθ hβ hμ c

/-- **Lemma 11.5** (lifting one occurrence at a time). Every gadget `G` of `𝒲` (unweighted terminals) is realised in
`Ψ`: the gadget `assemble D G` of `Ψ` has the same terminals, and with the number
`s = scale D G ≠ 0`, at all colours of the terminals its value is `s` times the product of the
phases of the terminal colours to the powers of their degrees (`diagonal D G`) times the value
of `G` at the coordinates of the classes of the colours. -/
theorem lemma_11_5_printed_core {q m n arity : ℕ} {P : TwoSorted.Presentation q q}
    {R : ResiduePalette P} {word : Fin arity → Bool}
    (D : TwoPrimaryMarkLift (m := m) (n := n) P R) (positive : 0 < q)
    (G : ResidueBoundaryGadget D.inducedGrading word) (unmarked : G.UnmarkedTerminals) :
    (TwoPrimaryMarkLift.Open.scale D G : P.field.K) ≠ 0 ∧
    ∀ colour : Fin arity → Fin q ⊕ Fin q,
      (TwoPrimaryMarkLift.Open.assemble D G).tensor colour =
        Mul.mul (α := P.field.K) ((TwoPrimaryMarkLift.Open.scale D G : P.field.K) *
            TwoPrimaryMarkLift.Open.diagonal D G colour)
          (G.tensor (TwoPrimaryMarkLift.Open.quotientColour D ∘ colour)) := by
  refine ⟨fun zero => ?_, fun colour => TwoPrimaryMarkLift.Open.assemble_tensor D G unmarked colour⟩
  have z : ((TwoPrimaryMarkLift.Open.scale D G : ℕ) : ℂ) = 0 := by
    simpa only [map_natCast, map_zero] using congrArg P.field.complexEmbedding zero
  exact Nat.cast_ne_zero.mpr (TwoPrimaryMarkLift.Open.scale_pos D G positive).ne' z

/-- **Corollary 11.6** (a bipartite twinned Hadamard matrix of finite type is in FP). If a bipartite twinned Hadamard matrix `B` (a
sorted sheet over an exact field) has finite type, then the bipartite problem of `B`, and with
it the problem `Pl-GH(bip(B))`, is in FP. -/
theorem corollary_11_6_printed {l r : ℕ} (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
    (sheet : (Assembly.EdgeProblem.sorted F B).IsSheet)
    (finite : (Assembly.EdgeProblem.sorted F B).FRT) :
    HasBarePolynomialTimeAlgorithm (unmarkedPresentation F B) ∧
      GHStatement.HasPolynomialTimeAlgorithm (bipartiteDouble F B) := by
  have h : GHStatement.HasPolynomialTimeAlgorithm (bipartiteDouble F B) := by
    rw [bipartiteDouble_eq_symmetricBlockPresentation]
    exact FiniteType.fp_of_sheet_frt sheet finite
  exact ⟨hasBarePolynomialTimeAlgorithm_of_bipartiteDouble F B h, h⟩

end SymPlGH.Paper
