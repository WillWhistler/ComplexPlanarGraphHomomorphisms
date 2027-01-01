module

public import SymPlGH.Paper.Witnesses.PinnedAssemblyOrdinary
public import SymPlGH.Paper.Witnesses.PinnedRecode
public import SymPlGH.Paper.Witnesses.RankOneProgram
public import SymPlGH.Paper.Witnesses.FormulaFieldConstants

/-!
# Computing formula (5) with pins in polynomial time, ordinary mode

The closed form of `ordinary_pinnedValue_closedForm` is computed in polynomial
time on `pinnedBits`, given polynomial-time pinned evaluation of the zero
sheet and of the pinned Ising sums:

* `fp_pinnedRecord`: the multigraph code and the pins are read from the input;
* `fp_pinVertexProduct`: the edge scalar and the product of the vertex factors,
  with the local factor an exponential polynomial in the degree;
* the zero sheet on the input with recoloured pins (`fp_mapPins`), mapped into
  the common field;
* the product of the pinned Ising sums.

`pinnedOneFaceEvaluation_ordinary`: pinned one-face evaluation of the block
from pinned one-face evaluation of the zero sheet and of the Ising sums.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure SymPlGH.Structure.Grid
open SymPlGH.Assembly SymPlGH.Core SymPlGH.Problem SymPlGH.Paper.Formula
open PlanarHom.Complexity PlanarHom.Complexity.PairProjectionMachines SymPlGH.Bridge
open scoped BigOperators

/-! ### Reading the graph and the pins -/

theorem fp_pinnedRecord {q : ℕ} :
    FP (pinnedBits q) (MixedCode.encoding.prod pinPairBits.list)
      (fun input : PinnedFaceInput q => (input.graph.toPlanarHomMixedCode, input.pinPairs)) := by
  have h := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    ⟨AlphabetDecodeMachine.unbitizeInputWitness recordWord recordWord_injective⟩
    pinnedRecord_parse_polytime
  refine tm2_pullback h PinnedFaceInput.record (fun input => ?_) (fun input => rfl)
  change SymPlGH.Bridge.encodeAlphabetWord (encodePinnedFaceInput input) =
    SymPlGH.Bridge.encodeAlphabetWord (recordWord input.record)
  rw [encodePinnedFaceInput_eq_record]

/-! ### The vertex factors -/

section Vertex

variable {K : Type} [Field K] [Algebra ℚ K] {dimension q : ℕ}

omit [Algebra ℚ K] in
theorem pinVertexFactor_eq_rankOne (ratio : Fin q → K) (R : ℕ → K) (d : ℕ) (cs : List ℕ) :
    pinVertexFactor ratio R d cs =
      rankOneVertexFactor ratio d cs + (cs.map fun _ => (0 : K)).prod * (R d - ∑ x, ratio x ^ d) :=
  rfl

/-- The vertex factor is computed in polynomial time from the unary degree
and the prescribed colours, for a local factor given as an exponential
polynomial. -/
theorem fp_pinVertexFactor (basis : Module.Basis (Fin dimension) ℚ K) (ratio : Fin q → K)
    {τ : Type} [Fintype τ] [DecidableEq τ] (a β : τ → K) :
    FP (BitEncoding.unaryNat.prod BitEncoding.nat.list) (numberFieldEncoding basis)
      (fun p => pinVertexFactor ratio (fun d => ∑ i, a i * β i ^ d) p.1 p.2) := by
  classical
  let E := BitEncoding.unaryNat.prod BitEncoding.nat.list
  have hrank := fp_rankOneVertexFactor basis ratio
  have hempty : FP E (numberFieldEncoding basis) (fun p => (p.2.map fun _ => (0 : K)).prod) :=
    ((fp_snd BitEncoding.unaryNat BitEncoding.nat.list).comp
      (PlanarHom.ListMapMachines.fp_map BitEncoding.nat (numberFieldEncoding basis) _
        (fp_const BitEncoding.nat (numberFieldEncoding basis) (0 : K)))).comp
      (PlanarHom.MaterializedFieldListMachines.fp_product basis)
  have hR : FP E (numberFieldEncoding basis) (fun p => ∑ i ∈ Finset.univ, a i * β i ^ p.1) :=
    fp_finsetSum basis E Finset.univ _ fun i _ =>
      (((fp_const E (numberFieldEncoding basis) (a i)).pair
        ((fp_fst BitEncoding.unaryNat BitEncoding.nat.list).comp
          (PlanarHom.FixedPowerMachines.fp_power basis (β i)))).comp
        (PlanarHom.FixedFieldArithmetic.fp_multiplication basis))
  have hS : FP E (numberFieldEncoding basis) (fun p => ∑ x ∈ Finset.univ, ratio x ^ p.1) :=
    fp_finsetSum basis E Finset.univ _ fun x _ =>
      (fp_fst BitEncoding.unaryNat BitEncoding.nat.list).comp
        (PlanarHom.FixedPowerMachines.fp_power basis (ratio x))
  have hdiff := (hR.pair hS).comp (PlanarHom.FixedFieldArithmetic.fp_subtraction basis)
  have hterm := (hempty.pair hdiff).comp (PlanarHom.FixedFieldArithmetic.fp_multiplication basis)
  exact ((hrank.pair hterm).comp (PlanarHom.FixedFieldArithmetic.fp_addition basis)).congr
    fun p => rfl

/-- The edge scalar and the vertex factors on the multigraph code and the
pins. -/
def pinVertexForm (c : K) (ratio : Fin q → K) (R : ℕ → K) (data : MixedCode × List (ℕ × ℕ)) : K :=
  c ^ data.1.edges.length *
    ((List.range data.1.vertices).reverse.map fun i =>
      pinVertexFactor ratio R (PlanarHom.GraphDegreeMachines.degree data.1 i)
        (pinColourList data.2 i)).prod

theorem fp_pinVertexForm (basis : Module.Basis (Fin dimension) ℚ K) (c : K) (ratio : Fin q → K)
    {τ : Type} [Fintype τ] [DecidableEq τ] (a β : τ → K) :
    FP (MixedCode.encoding.prod pinPairBits.list) (numberFieldEncoding basis)
      (pinVertexForm c ratio (fun d => ∑ i, a i * β i ^ d)) := by
  have hstep : FP (pinContextBits.prod BitEncoding.nat) (numberFieldEncoding basis)
      (fun p : (List ℕ × List (ℕ × ℕ)) × ℕ =>
        pinVertexFactor ratio (fun d => ∑ i, a i * β i ^ d)
          ((p.1.1.filter fun x => decide (x = p.2)).length) (pinColours p.1.2 p.2)) :=
    (fp_degreeAt.pair fp_coloursAt).comp (fp_pinVertexFactor basis ratio a β)
  have hlist := (fp_pinContext.pair fp_vertexRange).comp
    (PlanarHom.ListContextMachines.fp_mapWithContext pinContextBits BitEncoding.nat
      (numberFieldEncoding basis) _ hstep)
  exact (fp_edgePower_mul basis c
    (hlist.comp (PlanarHom.MaterializedFieldListMachines.fp_product basis))).congr fun data => rfl

omit [Algebra ℚ K] in
/-- The vertex form on the data read from a pinned input is the edge scalar
to the number of edges times the product of the vertex factors. -/
theorem pinVertexForm_record (c : K) (ratio : Fin q → K) (R : ℕ → K) (input : PinnedFaceInput q) :
    pinVertexForm c ratio R (input.graph.toPlanarHomMixedCode, input.pinPairs) =
      c ^ input.graph.edges.length *
        ∏ w : Fin input.graph.vertices, pinVertexFactor ratio R
          ((input.graph.toGraph input.valid).degree w) (pinColourList input.pinPairs w.val) := by
  unfold pinVertexForm
  rw [prod_map_range_reverse, toPlanarHomMixedCode_edges_length]
  congr 1
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [publicDegree_eq_mixedDegree input.graph input.valid w]

end Vertex


/-! ### Pinned one-face evaluation of an ordinary block -/

section Assembly

variable {U : Type} [CommGroup U] {π : U →* ℚˣ} {γ : U →* ℂˣ}

/-- **Pinned one-face evaluation of an ordinary block from its zero sheet.**
At the data of `ordinary_pinnedValue_closedForm`, with the local factor an
exponential polynomial in `L` and a periodic character family, pinned one-face
evaluation of the zero sheet and of the pinned Ising sums gives pinned
one-face evaluation of the block. -/
theorem pinnedOneFaceEvaluation_ordinary {q : ℕ} (P : Presentation q) (I : OrdinaryLift.Input q)
    (G : GridPresentation (EdgeProblem.ordinary I.lift).entry) (ordinary : G.IsOrdinary)
    (inj : Function.Injective π) (pos : ∀ u, 0 < ((π u : ℚˣ) : ℚ))
    (hco : ∀ x y, IsPurified π (I.A x y) ∧
      transport π γ (I.A x y) = P.field.complexEmbedding (P.interaction.table x y))
    (p : Fin q → {y : Fin (EdgeProblem.ordinary I.lift).rows // G.leftWord y = fun _ => false})
    (hp : ∀ x, G.leftCore (p x).1 = G.leftCore (Function.surjInv I.E_surjective x))
    (b : ℕ → G.Axis → Bool) (N : ℕ) (hN : 0 < N) (hper : ∀ d, b d = b (d % N))
    (hb : ∀ a s d, classMoment G.leftCore G.leftWord G.leftPhase a s d =
      classMoment G.leftCore G.leftWord G.leftPhase a (fun _ => false) d * wordSign (b d) s)
    (L : ExactFieldPresentation) (e : P.field.K →+* L.K)
    (e₀ : (ordinaryZeroSheet I.lift G).field.K →+* L.K) (scalar : L.K) (coupling : G.Axis → L.K)
    (gauge : Fin (EdgeProblem.ordinary I.lift).rows → L.K) (phase : Fin q → L.K) (R : ℕ → L.K)
    (he : ∀ x, L.complexEmbedding (e x) = P.field.complexEmbedding x)
    (he₀ : ∀ x, L.complexEmbedding (e₀ x) = (ordinaryZeroSheet I.lift G).field.complexEmbedding x)
    (hscalar : L.complexEmbedding scalar = transport π γ G.scale / G.scale)
    (hcoupling : ∀ ν, L.complexEmbedding (coupling ν) = transport π γ (G.axis ν))
    (hgauge : ∀ y, L.complexEmbedding (gauge y) = G.leftPhase y)
    (hphase : ∀ x, L.complexEmbedding (phase x) =
      G.leftPhase (Function.surjInv I.E_surjective x) * (transport π γ (I.w x))⁻¹)
    (hR : ∀ d, L.complexEmbedding (R d) = ordinaryFactor π γ I d)
    {τ : Type} [Fintype τ] (a β : τ → L.K) (hRexp : ∀ d, R d = ∑ i, a i * β i ^ d)
    (sheet : PinnedSheetEvaluation (.ordinary (ordinaryZeroSheet I.lift G)))
    (ising : PinnedIsingOneFace) :
    PinnedOneFaceEvaluation P := by
  classical
  rw [pinnedOneFaceEvaluation_iff_fp]
  let basisL := L.planarHomBasis
  let ι := Function.surjInv I.E_surjective
  let ratio : Fin q → L.K := fun x => phase x / gauge (p x).1
  have hRfun : R = fun d => ∑ i, a i * β i ^ d := funext hRexp
  -- the vertex form
  have hvert : FP (pinnedBits q) (numberFieldEncoding basisL) (fun input : PinnedFaceInput q =>
      scalar ^ input.graph.edges.length *
        ∏ w : Fin input.graph.vertices, pinVertexFactor ratio R
          ((input.graph.toGraph input.valid).degree w) (pinColourList input.pinPairs w.val)) := by
    refine (fp_pinnedRecord.comp (fp_pinVertexForm basisL scalar ratio a β)).congr fun input => ?_
    simp only [Function.comp_apply]
    rw [← hRfun, pinVertexForm_record]
  -- the zero sheet
  have hsheet : FP (pinnedBits q) (numberFieldEncoding basisL) (fun input : PinnedFaceInput q =>
      e₀ (pinnedValue (ordinaryZeroSheet I.lift G)
        (input.mapPins fun x => (zeroRowsEquiv I.lift G).symm (p x)))) :=
    ((fp_mapPins fun x => (zeroRowsEquiv I.lift G).symm (p x)).comp
      (fp_of_hasPolynomialTimeAlgorithm _ sheet)).comp
      (PlanarHom.FixedFieldEncodingTransport.fp_fieldEmbedding _ basisL e₀.toRatAlgHom)
  -- the pinned Ising sums
  let eA := Fintype.equivFin G.Axis
  have hising : FP (pinnedBits q) (numberFieldEncoding basisL) (fun input : PinnedFaceInput q =>
      ∏ ν, pinnedSiteIsingSum (input.graph.toGraph input.valid) (coupling ν)
        (fun v => b ((input.graph.toGraph input.valid).degree v) ν)
        (fun v => (pinOfList input.pins v).map fun x => G.leftWord (ι x) ν)) := by
    have h := fp_of_hasPolynomialTimeAlgorithm L (ising L (fun j => coupling (eA.symm j))
      (fun d j => b d (eA.symm j)) N hN (fun d => by rw [hper d])
      (fun x j => G.leftWord (ι x) (eA.symm j)))
    refine h.congr fun input => ?_
    unfold pinnedIsingProduct
    exact Fintype.prod_equiv eA.symm _ _ fun j => rfl
  have hclosed := (((hvert.pair hsheet).comp
      (PlanarHom.FixedFieldArithmetic.fp_multiplication basisL)).pair
    hising).comp (PlanarHom.FixedFieldArithmetic.fp_multiplication basisL)
  obtain ⟨r, hr, hfpr⟩ := PlanarHom.FixedFieldEncodingTransport.exists_fp_leftInverse
    P.field.planarHomBasis basisL e.toRatAlgHom.toLinearMap e.injective
  refine (hclosed.comp hfpr).congr fun input => ?_
  have hc := ordinary_pinnedValue_closedForm P I G ordinary inj pos hco p hp b hb L e e₀ scalar
    coupling gauge phase R he he₀ hscalar hcoupling hgauge hphase hR input
  exact (congrArg r hc).symm.trans (hr _)

end Assembly


/-! ### The statement for ordinary blocks -/

/-- **`OrdinaryBlockPinnedEvaluation` from pinned Ising sums on one face.** -/
theorem ordinaryBlockPinnedEvaluation_of_ising (ising : PinnedIsingOneFace) :
    OrdinaryBlockPinnedEvaluation := by
  intro q P hq zeroFree
  classical
  obtain ⟨pure, hpure, _, _⟩ := exists_primePurifiedExactPresentation P
  let P' := primePurifiedExactPresentation P pure
  let queries := primePurificationPublicQueries P pure hpure
  obtain ⟨J, hJ, γ, hco⟩ := exists_purifiedCoordinates P pure hpure zeroFree
  have zf : (EdgeProblem.ordinary P').ZeroFree := fun i j =>
    (map_ne_zero _).mpr ((primePurifiedExact_zero_iff P pure hpure i j).not.mp (zeroFree i j))
  have sp : (EdgeProblem.ordinary P').Specialized := by
    intro i j
    obtain ⟨ζ, hζ, u, hu⟩ := (hco i j).1
    exact ⟨ζ, ((finiteRationalPrimeCharacter J u : ℚˣ) : ℚ), hζ,
      finiteRationalPrimeCharacter_pos J u, hu⟩
  refine ⟨P', zf, sp,
    Transfers.of_queries (S := .ordinary P) (T := .ordinary P') queries.1 queries.2,
    fun pass k power G ordinary sheet => ?_⟩
  let I : OrdinaryLift.Input q := ⟨P', hq, zf, sp, pass.2, k, power⟩
  have inj := finiteRationalPrimeCharacter_injective J
  have pos := finiteRationalPrimeCharacter_pos J
  obtain ⟨L, e, e₀, scalar, coupling, gauge, phase, R, he, he₀, hscalar, hcoupling, hgauge, hphase,
    hR, ⟨τ, hτ, a, β, hRexp⟩, -⟩ := ordinary_formulaField (γ := γ) I G inj pos P.field
      (ordinaryZeroSheet I.lift G).field P.interaction.table hco
  obtain ⟨N, b, hN, hper, hb⟩ := exists_periodicCharacter G
  have hp : ∀ x, ∃ y : {y : Fin (EdgeProblem.ordinary I.lift).rows // G.leftWord y =
      fun _ => false},
      G.leftCore y.1 = G.leftCore (Function.surjInv I.E_surjective x) := fun x => by
    obtain ⟨y, hy, hw⟩ := G.left_onto (G.leftCore (Function.surjInv I.E_surjective x)) fun _ =>
        false
    exact ⟨⟨y, hw⟩, hy⟩
  choose p hp using hp
  exact pinnedOneFaceEvaluation_ordinary P I G ordinary inj pos hco p hp b N hN hper hb L e e₀
      scalar
    coupling gauge phase R he he₀ hscalar hcoupling hgauge hphase hR a β hRexp sheet ising

end SymPlGH.Paper.Witnesses
