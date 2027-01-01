/-
Adapted from `planar-homomorphisms-lean/PlanarHom/TypedContextualGadgetReductionX.lean`
and `TypedContextualGadgetClosure.lean`, commit
`9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/
module

public import SymPlGH.Problem.Source.SourceTypedGadgetAppendBatch
public import SymPlGH.Problem.Source.SourceCostedTypedContextualAvailability
public import SymPlGH.Problem.Source.SourceCostedTypedSideAccess
public import PlanarHom.TypedContextualGadgetReductionX
public import PlanarHom.ContextualGadgetClosure
public import PlanarHom.AlgebraicClosedMatrixFamily

/-! Costed same-side gadget closure through certified typed APPEND queries.
Endpoint domains, companion labels and exact generated fields remain explicit. -/

@[expose] public section

noncomputable section
open Classical
namespace PlanarHom.TypedBipartiteContext
open PlanarHom.AlgebraicProductInterpolation
open PlanarHom.AlgebraicProductInterpolation.RealLanguage
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains
open PlanarHom.FiniteLanguageAliases
open PlanarHom.TypedGadgetAppend
open PlanarHom.TypedBipartiteSpectral
open SymPlGH.Reduction.Exact
open PlanarHom.ClosedMatrixFamily
variable {x y bt ut p e : ℕ}

/-- The X-restricted coloured gadget is appended in the canonical real
language by an exact typed planar batch. -/
def xColoredAppendFinStructuredFiniteQuery
    (L : RealLanguage (x+y) bt ut)
    (B : Fin bt → Fin 2 → Fin 2 → Prop)
    (T : Fin ut → Fin 2 → Prop)
    (hunit : ∀ i, L.weights i = 1)
    (G : TwoTerminal (Fin p) (Fin e))
    (label : Fin e → Fin bt)
    (hG : TwoTerminal.PlanarEdgeGadget G)
    (hlabel : ∀ k, B (label k) = sameX) :
    StructuredFiniteQuery
      (typedSourceEncoding (appendOne B sameX) T)
      (typedSourceEncoding B T)
      (typedFieldEncoding
        (L.appendBinary (zeroExtendFin (xColoredGadgetMatrix L G label))
          (zeroExtendFin_algebraic _
            (xColoredGadgetMatrix_algebraic L G label))))
      (typedFieldEncoding L)
      (typedSourceValue
        (L.appendBinary (zeroExtendFin (xColoredGadgetMatrix L G label))
          (zeroExtendFin_algebraic _
            (xColoredGadgetMatrix_algebraic L G label)))
        (domains x y) (appendOne B sameX) T)
      (typedSourceValue L (domains x y) B T) := by
  apply coloredAppendRealizationStructuredFiniteQuery
    L (domains x y) B T hunit
    G label (fun _ => 0) hG sameX 0
    (fun a b hab k => by
      obtain ⟨rfl, rfl⟩ := hab
      rw [hlabel k, extend_X_tag, extend_X_tag]
      exact ⟨rfl, rfl⟩)
    _ _ (zeroExtendFin (xColoredGadgetMatrixK L G label))
  · intro i j
    rw [zeroExtendFin_coe]
    congr 2
    funext a b
    exact xColoredGadgetMatrixK_coe L G label a b
  · intro a b hab i hi j hj
    obtain ⟨rfl, rfl⟩ := hab
    obtain ⟨i, rfl⟩ := hi
    obtain ⟨j, rfl⟩ := hj
    change coloredDomainInteraction G label (fun _ => 0)
      L.matricesK (domains x y) (leftEmbedding i) (leftEmbedding j) =
        zeroExtendFin (xColoredGadgetMatrixK L G label)
          (leftEmbedding i) (leftEmbedding j)
    have hX := coloredDomainInteraction_X G label L.matricesK i j
    rw [hX, zeroExtendFin_left]
    rfl


/-- Reindex arbitrary finite private and edge types into the fixed
Fin-coded template compiler without changing the coloured signature. -/
def xColoredAppendStructuredFiniteQuery
    {J E : Type} [Fintype J] [Fintype E]
    (L : RealLanguage (x+y) bt ut)
    (B : Fin bt → Fin 2 → Fin 2 → Prop)
    (T : Fin ut → Fin 2 → Prop)
    (hunit : ∀ i, L.weights i = 1)
    (G : TwoTerminal J E)
    (label : E → Fin bt)
    (hG : TwoTerminal.PlanarEdgeGadget G)
    (hlabel : ∀ k, B (label k) = sameX) :
    StructuredFiniteQuery
      (typedSourceEncoding (appendOne B sameX) T)
      (typedSourceEncoding B T)
      (typedFieldEncoding
        (L.appendBinary (zeroExtendFin (xColoredGadgetMatrix L G label))
          (zeroExtendFin_algebraic _
            (xColoredGadgetMatrix_algebraic L G label))))
      (typedFieldEncoding L)
      (typedSourceValue
        (L.appendBinary (zeroExtendFin (xColoredGadgetMatrix L G label))
          (zeroExtendFin_algebraic _
            (xColoredGadgetMatrix_algebraic L G label)))
        (domains x y) (appendOne B sameX) T)
      (typedSourceValue L (domains x y) B T) := by
  let G' := G.reindexInternal (Fintype.equivFin J) (Fintype.equivFin E)
  let label' := fun k => label ((Fintype.equivFin E).symm k)
  have hp : TwoTerminal.PlanarEdgeGadget G' :=
    TwoTerminal.reindexInternal_planar G _ _ hG
  have he : xColoredGadgetMatrix L G' label' =
      xColoredGadgetMatrix L G label :=
    TwoTerminal.coloredSignature_reindexInternal G _ _
      (fun k => xBlock L.matrices (label k)) (fun _ => 1)
  have r := xColoredAppendFinStructuredFiniteQuery
    L B T hunit G' label' hp
    (fun k => hlabel ((Fintype.equivFin E).symm k))
  have hL := L.appendBinary_congr _ _
    (zeroExtendFin_algebraic _
      (xColoredGadgetMatrix_algebraic L G' label'))
    (zeroExtendFin_algebraic _
      (xColoredGadgetMatrix_algebraic L G label))
    (congrArg zeroExtendFin he)
  rw [hL] at r
  exact r

/-- Costed contextual availability is closed under a fixed finite-colour
planar two-terminal edge gadget whose edge matrices are available on X. -/
theorem costed_xFamily_colored_gadget
    {s n : ℕ} {J E : Type} [Fintype J] [Fintype E]
    (F : Fin s → Matrix (Fin (x+y)) (Fin (x+y)) ℝ)
    (FB : Fin s → Fin 2 → Fin 2 → Prop)
    (A : Fin n → Matrix (Fin x) (Fin x) ℝ)
    (hA : ∀ l, CostedTypedContextuallyAvailable (domains x y) F FB
      (zeroExtendFin (y:=y) (A l)) sameX)
    (G : TwoTerminal J E)
    (label : E → Fin n)
    (hG : TwoTerminal.PlanarEdgeGadget G) :
    CostedTypedContextuallyAvailable (domains x y) F FB
      (zeroExtendFin (y:=y)
        (TwoTerminal.coloredSignature G (fun k => A (label k)) (fun _ => 1)))
      sameX := by
  let L₀ := unitLanguage A (fun l =>
    TypedSideSourceAccess.costed_xFamily_algebraic F FB (A l) (hA l))
  have halg := L₀.coloredGadgetMatrix_algebraic G label
  apply costed_typed_contextual_operation (domains x y) F FB
    (fun l => zeroExtendFin (A l)) (fun _ => sameX) hA
    (zeroExtendFin
      (TwoTerminal.coloredSignature G (fun k => A (label k)) (fun _ => 1)))
    sameX (zeroExtendFin_algebraic _ halg)
  intro bt ut L B T hunit index hindex
  have he : xColoredGadgetMatrix L G (index ∘ label) =
      TwoTerminal.coloredSignature G (fun k => A (label k)) (fun _ => 1) := by
    unfold xColoredGadgetMatrix
    congr 1
    funext k i j
    change L.matrices (index (label k)) (leftEmbedding i) (leftEmbedding j) = _
    rw [(hindex (label k)).1]
    exact zeroExtendFin_left _ i j
  have r := xColoredAppendStructuredFiniteQuery
    L B T hunit G (index ∘ label) hG
    (fun k => (hindex (label k)).2)
  have hL := L.appendBinary_congr _ _
    (zeroExtendFin_algebraic _
      (xColoredGadgetMatrix_algebraic L G (index ∘ label)))
    (zeroExtendFin_algebraic _ halg) (congrArg zeroExtendFin he)
  rw [hL] at r
  exact ⟨r⟩


/-- Hermitian same-side matrices with costed access in every retained typed
context containing the generator palette. -/
def costedXFamily {s : ℕ}
    (F : Fin s → Matrix (Fin (x+y)) (Fin (x+y)) ℝ)
    (FB : Fin s → Fin 2 → Fin 2 → Prop) :
    Set (Matrix (Fin x) (Fin x) ℝ) :=
  {N | N.IsHermitian ∧ CostedTypedContextuallyAvailable
    (domains x y) F FB (zeroExtendFin (y:=y) N) sameX}

/-- A literal same-side generator belongs to the costed family. -/
theorem costedXFamily_generator
    {s : ℕ}
    (F : Fin s → Matrix (Fin (x+y)) (Fin (x+y)) ℝ)
    (FB : Fin s → Fin 2 → Fin 2 → Prop)
    (hF : ∀ l i j, IsAlgebraic ℚ (F l i j))
    (l : Fin s)
    (N : Matrix (Fin x) (Fin x) ℝ)
    (hN : F l = zeroExtendFin (y:=y) N)
    (hB : FB l = sameX)
    (hsym : N.IsHermitian) :
    N ∈ costedXFamily F FB := by
  refine ⟨hsym, ?_⟩
  have hgen := costed_typed_contextual_generator (domains x y) F FB hF l
  simpa only [hN, hB] using hgen

/-- Arbitrary finite coloured planar gadgets preserve the costed
same-side family, with Hermitian symmetry supplied for the output. -/
theorem costedXFamily_colored_gadget
    {s n : ℕ} {J E : Type} [Fintype J] [Fintype E]
    (F : Fin s → Matrix (Fin (x+y)) (Fin (x+y)) ℝ)
    (FB : Fin s → Fin 2 → Fin 2 → Prop)
    (A : Fin n → Matrix (Fin x) (Fin x) ℝ)
    (hA : ∀ l, A l ∈ costedXFamily F FB)
    (G : TwoTerminal J E)
    (label : E → Fin n)
    (hG : TwoTerminal.PlanarEdgeGadget G)
    (hsym : (TwoTerminal.coloredSignature G
      (fun k => A (label k)) (fun _ => 1)).IsHermitian) :
    TwoTerminal.coloredSignature G (fun k => A (label k))
      (fun _ => 1) ∈ costedXFamily F FB :=
  ⟨hsym, costed_xFamily_colored_gadget F FB A (fun l => (hA l).2)
    G label hG⟩

/-- The costed same-side family is closed under every finite planar
coloured edge gadget whose output is Hermitian. -/
theorem costedXFamily_mixedPlanarGadgetClosed
    {s : ℕ}
    (F : Fin s → Matrix (Fin (x+y)) (Fin (x+y)) ℝ)
    (FB : Fin s → Fin 2 → Fin 2 → Prop) :
    MixedPlanarGadgetClosed (costedXFamily F FB) where
  signature_mem J E _ _ G hG W hW hsym := by
    let A : Fin (Fintype.card E) → Matrix (Fin x) (Fin x) ℝ :=
      fun k => W ((Fintype.equivFin E).symm k)
    have hA : ∀ k, A k ∈ costedXFamily F FB := fun k => hW _
    have he : (fun k => A (Fintype.equivFin E k)) = W := by
      funext k
      simp only [A, Equiv.symm_apply_apply]
    have r := costedXFamily_colored_gadget F FB A hA G
      (Fintype.equivFin E) hG (by rw [he]; exact hsym)
    simpa only [he] using r


/-- Two parallel edges multiply the entries of two costedly available
same-side matrices. -/
theorem costedXFamily_parallel
    {s : ℕ}
    (F : Fin s → Matrix (Fin (x+y)) (Fin (x+y)) ℝ)
    (FB : Fin s → Fin 2 → Fin 2 → Prop)
    (H K : Matrix (Fin x) (Fin x) ℝ)
    (hH : H ∈ costedXFamily F FB)
    (hK : K ∈ costedXFamily F FB) :
    (fun i j => H i j * K i j) ∈ costedXFamily F FB := by
  let A : Fin 2 → Matrix (Fin x) (Fin x) ℝ :=
    Fin.cases H (fun _ => K)
  have ha : ∀ l, A l ∈ costedXFamily F FB :=
    Fin.cases hH (fun _ => hK)
  have hs : (show Matrix (Fin x) (Fin x) ℝ from
      fun i j => H i j * K i j).IsHermitian := by
    rw [Matrix.IsHermitian]
    ext i j
    have h₁ := congrFun (congrFun hH.1.eq i) j
    have h₂ := congrFun (congrFun hK.1.eq i) j
    change star (H j i * K j i) = H i j * K i j
    calc
      star (H j i * K j i) = star (H j i) * star (K j i) := by
        simp only [star_mul, mul_comm]
      _ = H i j * K i j := by
        simpa only [Matrix.conjTranspose_apply] using congrArg₂ (· * ·) h₁ h₂
  have r := costedXFamily_colored_gadget F FB A ha
    (TwoTerminal.parallelEdges 2) id
    (TwoTerminal.StripDrawing.parallelEdges_planarEdgeGadget 2)
    (by simpa only [Function.comp_def, id_eq, colored_parallel_pair, A] using hs)
  change (show Matrix (Fin x) (Fin x) ℝ from
    fun i j => H i j * K i j) ∈ costedXFamily F FB
  simpa only [Function.comp_def, id_eq, colored_parallel_pair, A] using r

end PlanarHom.TypedBipartiteContext
