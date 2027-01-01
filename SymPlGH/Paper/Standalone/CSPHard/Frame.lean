module

public import SymPlGH.Paper.Standalone.CSPHard.Access

@[expose] public section

attribute [local simp] Function.swap

/-!
# The tied Ising frame from nonhardness of a target

Lemma 21.5 with the target of the reductions an arbitrary plane
Holant problem `T` in place of a Pl-GH host. With atom access to `T`, the
balanced plane graphs over every finite family of tied-free binaries of a
palette reduce to `T` (`balancedAccessTo_frameActual_of_atoms`, through the
graph writer `balancedAccessTo_of_holantAccess`). A public Pl-GH problem with
a costed finite query to `T` is not hard when `T` is not
(`isTuringHard_of_publicHolantQuery`), so the Liu–Meng classification of the
positive rational points of the all-ones component goes through
(`rationalFrameClass_of_holantQuery`, `classify_positive_mixedPoint_to`,
`classify_frameZero_to`). This gives the positive tests of the tied-free
frame (`chart_frameZero_to`), and with the uniform half point the tied binary
frame (`exists_frame_of_half`).
-/

noncomputable section

namespace SymPlGH.Paper.Standalone.CSPHard

open SymPlGH.Hardness.Sorted SymPlGH.Hardness.Sorted.Cycles
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.IsingProbes
open PlanarHom.Boolean (Cube)
open SymPlGH.MixedTriangles SymPlGH.TwoSorted
open SymPlGH.Reduction.Exact SymPlGH.Bridge
open scoped Classical Matrix ComplexConjugate

variable {e d : ℕ}

local instance (F : ExactFieldPresentation) : CharZero F.K := F.charZero

section Public

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.MixedTriangles SymPlGH.TwoSorted
open PlanarHom.Structures PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases
open SymPlGH

/-- **Hardness transfer from a public Pl-GH problem to a plane Holant
problem.** If a public Pl-GH problem is #P-hard and reduces to the plane
Holant problem of `T` by one costed finite query, then `T` is #P-hard. -/
theorem isTuringHard_of_publicHolantQuery {q d' : ℕ} (source : SymPlGH.GHStatement.Presentation q)
    (T : SymPlGH.Statement.Presentation d')
    (reduction : StructuredFiniteQuery publicInputBits.toFinEncoding (planeInputBitEncoding T)
      (numberFieldEncoding source.field.planarHomBasis).toFinEncoding (valueBitEncoding T)
      (SymPlGH.GHStatement.value source) (planarHolantTarget T))
    (hard : SymPlGH.GHStatement.IsTuringHard source) : SymPlGH.Statement.IsTuringHard T := by
  apply isTuringHard_of_structuredAdaptiveFiniteQuery T
  intro problem
  let verifier : PlanarCounting.Statement.CountingProblem :=
    ⟨problem.witnessLength, problem.accepts, problem.verifier⟩
  obtain ⟨outer⟩ := (isTuringHard_iff_structuredGHAdaptive source).mp hard verifier
  exact ⟨outer.compOfOracleOutputSize reduction ([] : List Bool)
    (planarHolantTarget_polynomialOutputSize T)⟩

/-- **Liu–Meng tests through a plane Holant target**: a positive rational
symmetric cube matrix whose public Pl-GH problem reduces to a plane Holant
problem `T` that is not #P-hard is in the nonnegative class. -/
theorem rationalFrameClass_of_holantQuery {d' : ℕ} (A : CubeMatrix e ℚ) (symmetric : Aᵀ = A)
    (positive : ∀ x y, 0 < A x y) (T : SymPlGH.Statement.Presentation d')
    (nonhard : ¬ SymPlGH.Statement.IsTuringHard T)
    (query : StructuredFiniteQuery publicInputBits.toFinEncoding (planeInputBitEncoding T)
      (numberFieldEncoding (rationalFramePresentation A
        symmetric).field.planarHomBasis).toFinEncoding
      (valueBitEncoding T) (SymPlGH.GHStatement.value (rationalFramePresentation A symmetric))
      (planarHolantTarget T)) :
    NonnegativeClass (A.map (Rat.castHom ℝ)) := by
  let P := rationalFramePresentation A symmetric
  let ν := numberedSite e
  have reads (i j : Fin (Fintype.card (Cube e))) :
      P.field.complexEmbedding (P.interaction.table i j) = ((A (ν.symm i) (ν.symm j) : ℝ) : ℂ) := by
    let f : ℚ →+* ℂ := rationalExactField.complexEmbedding
    let r : ℚ := A (ν.symm i) (ν.symm j)
    have read := map_ratCast f r
    change f (Rat.castHom ℚ r) = (r : ℂ) at read
    change f r = ((r : ℝ) : ℂ)
    rw [Rat.castHom_rat, RingHom.id_apply] at read
    rw [read]
    simp
  have classifies := realNonnegative_publicClass_of_notHard P
    (fun i j => ⟨_, reads i j⟩)
    (fun i j => by
      rw [reads, Complex.ofReal_re]
      exact_mod_cast (positive (ν.symm i) (ν.symm j)).le)
    (fun hard => nonhard (isTuringHard_of_publicHolantQuery P T query hard))
  simp only [reads, Complex.ofReal_re] at classifies
  obtain ⟨n, block, covers, off, blocks⟩ := classifies
  have same (x y : Cube e) :
      A.map (Rat.castHom ℝ) x y = (A (ν.symm (ν x)) (ν.symm (ν y)) : ℝ) := by
    simp [Matrix.map_apply]
  refine ⟨n, block ∘ ν, covers.comp ν.surjective, fun x y different => ?_, fun r => ?_⟩
  · rw [same]
    exact off (ν x) (ν y) different
  · let C := {x : Cube e // block (ν x) = r}
    let onBlock : C ≃ {i // block i = r} :=
      ν.subtypeEquiv (p := fun x => block (ν x) = r) (q := fun i => block i = r) (fun _ => Iff.rfl)
    change AllowedBlock (fun x y : C => A.map (Rat.castHom ℝ) x.val y.val)
    have read : (fun x y : C => A.map (Rat.castHom ℝ) x.val y.val) =
        (fun x y : C => (A (ν.symm (ν x.val)) (ν.symm (ν y.val)) : ℝ)) :=
      funext fun x => funext fun y => same x.val y.val
    rw [read]
    exact (blocks r).equiv onBlock

/-- **The positive points of a mixed frame through a plane Holant target**
(Lemma 21.5): with balanced access of the labels to a plane Holant
problem `T` that is not #P-hard, a positive rational symmetric point of the
all-ones component of the mixed frame is in the nonnegative class. -/
theorem classify_positive_mixedPoint_to {d' b t : ℕ} (T : SymPlGH.Statement.Presentation d')
    (F : ExactFieldPresentation) (M : Fin b → CubeMatrix e F.K) (charge : Fin b → ℤ)
    (sides : Fin t → Fin 3 → Fin b)
    (nonhard : ¬ SymPlGH.Statement.IsTuringHard T)
    (common : ∀ l i, charge (sides l i) = charge (sides l 0))
    (access : BalancedAccessTo T F M charge)
    (A : CubeMatrix e ℚ) (pos : ∀ x y, 0 < A x y) (symm : Aᵀ = A)
    (member : A.map (Rat.castHom F.K) ∈
      matrixAllOnesComponent (mixedFrame {A : CubeMatrix e F.K | ∃ l, charge l = 0 ∧ M l = A}
        (Set.range (Code.cycleTable M sides))) (mixedFrame_ones _ _)) :
    NonnegativeClass (A.map (Rat.castHom ℝ)) := by
  obtain ⟨access⟩ := access
  let P := rationalFramePresentation A symm
  let embed : P.field.K →ₐ[ℚ] F.K := Algebra.ofId ℚ F.K
  let ν := (numberedSite e).symm
  let S := {A | PlacedBinaryValue {A : CubeMatrix e F.K | ∃ l, charge l = 0 ∧ M l = A}
    (Set.range (Code.cycleTable M sides)) A}
  let C : CubeMatrix e F.K := A.map (Rat.castHom F.K)
  have closed : @IsClosed _ (matrixFrameTopology (Cube e) F.K)
      (mixedFrame {A : CubeMatrix e F.K | ∃ l, charge l = 0 ∧ M l = A}
        (Set.range (Code.cycleTable M sides))) :=
    @isClosed_closure _ (matrixFrameTopology (Cube e) F.K) S
  have nonzero (x y : Cube e) : C x y ≠ 0 := by
    change (A x y : F.K) ≠ 0
    exact Rat.cast_ne_zero.mpr (pos x y).ne'
  obtain ⟨paid⟩ := exists_paidMixedCofacialAllOnesPoint F M charge sides common _
    (mixedFrame_ones _ _) closed (fun _ a _ b => mixedFrame_hadamard _ _ a b)
    C member nonzero (@subset_closure _ (matrixFrameTopology (Cube e) F.K) S) Set.Subset.rfl
  let larger := appendOne M C
  let numbered (l : Fin (b+1)) := (larger l).submatrix ν ν
  let newCharge := appendOne charge 0
  have exactReads (x y : Fin (Fintype.card (Cube e))) :
      numbered (Fin.last b) x y = embed (P.interaction.table x y) := by
    have old := congrArg (fun Z : CubeMatrix e F.K => Z (ν x) (ν y)) (appendOne_aux M C)
    refine old.trans ?_
    change (Rat.castHom F.K) (A (ν x) (ν y)) = embed.toRingHom (A (ν x) (ν y))
    exact DFunLike.congr_fun (Subsingleton.elim _ _) _
  let query := publicToBalancedLabelStructuredFiniteQuery P F embed numbered newCharge
    (Fin.last b) (appendOne_aux charge 0) exactReads
  have exactValue := funext (totalEvaluation_balancedColourReindex ν larger newCharge)
  exact rationalFrameClass_of_holantQuery A symm pos T nonhard
    (access.comp (paid.comp (query.changeSemantics rfl exactValue)))

/-- **The positive points of the tied-free frame are in the nonnegative
class** (Lemma 21.5), given balanced access of every finite family of tied-free
binaries to a plane Holant problem `T` that is not #P-hard. -/
theorem classify_frameZero_to {d' : ℕ} (T : SymPlGH.Statement.Presentation d')
    (notHard : ¬ SymPlGH.Statement.IsTuringHard T)
    (F : ExactFieldPresentation) (pal : ℕ → Set (Cycles.Tensor e))
    (access : ∀ (b : ℕ) (M : Fin b → CubeMatrix e F.K), (∀ l, M l ∈ PumpOne.frameActual F pal) →
      BalancedAccessTo T F M (fun _ => 0)) :
    ∀ Q : CubeMatrix e ℚ, (∀ x y, 0 < Q x y) → Qᵀ = Q →
      Q.map (Rat.castHom F.K) ∈ matrixAllOnesComponent (frameZero F pal) frameZero_ones →
      NonnegativeClass (Q.map (Rat.castHom ℝ)) := by
  intro Q pos symm member
  obtain ⟨b, M, hM, hsub⟩ := PumpOne.exists_mixed_allOnes F pal
  exact classify_positive_mixedPoint_to T F M (fun _ => 0)
    (Fin.elim0 : Fin 0 → Fin 3 → Fin b) notHard
    (fun l => l.elim0) (access b M hM) Q pos symm (hsub member)

/-- **The positive tests of the tied-free frame** (Lemma 21.5) through a plane
Holant target that is not #P-hard, from the uniform half point. -/
theorem chart_frameZero_to {d' : ℕ} (T : SymPlGH.Statement.Presentation d')
    (notHard : ¬ SymPlGH.Statement.IsTuringHard T)
    (F : ExactFieldPresentation) (pal : ℕ → Set (Cycles.Tensor e))
    (half : uniformHalfIsingKernel F.K e ∈ matrixAllOnesComponent (frameZero F pal) frameZero_ones)
    (access : ∀ (b : ℕ) (M : Fin b → CubeMatrix e F.K), (∀ l, M l ∈ PumpOne.frameActual F pal) →
      BalancedAccessTo T F M (fun _ => 0)) :
    ∀ Q : CubeMatrix e ℚ, (∀ x y, 0 < Q x y) → Qᵀ = Q →
      Q.map (Rat.castHom F.K) ∈ matrixAllOnesComponent (frameZero F pal) frameZero_ones →
      ∃ (σ : Fin e → ℝ) (c : ℝ), 0 < c ∧ (∀ i, 0 < σ i) ∧
        ∀ x y, (Q x y : ℝ) = c * PlanarHom.Boolean.tensor σ x y :=
  PumpOne.chart_of_classify F (frameZero F pal) frameZero_ones
    (fun _ a _ b => frameZero_hadamard a b) half
    (classify_frameZero_to T notHard F pal access)

end Public

section Holant

open SymPlGH.Statement
open SymPlGH.Hardness.Ordinary.Moments
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode

/-- **The graph writer to a target** (Lemma 21.5): balanced plane graphs over
binary labels on the cube reduce to a plane Holant problem `T` as soon as a
palette over the exact field whose left side holds the labels and `eq3`, and
whose right side holds the identity binary, has access to `T`. -/
theorem balancedAccessTo_of_holantAccess {d' b : ℕ} (T : SymPlGH.Statement.Presentation d')
    (F : ExactFieldPresentation) (cube : Fin d ≃ Cube e) (M : Fin b → CubeMatrix e F.K)
    (pal' : SymPlGH.Statement.Palette F.K d)
    (hM : ∀ l, ∃ σ ∈ pal'.left, ∃ hσ : σ.arity = 2, ∀ x : Fin 2 → Fin d,
      σ.table (x ∘ Fin.cast hσ) = M l (cube (x 0)) (cube (x 1)))
    (heq : ∃ σ ∈ pal'.left, ∃ hσ : σ.arity = 3, ∀ x : Fin 3 → Fin d,
      σ.table (x ∘ Fin.cast hσ) = if x 0 = x 1 ∧ x 1 = x 2 then 1 else 0)
    (hid : ∃ σ ∈ pal'.right, ∃ hσ : σ.arity = 2, ∀ x : Fin 2 → Fin d,
      σ.table (x ∘ Fin.cast hσ) = if x 0 = x 1 then 1 else 0)
    (access : HolantAccess T (exactPresentation F pal')) :
    BalancedAccessTo T F M (fun _ => 0) := by
  let P := exactPresentation F pal'
  choose idx hidx hlab using fun l => Writer.exists_index (hM l)
  obtain ⟨eqI, heqI, heqT⟩ := Writer.exists_index heq
  obtain ⟨idI, hidI, hidT⟩ := Writer.exists_index hid
  let I : Writer.Indices P.palette b := ⟨idx, eqI, idI⟩
  have Tab : I.Tables cube M := ⟨fun l => ⟨hidx l, hlab l⟩, ⟨heqI, heqT⟩, ⟨hidI, hidT⟩⟩
  let writeSource : Program P.K P.K P.bitEncoding
    (numberFieldEncoding F.planarHomBasis).toFinEncoding :=
    (PlanarHomFieldAnswerReverse.presentation_to_source_basis_fp P F.planarHomBasis
      (LinearMap.id : P.K →ₗ[ℚ] F.K)).toLocalProgram _ (fun _ => rfl)
  let readTarget : Program P.K P.K (valueBitEncoding P) P.bitEncoding :=
    (presentation_value_encoding_adapters P).toCoordinatesProgram
  let first := (Writer.writerQuery P Tab).recodeValues writeSource readTarget
    (fun _ => rfl) (fun _ => rfl)
  obtain ⟨query⟩ := access
  exact ⟨query.comp first⟩

/-- **Balanced access of the tied-free binaries to a target** (Lemma 21.5): with
atom access to `T`, the balanced plane graphs over every finite family of
tied-free binaries of the palette reduce to `T`. -/
theorem balancedAccessTo_frameActual_of_atoms {d' : ℕ} (T : SymPlGH.Statement.Presentation d')
    (F : ExactFieldPresentation) (pal : ℕ → Set (Cycles.Tensor e)) (cube : Fin d ≃ Cube e)
    (access : AtomAccessTo T F pal cube)
    (hS : ∀ z ∈ coeffField F, conj z ∈ coeffField F)
    (hpal : ∀ {n : ℕ} {f : Cycles.Tensor e}, f ∈ pal n → ∀ l : List (Cube e), l.length = n →
      f l ∈ coeffField F) :
    ∀ (b : ℕ) (M : Fin b → CubeMatrix e F.K), (∀ l, M l ∈ PumpOne.frameActual F pal) →
      BalancedAccessTo T F M (fun _ => 0) := by
  intro b M hM
  have eqMem : ∀ l : List (Cube e), l.length = 3 → eq3 l ∈ coeffField F := fun l hl =>
    atomTensor_mem hS hpal (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) l hl
  let eqS := PumpOne.sigOf F cube 3 eq3
  let pal' : SymPlGH.Statement.Palette F.K d :=
    ⟨List.ofFn (fun l => cubeSig F cube (M l)) ++ [eqS],
      [SymPlGH.Hardness.Ordinary.Moments.idSig F.K d]⟩
  have acc := holantAccess_of_frameActual T F pal cube access hS hpal M hM pal'
    (fun σ hσ => by
      rcases List.mem_append.mp hσ with hσ | hσ
      · obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hσ
        exact Or.inr ⟨l, rfl⟩
      · rw [List.mem_singleton.mp hσ]
        exact Or.inl ⟨eq3, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), fun l hl =>
          PumpOne.signatureTensor_sigOf F cube 3 eq3 eqMem l hl⟩)
    (fun σ hσ => by rw [List.mem_singleton.mp hσ]; exact idSig_right)
  refine balancedAccessTo_of_holantAccess T F cube M pal'
    (fun l => ⟨cubeSig F cube (M l), ?_, rfl, fun x => rfl⟩)
    ⟨eqS, ?_, rfl, fun x => ?_⟩ ⟨SymPlGH.Hardness.Ordinary.Moments.idSig F.K d, ?_, rfl,
      fun x => rfl⟩ acc
  · exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨l, rfl⟩)
  · exact List.mem_append_right _ (List.mem_singleton_self _)
  · apply F.complexEmbedding.injective
    show F.complexEmbedding ((PumpOne.sigOf F cube 3 eq3).table x) = _
    rw [PumpOne.sigOf_table F cube 3 eq3 eqMem]
    simp only [toB, eq3, List.ofFn_succ, List.ofFn_zero, List.getD_cons_zero, List.getD_cons_succ,
      EmbeddingLike.apply_eq_iff_eq]
    split_ifs <;> simp_all
  · exact List.mem_singleton_self _

end Holant

/-- **The tied Ising frame from nonhardness of a target** (Lemma 21.5 and Theorem 27.6). Let a
palette on `𝔽₂ᵉ` with values in the coefficient field of an exact
field closed under conjugation have atom access to a plane Holant problem `T`
that is not #P-hard, and let the uniform contraction `W(1/2)^{⊗e}` lie in the
all-ones component of the frame of its tied-free binaries. Then there are tie
classes `grp` of the bits and a tied binary frame on them whose matrices are
exactly this frame. -/
theorem exists_frame_of_half {d' : ℕ} (T : SymPlGH.Statement.Presentation d')
    (notHard : ¬ SymPlGH.Statement.IsTuringHard T) (F : ExactFieldPresentation)
    (pal : ℕ → Set (Cycles.Tensor e)) (cube : Fin d ≃ Cube e) (access : AtomAccessTo T F pal cube)
    (hS : ∀ z ∈ coeffField F, conj z ∈ coeffField F)
    (hpal : ∀ {n f}, f ∈ pal n → ∀ l, l.length = n → f l ∈ coeffField F)
    (half : uniformHalfIsingKernel F.K e ∈ matrixAllOnesComponent (frameZero F pal)
      frameZero_ones) :
    ∃ (m : ℕ) (grp : Fin e → Fin m) (frame : TiedBinaryFrame grp F.K),
      Function.Surjective grp ∧ frame.matrices = frameZero F pal :=
  exists_frame_frameZero F pal half
    (chart_frameZero_to T notHard F pal half
      (balancedAccessTo_frameActual_of_atoms T F pal cube access hS hpal))

end SymPlGH.Paper.Standalone.CSPHard
