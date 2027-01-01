module

public import SymPlGH.Problem.Mixed.MixedTiedBinaryFrame
public import SymPlGH.Problem.Paid.PaidStrictMixedPositiveTests
public import SymPlGH.Problem.ComplexMatrixClosure

@[expose] public section

attribute [local simp] Function.swap

/-!
# The binary component through `J` from one positive closure point

See Theorem 21.8. The palette is the balanced plane palette of the
mixed frames: binary labels `M` with charges and ternary
cyclic words `sides`, with ordinary equality on the cube `Fin d → Bool`.
Its neutral binaries and ternary words generate the frame
`mixedFrame Neutral Ternary`, the conic closure of the cofacial binary
gadget values (Section 18).

The input of Theorem 21.8 is one binary `T` of this closure, not necessarily an
actual label, whose complex reading is a strict Ising tensor
`∏ j, r j ^ (x j ⊕ y j)` with `0 < r j < 1` in the **given** bits.
Under public nonhardness of the host, `frame_of_strictClosurePoint`
returns tie groups and a `TiedBinaryFrame` on exactly this closure:
the component through `J` is the set of tables whose Walsh transform
is a tied product diagonal, which is the form of Theorem 21.8. It also returns the
consequences used by Sections 23 and 28:

* every closure binary of nonzero trace is diagonal in the Walsh basis
  with tied product eigenvalues (Theorem 21.8: every binary in the closure with
  nonzero trace has the frame form, read in the Walsh basis as in Section 23);
* every member of the component is symmetric (Lemma 21.5);
* the parameters of the strict point are constant on tie groups (Lemma 21.6).

The passage from an actual strict label
(`positiveSymmetricTensor_of_strictPaidMixedFrame`) to a closure point
is `uniformHalf_mem_component_of_strictClosurePoint`: the tie lemma
for the complex closure places the uniform contraction in the
component.
-/

noncomputable section

namespace SymPlGH.Structure.Frame

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.MixedTriangles SymPlGH.TwoSorted
open SymPlGH.IsingProbes
open PlanarHom.Boolean (Cube tensor tensor_pos W unitBit tensor_unitBit)
open PlanarHom.Structures PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases
open SymPlGH SymPlGH.Reduction.Exact
open scoped Classical Matrix BigOperators

variable {d b t h : ℕ}

local instance (G : ExactFieldPresentation) : CharZero G.K := G.charZero

section Closure

variable (F : ExactFieldPresentation) (neutral : Set (CubeMatrix d F.K))
  (ternary : Set ((Fin 3 → Cube d) → F.K))

/-- Lemma 21.6 input step: a strict Ising point of the closure, not
necessarily actual, places the uniform contraction `W(1/2)^{⊗d}` in
the component through `J`. -/
theorem uniformHalf_mem_component_of_strictClosurePoint
    (T : CubeMatrix d F.K) (member : T ∈ mixedFrame neutral ternary)
    (r : Fin d → ℝ) (strict : ∀ i, 0 < r i ∧ r i < 1)
    (read : ∀ x y, F.complexEmbedding (T x y) = (tensor r x y : ℂ)) :
    uniformHalfIsingKernel F.K d ∈
      matrixAllOnesComponent (mixedFrame neutral ternary) (mixedFrame_ones neutral ternary) := by
  let f := F.complexEmbedding
  let Wf := mixedFrame neutral ternary
  let Z := complexMatrixClosure f Wf
  let S : Set (Cube d × Cube d → ℂ) := matrixCoordinates '' Z
  have hadamard : ∀ A ∈ Wf, ∀ B ∈ Wf, A ⊙ B ∈ Wf :=
    fun _ a _ b => mixedFrame_hadamard neutral ternary a b
  have closedS : polynomialClosure S = S := by
    change polynomialClosure (matrixCoordinates '' Z) = matrixCoordinates '' Z
    rw [matrixCoordinates_complexMatrixClosure]
    exact polynomialClosure_idempotent _
  have back {p : Cube d × Cube d → ℂ} (hp : p ∈ polynomialClosure S) :
      Matrix.of (fun x y => p (x, y)) ∈ Z := by
    rw [closedS] at hp
    obtain ⟨M, hM, rfl⟩ := hp
    exact hM
  have forth {M : CubeMatrix d ℂ} (hM : M ∈ Z) : matrixCoordinates M ∈ polynomialClosure S := by
    rw [closedS]
    exact ⟨M, hM, rfl⟩
  have onesZ : (frameOnes : CubeMatrix d F.K).map f ∈ Z :=
    map_mem_complexMatrixClosure f (mixedFrame_ones neutral ternary)
  have ones : (1 : Cube d × Cube d → ℂ) ∈ polynomialClosure S := by
    have h := forth onesZ
    have e : matrixCoordinates ((frameOnes : CubeMatrix d F.K).map f) = 1 := by
      funext p
      simp [matrixCoordinates, frameOnes]
    rwa [e] at h
  have parallel : ∀ A ∈ polynomialClosure S, ∀ B ∈ polynomialClosure S,
      A * B ∈ polynomialClosure S := by
    intro A hA B hB
    have h := forth (complexMatrixClosure_hadamard f hadamard (back hA) (back hB))
    convert h using 1
    funext p
    simp [matrixCoordinates, Matrix.hadamard]
  have series : ∀ A ∈ polynomialClosure S, ∀ B ∈ polynomialClosure S,
      gridTableSeries A B ∈ polynomialClosure S := by
    intro A hA B hB
    have h := forth (complexMatrixClosure_mul f
      (fun _ a _ b => mixedFrame_mul neutral ternary a b) (back hA) (back hB))
    convert h using 1
    funext p
    simp [gridTableSeries, matrixCoordinates, Matrix.mul_apply]
  have scales : ∀ A ∈ polynomialClosure S, ∀ c : ℂ, c ≠ 0 →
      (fun p => c * A p) ∈ polynomialClosure S := by
    intro A hA c _
    have h := forth (complexMatrixClosure_smul f hadamard
      (fun c => mixedFrame_smul neutral ternary (mixedFrame_ones neutral ternary) c) (back hA) c)
    convert h using 1
    funext p
    simp [matrixCoordinates]
  let u : Fin d → ℝ := fun j => Real.log (r j)
  have uRead : expIsingTable u = matrixCoordinates (T.map f) := by
    funext p
    have recovery : Real.exp ∘ u = r := funext fun j => Real.exp_log (strict j).1
    simp only [expIsingTable, recovery, matrixCoordinates, Matrix.map_apply]
    exact (read p.1 p.2).symm
  have uMem : expIsingTable u ∈ polynomialClosure S := by
    rw [uRead]
    exact forth (map_mem_complexMatrixClosure f member)
  obtain ⟨_, group, tied⟩ := exists_ties_for_expIsingClosure_core S ones parallel series scales u uMem
    (fun j => (Real.log_neg (strict j).1 (strict j).2).ne)
  let β : Fin d → ℝ := fun _ => Real.log (1 / 2)
  have halfMem := (tied β).mpr (fun _ _ _ => rfl)
  have halfRead : Matrix.of (fun x y => expIsingTable β (x, y)) =
      (uniformHalfIsingKernel F.K d).map f := by
    ext x y
    have recovery : Real.exp ∘ β = fun _ => 1 / 2 :=
      funext fun _ => Real.exp_log (by norm_num)
    simp only [Matrix.of_apply, expIsingTable, recovery, Matrix.map_apply]
    exact (uniformHalfIsingKernel_embed F x y).symm
  let : TopologicalSpace (CubeMatrix d F.K) := matrixFrameTopology (Cube d) F.K
  have inW : uniformHalfIsingKernel F.K d ∈ Wf := by
    apply mem_of_map_mem_complexMatrixClosure f isClosed_closure
    rw [← halfRead]
    exact back halfMem
  exact matrixAllOnesComponent_mem_of_positive_entries Wf (mixedFrame_ones neutral ternary)
    isClosed_closure hadamard _ inW f _ (tensor_pos (fun _ => by norm_num))
    (uniformHalfIsingKernel_embed F)

end Closure

section Paid

variable (host : Presentation h) (F : ExactFieldPresentation) (M : Fin b → CubeMatrix d F.K)
variable (charge : Fin b → ℤ) (sides : Fin t → Fin 3 → Fin b)

local notation "Neutral" => (setOf (fun A : CubeMatrix d F.K => ∃ l, charge l = 0 ∧ M l = A))
local notation "Ternary" => Set.range (Code.cycleTable M sides)
local notation "Frame" => mixedFrame Neutral Ternary
local notation "Component" => matrixAllOnesComponent Frame (mixedFrame_ones Neutral Ternary)

/- The next two proofs are copied from this repository,
`SymPlGH/Problem/Paid/PaidStrictMixedPositiveTests.lean` at revision
`ed285cc5` (`classify_positive_mixedPoint`, private there, and
`positiveSymmetricTensor_of_strictPaidMixedFrame`), with the actual seed
replaced by membership of the uniform contraction in the component. -/

/-- The literature adapter of Lemma 21.5 (Lemma 21.5 through the balanced public
oracle): a positive rational symmetric point of the component is in
the nonnegative class. -/
theorem classify_positive_mixedPoint_core
    (nonhard : ¬ IsTuringHard host)
    (common : ∀ l i, charge (sides l i) = charge (sides l 0))
    (access : StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (BalancedPlaneValid charge))
      publicInputBits.toFinEncoding (numberFieldEncoding F.planarHomBasis).toFinEncoding
      (numberFieldEncoding host.field.planarHomBasis).toFinEncoding
      (fun g : {g // BalancedPlaneValid charge g} => totalEvaluation M Fin.elim0 (fun _ => 1) g.val)
      (value host))
    (A : CubeMatrix d ℚ) (pos : ∀ x y, 0 < A x y) (symm : Aᵀ = A)
    (member : A.map (Rat.castHom F.K) ∈ Component) : NonnegativeClass (A.map (Rat.castHom ℝ)) := by
  let P := rationalFramePresentation A symm
  let embed : P.field.K →ₐ[ℚ] F.K := Algebra.ofId ℚ F.K
  let e := (numberedSite d).symm
  let S := {A | PlacedBinaryValue Neutral Ternary A}
  let C : CubeMatrix d F.K := A.map (Rat.castHom F.K)
  have closed : @IsClosed _ (matrixFrameTopology (Cube d) F.K) Frame :=
    @isClosed_closure _ (matrixFrameTopology (Cube d) F.K) S
  have nonzero (x y : Cube d) : C x y ≠ 0 := by
    change (A x y : F.K) ≠ 0
    exact Rat.cast_ne_zero.mpr (pos x y).ne'
  obtain ⟨paid⟩ := exists_paidMixedCofacialAllOnesPoint F M charge sides common Frame
    (mixedFrame_ones Neutral Ternary) closed (fun _ a _ b => mixedFrame_hadamard _ _ a b)
    C member nonzero (@subset_closure _ (matrixFrameTopology (Cube d) F.K) S) Set.Subset.rfl
  let larger := appendOne M C
  let numbered (l : Fin (b+1)) := (larger l).submatrix e e
  let newCharge := appendOne charge 0
  have exactReads (x y : Fin (Fintype.card (Cube d))) :
      numbered (Fin.last b) x y = embed (P.interaction.table x y) := by
    have old := congrArg (fun Z : CubeMatrix d F.K => Z (e x) (e y)) (appendOne_aux M C)
    refine old.trans ?_
    change (Rat.castHom F.K) (A (e x) (e y)) = embed.toRingHom (A (e x) (e y))
    exact DFunLike.congr_fun (Subsingleton.elim _ _) _
  let query := publicToBalancedLabelStructuredFiniteQuery P F embed numbered newCharge
    (Fin.last b) (appendOne_aux charge 0) exactReads
  have exactValue := funext (totalEvaluation_balancedColourReindex e larger newCharge)
  exact rationalFrameClass_of_publicQuery A symm pos host nonhard
    (access.comp (paid.comp (query.changeSemantics rfl exactValue)))

/-- Lemma 21.5: with the uniform contraction in the component, every positive
rational symmetric point of the component is a positive scalar times
an Ising tensor in the given bits. -/
theorem positiveSymmetricTensor_of_half
    (nonhard : ¬ IsTuringHard host)
    (common : ∀ l i, charge (sides l i) = charge (sides l 0))
    (access : StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (BalancedPlaneValid charge))
      publicInputBits.toFinEncoding (numberFieldEncoding F.planarHomBasis).toFinEncoding
      (numberFieldEncoding host.field.planarHomBasis).toFinEncoding
      (fun g : {g // BalancedPlaneValid charge g} => totalEvaluation M Fin.elim0 (fun _ => 1) g.val)
      (value host))
    (half : uniformHalfIsingKernel F.K d ∈ Component)
    (A : CubeMatrix d ℚ) (positive : ∀ x y, 0 < A x y) (symmetric : Aᵀ = A)
    (member : A.map (Rat.castHom F.K) ∈ Component) :
    ∃ (σ : Fin d → ℝ) (c : ℝ), 0 < c ∧ (∀ i, 0 < σ i) ∧
      ∀ x y, (A x y : ℝ) = c * tensor σ x y := by
  let R := uniformHalfIsingKernel ℚ d
  let S (n : ℕ) : CubeMatrix d ℚ := fun x y => R x y ^ n * A x y
  have Rmap : R.map (Rat.castHom F.K) = uniformHalfIsingKernel F.K d := by
    ext x y
    simp only [R,uniformHalfIsingKernel,Matrix.map_apply,map_prod,apply_ite,map_one,map_div₀,map_ofNat]
  have admitted (n : ℕ) : (S n).map (Rat.castHom F.K) ∈ Component := by
    induction n with
    | zero =>
      have zeroS : S 0 = A := Matrix.ext fun x y => by
        change R x y ^ 0 * A x y = A x y
        rw [pow_zero,one_mul]
      rwa [zeroS]
    | succ n ih =>
      have next : (S (n+1)).map (Rat.castHom F.K) = R.map (Rat.castHom F.K) ⊙ (S n).map (Rat.castHom F.K) := by
        ext x y
        change Rat.castHom F.K (R x y ^ (n+1) * A x y) =
          Rat.castHom F.K (R x y) * Rat.castHom F.K (R x y ^ n * A x y)
        rw [pow_succ',mul_assoc,map_mul]
      rw [next,Rmap]
      exact matrixAllOnesComponent_hadamard Frame (mixedFrame_ones Neutral Ternary)
        (fun _ a _ b => mixedFrame_hadamard _ _ a b) half ih
  have Rpos (x y : Cube d) : 0 < R x y := by
    refine Finset.prod_pos fun i _ => ?_
    split <;> norm_num
  have Rsymm (x y : Cube d) : R y x = R x y := by
    unfold R uniformHalfIsingKernel
    apply Finset.prod_congr rfl
    intro i _
    by_cases same : x i = y i
    · simp only [same,ite_true]
    · rw [ite_eq_right (Ne.symm same),ite_eq_right same]
  have Rreal (x y : Cube d) : (R x y : ℝ) = tensor (fun _ => 1 / 2) x y := by
    change Rat.castHom ℝ _ = _
    simp only [R,uniformHalfIsingKernel,tensor,map_prod,apply_ite,map_one,map_div₀,map_ofNat]
    apply Finset.prod_congr rfl
    intro i _
    by_cases same : x i = y i <;> simp [same,W]
  apply exists_tensor_of_fullRank_positiveLiuMengSamples (fun _ => 1 / 2)
    (fun _ => by constructor <;> norm_num) (A.map (Rat.castHom ℝ))
    (fun x y => by change 0 < (A x y : ℝ); exact_mod_cast positive x y)
  intro n
  have classification := classify_positive_mixedPoint_core host F M charge sides nonhard common access (S n)
    (fun x y => mul_pos (pow_pos (Rpos x y) _) (positive x y)) (Matrix.ext fun x y => by
      change R y x ^ n * A y x = R x y ^ n * A x y
      rw [Rsymm,show A y x = A x y from congrFun (congrFun symmetric x) y]) (admitted n)
  have readS : (S n).map (Rat.castHom ℝ) =
      fun x y => tensor (fun _ => 1 / 2) x y ^ n * (A x y : ℝ) := by
    ext x y
    change Rat.castHom ℝ (R x y ^ n * A x y) = _
    rw [map_mul,map_pow]
    exact congrArg (fun z => z ^ n * (A x y : ℝ)) (Rreal x y)
  rwa [readS] at classification

end Paid

section Consequences

variable {K G : Type} [Field K]

/-- The component through `J` depends only on the frame set. -/
theorem component_congr {S S' : Set (CubeMatrix d K)} (h : frameOnes ∈ S) (h' : frameOnes ∈ S')
    (e : S = S') : matrixAllOnesComponent S h = matrixAllOnesComponent S' h' := by
  subst e
  rfl

/-- In a tied two-weight table the single-flip entry at a bit depends
only on the bit's tie group. -/
theorem tiedTwoWeight_unitBit (group : Fin d → G) (c : K) (w : G × Bool → K) (i : Fin d) :
    tiedTwoWeightMatrix group c w (fun _ => false) (unitBit i) * w (group i, true) =
      tiedTwoWeightMatrix group c w (fun _ => false) (fun _ => false) * w (group i, false) := by
  simp only [tiedTwoWeightMatrix, tiedBinaryWeight, Matrix.of_apply]
  have rest : ∀ k ∈ Finset.univ.erase i,
      w (group k, decide ((fun _ => false : Cube d) k = unitBit i k)) = w (group k, true) := by
    intro k hk
    have hk' : k ≠ i := Finset.ne_of_mem_erase hk
    simp [unitBit, hk']
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    Finset.prod_congr rfl rest]
  rw [← Finset.mul_prod_erase Finset.univ (fun k => w (group k, decide True)) (Finset.mem_univ i)]
  have single : decide (false = unitBit i i) = false := by simp [unitBit]
  rw [single]
  simp only [decide_true]
  ring

end Consequences

section Main

variable (host : Presentation h) (F : ExactFieldPresentation) (M : Fin b → CubeMatrix d F.K)
variable (charge : Fin b → ℤ) (sides : Fin t → Fin 3 → Fin b)

local notation "Neutral" => (setOf (fun A : CubeMatrix d F.K => ∃ l, charge l = 0 ∧ M l = A))
local notation "Ternary" => Set.range (Code.cycleTable M sides)
local notation "Frame" => mixedFrame Neutral Ternary
local notation "Component" => matrixAllOnesComponent Frame (mixedFrame_ones Neutral Ternary)

/-- **(Theorem 21.8).** In a nonhard balanced plane palette
on the cube `Fin d → Bool`, let `T` be a binary of the conic closure of
the cofacial binaries whose complex reading is `∏ j, r j ^ (x j ⊕ y j)`
with `0 < r j < 1`, in the given bits. Then there are tie groups such
that:

* the closure carries a `TiedBinaryFrame`: the component through `J`
  consists exactly of the tables whose Walsh transform is a tied
  product diagonal, i.e. tensor products of factors `a_G I + b_G J`
  over the groups, as in Theorem 21.8, including zero and singular points;
* every closure binary of nonzero trace lies in this form (Lemma 21.5),
  so it is diagonal in the Walsh basis with tied product eigenvalues
  (Section 23);
* every point of the component is symmetric (Lemma 21.5);
* the parameters of `T` are equal on each tie group (Lemma 21.6). -/
theorem frame_of_strictClosurePoint
    (nonhard : ¬ IsTuringHard host)
    (common : ∀ l i, charge (sides l i) = charge (sides l 0))
    (access : StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (BalancedPlaneValid charge))
      publicInputBits.toFinEncoding (numberFieldEncoding F.planarHomBasis).toFinEncoding
      (numberFieldEncoding host.field.planarHomBasis).toFinEncoding
      (fun g : {g // BalancedPlaneValid charge g} => totalEvaluation M Fin.elim0 (fun _ => 1) g.val)
      (value host))
    (T : CubeMatrix d F.K) (member : T ∈ Frame)
    (r : Fin d → ℝ) (strict : ∀ i, 0 < r i ∧ r i < 1)
    (read : ∀ x y, F.complexEmbedding (T x y) = (tensor r x y : ℂ)) :
    ∃ (g : ℕ) (group : Fin d → Fin g) (frame : TiedBinaryFrame group F.K),
      Function.Surjective group ∧ frame.matrices = Frame ∧
      (∀ Z ∈ Frame, Z.trace ≠ 0 → IsTiedProductDiagonal group (binaryFourier Z)) ∧
      (∀ Z ∈ Component, Zᵀ = Z) ∧
      (∀ i j, group i = group j → r i = r j) := by
  have half := uniformHalf_mem_component_of_strictClosurePoint F Neutral Ternary T member r strict read
  obtain ⟨g, group, frame, onto, same⟩ := exists_tiedBinaryFrame_of_mixedPositiveTests F Neutral Ternary
    half (fun Q positive symmetric inside =>
      positiveSymmetricTensor_of_half host F M charge sides nonhard common access half Q positive
        symmetric inside)
  have shape (Z : CubeMatrix d F.K) (inside : Z ∈ Component) :
      IsTiedProductDiagonal group (binaryFourier Z) := by
    apply (frame.component Z).mp
    rw [component_congr frame.ones (mixedFrame_ones Neutral Ternary) same]
    exact inside
  refine ⟨g, group, frame, onto, same, fun Z inside live => ?_, fun Z inside => ?_, ?_⟩
  · apply frame.isTiedProductDiagonal_of_trace_ne_zero Z (same ▸ inside)
    rwa [binaryFourier_trace]
  · obtain ⟨c, w, rfl⟩ := exists_twoWeightMatrix_of_isTiedProductDiagonal_fourier group Z
      (shape Z inside)
    ext x y
    simp only [Matrix.transpose_apply, tiedTwoWeightMatrix, tiedBinaryWeight, Matrix.of_apply]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    apply Finset.prod_congr rfl
    intro i _
    by_cases hxy : x i = y i
    · simp [hxy]
    · simp [hxy, Ne.symm hxy]
  · intro i j tie
    let : TopologicalSpace (CubeMatrix d F.K) := matrixFrameTopology (Cube d) F.K
    have hadamard : ∀ A ∈ Frame, ∀ B ∈ Frame, A ⊙ B ∈ Frame :=
      fun _ a _ b => mixedFrame_hadamard _ _ a b
    have inside : T ∈ Component :=
      matrixAllOnesComponent_mem_of_positive_entries Frame (mixedFrame_ones Neutral Ternary)
        isClosed_closure hadamard T member F.complexEmbedding _
        (tensor_pos (fun k => (strict k).1)) read
    obtain ⟨c, w, form⟩ := exists_twoWeightMatrix_of_isTiedProductDiagonal_fourier group T
      (shape T inside)
    let z : Cube d := fun _ => false
    have base : F.complexEmbedding (T z z) = 1 := by
      rw [read]
      simp [z, PlanarHom.Boolean.tensor_diag]
    have baseLive : T z z ≠ 0 := by
      intro zero
      rw [zero, map_zero] at base
      exact zero_ne_one base
    have weightLive (k : Fin d) : w (group k, true) ≠ 0 := by
      intro zero
      have h := tiedTwoWeight_unitBit group c w k
      rw [← form, zero, mul_zero] at h
      apply baseLive
      have prod : T z z = c * ∏ l, w (group l, true) := by
        rw [form]
        simp [tiedTwoWeightMatrix, tiedBinaryWeight, z]
      rw [prod]
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ k) zero)
    have flip (k : Fin d) : T z (unitBit k) = T z z * w (group k, false) / w (group k, true) := by
      rw [eq_div_iff (weightLive k), form]
      exact tiedTwoWeight_unitBit group c w k
    have readK (k : Fin d) : F.complexEmbedding (T z (unitBit k)) = (r k : ℂ) := by
      rw [read, tensor_unitBit]
    have equal : T z (unitBit i) = T z (unitBit j) := by
      rw [flip, flip, tie]
    have := congrArg F.complexEmbedding equal
    rw [readK, readK] at this
    exact_mod_cast this

end Main

end SymPlGH.Structure.Frame
