module

public import SymPlGH.Paper.Section15PiecesPrintedFamily
public import SymPlGH.Paper.Section15PiecesNumberedCount
public import SymPlGH.Paper.Section15PiecesEndRealisable

/-!
# Lemma 15.72(i) at the family of Lemma 15.67(a): from a left cut to a right cut

At the family of the label wires of the grades, the centre, `J` and `J′` with the coarse label wires, with one
numbering `𝒩` of the whole family adjoined, over `ℂ`: let `Y` be a piece, the range of the projection `G = Θ_x` of a
numbered label `x` of `J`, with the left end projection `sp′` and the right end projection `sp`. For a central
projection `e ≤ sp′` of `𝒩` with `eY ≠ 0` whose two actions agree on the lift, at every place, of every object of grade
zero (`e ∈ 𝒞`) and on which the closed diagrams of the lifts are scalars, there is a central projection `ẽ ≤ sp` with
`eG = Gẽ`.

* `ClosedDiagramsScalarOn`: the closed diagrams of the lifts are scalars on `e` (Lemma 15.71);
* `left_to_right_of_rightCut`: from `eG = Gr` for a central projection `r`, the central projection `ẽ = r sp ≤ sp`
  with `eG = Gẽ`;
* `isRegCentralProj_finsum`: a sum of orthogonal central projections is a central projection.

Paper: Lemma 15.72(i) (eq. 15.leftright); Lemma 15.71.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

/-- **The closed diagrams of the lifts are scalars on `e`** (the second property of Lemma 15.71): every map `T` of
`𝒩` to itself commuting with the two actions of `𝒩` and with the passage of `𝒩` through the numbered bundles of the
parts of grade zero of the two-letter strings is, cut by `e`, a multiple of `e`. -/
def ClosedDiagramsScalarOn {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k) (e : Fin k → ℂ) : Prop :=
  ∀ T : Matrix (Fin k) (Fin k) ℂ, (∀ a, T * leftMulR (frobRegAlg R) a = leftMulR (frobRegAlg R) a * T) →
    (∀ a, T * rightMulR (frobRegAlg R) a = rightMulR (frobRegAlg R) a * T) →
    (∀ B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc, IsTwoLetterPart B.X →
      MatrixPassNatural (R.carrierPass (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B))
        (R.carrierPass (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B)) T) →
    ∃ c : ℂ, regAlgProd (frobRegAlg R) e (T *ᵥ (frobRegAlg R).unit) = c • e

/-! ### Sums of central elements -/

section Sums

variable {X : Type} [Fintype X] [DecidableEq X] {A : RegAlgebra X ℂ}

theorem additive_finsum {β : Type} [AddCommMonoid β] (f : (X → ℂ) → β) (h0 : f 0 = 0)
    (hadd : ∀ a b, f (a + b) = f a + f b) {ι : Type} (s : Finset ι) (z : ι → X → ℂ) :
    f (∑ i ∈ s, z i) = ∑ i ∈ s, f (z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih]

theorem regAlgProd_add_left (a b c : X → ℂ) :
    regAlgProd A (a + b) c = regAlgProd A a c + regAlgProd A b c := by
  funext i
  simp only [regAlgProd, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem regAlgProd_add_right (a b c : X → ℂ) :
    regAlgProd A c (a + b) = regAlgProd A c a + regAlgProd A c b := by
  funext i
  simp only [regAlgProd, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem regAlgProd_zero_left (c : X → ℂ) : regAlgProd A 0 c = 0 := by
  funext i; simp [regAlgProd]

theorem regAlgProd_zero_right (c : X → ℂ) : regAlgProd A c 0 = 0 := by
  funext i; simp [regAlgProd]

theorem rightMulR_add'' (z z' : X → ℂ) : rightMulR A (z + z') = rightMulR A z + rightMulR A z' := by
  ext i b
  simp [rightMulR, mul_add, Finset.sum_add_distrib]

theorem leftMulR_zero'' : leftMulR A (0 : X → ℂ) = 0 := by
  ext i b; simp [leftMulR]

theorem rightMulR_zero'' : rightMulR A (0 : X → ℂ) = 0 := by
  ext i b; simp [rightMulR]

theorem regAlgProd_assoc' (hA : A.Assoc)
    (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a, b) = if i = a then 1 else 0) (a b c : X → ℂ) :
    regAlgProd A (regAlgProd A a b) c = regAlgProd A a (regAlgProd A b c) := by
  rw [← eq_leftMulR_mulVec_unit hmu (regAlgProd A (regAlgProd A a b) c),
    ← eq_leftMulR_mulVec_unit hmu (regAlgProd A a (regAlgProd A b c)), leftMulR_regAlgProd A hA,
    leftMulR_regAlgProd A hA, leftMulR_regAlgProd A hA, leftMulR_regAlgProd A hA, Matrix.mul_assoc]

/-- **A sum of pairwise orthogonal central projections is a central projection.** -/
theorem isRegCentralProj_finsum {ι : Type} (s : Finset ι) (g : ι → X → ℂ)
    (hg : ∀ i ∈ s, IsRegCentralProj A (g i))
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → regAlgProd A (g i) (g j) = 0) :
    IsRegCentralProj A (∑ i ∈ s, g i) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · unfold RegAlgCentral
    rw [additive_finsum (leftMulR A) leftMulR_zero'' (leftMulR_add' A),
      additive_finsum (rightMulR A) rightMulR_zero'' rightMulR_add'']
    exact Finset.sum_congr rfl fun i hi => (hg i hi).1
  · rw [additive_finsum (fun z => regAlgProd A z (∑ j ∈ s, g j)) (regAlgProd_zero_left _)
      (fun a b => regAlgProd_add_left a b _)]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [additive_finsum (fun z => regAlgProd A (g i) z) (regAlgProd_zero_right _)
      (fun a b => regAlgProd_add_right a b _), Finset.sum_eq_single i]
    · exact (hg i hi).2.1
    · intro j hj hji; exact horth i hi j hj (Ne.symm hji)
    · intro h; exact absurd hi h
  · have h0 : regAlgStar A (0 : X → ℂ) = 0 := by
      unfold regAlgStar; rw [leftMulR_zero'', Matrix.conjTranspose_zero, Matrix.zero_mulVec]
    have hadd : ∀ a b : X → ℂ, regAlgStar A (a + b) = regAlgStar A a + regAlgStar A b := by
      intro a b; unfold regAlgStar; rw [leftMulR_add', Matrix.conjTranspose_add, Matrix.add_mulVec]
    rw [additive_finsum (regAlgStar A) h0 hadd]
    exact Finset.sum_congr rfl fun i hi => (hg i hi).2.2

end Sums

section Cuts

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

theorem numLeft_add (a b : Fin k → ℂ) :
    numLeft M xfer roots conj keep positive d lxfer hpc R (a + b) =
      numLeft M xfer roots conj keep positive d lxfer hpc R a + numLeft M xfer roots conj keep positive d lxfer hpc R b := by
  simp only [numLeft, leftMulR_add', Matrix.add_kronecker]

theorem numLeft_zero : numLeft M xfer roots conj keep positive d lxfer hpc R 0 = 0 := by
  simp only [numLeft, leftMulR_zero'', Matrix.zero_kronecker]

theorem numRight_add (a b : Fin k → ℂ) :
    numRight M xfer roots conj keep positive d lxfer hpc R (a + b) =
      numRight M xfer roots conj keep positive d lxfer hpc R a + numRight M xfer roots conj keep positive d lxfer hpc R b := by
  ext p q
  simp [numRight, SymPlGH.Paper.numberedRightAct, mul_add, Finset.sum_add_distrib]

theorem numRight_zero : numRight M xfer roots conj keep positive d lxfer hpc R 0 = 0 := by
  ext p q
  simp [numRight, SymPlGH.Paper.numberedRightAct]

end Cuts

section Direct

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

/-- **Lemma 15.72(i) from a right cut by a central projection**: if `eG = Gr` for a central projection `r`, then
`ẽ = r sp` is a central projection below the right end projection `sp` with `eG = Gẽ`. -/
theorem left_to_right_of_rightCut (G : Matrix (Fin k × strType q [false, true])
      (Fin k × strType q [false, true]) ℂ) {sp e r : Fin k → ℂ}
    (hsp : IsRightEndProj M xfer roots conj keep positive d lxfer hpc R G sp)
    (hr : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R r)
    (her : leftCut M xfer roots conj keep positive d lxfer hpc R e G =
      rightCut M xfer roots conj keep positive d lxfer hpc R r G) :
    ∃ e' : Fin k → ℂ, IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e' ∧
      regAlgProd (frobRegAlg R) e' sp = e' ∧
      leftCut M xfer roots conj keep positive d lxfer hpc R e G =
        rightCut M xfer roots conj keep positive d lxfer hpc R e' G := by
  have hA := frobRegAlg_assoc R
  have hmu := frobRegAlg_mul_unit R
  have hsp1 : IsRegCentralProj (frobRegAlg R) sp := hsp.1
  have hr1 : IsRegCentralProj (frobRegAlg R) r := hr
  refine ⟨regAlgProd (frobRegAlg R) r sp,
    isRegCentralProj_prod hA hmu (frobRegAlg_leftMulR_adj R) hr1 hsp1, ?_, ?_⟩
  · rw [regAlgProd_assoc' hA hmu, hsp1.2.1]
  · rw [her]
    simp only [rightCut]
    rw [numRight_prod, ← Matrix.mul_assoc]
    have h := hsp.2.1
    simp only [rightCut] at h
    rw [h]

end Direct

/-- **Lemma 15.72(i) from the counts**: given the label projections of `J` on the doubled wire, the two partial traces
of the piece (`r L_{sp′}` and `r L_{sp}`, Step 6) and an injective chart into the algebra of the cut piece from a
domain of dimension `r² tr L_e` (Step 8), a central projection `e ≤ sp′` has a central projection `ẽ ≤ sp` with
`eG = Gẽ`. -/
theorem lemma_15_72_i_of_counts {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k) (x : Cs.X pieceSort)
    {sp' sp e : Fin k → ℂ}
    (hsp : IsRightEndProj M xfer roots conj keep positive d lxfer hpc R
      (pieceProj M xfer roots conj keep positive d lxfer hpc R x) sp)
    (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hle : regAlgProd (frobRegAlg R) e sp' = e)
    (hLP : SymPlGH.Paper.Section15.LabelProjections R pieceSort (pieceAction M xfer roots conj keep positive d lxfer hpc)
      (doubledCarrier M xfer roots conj keep positive d lxfer hpc))
    (dd : ℂ)
    (hR : SymPlGH.Evaluation.Odd.Codes.ptrR (pieceProj M xfer roots conj keep positive d lxfer hpc R x) =
      dd • leftMulR (frobRegAlg R) sp')
    (hL : SymPlGH.Evaluation.Odd.Codes.ptrL (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc) *
        pieceProj M xfer roots conj keep positive d lxfer hpc R x *
        (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc))ᴴ) =
      dd • leftMulR (frobRegAlg R) sp)
    {Dm : Type} [AddCommGroup Dm] [Module ℂ Dm] [FiniteDimensional ℂ Dm]
    (ch : Dm →ₗ[ℂ] Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ)
    (hinj : Function.Injective ch)
    (hc : ∀ y, leftCut M xfer roots conj keep positive d lxfer hpc R e
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x) * ch y = ch y ∧
      ch y * leftCut M xfer roots conj keep positive d lxfer hpc R e
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x) = ch y ∧
      ∀ z, ch y * numRight M xfer roots conj keep positive d lxfer hpc R z =
        numRight M xfer roots conj keep positive d lxfer hpc R z * ch y)
    (hd : (Module.finrank ℂ Dm : ℂ) = dd ^ 2 * (leftMulR (frobRegAlg R) e).trace) :
    ∃ e' : Fin k → ℂ, IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e' ∧
      regAlgProd (frobRegAlg R) e' sp = e' ∧
      leftCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) =
        rightCut M xfer roots conj keep positive d lxfer hpc R e' (pieceProj M xfer roots conj keep positive d lxfer hpc R x) := by
  obtain ⟨⟨r, hr, hi, ha, heq⟩, -⟩ := numbered_cut_and_onto R
    (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
    (pieceProj M xfer roots conj keep positive d lxfer hpc R x) e
    (pieceProj_idem M xfer roots conj keep positive d lxfer hpc R x)
    (pieceProj_herm M xfer roots conj keep positive d lxfer hpc R x)
    (fun z => pieceProj_comm_numRight M xfer roots conj keep positive d lxfer hpc R hLP x z)
    he.2.1 he.2.2 (numLeft_pieceProj_comm M xfer roots conj keep positive d lxfer hpc R x e)
    sp' sp hle hsp.2.1 dd hR hL ch hinj hc hd
  exact left_to_right_of_rightCut M xfer roots conj keep positive d lxfer hpc R _ hsp (r := r) ⟨hr, hi, ha⟩ heq.symm

end SymPlGH.Paper.Section15Steps
