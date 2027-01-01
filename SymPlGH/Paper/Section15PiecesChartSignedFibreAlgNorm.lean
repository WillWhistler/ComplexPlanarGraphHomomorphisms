module

public import SymPlGH.Paper.Section15FrobeniusTraceForm
public import SymPlGH.Paper.Section15PiecesChartSignedFibreTrace
public import SymPlGH.Paper.Section15CentreSlicesFaithful
public import SymPlGH.Paper.Section15LoopsEqualizer
public import SymPlGH.Paper.Section15BundlesCodeHoms

/-!
# The squared norm of the unit of the grade-zero algebra and of its bundle (Lemma 15.72, Step 8)

A special dagger Frobenius algebra of matrices whose cup `m^* η` is unchanged by the plain flip is in the standard form,
and the squared norm of its unit is its dimension (`unitNorm_of_cup_flip`). The cup of the doubled wire is symmetric
(`loopCupV_symm`); a subalgebra read through an isometry `ι` whose range contains the unit `𝟙` has the cup
`(ι ⊗ ι)^* m^* 𝟙`, again symmetric: the squared norm of the unit of the grade-zero algebra `𝔄`, and of the centre, is
the dimension (`centre₀_unitNorm`, `zeroAlgUnit_norm`, `centreUnit_norm`).

Lifting respects composition and adjoints (L2), so the lift `u^♮` of a unit `u` from the unit object has the Gram
`(u^♮)^* u^♮ = ‖u‖² · 1`, and the bundled unit `u̲ = u^♮ u_∅` has the squared norm `‖u‖² ‖u_∅‖²`
(`bundleUnitVec_gram`). The bundle of the centre, a code of the family of the bundles, has `‖u̲_Z‖² = |𝒪| |Z|`
(`centreBundleCode_unitNorm`); with `‖u_Z‖² = |Z|` this gives `‖u_∅‖² = |𝒪|`, and so the bundle of the grade-zero
algebra
has `‖u̲‖² = |𝒪| |𝔄| = |𝔄̲|` (`zeroAlgCode_unitNorm`).

Paper: Lemma 15.72 (Step 8, the calculus of the lifts: the adjoint keeps norms in the coordinates at `e`);
Lemma 15.63 (Step 3, the adjoint keeps norms); Lemma 15.67; Lemma 15.17.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Paper.Section15 SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
open scoped Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-! ### The standard form from a symmetric cup -/

section Generic

variable {N : Type} [Fintype N] [DecidableEq N] {m : Matrix N (N × N) ℂ} {η : Matrix N Unit ℂ}

/-- **A special dagger Frobenius algebra with a cup unchanged by the plain flip has the unit of squared norm the
dimension.** -/
theorem unitNorm_of_cup_flip (laws : SpecialDaggerFrobeniusMatrix m η 1)
    (h : coordFlip N * (mᴴ * η) = mᴴ * η) : (ηᴴ * η) () () = Fintype.card N :=
  unitNorm_of_std laws ((std_iff laws).2 (by
    rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, laws.special, Matrix.one_mul]))

/-- The plain flip is natural: `τ (A ⊗ A) = (A ⊗ A) τ`. -/
theorem coordFlip_kron {N' : Type} [Fintype N'] [DecidableEq N'] (A : Matrix N N' ℂ) :
    coordFlip N * (A ⊗ₖ A) = (A ⊗ₖ A) * coordFlip N' := by
  ext p r
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_eq_single p.swap, Fintype.sum_eq_single r.swap]
  · simp only [coordFlip, Matrix.of_apply, Prod.swap_swap, ite_true, one_mul, mul_one, Matrix.kroneckerMap_apply,
      Prod.fst_swap, Prod.snd_swap]
    ring
  · intro x hx
    simp [coordFlip, hx]
  · intro x hx
    have h' : ¬ p = x.swap := fun h => hx (by rw [h, Prod.swap_swap])
    simp [coordFlip, h']

end Generic

/-! ### The grade-zero algebra and the centre -/

section Loops

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

/-- **The cup of the doubled wire is unchanged by the plain flip.** -/
theorem loopCup_flip (b : Bool) :
    coordFlip _ * ((loopMul d b)ᴴ * loopOnes d b) = (loopMul d b)ᴴ * loopOnes d b := by
  have hw : ∀ y₁ y₂, ((loopMul d b)ᴴ * loopOnes d b) (y₁, y₂) () = loopCupV d b y₁ y₂ := fun y₁ y₂ => by
    rw [← loopMul_adj_ones]
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  ext ⟨y₁, y₂⟩ u
  obtain ⟨⟩ := u
  rw [Matrix.mul_apply, Fintype.sum_eq_single (y₂, y₁)]
  · simp only [coordFlip, Matrix.of_apply, Prod.swap_prod_mk, ite_true, one_mul, hw]
    rw [← Matrix.transpose_apply (loopCupV d b), loopCupV_symm]
  · intro x hx
    simp only [coordFlip, Matrix.of_apply]
    rw [if_neg (fun h => hx (by rw [← Prod.swap_swap x, ← h]; rfl)), zero_mul]

variable {d}

/-- **The unit of a subalgebra of the doubled wire containing the unit has the squared norm its dimension**: for an
isometry `ι` with `ι ι^* 𝟙 = 𝟙` and normalised product and unit `α m₀`, `β ι^* 𝟙` forming a special dagger Frobenius
algebra. -/
theorem centre₀_unitNorm {b : Bool} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {ι : Matrix (stringWire d (loopWord b)) Xo ℂ} (h1 : ι * ιᴴ * loopOnes d b = loopOnes d b) {α β : ℂ}
    (laws : SpecialDaggerFrobeniusMatrix (α • centreMul₀ d b ι) (β • centreUnit₀ d b ι) 1) :
    ((β • centreUnit₀ d b ι)ᴴ * (β • centreUnit₀ d b ι)) () () = Fintype.card Xo := by
  refine unitNorm_of_cup_flip laws ?_
  have e : (α • centreMul₀ d b ι)ᴴ * (β • centreUnit₀ d b ι) =
      (star α * β) • ((ιᴴ ⊗ₖ ιᴴ) * ((loopMul d b)ᴴ * loopOnes d b)) := by
    rw [centreMul₀, centreUnit₀, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_kronecker]
    congr 1
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc ι, h1]
  rw [e, Matrix.mul_smul, ← Matrix.mul_assoc, coordFlip_kron, Matrix.mul_assoc, loopCup_flip]

end Loops

/-! ### The bundles -/

section Bundle

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces
  SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Frames.CodeFamily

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "BA" => gradeZeroAlgBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "UB" => unitBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "ZB" => centreBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "ULC" => unitLiftCol (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
  (positive := positive) (d := d) (hpc := hpc)

/-- **The unit of the grade-zero algebra has the squared norm its dimension** (Lemma 15.63, Step 3: the adjoint keeps
norms). -/
theorem zeroAlgUnit_norm :
    ((zeroAlgUnit M xfer roots conj keep positive d hpc)ᴴ * zeroAlgUnit M xfer roots conj keep positive d hpc) () () =
      Fintype.card (BA).X.Xo := by
  have laws := zeroAlgBundle_laws M xfer roots conj keep positive d hpc
  unfold zeroAlgMul zeroAlgUnit at laws
  let ι : Matrix (stringWire d (loopWord true)) (BA).X.Xo ℂ := (BA).X.incl
  have hr : ι * ιᴴ = gradeZeroProj d (loopWord true) := zeroAlgBundle_range M xfer roots conj keep positive d hpc
  have h1 : ι * ιᴴ * loopOnes d true = loopOnes d true := by rw [hr, gradeZeroProj_loopOnes]
  exact centre₀_unitNorm (ι := ι) h1 laws

/-- **The unit of the centre has the squared norm its dimension.** -/
theorem centreUnit_norm :
    ((centreUnit M xfer roots conj keep positive d hpc)ᴴ * centreUnit M xfer roots conj keep positive d hpc) () () =
      Fintype.card (ZB).X.Xo := by
  have laws := centreBundle_laws M xfer roots conj keep positive d hpc
  unfold centreMul centreUnit at laws
  let ι : Matrix (stringWire d (loopWord true)) (ZB).X.Xo ℂ := (ZB).X.incl
  have hr : ι * ιᴴ = centreProj d true := centreRange_range xfer conj keep
  have h1 : ι * ιᴴ * loopOnes d true = loopOnes d true := by
    rw [hr]
    ext z u
    have h := congrFun (centreProj_spec d true).2.2.2.2 z
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h
  exact centre₀_unitNorm (ι := ι) h1 laws

/-- **The bundled unit has the squared norm `‖u‖² ‖u_∅‖²`**: the lift `u^♮` of a unit `u` from the unit object has
the Gram `‖u‖² · 1`, lifting respecting composition and adjoints (L2). -/
theorem bundleUnitVec_gram (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc) {u : Matrix B.X.Xo (UB).X.Xo ℂ} {fl : Matrix B.L (UB).L ℂ}
    (hfl : IsLiftOf (UB).base B.base u fl) :
    ((bundleUnitVec M xfer roots conj keep positive d hpc B fl)ᴴ *
        bundleUnitVec M xfer roots conj keep positive d hpc B fl) () () =
      (uᴴ * u) () () * ((ULC)ᴴ *
        ULC) () () := by
  have h1 := isLiftOf_comp_of hfl (isLiftOf_adjoint hpc hfl)
  have hu : uᴴ * u = ((uᴴ * u) () ()) • (1 : Matrix (UB).X.Xo (UB).X.Xo ℂ) := by
    ext a b
    obtain ⟨⟩ := a
    obtain ⟨⟩ := b
    exact (mul_one _).symm
  rw [hu] at h1
  have h2 := isLiftOf_unique hpc h1 (isLiftOf_smul_of (isLiftOf_one_lift _) ((uᴴ * u) () ()))
  have hv : bundleUnitVec M xfer roots conj keep positive d hpc B fl =
      fl * ULC := by
    ext x v
    simp only [bundleUnitVec, unitLiftCol, Matrix.of_apply, Matrix.mul_apply, ← Matrix.mulVec_mulVec]
    rfl
  have h2' : flᴴ * fl = ((uᴴ * u) () ()) • (1 : Matrix (UB).L (UB).L ℂ) := h2
  rw [hv, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc flᴴ, h2', Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]

/-- **The lift of the unit of the unit object has the squared norm `|𝒪|`**, read from the bundle of the centre. -/
theorem unitLiftCol_norm (lxfer : LocalToFine D period M.X hl hr) (hZ : Nonempty (ZB).X.Xo) :
    ((ULC)ᴴ * ULC) () () = Fintype.card ((shoreFamily M).Tup bundleSort) := by
  have h := centreBundleCode_unitNorm M xfer roots conj keep positive d hpc lxfer
  have hcard := card_centreBundleCode M xfer roots conj keep positive d hpc
  have hg := bundleUnitVec_gram M xfer roots conj keep positive d hpc (centreWithProduct M xfer roots conj keep
    positive d hpc).B (centreWithProduct M xfer roots conj keep positive d hpc).hfl
  have hc : ((centreWithProduct M xfer roots conj keep positive d hpc).uᴴ *
      (centreWithProduct M xfer roots conj keep positive d hpc).u) () () = Fintype.card (ZB).X.Xo :=
    centreUnit_norm M xfer roots conj keep positive d hpc
  have e1 : ((centreWithProduct M xfer roots conj keep positive d hpc).code.ηᴴ *
      (centreWithProduct M xfer roots conj keep positive d hpc).code.η) () () =
      ((centreWithProduct M xfer roots conj keep positive d hpc).uᴴ *
        (centreWithProduct M xfer roots conj keep positive d hpc).u) () () * ((ULC)ᴴ * ULC) () () := hg
  rw [hc, h, hcard] at e1
  push_cast at e1
  have hz : (Fintype.card (ZB).X.Xo : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have key : (Fintype.card (ZB).X.Xo : ℂ) * ((ULC)ᴴ * ULC) () () =
      (Fintype.card (ZB).X.Xo : ℂ) * Fintype.card ((shoreFamily M).Tup bundleSort) := by
    rw [← e1]; ring
  exact mul_left_cancel₀ hz key

/-- The centre is nonzero when the grade-zero algebra is: both contain the unit `𝟙` of the doubled wire. -/
theorem centre_nonempty (hA : Nonempty (BA).X.Xo) : Nonempty (ZB).X.Xo := by
  obtain ⟨a⟩ := hA
  have hw : Nonempty (stringWire d (loopWord true)) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have : IsEmpty (stringWire d (BA).X.word) := hne
    have e := congrFun (congrFun (zeroAlgBundle_iso M xfer roots conj keep positive d hpc) a) a
    rw [Matrix.mul_apply, Finset.univ_eq_empty, Finset.sum_empty, Matrix.one_apply_eq] at e
    exact zero_ne_one e
  obtain ⟨w⟩ := hw
  by_contra hne
  rw [not_nonempty_iff] at hne
  have := hne
  have hP : (ZB).X.incl * (ZB).X.inclᴴ = 0 := by
    ext i j
    rw [Matrix.mul_apply, Finset.univ_eq_empty, Finset.sum_empty]
    rfl
  rw [centreRange_range xfer conj keep] at hP
  have h := congrFun (centreProj_spec d true).2.2.2.2 w
  rw [hP] at h
  have h0 : (0 : ℂ) = 1 := (congrFun (Matrix.zero_mulVec _) w).symm.trans h
  exact zero_ne_one h0

/-- **The bundle of the grade-zero algebra has the standard norm**: `‖u̲‖² = |𝔄̲|` (Lemma 15.72, Step 8). -/
theorem zeroAlgCode_unitNorm (lxfer : LocalToFine D period M.X hl hr) :
    ((zeroAlgCode M xfer roots conj keep positive d hpc).ηᴴ * (zeroAlgCode M xfer roots conj keep positive d hpc).η)
      () () = Fintype.card (zeroAlgCode M xfer roots conj keep positive d hpc).H := by
  have hg := bundleUnitVec_gram M xfer roots conj keep positive d hpc (BA)
    (zeroAlgFl_spec M xfer roots conj keep positive d hpc)
  have e1 : ((zeroAlgCode M xfer roots conj keep positive d hpc).ηᴴ *
      (zeroAlgCode M xfer roots conj keep positive d hpc).η) () () =
      ((zeroAlgUnit M xfer roots conj keep positive d hpc)ᴴ * zeroAlgUnit M xfer roots conj keep positive d hpc) () () *
        ((ULC)ᴴ * ULC) () () := hg
  have hcard : Fintype.card (zeroAlgCode M xfer roots conj keep positive d hpc).H =
      Fintype.card ((shoreFamily M).Tup bundleSort) * Fintype.card (BA).X.Xo := card_placeLift_eq hpc (BA).base
  rw [e1, zeroAlgUnit_norm, hcard]
  by_cases hA : Nonempty (BA).X.Xo
  · rw [unitLiftCol_norm M xfer roots conj keep positive d hpc lxfer (centre_nonempty M xfer roots conj keep positive
      d hpc hA)]
    push_cast; ring
  · rw [not_nonempty_iff] at hA
    rw [Fintype.card_eq_zero]
    push_cast; ring

end Bundle

end SymPlGH.Paper.Section15Steps
