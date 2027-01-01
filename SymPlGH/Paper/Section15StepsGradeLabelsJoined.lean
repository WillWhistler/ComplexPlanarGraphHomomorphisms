module

public import SymPlGH.Paper.Section15StepsGrades
public import SymPlGH.Paper.Section15StepsComponentsBuiltPlaces
public import SymPlGH.Paper.Section15StepsJoinedFamily
public import SymPlGH.Evaluation.Frames.CarrierRightUnit
public import SymPlGH.Evaluation.Frames.CarrierHomOpened

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.28(iii), (iv): the label wires of the grades in the family of the coarse classes

The label wires of `𝒜_L` and `𝒜_R` join the family of the coarse classes (`joinedFamily`). The minimal projections
`P_γ` of `𝒜_b` are a reader of the fine wire `D_b` for the joined family (`joinedReader`): the application of a
matrix of `𝒜_b` to a vector, `e_γ ⊗ v ↦ P_γ v`, is natural for the coarse classes, being the composite of the
inclusion of the label wire into `D_b ⊗ D_b`, the cap of `D_b` and the unitors (`readerTheta_coarseHom`).

* `fine_transportedProjection_all`: **Lemma 15.28(ii)** for every realisable projection `q` (for `q = 0` the
  projection `U (1 ⊗ q) U^*` is zero).
* `joinedReader`, `readerTheta_joinedHom`: the `P_γ` read the fine wires for the joined family.
* `joined_numberedParts`: **Lemma 15.28(iv)** with the numbering of the joined family adjoined.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Paper.StepsNumberedAlgebra SymPlGH.Paper.StepsFamilyNumbering
  MarkedRectangularOperator
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-! ### Lemma 15.28(ii) for every projection -/

section Zero

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {Xp : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T}
  (d : FineCodeData Xp CR CL)

/-- **Lemma 15.28(ii)**: let `U` be a wire, `V : D ⊗ U → U ⊗ D` a realisable unitary with `V (𝟙 ⊗ c) = c ⊗ 𝟙` for
all `c`, and `q` a realisable projection on `U`. Then the projection `Q = V (1 ⊗ q) V^*` lies in `End(U) ⊗ 𝒜`: its
coefficients on `D` lie in `𝒜`. -/
theorem fine_transportedProjection_all (i : Bool) {k : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z] [Nonempty Z]
    (wU : Fin k → Bool) (K : Matrix (Fin k → (Fin q ⊕ Fin q)) Z ℂ) (isoK : Kᴴ * K = 1)
    (wireK : (1 : Matrix Z Z ℂ) ∈ Xp.palette.currentCodeMapBank wU wU 0 0 K K)
    {V : Matrix (Z × fineWire d i) (fineWire d i × Z) ℂ}
    (actual : V ∈ Xp.palette.currentCodeMapBank (Fin.append (fun _ : Fin 1 => d.F.shore i) wU)
      (Fin.append wU (fun _ : Fin 1 => d.F.shore i)) 0 0 (orderedProductChart (d.F.chart i) K)
      (orderedProductChart K (d.F.chart i)))
    (source : Vᴴ * V = 1) (target : V * Vᴴ = 1)
    (carry : ∀ c : Z → ℂ, V *ᵥ (fun p => c p.2) = fun p => c p.1)
    {qU : Matrix Z Z ℂ} (hq : qU ∈ Xp.palette.currentCodeMapBank wU wU 0 0 K K) (qherm : qUᴴ = qU)
    (qidem : qU * qU = qU) :
    ∀ s t : Z, (Matrix.of fun x y => (V * ((1 : Matrix (fineWire d i) (fineWire d i) ℂ) ⊗ₖ qU) * Vᴴ) (s, x) (t, y))
      ∈ fineAlgebra d i := by
  by_cases qne : qU = 0
  · subst qne
    intro s t
    have e : (Matrix.of fun x y => (V * ((1 : Matrix (fineWire d i) (fineWire d i) ℂ) ⊗ₖ (0 : Matrix Z Z ℂ)) * Vᴴ)
        (s, x) (t, y)) = 0 := by
      ext x y
      rw [Matrix.kronecker_zero, Matrix.mul_zero, Matrix.zero_mul]
      rfl
    rw [e]
    show (d.D i).commutantChannel *ᵥ entries 0 = entries 0
    have e0 : entries (0 : Matrix (fineWire d i) (fineWire d i) ℂ) = 0 := by
      funext p
      rfl
    rw [e0, Matrix.mulVec_zero]
  · exact fine_transportedProjection d i wU K isoK wireK actual source target carry hq qherm qidem qne

end Zero

/-! ### A natural decomposition by projections is a reader -/

section Generic

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **A family of projections whose decomposition `e_x ⊗ v ↦ ρ_x v` is natural is a reader.** -/
def readerOfHom {P : F.Carrier Y} {s : σ} (proj : F.X s → Matrix Y Y ℂ) (herm : ∀ x, (proj x).IsHermitian)
    (orth : ∀ x x', proj x * proj x' = if x = x' then proj x else 0) (sum : ∑ x, proj x = 1)
    (hom : CodeFamily.Carrier.Hom ((F.lineCarrier s).tensor P) P
      (Matrix.of fun y (p : F.X s × Y) => proj p.1 y p.2)) : F.Reader P s where
  proj := proj
  herm := herm
  orth := orth
  sum := sum
  natural t a c x := by
    ext y y'
    have h := congrFun (congrFun (hom t a c) y) (x, y')
    rw [CodeFamily.Carrier.tensor_pass, passageBlock_successiveCarrierPassage] at h
    simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type,
      kroneckerMap_apply, Matrix.of_apply, CodeFamily.lineCarrier_pass] at h ⊢
    rw [h]
    simp only [Finset.mul_sum, ← Fintype.sum_prod_type']
    exact Fintype.sum_equiv ⟨fun q => (q.2.2, q.1, q.2.1), fun p => (p.2.1, p.2.2, p.1), fun _ => rfl,
      fun _ => rfl⟩ _ _ (fun _ => by simp only [Equiv.coe_fn_mk]; ring)

end Generic

/-! ### The minimal projections read the fine wires for the joined family -/

section Joined

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts)
  (d : FineCodeData M.X charts.right charts.left)

local notation "Yb" b => FineProbeLabel pair.rightSupport pair.leftSupport b

/-- The cap `vec Y ↦ tr Y` of a fine wire. -/
abbrev fineCap (b : Bool) : Matrix Unit ((Yb b) × (Yb b)) ℂ :=
  CodeFamily.Carrier.onesRow (Yb b) * (coordinateCopy (C := Yb b))ᴴ

/-- The application of a matrix to a vector through the chart of the minimal projections:
`e_γ ⊗ v ↦ (P_γ v) / |P_γ|`, the inclusion of the label wire into `D ⊗ D`, the cap and the right unitor. -/
abbrev chartApply (b : Bool) : Matrix (Yb b) (Fin (d.s b) × (Yb b)) ℂ :=
  CodeFamily.Carrier.rightUnitorMat (Yb b) * (((1 : Matrix (Yb b) (Yb b) ℂ) ⊗ₖ fineCap b) *
    ((CodeFamily.Carrier.assocMat (Yb b) (Yb b) (Yb b))ᴴ * (d.B b ⊗ₖ (1 : Matrix (Yb b) (Yb b) ℂ))))

theorem chartApply_hom (b : Bool) :
    Carrier.Hom ((gradeCarrier M d b).tensor (coarseStrand M b)) (coarseStrand M b) (chartApply M d b) := by
  have hB := Carrier.Hom.restrict ((coarseStrand M b).tensor (coarseStrand M b)) (d.B b) (d.B_isometry b)
    (gradeChart_keeps M d b)
  have hcap : Carrier.Hom ((coarseStrand M b).tensor (coarseStrand M b)) (Carrier.unitC _) (fineCap b) :=
    (Carrier.hom_copy_of_carrierMagic _ (coarseStrand_magic M b)).comp
      (Carrier.hom_counit _ (coarseStrand_rowUnit M b))
  exact ((((hB.kron (Carrier.Hom.id (coarseStrand M b))).comp
    (Carrier.Hom.assoc (coarseStrand M b) (coarseStrand M b) (coarseStrand M b)).adjoint).comp
    ((Carrier.Hom.id (coarseStrand M b)).kron hcap)).comp (Carrier.hom_rightUnitor (coarseStrand M b)))

theorem chartApply_apply (b : Bool) (y : Yb b) (x : Fin (d.s b)) (y' : Yb b) :
    chartApply M d b y (x, y') = d.B b (y, y') x := by
  simp only [chartApply, fineCap, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    CodeFamily.Carrier.rightUnitorMat, CodeFamily.Carrier.onesRow, Matrix.of_apply, conjTranspose_apply,
    CodeFamily.Carrier.assocMat, coordinateCopy, Fintype.univ_unit, Finset.sum_singleton]
  simp [ite_and]

/-- **The decomposition of a fine wire by the label wire of its grades is natural for the coarse classes.** -/
theorem readerTheta_coarseHom (b : Bool) :
    Carrier.Hom ((gradeCarrier M d b).tensor (coarseStrand M b)) (coarseStrand M b) (readerTheta d b) := by
  have e : readerTheta d b = (d.D b).atomColumnLength (d.root b) • chartApply M d b := by
    refine Matrix.ext fun y p => ?_
    rcases p with ⟨x, y'⟩
    have h1 : readerTheta d b y (x, y') = (d.D b).atomColumnLength (d.root b) * d.B b (y, y') x := by
      show (d.D b).codeAtom x y y' = (d.D b).atomColumnLength (d.root b) *
        (((d.D b).atomColumnLength (d.root b))⁻¹ * (d.D b).codeAtom x y y')
      rw [← mul_assoc, mul_inv_cancel₀ ((d.D b).atomColumnLength_ne_zero (d.root b)), one_mul]
    exact h1.trans (congrArg ((d.D b).atomColumnLength (d.root b) * ·) (chartApply_apply M d b y x y').symm)
  rw [e]
  exact (chartApply_hom M d b).smul _

/-- **The decomposition of a fine wire by the label wire of its grades is natural for the joined family.** -/
theorem readerTheta_joinedHom (b : Bool) :
    Carrier.Hom (((joinedFamily M d).lineCarrier (Sum.inr b)).tensor (joinedStrand M d b)) (joinedStrand M d b)
      (readerTheta d b) := by
  intro x
  cases x with
  | inl s => exact readerTheta_coarseHom M d b s
  | inr t => exact readerTheta_hom d b t

/-- **The minimal projections `P_γ` of `𝒜_b` are a reader of the fine wire `D_b` for the joined family.** -/
def joinedReader (b : Bool) : (joinedFamily M d).Reader (joinedStrand M d b) (Sum.inr b) :=
  readerOfHom (fun x => fineLabel d b x) (fun x => (d.strandReader b).herm x) (fun x x' => (d.strandReader b).orth x x')
    (d.strandReader b).sum (readerTheta_joinedHom M d b)

end Joined

end SymPlGH.Paper.Section15Steps
