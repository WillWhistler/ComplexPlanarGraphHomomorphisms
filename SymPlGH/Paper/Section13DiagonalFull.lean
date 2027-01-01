module

public import SymPlGH.Paper.Section13ConjugateClosedTransfer
public import SymPlGH.Paper.Section13PrintedBoundary
public import SymPlGH.Paper.Section13LabelWireWord
public import SymPlGH.Paper.Section13LabelWireConjugationPasses
public import SymPlGH.Problem.CurrentCodeMapBankAssociator
public import SymPlGH.Evaluation.Frames.Diagonal

/-!
# Lemma 13.15 (the diagonal lemma) at a label wire of `𝒲`

Let `V` be a label wire (the range of a realisable projection on a string `u` whose legs have the
degree classes `κ`, with the isometric chart `J` of its basis and its equality structure), and let `𝒲` have finitely many lines at four legs of `V`. A
realisable unitary `P` on `V ⊗ V` that carries `1` past every vector in both orders and one basis
vector past every vector fixes the copying tensor (`DiagonalHypotheses.copy_invariant_full`).

The operator `Ω = (1 ⊗ (Δ 1)^*) (P Δ 1 ⊗ 1)` on `V` is realisable, being built from realisable maps
by juxtaposition and composition, and so are `W = Δ^* (Ω^* ⊗ 1) P Δ`, the Gram operators `Ω^* Ω`,
`W^* W` and their compressions `(G ⊗ G) Δ Δ^* (G ⊗ G)`; the adjoints are realisable by the conjugate
of a gadget (Lemma 6.6), read over a number field closed under conjugation that contains the
entries. Their powers lie on finitely many lines at four legs of `V`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Evaluation.Frames

open SymPlGH SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
  SymPlGH.TwoSorted.LabelWireRigidity SymPlGH.TwoSorted.LabelWireRigidityCurrents SymPlGH.CopyPartition
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Matrix Kronecker

/-- The positive powers of `G` lie on finitely many lines when those of `G ⊗ 1` do. -/
theorem finitePowerRays_of_kronecker_one {n I : Type} [Fintype n] [DecidableEq n] [Fintype I]
    [DecidableEq I] [Nonempty I] {G : Matrix n n ℂ}
    (h : FinitePowerRays (G ⊗ₖ (1 : Matrix I I ℂ))) : FinitePowerRays G := by
  let φ : Matrix n n ℂ →ₗ[ℂ] Matrix (n × I) (n × I) ℂ :=
    { toFun := fun M => M ⊗ₖ (1 : Matrix I I ℂ)
      map_add' := fun A B => Matrix.add_kronecker A B 1
      map_smul' := fun c A => Matrix.smul_kronecker c A 1 }
  have inj : Function.Injective φ := by
    intro A B hAB
    ext i j
    obtain ⟨x⟩ := ‹Nonempty I›
    have := congrFun (congrFun hAB (i, x)) (j, x)
    simpa [φ] using this
  have pw : ∀ k : ℕ, (G ⊗ₖ (1 : Matrix I I ℂ)) ^ k = φ (G ^ k) := by
    intro k
    induction k with
    | zero => simp [φ]
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      change ((G ^ k) ⊗ₖ (1 : Matrix I I ℂ)) * (G ⊗ₖ (1 : Matrix I I ℂ)) = (G ^ k * G) ⊗ₖ (1 : Matrix I I ℂ)
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  refine Set.Finite.of_finite_image (f := Submodule.map φ) ?_
    (Submodule.map_injective_of_injective inj).injOn
  refine h.subset ?_
  rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
  refine ⟨j, ?_⟩
  simp only [pw, projectiveRay, Submodule.map_span, Set.image_singleton]

section Bank

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P) {a : ℕ} {u : Fin a → Bool}
  {κ : Fin a → R.PortCurrent} {I : Type} [Fintype I] [DecidableEq I] (J : Matrix (Fin a → Fin l ⊕ Fin r) I ℂ)

local notation "pair" => orderedProductChart J J
local notation "word" => Fin.append u u
local notation "charge" => Fin.append κ κ

theorem append_zero_portCurrent {m n : ℕ} :
    Fin.append (0 : Fin m → R.PortCurrent) (0 : Fin n → R.PortCurrent) = 0 := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]; rfl
  · rw [Fin.append_right]; rfl

theorem zero_comp_cast {m n : ℕ} (h : m = n) :
    (0 : Fin n → R.PortCurrent) ∘ Fin.cast h = 0 := rfl

/-- **The operator `Ω` of the diagonal lemma is realisable**: `Ω = (1 ⊗ (Δ 1)^*) (P Δ 1 ⊗ 1)`, built
from the cup of `V`, its adjoint and `P` by juxtaposition and composition. -/
theorem omegaMatrix_mem_bank (Mi : BankAdjointData R) (iso : Jᴴ * J = 1)
    (wire : (1 : Matrix I I ℂ) ∈ R.currentCodeMapBank u u κ κ J J)
    (cup : (coordinateCupColumn : Matrix (I × I) Unit ℂ) ∈
      R.currentCodeMapBank Fin.elim0 word 0 charge emptyPacketChart pair)
    {Q : Matrix (I × I) (I × I) ℂ} (realisable : Q ∈ R.currentCodeMapBank word word charge charge pair pair) :
    omegaMatrix Q ∈ R.currentCodeMapBank u u κ κ J J := by
  have pairIso := orderedProductChart_isometry J J iso iso
  have qCup : Q * coordinateCupColumn ∈ R.currentCodeMapBank Fin.elim0 word 0 charge emptyPacketChart pair :=
    R.currentCodeMapBank_series (by convert pairIso) cup realisable
  have cap : (coordinateCupColumn : Matrix (I × I) Unit ℂ)ᴴ ∈
      R.currentCodeMapBank word Fin.elim0 charge 0 pair emptyPacketChart := Mi.adjoint_mem cup
  -- `Q Δ 1 ⊗ 1`, from `V` to `V ⊗ V ⊗ V`
  have x1 := R.currentCodeMapBank_parallel qCup wire
  have x1' := R.currentCodeMapBank_recastCuts (u' := u) (v' := Fin.append u word) (p' := κ)
    (q' := Fin.append κ charge) (A' := J) (B' := orderedProductChart J pair) x1 (Nat.zero_add a).symm
    (Nat.add_assoc a a a).symm (LabelWireWord.nil_append_word _ u) (append_assoc_cast u u u)
    (LabelWireWord.nil_append_word _ κ) (append_assoc_cast κ κ κ)
    (Equiv.punitProd I).symm (Equiv.prodAssoc I I I).symm
    (LabelWireWord.nil_chart_word J) (orderedProductChart_assocRight J J J)
  -- `1 ⊗ (Δ 1)^*`, from `V ⊗ V ⊗ V` to `V`
  have y1 := R.currentCodeMapBank_parallel wire cap
  have y1' := R.currentCodeMapBank_recastCuts (u' := Fin.append u word) (v' := u) (p' := Fin.append κ charge)
    (q' := κ) (A' := orderedProductChart J pair) (B' := J) y1 rfl (Nat.add_zero a).symm rfl
    (LabelWireWord.append_nil_word u _) rfl (LabelWireWord.append_nil_word κ _) (Equiv.refl _)
    (Equiv.prodPUnit I).symm
    (by ext x i; rfl) (LabelWireWord.chart_nil_word J)
  have s := R.currentCodeMapBank_series (by
    convert orderedProductChart_isometry J pair iso pairIso) x1' y1'
  convert s using 1
  ext a i
  simp only [omegaMatrix, omega_apply, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
    coordinateCupColumn, Matrix.of_apply, Equiv.prodAssoc_symm_apply, Equiv.punitProd_symm_apply,
    Equiv.prodPUnit_symm_apply, Equiv.refl_apply]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq', apply_ite star, ite_mul, mul_ite]

variable {R J}

/-- **The four powers of the diagonal lemma lie on finitely many lines**, when the adjoints of
realisable maps are realisable: `Ω^* Ω`, `W^* W` and their compressions are realisable maps at two
or four legs of `V`. -/
theorem diagonalFiniteType_of_bank [Nonempty I] (Mi : BankAdjointData R) (iso : Jᴴ * J = 1)
    (wire : (1 : Matrix I I ℂ) ∈ R.currentCodeMapBank u u κ κ J J)
    (copy : copyingTensor I ∈ R.currentCodeMapBank u word κ charge J pair)
    (ones : (Matrix.of fun (_ : I) (_ : Unit) => (1 : ℂ)) ∈
      R.currentCodeMapBank Fin.elim0 u 0 κ emptyPacketChart J)
    (finite : MarkedRectangularOperator.FiniteLinesAt R word word charge charge)
    {Q : Matrix (I × I) (I × I) ℂ} (realisable : Q ∈ R.currentCodeMapBank word word charge charge pair pair) :
    DiagonalFiniteType Q := by
  have pairIso := orderedProductChart_isometry J J iso iso
  have copyEq : copyingTensor I = copyMatrix I := by
    ext q i; rfl
  have cup := LabelWireWord.wireCup_mem_bank_word J iso copy ones
  have Ω := omegaMatrix_mem_bank R J Mi iso wire cup realisable
  have Ωs := Mi.adjoint_mem Ω
  have copyAdj := Mi.adjoint_mem copy
  rw [copyEq] at copy copyAdj
  have par {A B : Matrix I I ℂ} (hA : A ∈ R.currentCodeMapBank u u κ κ J J)
      (hB : B ∈ R.currentCodeMapBank u u κ κ J J) :
      A ⊗ₖ B ∈ R.currentCodeMapBank word word charge charge pair pair := by
    exact R.currentCodeMapBank_parallel hA hB
  have corrected : correctedPassage Q ∈ R.currentCodeMapBank word word charge charge pair pair :=
    R.currentCodeMapBank_series (by convert pairIso) realisable (par Ωs wire)
  have W : compressedPassage Q ∈ R.currentCodeMapBank u u κ κ J J := by
    have h := R.currentCodeMapBank_series (by convert pairIso)
      (R.currentCodeMapBank_series (by convert pairIso) copy corrected) copyAdj
    simpa only [compressedPassage, Matrix.mul_assoc] using h
  have Ws := Mi.adjoint_mem W
  have diag : diagonalProjection I ∈ R.currentCodeMapBank word word charge charge pair pair :=
    R.currentCodeMapBank_series (by convert iso) copyAdj copy
  have rays {M : Matrix (I × I) (I × I) ℂ} (h : M ∈ R.currentCodeMapBank word word charge charge pair pair) :
      FinitePowerRays M :=
    MarkedRectangularOperator.finitePowerRays_of_mem_currentCodeMapBank_at pair (by convert pairIso) finite h
  have gram {A : Matrix I I ℂ} (hA : A ∈ R.currentCodeMapBank u u κ κ J J) :
      FinitePowerRays A := finitePowerRays_of_kronecker_one (rays (par hA wire))
  have point {A : Matrix I I ℂ} (hA : A ∈ R.currentCodeMapBank u u κ κ J J) :
      FinitePowerRays ((A ⊗ₖ A) * diagonalProjection I * (A ⊗ₖ A)) := by
    have h1 := R.currentCodeMapBank_series (by convert pairIso) (par hA hA) diag
    have h2 := R.currentCodeMapBank_series (by convert pairIso) h1 (par hA hA)
    rw [← Matrix.mul_assoc] at h2
    exact rays h2
  have gC := R.currentCodeMapBank_series (by convert iso) Ω Ωs
  have gW := R.currentCodeMapBank_series (by convert iso) W Ws
  exact ⟨gram gC, point gC, gram gW, point gW⟩

end Bank

namespace DiagonalHypotheses

variable {l r : ℕ} {P₀ : Presentation l r} {R₀ : ResiduePalette P₀} (D₀ : FramedProductData P₀ R₀)
  {a : ℕ} {u : Fin a → Bool} {κ : Fin a → D₀.residuePalette.PortCurrent}
  {I : Type} [Fintype I] [DecidableEq I] {J : Matrix (Fin a → Fin l ⊕ Fin r) I ℂ}

local notation "pair" => orderedProductChart J J
local notation "word" => Fin.append u u
local notation "charge" => Fin.append κ κ

/-- **Lemma 13.15 (the diagonal lemma).** Let `𝒲` be given by framed product tables whose entries are
roots of unity of a common period, let `V` be a label wire of `𝒲` (the range of a realisable
projection on the string `u` whose legs have the degree classes `κ`, with the isometric chart `J` of
its basis; the identity of `V`, the copying tensor `e_a ↦ e_a ⊗ e_a` and the vector `1` realisable),
and let `𝒲` have finitely many lines at the boundary of four legs of `V`, two in and two out. Then a
realisable unitary `P` on `V ⊗ V` that carries `1` past every vector in both orders and one basis
vector `e_a` past every vector fixes the copying tensor: `P Δ = Δ`. -/
theorem copy_invariant_full (entryPeriod : ℕ) (positive : 0 < entryPeriod)
    (periodic : ∀ x y, D₀.presentation.block x y ^ entryPeriod = 1) (iso : Jᴴ * J = 1)
    (wire : (1 : Matrix I I ℂ) ∈ D₀.residuePalette.currentCodeMapBank u u κ κ J J)
    (copy : copyingTensor I ∈ D₀.residuePalette.currentCodeMapBank u word κ charge J pair)
    (ones : (Matrix.of fun (_ : I) (_ : Unit) => (1 : ℂ)) ∈
      D₀.residuePalette.currentCodeMapBank Fin.elim0 u 0 κ emptyPacketChart J)
    (finite : MarkedRectangularOperator.FiniteLinesAt D₀.residuePalette word word charge charge)
    {Q : Matrix (I × I) (I × I) ℂ}
    (realisable : Q ∈ D₀.residuePalette.currentCodeMapBank word word charge charge pair pair)
    (e : I) (h : DiagonalHypotheses Q e) :
    Q * copyMatrix I = copyMatrix I := by
  have : Nonempty I := ⟨e⟩
  obtain ⟨L, lift, keep, conj, compatible⟩ := exists_conjugateClosedExtension D₀.presentation.field
  obtain ⟨Mi⟩ := D₀.exists_bankAdjointData_coefficientExtend entryPeriod positive periodic lift keep conj
    compatible
  exact h.copy_invariant_core (diagonalFiniteType_of_bank (R := D₀.residuePalette.coefficientExtend lift) (u := u)
    (κ := κ) (J := J) Mi iso
    (currentCodeMapBank_lift (R := D₀.residuePalette) lift keep wire)
    (currentCodeMapBank_lift (R := D₀.residuePalette) lift keep copy)
    (currentCodeMapBank_lift (R := D₀.residuePalette) lift keep ones)
    (MarkedRectangularOperator.finiteLinesAt_coefficientExtend (R := D₀.residuePalette) lift finite)
    (currentCodeMapBank_lift (R := D₀.residuePalette) lift keep realisable))

/-- **Lemma 13.15 (the diagonal lemma).** The printed statement: `copy_invariant_full`. -/
alias copy_invariant := copy_invariant_full

end DiagonalHypotheses

end SymPlGH.Evaluation.Frames
