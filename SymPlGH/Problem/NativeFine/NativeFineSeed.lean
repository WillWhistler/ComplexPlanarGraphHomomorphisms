module

public import SymPlGH.Problem.NativeFine.NativeFineCodeProduct
public import SymPlGH.Problem.NativeFine.NativeFineCodeStates
public import SymPlGH.Problem.NativeFine.NativeFineCrossingNaturality
public import SymPlGH.Problem.Ordinary.OrdinaryCodeDiagramPlacement

/-!
# Naturality of the original fine-code seed

The paid inverse and braid-defect channel give the two inclusions
and the carrier slide of a single code chart. The matrix cup and
product on that chart give the unit and multiplication equations.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.CopyPartition Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix Kronecker

variable {I : Type} [Fintype I] [DecidableEq I]
  {E : Matrix (I × I) (I × I) ℂ}

private theorem probeUnit_natural (X : Matrix (I × I) (I × I) ℂ) (units : ProbeExchangeUnits X) :
    MatrixPassNatural unitCarrierPassage X (ordinaryUniformPoint I) := by
  rw [matrixPassNatural_iff_block]
  intro d t
  cases t
  ext c b
  simp only [ordinaryUniformPoint,Matrix.sum_apply,one_smul,Fintype.sum_unique,passageBlock,
    unitCarrierPassage,Matrix.submatrix_apply,units.first,Matrix.one_apply]

private theorem normalizedFineSeed_productRead (D : SplitExpectationModel I E)
    (root : Fin D.blockCount) (exchange : Matrix (Fin D.blockCount × Fin D.blockCount)
      (Fin D.blockCount × Fin D.blockCount) ℂ)
    (iso : (D.uniformAtomChart root)ᴴ * D.uniformAtomChart root = 1) :
    let B := D.uniformAtomChart root
    let S := ordinaryCodeSeed root exchange
    S.mul.submatrix (Equiv.funUnique (Fin 1) (Fin D.blockCount)).symm
      (CodeDiagramSeed.codePairEquiv (Fin D.blockCount)) =
      D.atomColumnLength root • (Bᴴ * ((staticHostCompositionMatrix (D := I) (K := ℂ)) * (B ⊗ₖ B))) := by
  intro B S
  let α := D.atomColumnLength root
  let Δ := coordinateCopy (C := Fin D.blockCount)
  let A := Fin D.blockCount
  have copyRead := ordinaryCodeSeed_copyRead root exchange
  have multiplication : S.mul.submatrix (Equiv.funUnique (Fin 1) A).symm
      (CodeDiagramSeed.codePairEquiv A) = Δᴴ := by
    ext x ⟨a,b⟩
    let e := (Equiv.funUnique (Fin 1) A).symm
    change S.mul (e x) (Fin.append (e a) (e b)) = star (Δ (a,b) x)
    rw [copyRead (e a) (e b) (e x)]
    simp only [e.injective.eq_iff,Δ,coordinateCopy,Prod.mk.injEq,apply_ite star,star_one,star_zero]
  let M : Matrix (I × I) ((I × I) × (I × I)) ℂ := staticHostCompositionMatrix
  have host : M * (B ⊗ₖ B) = α⁻¹ • (B * Δᴴ) :=
    normalizedFineCodeMultiplication_read D root
  change _ = α • (Bᴴ * (M * (B ⊗ₖ B)))
  rw [multiplication,host,Matrix.mul_smul,← Matrix.mul_assoc,iso,Matrix.one_mul,smul_smul,
    mul_inv_cancel₀ (D.atomColumnLength_ne_zero root),one_smul]

private theorem normalizedFineSeed_unitRead (D : SplitExpectationModel I E)
    (root : Fin D.blockCount) (exchange : Matrix (Fin D.blockCount × Fin D.blockCount)
      (Fin D.blockCount × Fin D.blockCount) ℂ)
    (iso : (D.uniformAtomChart root)ᴴ * D.uniformAtomChart root = 1) :
    let B := D.uniformAtomChart root
    let S := ordinaryCodeSeed root exchange
    S.unit.submatrix (Equiv.funUnique (Fin 1) (Fin D.blockCount)).symm
      (Equiv.ofUnique (CodeWordIndex (Fin D.blockCount) 0) Unit).symm =
      (D.atomColumnLength root)⁻¹ • (Bᴴ * codeCarrierCup) := by
  intro B S
  let α := D.atomColumnLength root
  let cup : Matrix (I × I) Unit ℂ := coordinateCupColumn
  let u : Matrix (Fin D.blockCount) Unit ℂ := Matrix.of fun _ _ => 1
  have cupRead : cup = α • (B * u) := normalizedFineCodeCup_read D root
  change _ = α⁻¹ • (Bᴴ * cup)
  rw [cupRead,Matrix.mul_smul,← Matrix.mul_assoc,iso,Matrix.one_mul,
    smul_smul,inv_mul_cancel₀ (D.atomColumnLength_ne_zero root),one_smul]
  rfl

namespace NativeNeutralProbeFamily

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {Z : Type} {V : Z → Type} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
  [∀ j, Nonempty (V j)] [Nonempty (Fin l ⊕ Fin r)]
  (F : NativeNeutralProbeFamily R V) (i : Z)

local notation "emb" => P.field.complexEmbedding
local notation "Site" => V i
local notation "J" => F.chart i
local notation "Pair" => orderedProductChart J J
local notation "word" => neutralChannelWord (F.shore i)
local notation "cross" => (NativeProbeExchange.exchange (F.exchange i i))
local notation "Id" => (1 : Matrix (V i) (V i) ℂ)

/-- The paid common fine chart gives an involutive self-adjoint
seed with all four naturality equations at the original exchange. -/
theorem selfCodeSeed_laws
    {E : Matrix (Site × Site) (Site × Site) ℂ} (D : SplitExpectationModel Site E)
    (root : Fin D.blockCount) (rankOne : ∀ a, D.multiplicity a = 1)
    (uniform : ∀ a, D.size a = D.size root)
    (code : D.commutantChannel ∈ R.currentCodeMapBank word word 0 0 Pair Pair)
    (native : SupportedAnchoredExpectation (I := Site) R word 0 Pair E)
    (common : ∀ A, SupportedAnchoredExpectation (I := Site) R word 0 Pair A → E * A = E ∧ A * E = E)
    (real : ∀ x a, star (J x a) = J x a)
    (M : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
    (keep : ∀ t, emb (conj t) = star (emb t))
    (edge : ∀ a b, emb (P.block a b ^ (M.period - 1)) = star (emb (P.block a b)))
    (left : ∀ j a, emb (P.leftFields.get (M.leftLabel j) a) = star (emb (P.leftFields.get j a)))
    (right : ∀ j b, emb (P.rightFields.get (M.rightLabel j) b) = star (emb (P.rightFields.get j b)))
    (finite : (ResidueBoundaryGadget.rays R (operatorContour word word)).Finite)
    (line : ∀ a, D.codeAtom a *ᵥ (1 : Site → ℂ) = if a = root then 1 else 0) :
    let B := D.uniformAtomChart root
    let reverse := (Id ⊗ₖ B)ᴴ * (successiveCablePassage cross cross * (B ⊗ₖ Id))
    let E₀ := restrictProbePassage B (successiveCarrierPassage reverse reverse)
    let S := ordinaryCodeSeed root E₀
    S.exchange * S.exchange = 1 ∧ S.exchangeᴴ = S.exchange ∧ S.NaturalSeed S.exchangePassage := by
  intro B reverse E₀ S
  let X := F.exchange i i
  let A := Fin D.blockCount
  let P₀ := successiveCarrierPassage reverse reverse
  let I₀ := (1 : Matrix A A ℂ)
  let α := D.atomColumnLength root
  let forward := restrictBetweenCurrentCharts B B (successiveCarrierPassage cross cross)
  have bIso := D.uniformAtomChart_isometry root rankOne uniform
  obtain ⟨_,_,iso,coiso,inverse,forwardRead,reverseRead⟩ :=
    F.paid_selfCodeInverse i D root rankOne uniform code native common real M conj keep edge left right finite
  change reverse = forwardᴴ at inverse
  have rIso : reverseᴴ * reverse = 1 := by rw [inverse,Matrix.conjTranspose_conjTranspose,coiso]
  have rCoiso : reverse * reverseᴴ = 1 := by rw [inverse,Matrix.conjTranspose_conjTranspose,iso]
  have read : MatrixPassNatural reverse (successiveCablePassage cross cross) B := reverseRead
  have back : successiveCarrierPassage cross cross * (Id ⊗ₖ B) = (B ⊗ₖ Id) * reverseᴴ := by
    rw [inverse,Matrix.conjTranspose_conjTranspose]
    exact forwardRead
  obtain ⟨support,eAdj⟩ := ordinaryPairedCode_support_and_selfAdjoint cross B bIso X.iso X.coiso
    reverse rIso rCoiso read back
  have exchangeRead : S.exchangePassage = restrictProbePassage B P₀ := rfl
  have self : S.exchangeᴴ = S.exchange := by
    let e := finTwoArrowEquiv A
    change (E₀.submatrix e e)ᴴ = E₀.submatrix e e
    rw [Matrix.conjTranspose_submatrix,eAdj]
  have crossRead := (F.selfCodeCrossing_natural i D root rankOne uniform code native common real
    M conj keep edge left right finite).1
  change MatrixPassNatural (successiveCablePassage reverseᴴ reverseᴴ)
    (successiveCablePassage reverseᴴ reverseᴴ) cross at crossRead
  rw [← successiveCarrierPassage_adjoint] at crossRead
  have reverseSlide : P₀ᴴ * (cross ⊗ₖ I₀) = (I₀ ⊗ₖ cross) * P₀ᴴ := crossRead
  obtain ⟨pIso,pCoiso⟩ := successiveCarrierPassage_unitary reverse reverse rIso rCoiso rIso rCoiso
  have slide : P₀ * (I₀ ⊗ₖ cross) = (cross ⊗ₖ I₀) * P₀ := by
    calc
      _ = P₀ * (((I₀ ⊗ₖ cross) * P₀ᴴ) * P₀) := by
        rw [Matrix.mul_assoc (I₀ ⊗ₖ cross),pIso,Matrix.mul_one]
      _ = P₀ * ((P₀ᴴ * (cross ⊗ₖ I₀)) * P₀) := by rw [reverseSlide]
      _ = _ := by rw [← Matrix.mul_assoc P₀,← Matrix.mul_assoc P₀,pCoiso,Matrix.one_mul]
  have cup := ordinaryHalfPassage_cup_natural_of_flip (successiveCablePassage cross cross)
    (X.cableCup M conj keep edge left right)
  let η := ordinaryUniformPoint Site
  have ηLive : η ≠ 0 := by
    obtain ⟨a⟩ := (inferInstance : Nonempty Site)
    intro zero
    exact one_ne_zero (congrArg (fun T : Matrix Site Unit ℂ => T a ()) zero)
  let point : CodeWordIndex A 1 := fun _ => root
  let atoms (a : CodeWordIndex A 1) := D.codeAtom (a 0)
  have orthogonal (a b : CodeWordIndex A 1) : atoms a * atoms b = if a = b then atoms a else 0 :=
    (D.codeAtom_mul (a 0) (b 0)).trans (if_congr (Equiv.funUnique (Fin 1) A).injective.eq_iff rfl rfl)
  have anchor : atoms point *ᵥ (fun x => η x ()) = (fun x => η x ()) := by
    change D.codeAtom root *ᵥ (1 : Site → ℂ) = 1
    rw [line,ite_eq_left rfl]
  refine ⟨S.exchange_involutive_of_supported_unitary reverse B bIso rIso rCoiso support exchangeRead self,
    self,?_⟩
  exact ⟨S.mul_natural_of_hostProduct cross reverse B bIso α X.iso X.coiso rCoiso cup read
      (normalizedFineSeed_productRead D root E₀ bIso) exchangeRead support,
    S.unit_natural_of_hostCup cross reverse B bIso α⁻¹ X.iso X.coiso rCoiso cup read
      (normalizedFineSeed_unitRead D root E₀ bIso) exchangeRead,
    S.vacuum_natural_of_projectionReader B bIso atoms α (D.atomColumnLength_ne_zero root)
      (fun _ _ _ => rfl) point (ordinaryCodeSeed_vacuumRead root E₀) orthogonal η ηLive anchor
      cross reverse (probeUnit_natural cross X.units) rCoiso
      (projectionCodeReader_natural cross reverse B X.iso X.coiso cup read) exchangeRead,
    S.exchange_natural_of_carrierSlide cross reverse B bIso rIso rCoiso read support slide exchangeRead self⟩

end NativeNeutralProbeFamily

end SymPlGH.TwoSorted
