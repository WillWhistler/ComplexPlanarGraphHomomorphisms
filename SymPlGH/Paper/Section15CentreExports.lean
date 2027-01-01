module

public import SymPlGH.Paper.Section15CentreCornerMarks
public import SymPlGH.Paper.Section15CentreStateProducts
public import SymPlGH.Evaluation.Odd.Structure.FrobeniusFullness

@[expose] public section

attribute [local simp] Function.swap

/-!
# The summand states multiply as orthogonal idempotents (Lemma 15.17(b), step 15.p.4)

At the cut refined by the numbered centre, read the product of the host through the comparisons with the opened host
as the product of the algebra of the marks compressed to the corner (`FineCut.CentreCorner.HostMulReading`). Then the
left multiplications by the flat values of the summand states are orthogonal idempotents
(`FineCut.CentreCorner.summand_hvv`), the field `hvv` of the refined blocks.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine SymPlGH.Decision.Spaces.Pair
  SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open scoped Kronecker

attribute [local instance] StrandComponent.positionGroup

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}
  {d : FineCodeData X CR CL} {c : SymPlGH.Evaluation.Odd.Fine.FineCut d}

/-- The left multiplication by zero is zero. -/
theorem frobeniusLeftAction_zero {Xg : Type} [Fintype Xg] [DecidableEq Xg] (m : Matrix Xg (Xg × Xg) ℂ) :
    frobeniusLeftAction m 0 = 0 := by
  unfold frobeniusLeftAction insertLeftUnit
  rw [Matrix.zero_kronecker]
  simp

/-- The left multiplication by the flat unit of a host is the identity. -/
theorem leftAction_flatUnit {Kf : Type} [Ring Kf] [Algebra ℂ Kf] [StarRing Kf] {Fr : RefFrobenius Kf} {ℓ : Type}
    {Aw : ℓ → BimCat Fr} {Γ : Type} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
    (Hs : GradedHost (BalObj.monoidalDagger Aw) Γ) (laws : Hs.FrobeniusLaws) :
    frobeniusLeftAction (hostFlatMul Hs) (hostFlatUnit Hs) = 1 :=
  (hostFlat_laws Hs laws).leftUnit

namespace FineCut.CentreCorner

variable (K : FineCut.CentreCorner c)

/-- The opened host at the corner. -/
abbrev host : OpenedCarrierData (FineCut.centreWire c).centreChain.laws (FineCut.centreWire c).centreChain.std
    K.hV K.hp :=
  FineCentreWire.hostOpened (FineCut.centreWire c) K.hV K.hp K.passing.pass

/-- A column of the opened host at the corner, read on the host coordinates of the tower. -/
def toTower (u : Matrix K.host.letter.bim.ι Unit ℂ) : Matrix (Fin K.r' × (FineCut.centreWire c).host.Y) Unit ℂ :=
  Matrix.of fun i j => u i j

/-- A column on the host coordinates of the tower, read on the opened host at the corner. -/
def ofTower (u : Matrix (Fin K.r' × (FineCut.centreWire c).host.Y) Unit ℂ) : Matrix K.host.letter.bim.ι Unit ℂ :=
  Matrix.of fun i j => u i j

theorem ofTower_toTower (u : Matrix K.host.letter.bim.ι Unit ℂ) : K.ofTower (K.toTower u) = u := rfl

theorem toTower_ofTower (u : Matrix (Fin K.r' × (FineCut.centreWire c).host.Y) Unit ℂ) :
    K.toTower (K.ofTower u) = u := rfl

theorem ofTower_zero : K.ofTower 0 = 0 := rfl

/-- **The compressed summand column is the compression by `U = ι V'` of the summand column.** -/
theorem cornerColumn_numberedSummand (i : Fin (FineCut.centreWire c).z) :
    K.toTower (FineCentreWire.cornerColumn (FineCut.numberedSummand K.hV K.hp K.passing.pass i)) =
      CentreWireRelations.compress K.towerCorner * (FineCut.centreWire c).summandCol i := by
  have key : (K.V' ⊗ₖ (1 : Matrix (FineCut.centreWire c).host.Y (FineCut.centreWire c).host.Y ℂ))ᴴ *
      (((FineCut.centreWire c).refNumberingᴴ ⊗ₖ
        (1 : Matrix (FineCut.centreWire c).host.Y (FineCut.centreWire c).host.Y ℂ)) * (FineCut.centreWire c).summandCol i) =
      CentreWireRelations.compress K.towerCorner * (FineCut.centreWire c).summandCol i := by
    unfold CentreWireRelations.compress towerCorner
    rw [conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      conjTranspose_mul]
  exact key

/-- **The product of the host at the refined cut read as the product of the marks**: through the comparisons with the
opened host and the opened tensor of two opened hosts, the carried product of the host is a map `Rm` whose matrix,
after the compressed multiplication map of two compressed columns `u`, `w`, is the product of the algebra of the marks
of the columns lifted by `U = ι V'`, compressed by `U`. -/
structure HostMulReading {B : c.Bridge K.letters K.hk} (hB : c.Realizable B) where
  Rm : (succTensor K.host K.host).letter ⟶ K.host.letter
  hom_eq : BalObj.hom (FineCut.carriedStrands hB).hostMul =
    ((FineCentreWire.hostIso (FineCut.centreWire c) K.hV K.hp K.passing.pass).hom ⊗ₘ
      (FineCentreWire.hostIso (FineCut.centreWire c) K.hV K.hp K.passing.pass).hom) ≫
    (succTensorIso K.host K.host).hom ≫ Rm ≫ (FineCentreWire.hostIso (FineCut.centreWire c) K.hV K.hp K.passing.pass).inv
  mat_eq : ∀ u w : Matrix K.host.letter.bim.ι Unit ℂ,
    mat Rm * (show Matrix (succTensor K.host K.host).letter.bim.ι Unit ℂ from
      OpenedCarrierData.tensorMap K.host K.host *
      Matrix.of (fun (i : (Fin K.r' × K.host.Y) × (Fin K.r' × K.host.Y)) (_ : Unit) => (u ⊗ₖ w) i ((), ()))) =
      K.ofTower (CentreWireRelations.compress K.towerCorner *
        (frobeniusLeftAction (FineCut.centreWire c).markMul
          ((K.towerCorner ⊗ₖ (1 : Matrix (FineCut.centreWire c).host.Y (FineCut.centreWire c).host.Y ℂ)) *
            K.toTower u) *
          ((K.towerCorner ⊗ₖ (1 : Matrix (FineCut.centreWire c).host.Y (FineCut.centreWire c).host.Y ℂ)) *
            K.toTower w)))

theorem lift_cornerColumn (i : Fin (FineCut.centreWire c).z) :
    (K.towerCorner ⊗ₖ (1 : Matrix (FineCut.centreWire c).host.Y (FineCut.centreWire c).host.Y ℂ)) *
        K.toTower (FineCentreWire.cornerColumn (FineCut.numberedSummand K.hV K.hp K.passing.pass i)) =
      CentreWireRelations.rangeProj K.towerCorner * (FineCut.centreWire c).summandCol i := by
  rw [cornerColumn_numberedSummand, ← Matrix.mul_assoc]
  unfold CentreWireRelations.compress CentreWireRelations.rangeProj
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- The product column of two summand states: the summand column when they agree, zero otherwise. -/
def pairSummand (i j : Fin (FineCut.centreWire c).z) :
    Matrix (Fin (FineCut.centreWire c).refDim × K.host.Y) Unit ℂ :=
  if i = j then FineCut.numberedSummand K.hV K.hp K.passing.pass i else 0

theorem pairSummand_balanced (hbal : FineCut.SummandBalanced c) (i j : Fin (FineCut.centreWire c).z) :
    ∀ T ∈ regularAlg (FineCut.centreWire c).refMul (FineCut.centreWire c).centreChain.laws,
      openedRight (FineCut.centreWire c).refMul (FineCut.centreWire c).refUnit K.host.c T * K.pairSummand i j =
        (T ⊗ₖ (1 : Matrix K.host.Y K.host.Y ℂ)) * K.pairSummand i j := by
  intro T hT
  unfold pairSummand
  split_ifs
  · exact FineCut.numberedSummand_balanced K.hV K.hp K.passing.pass hbal i T hT
  · rw [Matrix.mul_zero, Matrix.mul_zero]

variable {K}

/-- **The product of two summand states is the summand state when they agree and zero otherwise.** -/
theorem summandState_mul {B : c.Bridge K.letters K.hk} {hB : c.Realizable B} (hbal : FineCut.SummandBalanced c)
    (Rl : CentreWireRelations (FineCut.centreWire c)) (hm : K.HostMulReading hB) (i j : Fin (FineCut.centreWire c).z) :
    FineCut.summandState K.hV K.hp K.passing.pass hbal i ≫ stateRMul (FineCut.carriedStrands hB).hostMul
      (FineCut.summandState K.hV K.hp K.passing.pass hbal j) =
      FineCentreWire.columnState (K.pairSummand_balanced hbal i j) := by
  refine (state_rmul_eq (mul := (FineCut.carriedStrands hB).hostMul) _ _).trans ?_
  refine FineCentreWire.columnState_product (FineCut.numberedSummand_balanced K.hV K.hp K.passing.pass hbal i)
    (FineCut.numberedSummand_balanced K.hV K.hp K.passing.pass hbal j) (K.pairSummand_balanced hbal i j)
    (FineCut.carriedStrands hB).hostMul hm.Rm hm.hom_eq ?_
  rw [hm.mat_eq, lift_cornerColumn, lift_cornerColumn,
    CentreWireRelations.mark_product Rl K.towerCorner_iso K.towerCorner_numbering K.towerProj_markLeft
      K.towerProj_comm]
  unfold pairSummand
  split_ifs with hij
  · rw [← cornerColumn_numberedSummand, ofTower_toTower]
  · rw [ofTower_zero]
    unfold FineCentreWire.cornerColumn
    rw [Matrix.mul_zero]
    rfl

/-- **The left multiplications by the flat values of the summand states are orthogonal idempotents** (the field
`hvv` of the refined blocks). -/
theorem summand_hvv {B : c.Bridge K.letters K.hk} {hB : c.Realizable B} (hbal : FineCut.SummandBalanced c)
    (Rl : CentreWireRelations (FineCut.centreWire c)) (hm : K.HostMulReading hB)
    (i j : Fin (FineCut.centreWire c).z) :
    frobeniusLeftAction (hostFlatMul (K.centreRefinedCut hB hbal).Ks.host)
        (hostStateVec (K.centreRefinedCut hB hbal).Ks.host ((K.centreRefinedCut hB hbal).copy i)) *
      frobeniusLeftAction (hostFlatMul (K.centreRefinedCut hB hbal).Ks.host)
        (hostStateVec (K.centreRefinedCut hB hbal).Ks.host ((K.centreRefinedCut hB hbal).copy j)) =
    if i = j then frobeniusLeftAction (hostFlatMul (K.centreRefinedCut hB hbal).Ks.host)
        (hostStateVec (K.centreRefinedCut hB hbal).Ks.host ((K.centreRefinedCut hB hbal).copy i))
    else 0 := by
  have hval : frobeniusLeftAction (hostFlatMul (K.centreRefinedCut hB hbal).Ks.host)
      (hostStateVec (K.centreRefinedCut hB hbal).Ks.host ((K.centreRefinedCut hB hbal).copy i)) *
      hostStateVec (K.centreRefinedCut hB hbal).Ks.host ((K.centreRefinedCut hB hbal).copy j) =
      if i = j then hostStateVec (K.centreRefinedCut hB hbal).Ks.host ((K.centreRefinedCut hB hbal).copy i)
      else 0 := by
    refine (hostStateVec_rmul (K.centreRefinedCut hB hbal).Ks.host _ _).symm.trans ?_
    refine (congrArg (hostStateVec (K.centreRefinedCut hB hbal).Ks.host) (summandState_mul hbal Rl hm i j)).trans ?_
    refine (FineCentreWire.columnState_refOne (K.pairSummand_balanced hbal i j)).trans ?_
    unfold pairSummand
    by_cases hij : i = j
    · subst hij
      simp only [ite_true]
      exact (FineCentreWire.columnState_refOne
        (FineCut.numberedSummand_balanced K.hV K.hp K.passing.pass hbal i)).symm
    · simp only [hij, ite_false]
      unfold FineCentreWire.cornerColumn
      rw [Matrix.mul_zero]
      exact Matrix.mul_zero _
  refine (leftAction_leftAction (hostFlat_laws (K.centreRefinedCut hB hbal).Ks.host
    (K.centreRefinedCut hB hbal).hostLaws) _ _).symm.trans
    ((congrArg (frobeniusLeftAction (hostFlatMul (K.centreRefinedCut hB hbal).Ks.host)) hval).trans ?_)
  split_ifs
  · rfl
  · exact frobeniusLeftAction_zero _

variable (K) in
/-- **The unit of the host at the refined cut read as the unit of the marks**: the flat unit of the carried host is the
comparison of the compression by `U = ι V'` of the unit of the algebra of the marks. -/
structure HostUnitReading {B : c.Bridge K.letters K.hk} (hB : c.Realizable B) : Prop where
  unit_eq : hostFlatUnit (FineCut.carriedStrands hB).host =
    mat (FineCentreWire.hostIso (FineCut.centreWire c) K.hV K.hp K.passing.pass).inv *
      K.ofTower (CentreWireRelations.compress K.towerCorner * (FineCut.centreWire c).markUnit)

theorem ofTower_sum {ι : Type} (s : Finset ι) (u : ι → Matrix (Fin K.r' × (FineCut.centreWire c).host.Y) Unit ℂ) :
    K.ofTower (∑ i ∈ s, u i) = ∑ i ∈ s, K.ofTower (u i) := by
  ext a b
  simp only [ofTower, Matrix.of_apply, Matrix.sum_apply]
  exact Matrix.sum_apply a b s u

/-- **The left multiplications by the flat values of the summand states sum to the identity** (the field `hv1` of the
refined blocks). -/
theorem summand_hv1 {B : c.Bridge K.letters K.hk} {hB : c.Realizable B} (hbal : FineCut.SummandBalanced c)
    (Rl : CentreWireRelations (FineCut.centreWire c)) (hu : K.HostUnitReading hB) :
    ∑ i, frobeniusLeftAction (hostFlatMul (K.centreRefinedCut hB hbal).Ks.host)
      (hostStateVec (K.centreRefinedCut hB hbal).Ks.host ((K.centreRefinedCut hB hbal).copy i)) = 1 := by
  have hv : ∀ i : Fin (FineCut.centreWire c).z,
      hostStateVec (K.centreRefinedCut hB hbal).Ks.host ((K.centreRefinedCut hB hbal).copy i) =
        mat (FineCentreWire.hostIso (FineCut.centreWire c) K.hV K.hp K.passing.pass).inv *
          K.ofTower (CentreWireRelations.compress K.towerCorner * (FineCut.centreWire c).summandCol i) := by
    intro i
    refine (FineCentreWire.columnState_refOne
      (FineCut.numberedSummand_balanced K.hV K.hp K.passing.pass hbal i)).trans ?_
    rw [← cornerColumn_numberedSummand, ofTower_toTower]
  refine (frobeniusLeftAction_sum (hostFlatMul (K.centreRefinedCut hB hbal).Ks.host) Finset.univ _).symm.trans ?_
  have hsum : (∑ i, hostStateVec (K.centreRefinedCut hB hbal).Ks.host ((K.centreRefinedCut hB hbal).copy i)) =
      hostFlatUnit (FineCut.carriedStrands hB).host := by
    refine (Finset.sum_congr rfl fun i _ => hv i).trans ?_
    change (∑ i : Fin (FineCut.centreWire c).z,
      mat (FineCentreWire.hostIso (FineCut.centreWire c) K.hV K.hp K.passing.pass).inv *
        K.ofTower (CentreWireRelations.compress K.towerCorner * (FineCut.centreWire c).summandCol i)) = _
    rw [← Matrix.mul_sum, ← ofTower_sum,
      CentreWireRelations.mark_sum Rl K.towerCorner_iso K.towerCorner_numbering]
    exact hu.unit_eq.symm
  exact (congrArg (frobeniusLeftAction (hostFlatMul (K.centreRefinedCut hB hbal).Ks.host)) hsum).trans
    (leftAction_flatUnit _ (K.centreRefinedCut hB hbal).hostLaws)

end FineCut.CentreCorner

end SymPlGH.Paper.Section15
