module

public import SymPlGH.Paper.Section15StepsLiftsJunctions
public import SymPlGH.Paper.Section15StepsLiftsPlacesGen
public import SymPlGH.Paper.Section15StepsLiftsPassingGen

/-!
# Section 15.11, Lemma 15.45 (10a): the concatenation of strings and the actions at a junction

The concatenation `ε : (𝒩 ⊗ S) ⊗ (𝒩 ⊗ S') → 𝒩 ⊗ S S'` carries `(ξ ⊗ s) ⊗ (η ⊗ s')` to
`((ξ ⊗ s) · η) ⊗ s'`, the right action of `η` on `𝒩 ⊗ S` beside `s'` (`strConcat_eq_submatrix`). Hence:

* `strConcat_balance`: `ε (r(η) ⊗ 1) = ε (1 ⊗ l(η))`, the concatenation balances the two actions;
* `strConcat_mul_balance`: `ε B = ε`, `B` the product over `𝒩`;
* `strConcat_adjLeft`: `ε (l(η) ⊗ 1) = l(η) ε`;
* `strConcat_junction`: for a central `y`, `r_{|S|}(y) ε = ε (r(y) ⊗ 1)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
open SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
attribute [default_instance 101] Matrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q} {N : ℕ} {sort : Fin N → Bool}

/-- **Lemma 15.45, second statement: the passage of the lift commutes with the action of a realisable
central projection at every junction**: by (L1) the passage through `S S'` is made letter by letter, by
maps that commute with the two actions, and where the lift stands at the junction the element passes
from its one side to the other by the first statement. -/
theorem lift_junctionsGen {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
      (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
    (Y : PlaceLiftGen (K := K) (pc := pc) Xo cX) (hL1 : rule_L1Gen (K := K) Y) (hL4 : rule_L4Gen (K := K) Y) (hR0 : liftPassage_empty_statementGen (K := K) Y)
    (y : CodeFamily.Tup (shoreFamily M) sort → ℂ) (hy : RealisableCentralProjectionGen M K sort y) (S S' : List Bool) :
    relRuleGen (K := K) Y (S ++ S') (junctionAction K sort S S' y) := by
  have hpl := lift_placesGen (K := K) Y hL4 hR0 y hy
  have hcen : ∀ η, (shoreFamily M).frameProd sort y η = (shoreFamily M).frameProd sort η y := hy.1
  set L := Y.Λ.L
  set A := CodeFamily.Tup (shoreFamily M) sort × strType q S
  set B := CodeFamily.Tup (shoreFamily M) sort × strType q S'
  set ε := strConcat K sort S S' with hε
  set J := junctionAction K sort S S' y with hJ
  set ry := adjRight (shoreFamily M) sort (K.strCarrier S) y with hry
  set R := Y.R S
  set R' := Y.R S'
  set R'' := Y.R (S ++ S')
  obtain ⟨hRR, -, hRl, hRr, -⟩ := Y.isPass S
  obtain ⟨-, -, hRl', -, -⟩ := Y.isPass S'
  obtain ⟨hRR'', -, -, -, -⟩ := Y.isPass (S ++ S')
  have hL1' := hL1 S S'
  set F1 := (ε ⊗ₖ (1 : Matrix L L ℂ)).submatrix id (Equiv.prodAssoc A B L).symm with hF1
  set F2 := ((1 : Matrix A A ℂ) ⊗ₖ R').submatrix id (Equiv.prodAssoc A L B) with hF2
  set F3 := (R ⊗ₖ (1 : Matrix B B ℂ)).submatrix id (Equiv.prodAssoc L A B).symm with hF3
  set Dom := liftDomGen (K := K) Y S S' with hDom
  -- (i) the right action of `y` on the first string passes the passage through it
  have hRr' : R * ((1 : Matrix L L ℂ) ⊗ₖ ry) = ((1 : Matrix A A ℂ) ⊗ₖ Y.Λ.bim.r y) * R := hRr y
  have hRl'' : R' * (Y.Λ.bim.l y ⊗ₖ (1 : Matrix B B ℂ)) =
      (adjLeft (Y := strType q S') (shoreFamily M) sort y ⊗ₖ (1 : Matrix L L ℂ)) * R' := hRl' y
  have hR_ry : R * ((1 : Matrix L L ℂ) ⊗ₖ ry) = ((1 : Matrix A A ℂ) ⊗ₖ Y.Λ.bim.l y) * R := by
    rw [hRr', hpl]
  have s3 : F3 * ((1 : Matrix L L ℂ) ⊗ₖ (ry ⊗ₖ (1 : Matrix B B ℂ))) =
      (((1 : Matrix A A ℂ) ⊗ₖ Y.Λ.bim.l y) ⊗ₖ (1 : Matrix B B ℂ)) * F3 := by
    rw [hF3, kron_kron_one_assoc, ← Matrix.submatrix_mul _ _ _ _ _ (Equiv.prodAssoc L A B).symm.bijective,
      ← Matrix.mul_kronecker_mul, hR_ry, Matrix.mul_kronecker_mul,
      Matrix.submatrix_mul _ _ id id _ Function.bijective_id, Matrix.submatrix_id_id]
  -- (ii) the left action of `y` on the lift passes the passage through the second string
  have s2 : F2 * (((1 : Matrix A A ℂ) ⊗ₖ Y.Λ.bim.l y) ⊗ₖ (1 : Matrix B B ℂ)) =
      ((1 : Matrix A A ℂ) ⊗ₖ (adjLeft (Y := strType q S') (shoreFamily M) sort y ⊗ₖ (1 : Matrix L L ℂ))) * F2 := by
    rw [hF2, kron_one_kron_assoc, ← Matrix.submatrix_mul _ _ _ _ _ (Equiv.prodAssoc A L B).bijective,
      ← Matrix.mul_kronecker_mul, hRl'', Matrix.mul_kronecker_mul,
      Matrix.submatrix_mul _ _ id id _ Function.bijective_id, Matrix.submatrix_id_id]
  -- (iii) at the concatenation, the left action on the second string is the action at the junction
  have hεJ : ε * ((1 : Matrix A A ℂ) ⊗ₖ adjLeft (Y := strType q S') (shoreFamily M) sort y) = J * ε := by
    rw [hε, strConcat_balance, hJ, strConcat_junction _ _ y hcen]
  have s1 : F1 * ((1 : Matrix A A ℂ) ⊗ₖ (adjLeft (Y := strType q S') (shoreFamily M) sort y ⊗ₖ (1 : Matrix L L ℂ))) =
      (J ⊗ₖ (1 : Matrix L L ℂ)) * F1 := by
    rw [hF1, kron_kron_one_assoc, ← Matrix.submatrix_mul _ _ _ _ _ (Equiv.prodAssoc A B L).symm.bijective,
      ← Matrix.mul_kronecker_mul, hεJ, Matrix.mul_kronecker_mul,
      Matrix.submatrix_mul _ _ id id _ Function.bijective_id, Matrix.submatrix_id_id]
  have s4 : F1 * F2 * F3 * ((1 : Matrix L L ℂ) ⊗ₖ (ry ⊗ₖ (1 : Matrix B B ℂ))) = (J ⊗ₖ (1 : Matrix L L ℂ)) * (F1 * F2 * F3) := by
    rw [Matrix.mul_assoc, s3, ← Matrix.mul_assoc, Matrix.mul_assoc F1, s2, ← Matrix.mul_assoc, s1]
    simp only [Matrix.mul_assoc]
  -- the domain commutes with `1 ⊗ r(y) ⊗ 1`
  have hryc : ∀ η, ry * adjRight (shoreFamily M) sort (K.strCarrier S) η =
      adjRight (shoreFamily M) sort (K.strCarrier S) η * ry := by
    intro η
    have hr := isRightActionOf_adjRight (Y := strType q S) (sort := sort) (K.strCarrier S)
    rw [hry, ← hr.mul, ← hr.mul, hcen]
  have hDc : ((1 : Matrix L L ℂ) ⊗ₖ (ry ⊗ₖ (1 : Matrix B B ℂ))) * Dom = Dom * ((1 : Matrix L L ℂ) ⊗ₖ (ry ⊗ₖ (1 : Matrix B B ℂ))) := by
    have c1 : ((1 : Matrix L L ℂ) ⊗ₖ ry) * balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q S) (shoreFamily M) sort) =
        balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q S) (shoreFamily M) sort) * ((1 : Matrix L L ℂ) ⊗ₖ ry) :=
      balanceWith_commute_right fun η => (adjLeft_adjRight_comm _ _ _ _ _).symm
    have c2 : (ry ⊗ₖ (1 : Matrix B B ℂ)) * balanceWith sort (adjRight (shoreFamily M) sort (K.strCarrier S))
        (adjLeft (Y := strType q S') (shoreFamily M) sort) =
        balanceWith sort (adjRight (shoreFamily M) sort (K.strCarrier S))
          (adjLeft (Y := strType q S') (shoreFamily M) sort) * (ry ⊗ₖ (1 : Matrix B B ℂ)) :=
      balanceWith_commute_left hryc
    have e1 : ((1 : Matrix L L ℂ) ⊗ₖ (ry ⊗ₖ (1 : Matrix B B ℂ))) *
        (balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q S) (shoreFamily M) sort) ⊗ₖ (1 : Matrix B B ℂ)).submatrix
          (Equiv.prodAssoc L A B).symm (Equiv.prodAssoc L A B).symm =
        (balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q S) (shoreFamily M) sort) ⊗ₖ (1 : Matrix B B ℂ)).submatrix
          (Equiv.prodAssoc L A B).symm (Equiv.prodAssoc L A B).symm *
        ((1 : Matrix L L ℂ) ⊗ₖ (ry ⊗ₖ (1 : Matrix B B ℂ))) := by
      rw [kron_kron_one_assoc, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, c1]
    have e2 : ((1 : Matrix L L ℂ) ⊗ₖ (ry ⊗ₖ (1 : Matrix B B ℂ))) *
        ((1 : Matrix L L ℂ) ⊗ₖ balanceWith sort (adjRight (shoreFamily M) sort (K.strCarrier S))
          (adjLeft (Y := strType q S') (shoreFamily M) sort)) =
        ((1 : Matrix L L ℂ) ⊗ₖ balanceWith sort (adjRight (shoreFamily M) sort (K.strCarrier S))
          (adjLeft (Y := strType q S') (shoreFamily M) sort)) * ((1 : Matrix L L ℂ) ⊗ₖ (ry ⊗ₖ (1 : Matrix B B ℂ))) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, c2]
    rw [hDom, liftDomGen, ← Matrix.mul_assoc, e1, Matrix.mul_assoc, e2, ← Matrix.mul_assoc]
  -- the key identity on the domain
  have hQ : F1 * F2 * F3 * Dom = R'' * ((1 : Matrix L L ℂ) ⊗ₖ ε) * Dom := hL1'
  have key : R'' * ((1 : Matrix L L ℂ) ⊗ₖ J) * ((1 : Matrix L L ℂ) ⊗ₖ ε) * Dom =
      (J ⊗ₖ (1 : Matrix L L ℂ)) * R'' * ((1 : Matrix L L ℂ) ⊗ₖ ε) * Dom := by
    calc R'' * ((1 : Matrix L L ℂ) ⊗ₖ J) * ((1 : Matrix L L ℂ) ⊗ₖ ε) * Dom
        = R'' * ((1 : Matrix L L ℂ) ⊗ₖ ε) * (((1 : Matrix L L ℂ) ⊗ₖ (ry ⊗ₖ (1 : Matrix B B ℂ))) * Dom) := by
          rw [Matrix.mul_assoc R'', ← Matrix.mul_kronecker_mul, Matrix.one_mul, hJ,
            strConcat_junction _ _ y hcen, ← hε, ← hry, ← Matrix.one_mul (1 : Matrix L L ℂ), Matrix.mul_kronecker_mul]
          simp only [Matrix.mul_assoc, Matrix.one_mul]
      _ = F1 * F2 * F3 * Dom * ((1 : Matrix L L ℂ) ⊗ₖ (ry ⊗ₖ (1 : Matrix B B ℂ))) := by
          rw [hDc, ← Matrix.mul_assoc, hQ]
      _ = (J ⊗ₖ (1 : Matrix L L ℂ)) * (F1 * F2 * F3) * Dom := by
          rw [Matrix.mul_assoc _ Dom, ← hDc, ← Matrix.mul_assoc, s4]
      _ = _ := by rw [Matrix.mul_assoc _ (F1 * F2 * F3), hQ]; simp only [Matrix.mul_assoc]
  -- `(1 ⊗ ε) Dom (1 ⊗ ε^*)` is the product over `𝒩` of the lift and `𝒩 ⊗ S S'`
  have hεD : ((1 : Matrix L L ℂ) ⊗ₖ ε) * Dom * ((1 : Matrix L L ℂ) ⊗ₖ εᴴ) =
      balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q (S ++ S')) (shoreFamily M) sort) := by
    have b1 : ((1 : Matrix L L ℂ) ⊗ₖ ε) *
        (balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q S) (shoreFamily M) sort) ⊗ₖ (1 : Matrix B B ℂ)).submatrix
          (Equiv.prodAssoc L A B).symm (Equiv.prodAssoc L A B).symm =
        balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q (S ++ S')) (shoreFamily M) sort) *
          ((1 : Matrix L L ℂ) ⊗ₖ ε) := by
      have b1p : ∀ a b : CodeFamily.Tup (shoreFamily M) sort, ((1 : Matrix L L ℂ) ⊗ₖ ε) *
          ((Y.Λ.bim.r (Pi.single a 1) ⊗ₖ adjLeft (Y := strType q S) (shoreFamily M) sort (Pi.single b 1)) ⊗ₖ
            (1 : Matrix B B ℂ)).submatrix (Equiv.prodAssoc L A B).symm (Equiv.prodAssoc L A B).symm =
          (Y.Λ.bim.r (Pi.single a 1) ⊗ₖ adjLeft (Y := strType q (S ++ S')) (shoreFamily M) sort (Pi.single b 1)) *
            ((1 : Matrix L L ℂ) ⊗ₖ ε) := by
        intro a b
        rw [← kron_kron_one_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
          Matrix.mul_one, hε, strConcat_adjLeft]
      simp only [balanceWith, sum_smul_kronecker_left, submatrix_sum_smul, Matrix.mul_sum, Matrix.sum_mul,
        Matrix.mul_smul, Matrix.smul_mul, b1p]
    rw [hDom, liftDomGen, ← Matrix.mul_assoc, b1, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_assoc ε, hε, strConcat_mul_balance, strConcatTo_coisometry]
    simp only [Matrix.mul_one, Matrix.one_kronecker_one]
  -- conclusion
  have hJB : ((1 : Matrix L L ℂ) ⊗ₖ J) *
      balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q (S ++ S')) (shoreFamily M) sort) =
      balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q (S ++ S')) (shoreFamily M) sort) *
        ((1 : Matrix L L ℂ) ⊗ₖ J) :=
    balanceWith_commute_right fun η => junctionAction_adjLeft_comm _ _ S S' y η
  have hRB : R'' * balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q (S ++ S')) (shoreFamily M) sort) = R'' :=
    mul_balance_of_gram R'' _ hRR'' (balanceWith_idem Y.Λ.bim.isRightActionOf isLeftActionOf_adjLeft)
  show R'' * ((1 : Matrix L L ℂ) ⊗ₖ J) = (J ⊗ₖ (1 : Matrix L L ℂ)) * R''
  calc R'' * ((1 : Matrix L L ℂ) ⊗ₖ J)
      = R'' * ((1 : Matrix L L ℂ) ⊗ₖ J) *
          balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q (S ++ S')) (shoreFamily M) sort) := by
        rw [Matrix.mul_assoc, hJB, ← Matrix.mul_assoc, hRB]
    _ = R'' * ((1 : Matrix L L ℂ) ⊗ₖ J) * ((1 : Matrix L L ℂ) ⊗ₖ ε) * Dom * ((1 : Matrix L L ℂ) ⊗ₖ εᴴ) := by
        rw [← hεD]; simp only [Matrix.mul_assoc]
    _ = (J ⊗ₖ (1 : Matrix L L ℂ)) * R'' * ((1 : Matrix L L ℂ) ⊗ₖ ε) * Dom * ((1 : Matrix L L ℂ) ⊗ₖ εᴴ) := by
        rw [key]
    _ = (J ⊗ₖ (1 : Matrix L L ℂ)) * R'' := by
        rw [Matrix.mul_assoc _ _ Dom, Matrix.mul_assoc, Matrix.mul_assoc, hεD, hRB]

end Shores

end SymPlGH.Paper.Section15Steps
