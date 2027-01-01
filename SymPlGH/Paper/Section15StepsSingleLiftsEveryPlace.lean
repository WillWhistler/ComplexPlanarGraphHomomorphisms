module

public import SymPlGH.Paper.Section15StepsHostPlaces
public import SymPlGH.Paper.Section15StepsSingleLiftsStatements
public import SymPlGH.Paper.Section15StepsLiftsSecondWaySeed
public import SymPlGH.Paper.Section15StepsLiftsRealUnitPass

/-!
# Section 15.11, Lemma 15.51 ((10g)): every place survives

From (15.hostplaces) for the passages of the fine classes of rows and of columns through the host
(`HostPlacesRows`, `HostPlacesCols`): the vector `ŷ = r₁(y) u_E` of the host is transparent, so by (L3) the two
actions of a place agree on the lift of a single wire (15.diag); by (L1) the passage through a string is made
letter by letter, so it commutes with the action of the place at every junction.

* `lift_junctions_of_places`: (L1) and `l(y) = r(y)` give the projection rule at every junction.
* `junctionAt_returning_comm`, `cutLetter_transparent_of`: the cut letter passes `ŷ`.
* `everyPlace`: **Lemma 15.51** (`everyPlace_statement`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxSize 512

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Junctions

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {N : ℕ} {sort : Fin N → Bool}

/-- **The projection rule at every junction from the agreement of the two actions** (Lemma 15.51, as in
Lemma 15.45): by (L1) the passage through `S S'` is made letter by letter, by maps that commute with the two
actions, and where the lift stands at the junction the element passes from its one side to the other. -/
theorem lift_junctions_of_places {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {Xo : Type} [Fintype Xo]
    [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
      (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
    (Y : PlaceLift (pc := pc) Xo cX) (hL1 : rule_L1 Y) (y : CodeFamily.Tup (shoreFamily M) sort → ℂ)
    (hcen : ∀ η, (shoreFamily M).frameProd sort y η = (shoreFamily M).frameProd sort η y)
    (hpl : Y.Λ.bim.l y = Y.Λ.bim.r y) (S S' : List Bool) :
    relRule Y (S ++ S') (junctionAction (shoreKindCharts M) sort S S' y) := by
  set L := Y.Λ.L
  set A := CodeFamily.Tup (shoreFamily M) sort × strType q S
  set B := CodeFamily.Tup (shoreFamily M) sort × strType q S'
  set ε := strConcat (shoreKindCharts M) sort S S' with hε
  set J := junctionAction (shoreKindCharts M) sort S S' y with hJ
  set ry := adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier S) y with hry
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
  set Dom := liftDom Y S S' with hDom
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
  have hryc : ∀ η, ry * adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier S) η =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier S) η * ry := by
    intro η
    have hr := isRightActionOf_adjRight (Y := strType q S) (sort := sort) ((shoreKindCharts M).strCarrier S)
    rw [hry, ← hr.mul, ← hr.mul, hcen]
  have hDc : ((1 : Matrix L L ℂ) ⊗ₖ (ry ⊗ₖ (1 : Matrix B B ℂ))) * Dom = Dom * ((1 : Matrix L L ℂ) ⊗ₖ (ry ⊗ₖ (1 : Matrix B B ℂ))) := by
    have c1 : ((1 : Matrix L L ℂ) ⊗ₖ ry) * balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q S) (shoreFamily M) sort) =
        balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q S) (shoreFamily M) sort) * ((1 : Matrix L L ℂ) ⊗ₖ ry) :=
      balanceWith_commute_right fun η => (adjLeft_adjRight_comm _ _ _ _ _).symm
    have c2 : (ry ⊗ₖ (1 : Matrix B B ℂ)) * balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier S))
        (adjLeft (Y := strType q S') (shoreFamily M) sort) =
        balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier S))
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
        ((1 : Matrix L L ℂ) ⊗ₖ balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier S))
          (adjLeft (Y := strType q S') (shoreFamily M) sort)) =
        ((1 : Matrix L L ℂ) ⊗ₖ balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier S))
          (adjLeft (Y := strType q S') (shoreFamily M) sort)) * ((1 : Matrix L L ℂ) ⊗ₖ (ry ⊗ₖ (1 : Matrix B B ℂ))) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, c2]
    rw [hDom, liftDom, ← Matrix.mul_assoc, e1, Matrix.mul_assoc, e2, ← Matrix.mul_assoc]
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
    rw [hDom, liftDom, ← Matrix.mul_assoc, b1, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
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

end Junctions

section Place

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left} {N : ℕ}
  {sort : Fin (N + 1) → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

/-- **The action of a central element at a junction keeps the string returning to the place.** -/
theorem junctionAt_returning_comm (S S' : List Bool) {T : List Bool} (h : S ++ S' = T) (y : G → ℂ)
    (hy : ∀ η, (shoreFamily M).frameProd sort y η = (shoreFamily M).frameProd sort η y) :
    junctionAt (shoreKindCharts M) sort S S' h y * returning (shoreKindCharts M) sort pc T =
      returning (shoreKindCharts M) sort pc T * junctionAt (shoreKindCharts M) sort S S' h y := by
  subst h
  change junctionAction (shoreKindCharts M) sort S S' y *
      (adjLeft (shoreFamily M) sort pc * adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (S ++ S')) pc) =
    adjLeft (shoreFamily M) sort pc * adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (S ++ S')) pc *
      junctionAction (shoreKindCharts M) sort S S' y
  rw [← Matrix.mul_assoc, junctionAction_adjLeft_comm, Matrix.mul_assoc, junctionAction_adjRight_comm S S' y hy,
    Matrix.mul_assoc]

/-- **A vector of the host fixed by the place and transparent for the passage of a letter is transparent for the
passage of the string of that letter**, cut by the place. -/
theorem cutLetter_transparent_of (b : Bool) (t : G × strType q (padded []) → ℂ)
    (hRt : returning (shoreKindCharts M) sort pc (padded []) *ᵥ t = t)
    (h7 : Transparent (finePassOf (FP []) b) t) :
    Transparent (cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) [] [(b, false)]) t := by
  intro a c
  unfold cutStringThrough
  rw [passageBlock_mul_kron_one, ← Matrix.mulVec_mulVec, hRt]
  have e2 : passageBlock (stringThrough M d sort pc FP [] [(b, false)]) a c =
      passageBlock (letterPass d (paddedFinePass M d sort pc FP []) (b, false)) a.1 c.1 *
        passageBlock (stringPass d (paddedFinePass M d sort pc FP []) []) a.2 c.2 := rfl
  have e3 : passageBlock (stringPass d (paddedFinePass M d sort pc FP []) []) a.2 c.2 = 1 := by
    ext u v
    simp [passageBlock, stringPass, Matrix.one_apply]
  have e4 : letterPass d (paddedFinePass M d sort pc FP []) (b, false) = finePassOf (FP []) b := by
    simp [letterPass]
  rw [e2, e3, Matrix.mul_one, e4, h7 a.1 c.1]
  obtain ⟨a1, a2⟩ := a
  obtain ⟨c1, c2⟩ := c
  have hu : a2 = c2 := Subsingleton.elim _ _
  subst hu
  by_cases h : a1 = c1
  · subst h
    rw [ite_eq_left rfl]
    exact (ite_eq_left rfl).symm
  · rw [ite_eq_right h]
    exact (ite_eq_right (fun e => h (congrArg Prod.fst e))).symm

end Place

section Statement

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}

/-- **Lemma 15.51 ((10g) Every place survives).** For the passages `FPc` of Lemma 15.39 at a place `c`, with their
seeds and host, for which the action of every place at the inner junction of the host commutes with the passages of
the fine classes of rows and of columns (15.hostplaces), and the lift `P` of a single wire with (L1) and (L3):
`l(p_{c₁}) = r(p_{c₁})` on `P` (15.diag), and `R^c_{D,T}` commutes with the action of `p_{c₁}` at every junction. -/
theorem everyPlace {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
    [Nonempty pair.rightSupport] (hpc : IsPlace M sort pc)
    {FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T}
    (hSH : Corner.FinePassesSeedHost M d sort pc FPc) (hrows : HostPlacesRows M d sort pc FPc)
    (hcols : HostPlacesCols M d sort pc FPc) (b : Bool)
    (Pw : LiftedString (FP := fun T => FPc (padded T)) [(b, false)]) (hL1 : rule_L1 Pw)
    (hL3 : rule_L3_string Pw FPc) : everyPlace_statement b Pw := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := by
    obtain ⟨lnum, -⟩ := hpc
    exact ⟨N - 1, by have := lnum.isLt; omega⟩
  intro y hy
  have hcen := (isPlace_letterFacts _ _ _ hy).2.1
  have h1 : paddedFinePass M d sort pc (fun T => FPc (padded T)) [] b *
      ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ
        junctionAt (shoreKindCharts M) sort [true] [false] (T := padded []) rfl y) =
      (junctionAt (shoreKindCharts M) sort [true] [false] (T := padded []) rfl y ⊗ₖ
        (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) * paddedFinePass M d sort pc (fun T => FPc (padded T)) [] b := by
    cases b
    · exact hrows y hy
    · exact hcols y hy
  have hu : Transparent (finePassOf (FPc (padded [])) b) (hostUnit M sort pc) := by
    cases b
    · exact hSH.2.2.2.2.1
    · exact hSH.2.2.2.2.2
  have hJu : Transparent (finePassOf (FPc (padded [])) b) (hostHat M sort pc y) := Transparent.map hu h1
  have hRt : returning (shoreKindCharts M) sort pc (padded []) *ᵥ hostHat M sort pc y = hostHat M sort pc y := by
    unfold hostHat
    rw [Matrix.mulVec_mulVec, ← junctionAt_returning_comm (pc := pc) [true] [false] (T := padded []) rfl y hcen, ← Matrix.mulVec_mulVec,
      returning_hostUnit hpc]
  have hdiag : Pw.Λ.bim.l y = Pw.Λ.bim.r y :=
    (hL3.2.1 y hcen).mpr (cutLetter_transparent_of (FP := fun T => FPc (padded T)) b _ hRt hJu)
  exact ⟨h1, hdiag, fun S S' => lift_junctions_of_places Pw hL1 y hcen hdiag S S'⟩

end Statement

end SymPlGH.Paper.Section15Steps
