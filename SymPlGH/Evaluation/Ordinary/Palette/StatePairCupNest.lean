module

public import SymPlGH.Evaluation.Ordinary.Palette.StateCutCupClosure
public import SymPlGH.Evaluation.Ordinary.Palette.StateRecordX
public import SymPlGH.Evaluation.Ordinary.Palette.ClassReads
public import SymPlGH.Evaluation.Ordinary.Palette.StandardCupMoves

/-!
# The pure bend of the whole pair through the nested COPY cups of the strand

Theorem 17.23 (the pair of mutually dual fibre bases is identified by the standard pairing, the dual basis being
the basis on a reversed wire, and the nested pair cup `Σ_{b,D} (b, D, D, b)` is inserted first), Lemma 17.7 (the
odd strand presented on the even word `A A`).

* The pair `A ⊗ A` of strands is read as the dual odd letter through the identity of the realized pair
  (`statePairToDual`), and as the odd letter followed by the empty word through the inverse right unitor of the
  realized pair (`statePairToUnitR`). Both are products of permutation charts, hence unitary
  (`statePairToDual_unitary`, `statePairToUnitR_unitary`).
* The pure bend of the whole pair of an odd letter is the nested pair of COPY cups of the strand followed by these two
  identifications (`statePairCup_eq`): in coordinates both read `(x, (y, ())) ↦ [y = rev x]` on the pairs of their
  charts (`pairCup_nest_matrix_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open scoped Matrix Kronecker

/-- **A unitary map read through unitary charts is unitary.** -/
theorem chart_sandwich_unitary {ι ι' κ μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype μ] [DecidableEq ι]
    [DecidableEq ι'] [DecidableEq κ] [DecidableEq μ] (X : Matrix ι' κ ℂ) (C : Matrix ι' ι ℂ) (Y : Matrix ι μ ℂ)
    (hX : X * Xᴴ = 1) (hX' : Xᴴ * X = 1) (hC : Cᴴ * C = 1) (hC' : C * Cᴴ = 1) (hY : Y * Yᴴ = 1)
    (hY' : Yᴴ * Y = 1) :
    (Xᴴ * C * Y)ᴴ * (Xᴴ * C * Y) = 1 ∧ (Xᴴ * C * Y) * (Xᴴ * C * Y)ᴴ = 1 := by
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  constructor
  · rw [← Matrix.mul_assoc X, hX, Matrix.one_mul, ← Matrix.mul_assoc Cᴴ, hC, Matrix.one_mul, hY']
  · rw [← Matrix.mul_assoc Y, hY, Matrix.one_mul, ← Matrix.mul_assoc C, hC', Matrix.one_mul, hX']

/-- **The identity read through unitary charts is unitary.** -/
theorem chart_sandwich_unitary_one {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq ι] [DecidableEq κ]
    [DecidableEq μ] (X : Matrix ι κ ℂ) (Y : Matrix ι μ ℂ) (hX : X * Xᴴ = 1) (hX' : Xᴴ * X = 1) (hY : Y * Yᴴ = 1)
    (hY' : Yᴴ * Y = 1) :
    (Xᴴ * (1 : Matrix ι ι ℂ) * Y)ᴴ * (Xᴴ * (1 : Matrix ι ι ℂ) * Y) = 1 ∧
      (Xᴴ * (1 : Matrix ι ι ℂ) * Y) * (Xᴴ * (1 : Matrix ι ι ℂ) * Y)ᴴ = 1 :=
  chart_sandwich_unitary X 1 Y hX hX' (by rw [Matrix.conjTranspose_one, Matrix.one_mul])
    (by rw [Matrix.conjTranspose_one, Matrix.one_mul]) hY hY'

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period)) [NeZero L.period]

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))
local notation "Pr" => (Word.tensor (Word.letter ()) (Word.letter ()) : Word Unit)

/-- **The pair of strands read as the dual odd letter** Lemma 17.7: the reading of the identity of the realized
pair `A A`. -/
def statePairToDual (o : Bool) :
    (statePalette P words).homSpan (.tensor αA αA) (.letter (some (CompiledLetter.dualL (.odd o)))) :=
  ⟨(statePalette P words).read ⟨(1 : Mat (lineExtAlph P words).dim Pr Pr), (lineExtAlph P words).one_mem Pr⟩,
    (statePalette P words).gen_mem _⟩

/-- **The pair of strands read as the odd letter followed by the empty word** Lemma 17.7: the reading of the
inverse right unitor of the realized pair `A A`. -/
def statePairToUnitR (o : Bool) :
    (statePalette P words).homSpan (.tensor αA αA) (.tensor (.letter (some (.odd o))) .empty) :=
  ⟨(statePalette P words).read
      ⟨(lineExtAlph P words).read' (X := Pr) (Y := .tensor Pr .empty) (.adjoint (.unitR Pr)),
        (lineExtAlph P words).read_mem _⟩,
    (statePalette P words).gen_mem _⟩

/-- The chart of the pair of strands is a unitary permutation. -/
theorem strandPair_chart_mul_adj :
    stateChartL P words (.tensor αA αA) * (stateChartL P words (.tensor αA αA))ᴴ = 1 := by
  have hA : stateIota P words (some CompiledLetter.even) * (stateIota P words (some CompiledLetter.even))ᴴ = 1 :=
    ofEquiv_mul_adj_self _
  change (stateIota P words (some CompiledLetter.even) ⊗ₖ stateIota P words (some CompiledLetter.even)) *
    (stateIota P words (some CompiledLetter.even) ⊗ₖ stateIota P words (some CompiledLetter.even))ᴴ = 1
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hA, Matrix.one_kronecker_one]

/-- **The pair of strands read as the dual odd letter is unitary.** -/
theorem statePairToDual_unitary (o : Bool) :
    (statePairToDual P words o).1ᴴ * (statePairToDual P words o).1 = 1 ∧
      (statePairToDual P words o).1 * (statePairToDual P words o).1ᴴ = 1 :=
  chart_sandwich_unitary_one (stateChartL P words (.letter (some (CompiledLetter.dualL (.odd o)))))
    (stateChartL P words (.tensor αA αA)) (ofEquiv_mul_adj_self _) (stateChartL_isometry P words _)
    (strandPair_chart_mul_adj P words) (stateChartL_isometry P words _)

/-- **The pair of strands read as the odd letter followed by the empty word is unitary.** -/
theorem statePairToUnitR_unitary (o : Bool) :
    (statePairToUnitR P words o).1ᴴ * (statePairToUnitR P words o).1 = 1 ∧
      (statePairToUnitR P words o).1 * (statePairToUnitR P words o).1ᴴ = 1 := by
  have hXo : stateIota P words (some (.odd o)) * (stateIota P words (some (.odd o)))ᴴ = 1 := ofEquiv_mul_adj_self _
  have hX : stateChartL P words (.tensor (.letter (some (.odd o))) .empty) *
      (stateChartL P words (.tensor (.letter (some (.odd o))) .empty))ᴴ = 1 := by
    change (stateIota P words (some (.odd o)) ⊗ₖ (1 : Matrix Unit Unit ℂ)) *
      (stateIota P words (some (.odd o)) ⊗ₖ (1 : Matrix Unit Unit ℂ))ᴴ = 1
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hXo, Matrix.conjTranspose_one, Matrix.mul_one,
      Matrix.one_kronecker_one]
  have hC : ((ofEquiv (Equiv.prodUnique (Index (lineExtAlph P words).dim Pr) Unit))ᴴ)ᴴ *
      (ofEquiv (Equiv.prodUnique (Index (lineExtAlph P words).dim Pr) Unit))ᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose, ofEquiv_mul_adj_self]
  have hC' : (ofEquiv (Equiv.prodUnique (Index (lineExtAlph P words).dim Pr) Unit))ᴴ *
      ((ofEquiv (Equiv.prodUnique (Index (lineExtAlph P words).dim Pr) Unit))ᴴ)ᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose, ofEquiv_adj_mul_self]
  exact chart_sandwich_unitary (stateChartL P words (.tensor (.letter (some (.odd o))) .empty))
    ((ofEquiv (Equiv.prodUnique (Index (lineExtAlph P words).dim Pr) Unit))ᴴ) (stateChartL P words (.tensor αA αA))
    hX (stateChartL_isometry P words _) hC hC' (strandPair_chart_mul_adj P words) (stateChartL_isometry P words _)

/-! ## The pure bend of the whole pair in coordinates -/

/-- The entries of the COPY cup of the strand in coordinates: `(a, b) ↦ [a = b]` through the permutation chart `e`. -/
theorem cupMatrix_apply {n m : ℕ} (e : Fin m ≃ Fin n) (a b : Fin m) (u : Unit) :
    (((ofEquiv e)ᴴ * (SymPlGH.Evaluation.Frames.copyMatrix (Fin n))ᴴ * (ofEquiv e ⊗ₖ ofEquiv e))ᴴ *
        ((ofEquiv e)ᴴ * (unitMatrix (n := n)) * (1 : Matrix Unit Unit ℂ))) (a, b) u = if a = b then 1 else 0 := by
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose,
    ofEquiv_adj, Matrix.mul_one]
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, ofEquiv_apply,
    SymPlGH.Evaluation.Frames.copyMatrix, unitMatrix, Equiv.eq_symm_apply, ite_and, Finset.sum_ite_eq,
    Finset.sum_ite_eq', mul_ite]

/-- The entries of a pair read as a letter through the identity: `x ↦ (a, b)` exactly when `e x = (eA a, eA b)`. -/
theorem pairDualMatrix_apply {n m k : ℕ} (e : Fin k ≃ Fin n × Fin n) (eA : Fin m ≃ Fin n) (x : Fin k)
    (a b : Fin m) :
    ((ofEquiv e)ᴴ * (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) * (ofEquiv eA ⊗ₖ ofEquiv eA)) x (a, b) =
      if e x = (eA a, eA b) then 1 else 0 := by
  rw [Matrix.mul_one, ofEquiv_adj]
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, ofEquiv_apply, Equiv.eq_symm_apply,
    Prod.ext_iff, ite_and, Finset.sum_ite_eq', mul_ite, eq_comm]

/-- The entries of a pair read as a letter followed by the empty word through the inverse right unitor. -/
theorem pairUnitRMatrix_apply {n m k : ℕ} (e : Fin k ≃ Fin n × Fin n) (eA : Fin m ≃ Fin n) (y : Fin k) (u : Unit)
    (a b : Fin m) :
    ((ofEquiv e ⊗ₖ (1 : Matrix Unit Unit ℂ))ᴴ * (ofEquiv (Equiv.prodUnique (Fin n × Fin n) Unit))ᴴ *
        (ofEquiv eA ⊗ₖ ofEquiv eA)) (y, u) (a, b) = if e y = (eA a, eA b) then 1 else 0 := by
  simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ofEquiv_adj]
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, ofEquiv_apply, Equiv.eq_symm_apply,
    Prod.ext_iff, ite_and, Finset.sum_ite_eq', mul_ite, eq_comm]
  split_ifs <;> simp

/-- The entries of the pure bend of the whole pair read through the charts `e₁`, `e₂` of the two letters. -/
theorem pairCupMatrix_apply {n k k' : ℕ} (e₁ : Fin k ≃ Fin n × Fin n) (e₂ : Fin k' ≃ Fin n × Fin n) (x : Fin k)
    (y : Fin k') (u v : Unit) :
    ((ofEquiv e₁ ⊗ₖ (ofEquiv e₂ ⊗ₖ (1 : Matrix Unit Unit ℂ)))ᴴ *
        (nestedCupDual (n := n)).submatrix (pu (Fin n × Fin n) (Fin n × Fin n)) (Equiv.refl Unit) *
        (1 : Matrix Unit Unit ℂ)) (x, (y, u)) v =
      if (e₁ x).2 = (e₂ y).1 ∧ (e₁ x).1 = (e₂ y).2 then 1 else 0 := by
  simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ofEquiv_adj, Matrix.mul_one]
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, ofEquiv_apply, Equiv.eq_symm_apply,
    nestedCupDual, Matrix.submatrix_apply, Prod.ext_iff, ite_and, Finset.sum_ite_eq, mul_ite]
  split_ifs <;> simp_all

/-- The entries of the nested pair of cups `ω₂` inside `ω₁`: `((a, b), (c, d)) ↦ ω₁ (a, d) ω₂ (b, c)`. -/
theorem nestMatrix_apply {m : ℕ} (ω₁ ω₂ : Matrix (Fin m × Fin m) Unit ℂ) (a b c d : Fin m) :
    (((ofEquiv (Equiv.prodAssoc (Fin m) (Fin m) (Fin m × Fin m)))ᴴ *
        ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ ofEquiv (Equiv.prodAssoc (Fin m) (Fin m) (Fin m)))) *
      (((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ
          ((ω₂ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * (ofEquiv (Equiv.uniqueProd (Fin m) Unit))ᴴ)) * ω₁))
        ((a, b), (c, d)) () = ω₁ (a, d) () * ω₂ (b, c) () := by
  simp only [ofEquiv_adj]
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, ofEquiv_apply, Matrix.one_apply,
    Prod.ext_iff, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', mul_ite, ite_mul]
  exact mul_comm _ _

/-- Two Kronecker deltas collapse a double sum. -/
theorem sum_sum_delta {m : ℕ} (F : Fin m → Fin m → ℂ) (a b : Fin m) :
    ∑ c, ∑ d, F c d * ((if a = d then (1 : ℂ) else 0) * (if b = c then 1 else 0)) = F b a := by
  simp [mul_ite, Finset.sum_ite_eq]

/-- A pair of chart coordinates collapses a double sum at the preimage of the pair. -/
theorem sum_sum_chart {n m : ℕ} (eA : Fin m ≃ Fin n) (p : Fin n × Fin n) (G : Fin m → Fin m → ℂ) :
    ∑ a, ∑ b, (if p = (eA a, eA b) then (1 : ℂ) else 0) * G a b = G (eA.symm p.1) (eA.symm p.2) := by
  have h : ∀ a b, (if p = (eA a, eA b) then (1 : ℂ) else 0) * G a b =
      (if eA.symm p.1 = a then 1 else 0) * ((if eA.symm p.2 = b then 1 else 0) * G a b) := by
    intro a b
    obtain ⟨p₁, p₂⟩ := p
    by_cases h₁ : eA.symm p₁ = a <;> by_cases h₂ : eA.symm p₂ = b <;>
      simp [h₁, h₂, Prod.ext_iff, ← Equiv.symm_apply_eq]
  simp only [h, ← Finset.mul_sum, Finset.sum_boole_mul, Finset.mem_univ, ite_true]

/-- **The pure bend of the whole pair through two permutation charts is the nested pair of COPY cups of the strand
followed by the two identifications of the pair**, in coordinates. -/
theorem pairCup_nest_matrix_eq {n m k k' : ℕ} (eA : Fin m ≃ Fin n) (e₁ : Fin k ≃ Fin n × Fin n)
    (e₂ : Fin k' ≃ Fin n × Fin n) (N' : Matrix ((Fin n × Fin n) × ((Fin n × Fin n) × Unit)) Unit ℂ)
    (hN : N' = (nestedCupDual (n := n)).submatrix (pu (Fin n × Fin n) (Fin n × Fin n)) (Equiv.refl Unit))
    (ω : Matrix (Fin m × Fin m) Unit ℂ)
    (hω : ω = ((ofEquiv eA)ᴴ * (SymPlGH.Evaluation.Frames.copyMatrix (Fin n))ᴴ * (ofEquiv eA ⊗ₖ ofEquiv eA))ᴴ *
      ((ofEquiv eA)ᴴ * (unitMatrix (n := n)) * (1 : Matrix Unit Unit ℂ))) :
    (ofEquiv e₁ ⊗ₖ (ofEquiv e₂ ⊗ₖ (1 : Matrix Unit Unit ℂ)))ᴴ * N' * (1 : Matrix Unit Unit ℂ) =
      (((ofEquiv e₁)ᴴ * (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) * (ofEquiv eA ⊗ₖ ofEquiv eA)) ⊗ₖ
        ((ofEquiv e₂ ⊗ₖ (1 : Matrix Unit Unit ℂ))ᴴ * (ofEquiv (Equiv.prodUnique (Fin n × Fin n) Unit))ᴴ *
          (ofEquiv eA ⊗ₖ ofEquiv eA))) *
      (((ofEquiv (Equiv.prodAssoc (Fin m) (Fin m) (Fin m × Fin m)))ᴴ *
          ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ ofEquiv (Equiv.prodAssoc (Fin m) (Fin m) (Fin m)))) *
        (((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ
            ((ω ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * (ofEquiv (Equiv.uniqueProd (Fin m) Unit))ᴴ)) * ω)) := by
  subst hN hω
  ext ⟨x, y, ⟨⟩⟩ ⟨⟩
  rw [pairCupMatrix_apply, Matrix.mul_apply]
  simp only [Fintype.sum_prod_type, Matrix.kroneckerMap_apply, pairDualMatrix_apply, pairUnitRMatrix_apply,
    nestMatrix_apply, cupMatrix_apply]
  simp only [sum_sum_delta, sum_sum_chart, Equiv.apply_symm_apply]
  split_ifs <;> simp_all [Prod.ext_iff]

/-- **The pure bend of the whole pair is the nested cup read through the flattening of the pair of pairs.** -/
theorem statePairCupMat_eq (o : Bool) :
    statePairCupMat P words o =
      (nestedCupDual (n := L.order)).submatrix (pu (Fin L.order × Fin L.order) (Fin L.order × Fin L.order))
        (Equiv.refl Unit) := by
  unfold statePairCupMat
  exact retype_eq_submatrix (X := .empty) (Y := .tensor Pr Pr) (X' := rL P words .empty)
    (Y' := rL P words (roleWord [CompiledLetter.dualL (.odd o), .odd o])) rfl rfl _ _ _
    (fun y => by funext i; fin_cases i <;> rfl) (fun x => by funext i; exact i.elim0)

/-- **The pure bend of the whole pair of an odd letter is the nested pair of COPY cups of the strand followed by the
two identifications of the pair** (Theorem 17.23, with the nested pair cup `Σ_{b,D} (b, D, D, b)`; Lemma 17.7):
the pair `A ⊗ A` on the left leg read as `Xᵛ` through the identity of the realized pair, the pair on the right
leg read as `X ⊗ 1` through its inverse right unitor. -/
theorem statePairCup_eq (o : Bool) :
    statePairCup P words o =
      cupTensorComp (cupNest (stateCupA P words) (stateCupA P words)) (statePairToDual P words o)
        (statePairToUnitR P words o) :=
  Subtype.ext (pairCup_nest_matrix_eq (wordPaletteIdx P words αA)
    (wordPaletteIdx P words (.letter (some (CompiledLetter.dualL (.odd o)))))
    (wordPaletteIdx P words (.letter (some (.odd o)))) _ (statePairCupMat_eq P words o) _ rfl)

end SymPlGH.Evaluation.Ordinary.Palette
