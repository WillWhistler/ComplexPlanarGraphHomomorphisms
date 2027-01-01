module

public import SymPlGH.Evaluation.Ordinary.Palette.StateRecordZCups
public import SymPlGH.Evaluation.Ordinary.Palette.StateChartAlgebraic
public import SymPlGH.Evaluation.Ordinary.Palette.StateLineCups

/-!
# The cups of the letters of the record palette at refined tags are algebraic

Theorem 17.23 (the cups of the letters: the cup of `A`, the cup of a line and the cups of a reversed
wire), Lemmas 17.8 and 17.29. The cups of the letter bends of the
record palette at refined tags have algebraic entries (`recordZ_cupF_algebraic`), at every chart of the record code
letter: on the compiled letters the record charts are the identity, the cup of `A` is the COPY cup of the strand
(`stateCupA_mem_algNum`), the unit followed by the adjoint of the product read through the permutation charts, the
cup of a line reads as one (`stateLineCup_eq`), and the cup of an odd letter is the pure bend of the whole pair read
through the permutation charts of the pairs (`statePairCup_mem_algNum`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Odd.Overlap.ShiftClock (algNum mem_algNum star_mem_algNum)
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open scoped Matrix Kronecker

/-! ## Algebraic entries under the matrix operations -/

/-- A product of matrices with algebraic entries has algebraic entries. -/
theorem mul_apply_mem_algNum {l m n : Type} [Fintype m] {A : Matrix l m ℂ} {B : Matrix m n ℂ}
    (hA : ∀ i j, A i j ∈ algNum) (hB : ∀ i j, B i j ∈ algNum) (i : l) (j : n) : (A * B) i j ∈ algNum := by
  rw [Matrix.mul_apply]
  exact sum_mem fun k _ => mul_mem (hA i k) (hB k j)

/-- A Kronecker product of matrices with algebraic entries has algebraic entries. -/
theorem kronecker_apply_mem_algNum {a b c d : Type} {A : Matrix a b ℂ} {B : Matrix c d ℂ}
    (hA : ∀ i j, A i j ∈ algNum) (hB : ∀ i j, B i j ∈ algNum) (i : a × c) (j : b × d) :
    (A ⊗ₖ B) i j ∈ algNum :=
  mul_mem (hA i.1 j.1) (hB i.2 j.2)

/-- The conjugate transpose of a matrix with algebraic entries has algebraic entries. -/
theorem conjTranspose_apply_mem_algNum {a b : Type} {A : Matrix a b ℂ} (hA : ∀ i j, A i j ∈ algNum) (i : b)
    (j : a) : Aᴴ i j ∈ algNum :=
  star_mem_algNum (hA j i)

/-- A matrix carried along an equality of its target words keeps algebraic entries. -/
theorem cast_apply_mem_algNum {Λ : Type} {F : Alphabet Λ} {X Y Y' : Word Λ} (e : Y = Y') (A : Mat F.dim X Y)
    (hA : ∀ i j, A i j ∈ algNum) : ∀ i j, (e ▸ A : Mat F.dim X Y') i j ∈ algNum := by
  subst e
  exact hA

/-- The reading of a diagram carried along an equality of its target words keeps algebraic entries. -/
theorem read'_cast_apply_mem_algNum {Λ : Type} {F : Alphabet Λ} {X Y Y' : Word Λ} (e : Y = Y')
    (D : Diagram F.Gen X Y) (hD : ∀ i j, F.read' D i j ∈ algNum) :
    ∀ i j, F.read' (e ▸ D : Diagram F.Gen X Y') i j ∈ algNum := by
  subst e
  exact hD

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))

/-! ## The cups of the palette with field lines on states -/

/-- The entries of the copy matrix are algebraic numbers. -/
theorem copyMatrix_mem_algNum (n : ℕ) (i : Fin n × Fin n) (j : Fin n) :
    SymPlGH.Evaluation.Frames.copyMatrix (Fin n) i j ∈ algNum := by
  unfold SymPlGH.Evaluation.Frames.copyMatrix
  split_ifs
  · exact one_mem _
  · exact zero_mem _

/-- **The COPY cup of the strand has algebraic entries**: the unit followed by the adjoint of the product, read through
the permutation charts. -/
theorem stateCupA_mem_algNum : ∀ i j, (stateCupA P words).1 i j ∈ algNum :=
  mul_apply_mem_algNum
    (conjTranspose_apply_mem_algNum (mul_apply_mem_algNum (mul_apply_mem_algNum
      (conjTranspose_apply_mem_algNum (stateChartL_mem_algNum P words _))
      (conjTranspose_apply_mem_algNum (copyMatrix_mem_algNum L.order))) (stateChartL_mem_algNum P words _)))
    (mul_apply_mem_algNum (mul_apply_mem_algNum (conjTranspose_apply_mem_algNum (stateChartL_mem_algNum P words _))
      (fun _ _ => one_mem _)) (stateChartL_mem_algNum P words _))

/-- The entries of the nested dual cup are algebraic. -/
theorem nestedCupDual_mem_algNum (n : ℕ) (i : (Fin n × Fin n) × (Fin n × Fin n)) (j : Unit) :
    nestedCupDual (n := n) i j ∈ algNum := by
  unfold nestedCupDual
  split_ifs
  · exact one_mem _
  · exact zero_mem _

/-- A matrix read between two other words with the same numbers of flat ports keeps algebraic entries. -/
theorem retype_mem_algNum {n : ℕ} {X Y X' Y' : Word Unit} (hX : wlen X' = wlen X) (hY : wlen Y' = wlen Y)
    (A : Matrix (Index (fun _ : Unit => n) Y) (Index (fun _ : Unit => n) X) ℂ) (hA : ∀ i j, A i j ∈ algNum) :
    ∀ i j, retype hX hY A i j ∈ algNum :=
  fun _ _ => hA _ _

/-- The entries of the pair cup matrices are algebraic. -/
theorem statePairCupMat_mem_algNum (o : Bool) : ∀ i j, statePairCupMat P words o i j ∈ algNum :=
  retype_mem_algNum _ _ _ (nestedCupDual_mem_algNum L.order)

/-- **The pure bend of the whole pair of an odd letter has algebraic entries**: the nested pair of structural cups
read through the permutation charts of the pairs. -/
theorem statePairCup_mem_algNum (o : Bool) : ∀ i j, (statePairCup P words o).1 i j ∈ algNum :=
  mul_apply_mem_algNum (mul_apply_mem_algNum (conjTranspose_apply_mem_algNum (stateChartL_mem_algNum P words _))
    (statePairCupMat_mem_algNum P words o)) (stateChartL_mem_algNum P words _)

/-- The entries of the line cups are algebraic. -/
theorem stateLineCup_mem_algNum (r : Fin L.period) (d : Bool) :
    ∀ i j, (stateLineCup P words r d).1 i j ∈ algNum := by
  intro i j
  rw [stateLineCup_eq]
  exact one_mem _

/-! ## The cups of the letter bends of the record palette at refined tags -/

section Bends

variable {P words}

variable [NeZero L.period] {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecord.TypedRecordTables Lp} (ρ : TypedRecord.CompiledRoles T L.period W)
  (σ' : Fin T.letters → CompiledLetter L.period) (hσ : ∀ x, σ' (ρ.letter x) = x)

/-- The entries of the strand cup at refined tags are algebraic. -/
theorem recordZCupA_mem_algNum (Z : ZChart P words) : ∀ i j, (recordZCupA Z).1 i j ∈ algNum := by
  have hZ : (recordZCupA Z).1 = (stateCupA P words).1 := by
    have hc := zChartL_compress_compiled Z (X := .empty) (Y := .tensor αA αA) trivial
      ⟨Option.some_ne_none _, Option.some_ne_none _⟩ (stateCupA P words).1
    ext i j
    exact (congrFun (congrFun hc i) j).trans rfl
  rw [hZ]
  exact stateCupA_mem_algNum P words

/-- The cup of a line of the record palette has algebraic entries: the line cup of the palette, which reads as one,
followed by the inverse right unitor and the associator. -/
theorem recordLetterCup_line_mem_algNum (r : Fin L.period) (d : Bool) :
    ∀ i j, (recordPalette P words).read' (recordLetterCupDiagram P words (.line r d)) i j ∈ algNum :=
  read'_cast_apply_mem_algNum (stateLineCup_word r d) _
    (mul_apply_mem_algNum (mul_apply_mem_algNum (fun _ _ => ofEquiv_mem_algNum _ _ _)
      (conjTranspose_apply_mem_algNum (fun _ _ => ofEquiv_mem_algNum _ _ _)))
      (stateLineCup_mem_algNum P words (-r) (!d)))

/-- **The cups of the letter bends of the record palette at refined tags have algebraic entries**
(Lemmas 17.27 and 17.9), at every chart of the record code letter. -/
theorem recordZ_cupF_mem_algNum (Z : ZChart P words) :
    ∀ (x : CompiledLetter L.period) i j, (recordZLetterBends ρ σ' hσ Z).cupF x i j ∈ algNum
  | .even, i, j => by
    rw [recordZLetterBends_cupF_even ρ σ' hσ Z]
    have hK : ∀ i j, ((1 : Mat (statePalette P words).dim αA αA) ⊗ₖ
        (ofEquiv (Equiv.prodUnique (Index (statePalette P words).dim αA) Unit))ᴴ) i j ∈ algNum :=
      fun _ _ => mul_mem (one_apply_mem_algNum _ _) (star_mem_algNum (ofEquiv_mem_algNum _ _ _))
    have h : ∀ i j, (((1 : Mat (statePalette P words).dim αA αA) ⊗ₖ
        (ofEquiv (Equiv.prodUnique (Index (statePalette P words).dim αA) Unit))ᴴ) *
          @id (Mat (statePalette P words).dim .empty (.tensor αA αA)) (recordZCupA Z).1 :
          Mat (statePalette P words).dim .empty (roleWord [CompiledLetter.dualL .even, .even])) i j ∈ algNum :=
      mul_apply_mem_algNum hK (recordZCupA_mem_algNum Z)
    exact cast_apply_mem_algNum (F := statePalette P words) (stateLetterCupWord_eq ρ σ' hσ .even) _ h i j
  | .odd o, i, j => by
    rw [recordZLetterBends_cupF_odd ρ σ' hσ Z o]
    exact cast_apply_mem_algNum (F := statePalette P words) (stateLetterCupWord_eq ρ σ' hσ (.odd o)) _
      (statePairCup_mem_algNum P words o) i j
  | .line r d, i, j => by
    rw [recordZLetterBends_cupF ρ σ' hσ Z (.line r d) (fun o h => by cases h)]
    exact read'_cast_apply_mem_algNum (stateLetterCupWord_eq ρ σ' hσ (.line r d)) _
      (recordLetterCup_line_mem_algNum r d) i j

/-- **The cups of the letter bends of the record palette at refined tags are algebraic** (Lemma 17.27). -/
theorem recordZ_cupF_algebraic (Z : ZChart P words) (x : CompiledLetter L.period) (i j) :
    IsAlgebraic ℚ ((recordZLetterBends ρ σ' hσ Z).cupF x i j) :=
  mem_algNum.mp (recordZ_cupF_mem_algNum ρ σ' hσ Z x i j)

end Bends

end SymPlGH.Evaluation.Ordinary.Palette
