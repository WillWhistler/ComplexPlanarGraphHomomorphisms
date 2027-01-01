module

public import SymPlGH.Evaluation.Ordinary.Palette.StateRecordZBends
public import SymPlGH.Evaluation.Ordinary.Palette.StateRecordZLoop
public import SymPlGH.Evaluation.Ordinary.Palette.ClassReads

/-!
# The cups of the odd letters and of the strand in the record palette at refined tags

Lemma 17.27 (the cups of a reversed wire, the cup of `A`), Lemma 17.9,
Lemma 17.16.

* The cup of an odd letter in the record palette at refined tags is the generator given by the pure bend of the whole
  pair (`recordZCupX`); it is the pure bend of the palette with field lines on states (`recordZCupX_val`) and the cup of
  the letter bends of the record palette at refined tags (`recordZLetterBends_cupF_odd_eq`).
* On a word of compiled letters the record chart is the identity, so the range of the word of the cup of an odd letter
  is the whole word (`readProj_codeFree_pair`) and the inclusions of its two factors carry the cup state of the record
  cup to the cup state of the pure bend (`recordZ_cupStateX`, `recordZ_cupIdentifiedX`).
* The cup of `A` in the letter bends of the record palette at refined tags is the COPY cup of the strand followed by the
  inverse right unitor on its second factor (`recordZLetterBends_cupF_even`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Odd (TypedRealization)
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open scoped Matrix Kronecker

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))

/-! ## The cups of the odd letters -/

/-- **The cup of an odd letter in the record palette at refined tags**: the generator given by the pure bend of the
whole pair. -/
def recordZCupX (Z : ZChart P words) (o : Bool) :
    (recordZPalette P words Z).homSpan .empty (roleWord [CompiledLetter.dualL (.odd o), .odd o]) :=
  ⟨(recordZPalette P words Z).read' (.gen (.gen (.pairCup o))), (recordZPalette P words Z).read_mem _⟩

/-- **The cup of an odd letter of the record palette at refined tags is the pure bend of the palette with field lines
on states**: on the compiled letters the record charts are the identity. -/
theorem recordZCupX_val (Z : ZChart P words) (o : Bool) :
    (recordZCupX Z o).1 = (statePairCup P words o).1 := by
  have hc := zChartL_compress_compiled Z (X := .empty) (Y := roleWord [CompiledLetter.dualL (.odd o), .odd o])
    trivial ⟨Option.some_ne_none _, Option.some_ne_none _, trivial⟩ (statePairCup P words o).1
  ext i j
  exact (congrFun (congrFun hc i) j).trans rfl

/-- **The root followed by the copy on the realized words of `A`, in coordinates, is the COPY cup followed by the
inverse right unitor on its second factor**: both read `(a, (b, ())) ↦ [a = b]` through the permutation chart `e`. -/
theorem rootCopy_matrix_eq {n m : ℕ} (e : Fin m ≃ Fin n) (Cp : Matrix (Fin n × (Fin n × Unit)) (Fin n × Unit) ℂ)
    (Rt : Matrix (Fin n × Unit) Unit ℂ)
    (hC : Cp = (SymPlGH.Evaluation.Frames.copyMatrix (Fin n)).submatrix (pu (Fin n) (Fin n))
      (Equiv.prodUnique (Fin n) Unit))
    (hR : Rt = (unitMatrix (n := n)).submatrix (Equiv.prodUnique (Fin n) Unit) id) :
    ((ofEquiv e ⊗ₖ (ofEquiv e ⊗ₖ (1 : Matrix Unit Unit ℂ)))ᴴ *
        ((((1 : Matrix (Fin n) (Fin n) ℂ) * 1) ⊗ₖ (((1 : Matrix (Fin n) (Fin n) ℂ) * 1) ⊗ₖ
            (1 : Matrix Unit Unit ℂ))) * Cp * (((1 : Matrix (Fin n) (Fin n) ℂ) * 1) ⊗ₖ (1 : Matrix Unit Unit ℂ))ᴴ) *
        (ofEquiv e ⊗ₖ (1 : Matrix Unit Unit ℂ))) *
      ((ofEquiv e ⊗ₖ (1 : Matrix Unit Unit ℂ))ᴴ *
        ((((1 : Matrix (Fin n) (Fin n) ℂ) * 1) ⊗ₖ (1 : Matrix Unit Unit ℂ)) * Rt * (1 : Matrix Unit Unit ℂ)ᴴ) *
        (1 : Matrix Unit Unit ℂ)) =
    ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ (ofEquiv (Equiv.prodUnique (Fin m) Unit))ᴴ) *
      (((ofEquiv e)ᴴ * (SymPlGH.Evaluation.Frames.copyMatrix (Fin n))ᴴ * (ofEquiv e ⊗ₖ ofEquiv e))ᴴ *
        ((ofEquiv e)ᴴ * (unitMatrix (n := n)) * (1 : Matrix Unit Unit ℂ))) := by
  subst hC hR
  simp only [Matrix.one_mul, Matrix.one_kronecker_one, Matrix.conjTranspose_one, Matrix.mul_one,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, ofEquiv_adj]
  ext ⟨a, b, u⟩ v
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, ofEquiv_apply,
    SymPlGH.Evaluation.Frames.copyMatrix, unitMatrix, Matrix.submatrix_apply, Matrix.one_apply, Equiv.eq_symm_apply,
    ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', ite_mul, mul_ite]
  split_ifs with h
  · subst h
    rw [Finset.card_singleton, Nat.cast_one, one_mul, Nat.cast_eq_one, Finset.card_eq_one]
    exact ⟨(e a, ()), Finset.ext fun x => by simp [Prod.ext_iff, eq_comm]⟩
  · simp

section Bends

variable [NeZero L.period] {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecord.TypedRecordTables Lp} (ρ : TypedRecord.CompiledRoles T L.period W)
  (σ' : Fin T.letters → CompiledLetter L.period) (hσ : ∀ x, σ' (ρ.letter x) = x)

/-- **The cup of an odd letter in the letter bends of the record palette at refined tags is the record cup of the
letter**, on the word of the table. -/
theorem recordZLetterBends_cupF_odd_eq (Z : ZChart P words) (o : Bool) :
    (recordZLetterBends ρ σ' hσ Z).cupF (.odd o) =
      (stateLetterCupWord_eq ρ σ' hσ (.odd o) ▸ ((recordZCupX Z o).1 :
          Mat (statePalette P words).dim .empty (roleWord [CompiledLetter.dualL (.odd o), .odd o])) :
        Mat (statePalette P words).dim .empty
          (TypedRecord.ofList (TypedRecord.CodeLegs.someL σ')
            [ρ.letter (CompiledLetter.dualL (.odd o)), ρ.letter (.odd o)])) := by
  rw [recordZLetterBends_cupF_odd ρ σ' hσ Z o, recordZCupX_val]

/-- A word equality carries the reading of a diagram along it. -/
theorem read'_cast_eq {F : Alphabet (PLetter L.period)} {Y Y' : Word (PLetter L.period)} (e : Y = Y')
    (D : Diagram F.Gen .empty Y) (X : Mat F.dim .empty Y) (h : F.read' D = X) :
    F.read' (e ▸ D : Diagram F.Gen .empty Y') = (e ▸ X : Mat F.dim .empty Y') := by
  subst e
  exact h

/-- **The cup of `A` in the letter bends of the record palette at refined tags is the COPY cup of the strand followed
by the inverse right unitor on its second factor** (Lemmas 17.27 and 17.19): the root followed by the copy is the unit
followed by the adjoint of the product, `Σ_i e_i ⊗ e_i`, on the word `A ⊗ (A ⊗ 1)`. -/
theorem recordZLetterBends_cupF_even (Z : ZChart P words) :
    (recordZLetterBends ρ σ' hσ Z).cupF .even =
      (stateLetterCupWord_eq ρ σ' hσ .even ▸
        (((1 : Mat (statePalette P words).dim αA αA) ⊗ₖ
          (ofEquiv (Equiv.prodUnique (Index (statePalette P words).dim αA) Unit))ᴴ) *
            @id (Mat (statePalette P words).dim .empty (.tensor αA αA)) (recordZCupA Z).1 :
            Mat (statePalette P words).dim .empty (roleWord [CompiledLetter.dualL .even, .even])) :
        Mat (statePalette P words).dim .empty
          (TypedRecord.ofList (TypedRecord.CodeLegs.someL σ')
            [ρ.letter (CompiledLetter.dualL .even), ρ.letter .even])) := by
  rw [recordZLetterBends_cupF ρ σ' hσ Z .even (fun o h => by cases h)]
  refine read'_cast_eq (stateLetterCupWord_eq ρ σ' hσ .even) (recordLetterCupDiagram P words .even) _ ?_
  have hZ : (recordZCupA Z).1 = (stateCupA P words).1 := by
    have hc := zChartL_compress_compiled Z (X := .empty) (Y := .tensor αA αA) trivial
      ⟨Option.some_ne_none _, Option.some_ne_none _⟩ (stateCupA P words).1
    ext i j
    exact (congrFun (congrFun hc i) j).trans rfl
  rw [hZ]
  exact rootCopy_matrix_eq (wordPaletteIdx P words αA) _ _ (read_copy P words trivial) (read_root P words trivial)

end Bends

/-! ## The cup states of the odd letters -/

section Reading

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable {d : MonoidalDagger Q} (Z : ZChart P words)
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d) (statePalette P words))

/-- **The range of the word of the cup of an odd letter is the whole word**: on a compiled letter the record chart is
the identity. -/
theorem readProj_codeFree_pair (o : Bool) :
    R.readProj (stateZRealization P words Z) (roleWord [CompiledLetter.dualL (.odd o), .odd o]) = 𝟙 _ := by
  refine (R.G_congr ?_).trans (R.G_one _)
  change ((1 : Matrix (Fin (stateDim P (some (CompiledLetter.dualL (.odd o)))))
      (Fin (stateDim P (some (CompiledLetter.dualL (.odd o))))) ℂ) ⊗ₖ
      ((1 : Matrix (Fin (stateDim P (some (.odd o)))) (Fin (stateDim P (some (.odd o)))) ℂ) ⊗ₖ
        (1 : Matrix Unit Unit ℂ))) *
    ((1 : Matrix (Fin (stateDim P (some (CompiledLetter.dualL (.odd o)))))
      (Fin (stateDim P (some (CompiledLetter.dualL (.odd o))))) ℂ) ⊗ₖ
      ((1 : Matrix (Fin (stateDim P (some (.odd o)))) (Fin (stateDim P (some (.odd o)))) ℂ) ⊗ₖ
        (1 : Matrix Unit Unit ℂ)))ᴴ = 1
  rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.conjTranspose_one, Matrix.mul_one]

/-- The inclusion of the dual odd letter of the record reading into the letter of the reading. -/
abbrev recordZDualIncl (o : Bool) :
    (recordZReading Z R).w (.letter (some (CompiledLetter.dualL (.odd o)))) ⟶
      R.w (.letter (some (CompiledLetter.dualL (.odd o)))) :=
  R.rangeIncl (stateZRealization P words Z) (stateZRealization_expands Z) _

/-- The inclusion of the odd letter, followed by the unit, of the record reading into the reading. -/
abbrev recordZOddIncl (o : Bool) :
    (recordZReading Z R).w (.tensor (.letter (some (.odd o))) .empty) ⟶
      R.w (.tensor (.letter (some (.odd o))) .empty) :=
  R.rangeIncl (stateZRealization P words Z) (stateZRealization_expands Z) _

/-- **The inclusions of the factors carry the cup state of the record cup of an odd letter to the cup state of the
pure bend** (Lemma 17.27, the cups of a reversed wire). -/
theorem recordZ_cupStateX (o : Bool) :
    ((recordZReading Z R).e₀.inv ≫ (recordZReading Z R).G (recordZCupX Z o) ≫
        ((recordZReading Z R).e (.letter (some (CompiledLetter.dualL (.odd o))))
          (.tensor (.letter (some (.odd o))) .empty)).hom) ≫
        (recordZDualIncl Z R o ⊗ₘ recordZOddIncl Z R o) =
      R.e₀.inv ≫ R.G (statePairCup P words o) ≫
        (R.e (.letter (some (CompiledLetter.dualL (.odd o)))) (.tensor (.letter (some (.odd o))) .empty)).hom := by
  have h2 := R.readExpand_compress (stateZRealization P words Z) (stateZRealization_expands Z)
    (subMap _ _ _ (recordZCupX Z o)) (statePairCup P words o) rfl
  have h3 := R.readProj_empty (stateZRealization P words Z)
  have h4 := readProj_codeFree_pair Z R o
  refine (ofRealizationIn_cupState (stateZRealization P words Z) (stateZRealization_expands Z) R
    (subMap _ _ _ (recordZCupX Z o))).trans ?_
  refine congrArg (fun k => R.e₀.inv ≫ k ≫ (R.e _ _).hom) (h2.trans ?_)
  exact (congrArg₂ (fun a b => a ≫ R.G (statePairCup P words o) ≫ b) h3 h4).trans
    ((Category.id_comp _).trans (Category.comp_id _))

/-- **The record cup of an odd letter is identified with the pure bend** by the unitary inclusions of its factors. -/
theorem recordZ_cupIdentifiedX (o : Bool) :
    CupIdentified R (recordZReading Z R) (statePairCup P words o) (recordZCupX Z o) (recordZDualIncl Z R o)
      (recordZOddIncl Z R o) := by
  refine ⟨?_, ?_, ?_, ?_, recordZ_cupStateX Z R o⟩
  · exact (congrArg (recordZDualIncl Z R o ≫ ·)
      (R.adjoint_rangeIncl (stateZRealization P words Z) (stateZRealization_expands Z) _)).trans
        (R.rangeIncl_out (stateZRealization P words Z) (stateZRealization_expands Z) _)
  · exact (congrArg (· ≫ recordZDualIncl Z R o)
      (R.adjoint_rangeIncl (stateZRealization P words Z) (stateZRealization_expands Z) _)).trans
        ((R.rangeOut_incl (stateZRealization P words Z) (stateZRealization_expands Z) _).trans
          ((R.G_congr (by
            change (1 : Matrix (Fin (stateDim P (some (CompiledLetter.dualL (.odd o)))))
              (Fin (stateDim P (some (CompiledLetter.dualL (.odd o))))) ℂ) *
              (1 : Matrix (Fin (stateDim P (some (CompiledLetter.dualL (.odd o)))))
                (Fin (stateDim P (some (CompiledLetter.dualL (.odd o))))) ℂ)ᴴ = 1
            rw [Matrix.conjTranspose_one, Matrix.mul_one])).trans (R.G_one _)))
  · exact (congrArg (recordZOddIncl Z R o ≫ ·)
      (R.adjoint_rangeIncl (stateZRealization P words Z) (stateZRealization_expands Z) _)).trans
        (R.rangeIncl_out (stateZRealization P words Z) (stateZRealization_expands Z) _)
  · exact (congrArg (· ≫ recordZOddIncl Z R o)
      (R.adjoint_rangeIncl (stateZRealization P words Z) (stateZRealization_expands Z) _)).trans
        ((R.rangeOut_incl (stateZRealization P words Z) (stateZRealization_expands Z) _).trans
          ((R.G_congr (by
            change ((1 : Matrix (Fin (stateDim P (some (.odd o)))) (Fin (stateDim P (some (.odd o)))) ℂ) ⊗ₖ
              (1 : Matrix Unit Unit ℂ)) *
              ((1 : Matrix (Fin (stateDim P (some (.odd o)))) (Fin (stateDim P (some (.odd o)))) ℂ) ⊗ₖ
                (1 : Matrix Unit Unit ℂ))ᴴ = 1
            rw [Matrix.one_kronecker_one, Matrix.conjTranspose_one, Matrix.mul_one])).trans (R.G_one _)))

end Reading

end SymPlGH.Evaluation.Ordinary.Palette
