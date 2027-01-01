module

public import SymPlGH.Paper.Section15GradeZeroBentPasses

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.31, the step "total grade zero", for any passages with a reader

The step "total grade zero" uses of the wire `T` only the passages `c_b` of the fine classes (passages in the sense
of Section 13), their mates, and (15.reader) for the passage `R = (1 ⊗ c̄)(c ⊗ 1)` through `T ⊗ T̄` at a vector `E`:
`R (x ⊗ E) = Σ_γ Z_γ ⊗ P_γ x` with `Z_0 = E`. For every string `X` of one side and their duals,
`R_X (x ⊗ E) = Σ_e Z_e ⊗ S^X_{0,e} x`, and so the part of grade zero passes `E` (`passesVectorOn_of_reader`).

* `bendPass c b`: the passage `(1 ⊗ c̄_b)(c_b ⊗ 1)` through `T ⊗ T̄`.
* `stringPass_bendPass`: a string passes `T ⊗ T̄` by `R_X = (1 ⊗ c̄_X)(c_X ⊗ 1)`.
* `passesVectorOn_of_reader`: the part of grade zero of a string of one side passes the vector `E`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Fine MarkedRectangularOperator
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} {d : FineCodeData X CR CL}
  {Tw : Type} [Fintype Tw] [DecidableEq Tw]
  (c : ∀ b : Bool, Matrix (Tw × fineWire d b) (fineWire d b × Tw) ℂ)
  (hc : ∀ b, SymPlGH.Paper.StepsDualYB.IsPassage (c b))

/-- **The passage of the fine classes through `T ⊗ T̄`**: through `T`, then through `T̄` by the mate. -/
def bendPass (b : Bool) : Matrix ((Tw × Tw) × fineWire d b) (fineWire d b × (Tw × Tw)) ℂ :=
  successiveCarrierPassage (c b) (SymPlGH.Paper.StepsDualYB.mate (c b))

include hc

theorem bendPass_magic (b : Bool) : CheckerboardBlockProjections (bendPass c b) :=
  (SymPlGH.Paper.StepsDualYB.blocks_of_isPassage (hc b)).successiveCarrier
    (SymPlGH.Paper.StepsDualYB.blocks_of_isPassage (SymPlGH.Paper.StepsDualYB.mate_isPassage (hc b)))

theorem bendPass_isPassage (b : Bool) : SymPlGH.Paper.StepsDualYB.IsPassage (bendPass c b) :=
  (SymPlGH.Paper.MagicUnitary.passage_iff_magicEntries _).2
    ⟨(bendPass_magic c hc b).hermitian, (bendPass_magic c hc b).idempotent, (bendPass_magic c hc b).rowSum,
      (bendPass_magic c hc b).columnSum⟩

theorem letterPass_of_passage (l : FineLetter) : letterPass d c l = c l.1 := by
  unfold letterPass
  split_ifs
  · exact letterPassDual_eq_self (SymPlGH.Paper.StepsDualYB.blocks_of_isPassage (hc l.1)).hermitian
  · rfl

theorem letterPass_of_mate (l : FineLetter) :
    letterPass d (fun b => SymPlGH.Paper.StepsDualYB.mate (c b)) l = SymPlGH.Paper.StepsDualYB.mate (c l.1) := by
  unfold letterPass
  split_ifs
  · exact letterPassDual_eq_self
      (mate_blocks_hermitian (SymPlGH.Paper.StepsDualYB.blocks_of_isPassage (hc l.1)).hermitian)
  · rfl

theorem letterPass_of_bend (l : FineLetter) : letterPass d (bendPass c) l = bendPass c l.1 := by
  unfold letterPass
  split_ifs
  · exact letterPassDual_eq_self (bendPass_magic c hc l.1).hermitian
  · rfl

/-- **A string passes `T ⊗ T̄` by `R_X`**: its passage through `T ⊗ T̄` is the successive passage through `T` and
then `T̄`. -/
theorem stringPass_bendPass : (L : List FineLetter) →
    stringPass d (bendPass c) L = successiveCarrierPassage (stringPass d c L)
      (stringPass d (fun b => SymPlGH.Paper.StepsDualYB.mate (c b)) L)
  | [] => by
      refine passage_ext (T := Tw × Tw) (D := stringWire d []) fun a a' => ?_
      have h1 := FinePassedWire.stringPass_nil_block (Tw := Tw × Tw) (bendPass c) a a'
      have h2 := passageBlock_successiveCarrierPassage (stringPass d c [])
        (stringPass d (fun b => SymPlGH.Paper.StepsDualYB.mate (c b)) []) a a'
      rw [Fintype.sum_unique, FinePassedWire.stringPass_nil_block, FinePassedWire.stringPass_nil_block,
        one_kronecker_one] at h2
      exact h1.trans h2.symm
  | l :: L => by
      show successiveCablePassage (letterPass d (bendPass c) l) (stringPass d (bendPass c) L) =
        successiveCarrierPassage (successiveCablePassage (letterPass d c l) (stringPass d c L))
          (successiveCablePassage (letterPass d (fun b => SymPlGH.Paper.StepsDualYB.mate (c b)) l)
            (stringPass d (fun b => SymPlGH.Paper.StepsDualYB.mate (c b)) L))
      rw [letterPass_of_bend c hc, letterPass_of_passage c hc, letterPass_of_mate c hc,
        stringPass_bendPass L]
      exact cable_successive_interchange _ _ _ _

variable {b : Bool} {Z : Fin (fineCount d b) → (Tw × Tw → ℂ)}
  (hread : ∀ x : fineWire d b → ℂ, bendPass c b *ᵥ (fun r => x r.1 * Z (fineZero d b) r.2) =
    fun p => ∑ γ, Z γ p.1 * (fineLabel d b γ *ᵥ x) p.2)

include hread

theorem bendPass_shifts : PassShifts (bendPass c b) Z (labelShift d b) := by
  obtain ⟨-, -, -, -, herm, mul, -⟩ := fine_projection d b
  exact passShifts_of_reader (bendPass_isPassage c hc b).2.2.1 hread mul (fun γ => herm γ)
    (fineLabel_diag' b)

theorem bend_string_shifts :
    ∀ δ : List Bool, PassShifts (stringPass d (bendPass c) (δ.map fun du => (b, du))) Z (stringShift d b δ)
  | [] => passShifts_nil Z
  | du :: δ => by
      have hl : letterPass d (bendPass c) (b, du) = bendPass c b := letterPass_of_bend c hc (b, du)
      have := passShifts_cable (A := letterPass d (bendPass c) (b, du)) (hl ▸ bendPass_shifts c hc hread)
        (bend_string_shifts δ)
      exact this

/-- **The part of grade zero of a string of one side passes the vector of the reader** (the step "total grade
zero" of Lemma 15.31): `R_X (x ⊗ E) = E ⊗ x` for `x` in the part of grade zero, `E = Z_0`. -/
theorem passesVectorOn_of_reader (δ : List Bool) :
    PassesVectorOn (gradeZeroProj d (sideString b δ))
      (objectPassPair (stringPass d c (sideString b δ))
        (stringPass d (fun b => SymPlGH.Paper.StepsDualYB.mate (c b)) (sideString b δ)))
      (Z (fineZero d b)) (gradeZeroProj d (sideString b δ)) := by
  have hS := bend_string_shifts c hc hread δ (fineZero d b)
  rw [stringPass_bendPass c hc, ← objectPassPair_eq] at hS
  intro w x' x
  have h := hS (fun x₀ => gradeZeroProj d (sideString b δ) x₀ x)
  have h' := congrFun h (w, x')
  have hR : ∀ e, (stringShift d b δ (fineZero d b) e *ᵥ fun x₀ => gradeZeroProj d (sideString b δ) x₀ x) x' =
      if e = d.root b then gradeZeroProj d (sideString b δ) x' x else 0 := by
    intro e
    have := congrFun (congrFun (stringShift_gradeZero b δ e) x') x
    rw [Matrix.mul_apply] at this
    rw [Matrix.mulVec, dotProduct, this]
    split_ifs <;> rfl
  simp only [hR, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h'
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type] at h'
  rw [← h']
  refine Finset.sum_congr rfl fun x₀ _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ => by ring

end SymPlGH.Paper.Section15Steps
