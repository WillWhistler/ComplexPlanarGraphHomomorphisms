module

public import SymPlGH.Problem.Native.NativeCodeDiagramPlacement
public import SymPlGH.Problem.OrientedPairWordPins

/-!
# The physical tensor powers of a two-slot code inclusion
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.TwoSorted.FramedCyclicPresentation
open scoped Matrix Kronecker

variable {I Colour : Type}

def NativeCodePairInclusions.pairAssignments (n : ℕ) : (Fin (2 * n) → Colour) ≃ (Fin n → Fin 2 → Colour) :=
  (Equiv.arrowCongr orientedSlotIndex.symm (Equiv.refl _)).trans (Equiv.curry _ _ _)
open NativeCodePairInclusions

private theorem pairAssignments_at (n : ℕ) (x : Fin (2 * n) → Colour) (i : Fin n) (j : Fin 2) :
    pairAssignments n x i j = x (orientedSlotIndex (i, j)) :=
  rfl

/-- Read each pair of original slots by the same one-code inclusion. -/
def codePairInclusion (J : Matrix (Fin 2 → Colour) I ℂ) (n : ℕ) :
    Matrix (Fin (2 * n) → Colour) (CodeWordIndex I n) ℂ :=
  Matrix.of fun x a => ∏ i, J (pairAssignments n x i) (a i)

/-- The code pair inclusion is an isometry. -/
theorem codePairInclusion_isometric [Fintype Colour] [DecidableEq I]
    (J : Matrix (Fin 2 → Colour) I ℂ) (isometric : Jᴴ * J = 1) (n : ℕ) :
    (codePairInclusion J n)ᴴ * codePairInclusion J n = 1 := by
  classical
  ext a b
  calc
    _ = ∑ x : Fin n → Fin 2 → Colour, ∏ i, star (J (x i) (a i)) * J (x i) (b i) := by
      rw [Matrix.mul_apply]
      apply Fintype.sum_equiv (pairAssignments n) _ _
      intro x
      simp only [Matrix.conjTranspose_apply, codePairInclusion, Matrix.of_apply, star_prod,
        Finset.prod_mul_distrib]
    _ = ∏ i, (Jᴴ * J) (a i) (b i) :=
      (Fintype.prod_sum (fun (i : Fin n) (u : Fin 2 → Colour) => star (J u (a i)) * J u (b i))).symm
    _ = _ := by
      rw [isometric]
      by_cases equal : a = b
      · subst b
        simp
      · obtain ⟨i, different⟩ : ∃ i, a i ≠ b i := by
          by_contra! no
          exact equal (funext no)
        rw [Matrix.one_apply_ne equal]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne different)

private theorem pairIndex_left {a b : ℕ} (i : Fin a) (j : Fin 2) :
    Fin.cast (Nat.mul_add 2 a b).symm (Fin.castAdd (2 * b) (orientedSlotIndex (i, j))) =
      orientedSlotIndex (Fin.castAdd b i, j) := by
  apply Fin.ext
  simp only [Fin.val_cast, Fin.val_castAdd, orientedSlotIndex_val]

private theorem pairIndex_right {a b : ℕ} (i : Fin b) (j : Fin 2) :
    Fin.cast (Nat.mul_add 2 a b).symm (Fin.natAdd (2 * a) (orientedSlotIndex (i, j))) =
      orientedSlotIndex (Fin.natAdd a i, j) := by
  apply Fin.ext
  simp only [Fin.val_cast, Fin.val_natAdd, orientedSlotIndex_val]
  omega

/-- The chart formed from the one-pair inclusion respects both
ordered concatenations. -/
theorem codePairInclusion_concatenate {l r : ℕ}
    (J : Matrix (Fin 2 → Fin l ⊕ Fin r) I ℂ) (a b : ℕ) :
    concatenateInclusions (width := 2) (codePairInclusion J a) (codePairInclusion J b) =
      codePairInclusion J (a + b) := by
  ext x v
  let p := (Fin.appendEquiv (2 * a) (2 * b)).symm (x ∘ Fin.cast (Nat.mul_add 2 a b).symm)
  let q := (Fin.appendEquiv a b).symm v
  have physical : Fin.append p.1 p.2 = x ∘ Fin.cast (Nat.mul_add 2 a b).symm :=
    (Fin.appendEquiv (2 * a) (2 * b)).apply_symm_apply _
  have logical : Fin.append q.1 q.2 = v := (Fin.appendEquiv a b).apply_symm_apply _
  change (∏ i, J (pairAssignments a p.1 i) (q.1 i)) *
    (∏ i, J (pairAssignments b p.2 i) (q.2 i)) =
      ∏ i, J (pairAssignments (a + b) x i) (v i)
  rw [Fin.prod_univ_add]
  refine congrArg₂ (· * ·) ?_ ?_
  · apply Finset.prod_congr rfl
    intro i _
    refine congrArg₂ (fun row col => J row col) ?_ ?_
    · funext j
      have atSlot := congrFun physical (Fin.castAdd (2 * b) (orientedSlotIndex (i, j)))
      rw [Fin.append_left, Function.comp_apply, pairIndex_left] at atSlot
      exact atSlot
    · exact (Fin.append_left q.1 q.2 i).symm.trans
        (congrFun logical (Fin.castAdd b i))
  · apply Finset.prod_congr rfl
    intro i _
    refine congrArg₂ (fun row col => J row col) ?_ ?_
    · funext j
      have atSlot := congrFun physical (Fin.natAdd (2 * a) (orientedSlotIndex (i, j)))
      rw [Fin.append_right, Function.comp_apply, pairIndex_right] at atSlot
      exact atSlot
    · exact (Fin.append_right q.1 q.2 i).symm.trans
        (congrFun logical (Fin.natAdd a i))

/-- The one-code chart drops the singleton word index. -/
theorem codePairInclusion_one (J : Matrix (Fin 2 → Colour) I ℂ) :
    codePairInclusion J 1 = J.submatrix id (fun x : CodeWordIndex I 1 => x 0) := by
  ext x v
  change (∏ i : Fin 1, J (pairAssignments 1 x i) (v i)) = J x (v 0)
  rw [Fin.prod_univ_one]
  have rows : pairAssignments 1 x 0 = x := by
    funext j
    have slot : orientedSlotIndex ((0 : Fin 1), j) = j := by
      apply Fin.ext
      simpa only [Fin.val_zero, Nat.mul_zero, Nat.zero_add] using orientedSlotIndex_val (0 : Fin 1) j
    rw [pairAssignments_at, slot]
  rw [rows]

namespace NativeCodeDiagramPlacement

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
  {embed : P.field.K →+* ℂ} [Fintype I] [DecidableEq I] {S : CodeDiagramSeed I}

def codePairEmpty (J : Matrix (Fin 2 → Fin l ⊕ Fin r) I ℂ) :
    SupportedNeutralOperator (R := R) (side := side) embed
      (codePairInclusion J 0) (codePairInclusion J 0) (1 : CodeWordMatrix I 0 0) where
  placed := UniformNeutralMarkedOperator.empty R side
  scale := 1
  nonzero := one_ne_zero
  read := by
    let : Unique (CodeWordIndex I 0) := ⟨⟨Fin.elim0⟩, fun _ => funext fun i => i.elim0⟩
    ext y x
    change embed ((UniformNeutralMarkedOperator.empty R side).table y x) =
      (1 : ℂ) • (codePairInclusion J 0 * (1 : CodeWordMatrix I 0 0) * (codePairInclusion J 0)ᴴ) y x
    rw [UniformNeutralMarkedOperator.table_empty, map_one, one_smul, Matrix.mul_one, Matrix.mul_apply,
      Fintype.sum_unique]
    simp [codePairInclusion]

/-- From the one-code inclusion and the placed generators, build the
compatible physical inclusions of every tensor word. -/
def ofPairInclusion (J : Matrix (Fin 2 → Fin l ⊕ Fin r) I ℂ) (isometric : Jᴴ * J = 1)
    (projector : SupportedNeutralOperator (R := R) (side := side) embed
      (codePairInclusion J 1) (codePairInclusion J 1) 1)
    (mul : SupportedNeutralOperator (R := R) (side := side) embed
      (codePairInclusion J 2) (codePairInclusion J 1) S.mul)
    (unit : SupportedNeutralOperator (R := R) (side := side) embed
      (codePairInclusion J 0) (codePairInclusion J 1) S.unit)
    (vacuum : SupportedNeutralOperator (R := R) (side := side) embed
      (codePairInclusion J 0) (codePairInclusion J 1) S.vacuum)
    (exchange : SupportedNeutralOperator (R := R) (side := side) embed
      (codePairInclusion J 2) (codePairInclusion J 2) S.exchange) :
    NativeCodeDiagramPlacement R side 2 embed S where
  inclusion := codePairInclusion J
  isometric := codePairInclusion_isometric J isometric
  concatenate := codePairInclusion_concatenate J
  empty := codePairEmpty J
  projector := projector
  mul := mul
  unit := unit
  vacuum := vacuum
  exchange := exchange

end NativeCodeDiagramPlacement

end SymPlGH.TwoSorted
