module

public import SymPlGH.Problem.CurrentCodeMapBank
public import SymPlGH.Even.Direct.EntranceRechart
public import SymPlGH.Evaluation.Odd.BankTypedRealization
public import SymPlGH.Core.AlgebraicMatrixEntries

/-!
# The ranges of member projections as charts

Section 15 (a supported actual map is the restriction of an actual map to the ranges of actual orthogonal
projections at its two ends), Lemma 13.28 (codes placed by isometric charts with their identities as members).

Let `A` be an isometric chart and `J` an isometry whose range projection `J Jᴴ` is a member at `A`. Then `A J` is an
isometric chart (`rangeChart_iso`), vanishing off the typed tuples when `A` does (`rangeChart_typed`), with algebraic
entries when `A` and `J` have them (`rangeChart_algebraic`), and its identity is a member
(`currentCodeMapBank_rangeWire`). A member `M` between isometric charts, compressed to the ranges of member projections
at its two ends, is a member between the range charts (`currentCodeMapBank_compress`; at one end only:
`currentCodeMapBank_rangeIn`, `currentCodeMapBank_rangeOut`). The ordered product of two range charts is the range chart
of the Kronecker product of the isometries (`orderedProductChart_mul_kronecker`), whose range projection is a member
when the two range projections are (`currentCodeMapBank_rangeProj_parallel`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.ResiduePalette

open SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker

variable {l r a b c : ℕ} {P : Presentation l r} (R : ResiduePalette P)
  {I J K I' J' K' : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype I'] [Fintype J'] [Fintype K']
  {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool}
  {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent} {s : Fin c → R.PortCurrent}
  {A : Matrix (Fin a → Fin l ⊕ Fin r) I ℂ} {B : Matrix (Fin b → Fin l ⊕ Fin r) J ℂ}
  {C : Matrix (Fin c → Fin l ⊕ Fin r) K ℂ}

/-- **A member compressed to the range of a member projection at its output** is a member at the range chart. -/
theorem currentCodeMapBank_rangeOut [DecidableEq J] (isoB : Bᴴ * B = 1) {Jo : Matrix J J' ℂ} {M : Matrix J I ℂ}
    (mem : M ∈ R.currentCodeMapBank u v p q A B) (proj : Jo * Joᴴ ∈ R.currentCodeMapBank v v q q B B) :
    Joᴴ * M ∈ R.currentCodeMapBank u v p q A (B * Jo) := by
  obtain ⟨G, g, live, h⟩ := R.currentCodeMapBank_series (by convert isoB) mem proj
  exact ⟨G, g, live, by rw [h]; simp only [Matrix.mul_assoc]⟩

/-- **A member restricted to the range of a member projection at its input** is a member at the range chart. -/
theorem currentCodeMapBank_rangeIn [DecidableEq I] (isoA : Aᴴ * A = 1) {Ji : Matrix I I' ℂ} {M : Matrix J I ℂ}
    (proj : Ji * Jiᴴ ∈ R.currentCodeMapBank u u p p A A) (mem : M ∈ R.currentCodeMapBank u v p q A B) :
    M * Ji ∈ R.currentCodeMapBank u v p q (A * Ji) B := by
  obtain ⟨G, g, live, h⟩ := R.currentCodeMapBank_series (by convert isoA) proj mem
  exact ⟨G, g, live, by rw [h, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]⟩

/-- **The compression of a member to the ranges of member projections at its two ends** is a member between the range
charts (Section 15: a supported actual map). -/
theorem currentCodeMapBank_compress [DecidableEq I] [DecidableEq J] (isoA : Aᴴ * A = 1) (isoB : Bᴴ * B = 1) {Ji : Matrix I I' ℂ}
    {Jo : Matrix J J' ℂ} {M : Matrix J I ℂ} (projIn : Ji * Jiᴴ ∈ R.currentCodeMapBank u u p p A A)
    (mem : M ∈ R.currentCodeMapBank u v p q A B) (projOut : Jo * Joᴴ ∈ R.currentCodeMapBank v v q q B B) :
    Joᴴ * M * Ji ∈ R.currentCodeMapBank u v p q (A * Ji) (B * Jo) :=
  R.currentCodeMapBank_rangeIn isoA projIn (R.currentCodeMapBank_rangeOut isoB mem projOut)

/-- **The identity of the range of a member projection is a member at the range chart.** -/
theorem currentCodeMapBank_rangeWire [DecidableEq I'] {Jr : Matrix I I' ℂ}
    (proj : Jr * Jrᴴ ∈ R.currentCodeMapBank u u p p A A) :
    (1 : Matrix I' I' ℂ) ∈ R.currentCodeMapBank u u p p (A * Jr) (A * Jr) := by
  obtain ⟨G, g, live, h⟩ := proj
  exact ⟨G, g, live, by rw [h, Matrix.conjTranspose_mul]; simp only [Matrix.mul_one, Matrix.mul_assoc]⟩

/-- **The range projection of a Kronecker product of isometries is a member** at the ordered product of the charts
when the two range projections are members. -/
theorem currentCodeMapBank_rangeProj_parallel {Ji : Matrix I I' ℂ} {Jk : Matrix K K' ℂ}
    (projI : Ji * Jiᴴ ∈ R.currentCodeMapBank u u p p A A) (projK : Jk * Jkᴴ ∈ R.currentCodeMapBank w w s s C C) :
    (Ji ⊗ₖ Jk) * (Ji ⊗ₖ Jk)ᴴ ∈ R.currentCodeMapBank (Fin.append u w) (Fin.append u w) (Fin.append p s)
      (Fin.append p s) (orderedProductChart A C) (orderedProductChart A C) := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
  exact R.currentCodeMapBank_parallel projI projK

/-- **The range projection of `J ⊗ 1` is a member** when that of `J` and the identity of the second chart are. -/
theorem currentCodeMapBank_rangeProj_oneRight [DecidableEq K] {Ji : Matrix I I' ℂ}
    (projI : Ji * Jiᴴ ∈ R.currentCodeMapBank u u p p A A)
    (wire : (1 : Matrix K K ℂ) ∈ R.currentCodeMapBank w w s s C C) :
    (Ji ⊗ₖ (1 : Matrix K K ℂ)) * (Ji ⊗ₖ (1 : Matrix K K ℂ))ᴴ ∈ R.currentCodeMapBank (Fin.append u w)
      (Fin.append u w) (Fin.append p s) (Fin.append p s) (orderedProductChart A C) (orderedProductChart A C) := by
  refine R.currentCodeMapBank_rangeProj_parallel projI ?_
  rwa [Matrix.conjTranspose_one, Matrix.mul_one]

/-- **The range projection of `1 ⊗ J` is a member** when the identity of the first chart and the range projection of
`J` are. -/
theorem currentCodeMapBank_rangeProj_oneLeft [DecidableEq I] {Jk : Matrix K K' ℂ}
    (wire : (1 : Matrix I I ℂ) ∈ R.currentCodeMapBank u u p p A A)
    (projK : Jk * Jkᴴ ∈ R.currentCodeMapBank w w s s C C) :
    ((1 : Matrix I I ℂ) ⊗ₖ Jk) * ((1 : Matrix I I ℂ) ⊗ₖ Jk)ᴴ ∈ R.currentCodeMapBank (Fin.append u w)
      (Fin.append u w) (Fin.append p s) (Fin.append p s) (orderedProductChart A C) (orderedProductChart A C) := by
  refine R.currentCodeMapBank_rangeProj_parallel ?_ projK
  rwa [Matrix.conjTranspose_one, Matrix.mul_one]

/-- **A member into an ordered product compressed to the range of a member projection in the first factor** is a
member into the ordered product of the range chart and the second chart. -/
theorem currentCodeMapBank_rangeOut_fst [DecidableEq J] [DecidableEq K] (isoB : Bᴴ * B = 1) (isoC : Cᴴ * C = 1)
    {Jo : Matrix J J' ℂ} {M : Matrix (J × K) I ℂ} (proj : Jo * Joᴴ ∈ R.currentCodeMapBank v v q q B B)
    (wire : (1 : Matrix K K ℂ) ∈ R.currentCodeMapBank w w s s C C)
    (mem : M ∈ R.currentCodeMapBank u (Fin.append v w) p (Fin.append q s) A (orderedProductChart B C)) :
    (Jo ⊗ₖ (1 : Matrix K K ℂ))ᴴ * M ∈ R.currentCodeMapBank u (Fin.append v w) p (Fin.append q s) A
      (orderedProductChart (B * Jo) C) := by
  have h := R.currentCodeMapBank_rangeOut (orderedProductChart_isometry B C isoB isoC) mem
    (R.currentCodeMapBank_rangeProj_oneRight proj wire)
  rwa [orderedProductChart_mul_kronecker, Matrix.mul_one] at h

end SymPlGH.TwoSorted.ResiduePalette

namespace SymPlGH.Evaluation.Odd.Typed

open SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Decision.Spaces Word
open scoped Matrix Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

/-- **A range chart of an isometric chart is isometric.** -/
theorem rangeChart_iso {Z I X : Type} [Fintype Z] [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    {A : Matrix Z I ℂ} {J : Matrix I X ℂ} (isoA : Aᴴ * A = 1) (isoJ : Jᴴ * J = 1) : (A * J)ᴴ * (A * J) = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ, isoA, Matrix.one_mul, isoJ]

/-- **A range chart vanishes off the typed tuples** when the chart does. -/
theorem rangeChart_typed {I X : Type} [Fintype I] (W : Word (Letter R)) {A : Matrix (Fin (len W) → Fin q ⊕ Fin q) I ℂ}
    (J : Matrix I X ℂ) (typed : ∀ z, ¬ (∀ j, shoreSide (z j) = shores W j) → ∀ x, A z x = 0) :
    ∀ z, ¬ (∀ j, shoreSide (z j) = shores W j) → ∀ x, (A * J) z x = 0 := by
  intro z hz x
  simp only [Matrix.mul_apply, typed z hz, zero_mul, Finset.sum_const_zero]

/-- **A range chart has algebraic entries** when the chart and the isometry have. -/
theorem rangeChart_algebraic {Z I X : Type} [Fintype I] {A : Matrix Z I ℂ} {J : Matrix I X ℂ}
    (hA : ∀ z i, IsAlgebraic ℚ (A z i)) (hJ : ∀ i x, IsAlgebraic ℚ (J i x)) : ∀ z x, IsAlgebraic ℚ ((A * J) z x) :=
  SymPlGH.AlgEntries.mul hA hJ

/-- **An ordered product of charts with algebraic entries has algebraic entries.** -/
theorem orderedProductChart_algebraic {n m : ℕ} {X Y : Type} {A : Matrix (Fin n → Fin q ⊕ Fin q) X ℂ}
    {B : Matrix (Fin m → Fin q ⊕ Fin q) Y ℂ} (hA : ∀ z x, IsAlgebraic ℚ (A z x))
    (hB : ∀ z y, IsAlgebraic ℚ (B z y)) : ∀ z xy, IsAlgebraic ℚ (orderedProductChart A B z xy) :=
  fun _ _ => SymPlGH.AlgEntries.kronecker hA hB _ _

end SymPlGH.Evaluation.Odd.Typed
