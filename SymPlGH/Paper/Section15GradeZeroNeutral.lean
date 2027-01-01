module

public import SymPlGH.Paper.Section15StepsLiftsBentWire
public import SymPlGH.Paper.Section15StepsReader

/-!
# Lemma 15.31 (Step 6: grade zero passes a realisable vector up to a unitary), the printed statement

Let `T` be a wire that the fine classes pass (`FinePassedWire`: realisable unitary passages that carry `𝟙`
across, respect the product, with realisable mates for which the pair passes the cup of `T`).

* `FineNeutralPrinted W v`: **the statement of Lemma 15.31**. Let `T` have a nonzero vector `t₀` transparent
  for the passage of a side, and let `v` be a realisable nonzero vector of `T`. Then for every string `X` of
  fine classes of that side and their duals the passage `c_X` of `X` through `T` commutes with the
  projection `P_X` onto the part of grade zero (15.keeps), and its restriction to that part satisfies
  (15.neutral), `c_X (x ⊗ v) = v ⊗ U_v x` with a unitary `U_v` of the part. The same holds for strings with
  letters of both sides when `t₀` is transparent for the passages of both sides and the two passages satisfy
  the Yang–Baxter relation with the passage of the fine classes through each other (Lemma 15.26).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Fine MarkedRectangularOperator
open scoped Classical Matrix Kronecker

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T}
  (d : FineCodeData X CR CL)

/-- **(15.keeps)**: the passage `c_X` of a string through `T` commutes with the projection `P` onto the part
of grade zero, `c_X (P ⊗ 1) = (1 ⊗ P) c_X`. -/
def KeepsPart {Xs Tw : Type} [Fintype Xs] [DecidableEq Xs] [Fintype Tw] [DecidableEq Tw]
    (P : Matrix Xs Xs ℂ) (cX : Matrix (Tw × Xs) (Xs × Tw) ℂ) : Prop :=
  cX * (P ⊗ₖ (1 : Matrix Tw Tw ℂ)) = ((1 : Matrix Tw Tw ℂ) ⊗ₖ P) * cX

/-- **The statement of Lemma 15.31** (Step 6), as printed: for a wire `T` that the fine classes pass and a
realisable nonzero vector `v` of `T`: (one side) if `T` has a nonzero vector transparent for the passage of
the side `b`, then for every string of fine classes of that side and their duals, (15.keeps) and
(15.neutral) hold for the part of grade zero; (both sides) if a nonzero vector of `T` is transparent for
the passages of both sides and the two passages satisfy the Yang–Baxter relation with the passage of the
fine classes of one side through those of the other, the same holds for every string. -/
def FineNeutralPrinted (W : FinePassedWire d) (v : W.Tw → ℂ) : Prop :=
  (Matrix.of fun t (_ : Unit) => v t) ∈ X.palette.currentCodeMapBank Fin.elim0 W.word 0 0 emptyPacketChart W.chart →
  v ≠ 0 →
  (∀ b : Bool, (∃ t₀ : W.Tw → ℂ, t₀ ≠ 0 ∧ Transparent (W.pass b) t₀) →
    ∀ L : List FineLetter, (∀ l ∈ L, l.1 = b) → ∀ Pz : GradeZeroString d L,
      KeepsPart Pz.P (stringPass d W.pass L) ∧ NeutralRelation Pz.P (stringPass d W.pass L) v) ∧
  ((∀ i j : Bool, i ≠ j → ProbeHalfBraid (finePass d i j) (W.pass i) (W.pass j)) →
    (∃ t₀ : W.Tw → ℂ, t₀ ≠ 0 ∧ Transparent (W.pass false) t₀ ∧ Transparent (W.pass true) t₀) →
    ∀ (L : List FineLetter) (Pz : GradeZeroString d L),
      KeepsPart Pz.P (stringPass d W.pass L) ∧ NeutralRelation Pz.P (stringPass d W.pass L) v)

end SymPlGH.Paper.Section15Steps
