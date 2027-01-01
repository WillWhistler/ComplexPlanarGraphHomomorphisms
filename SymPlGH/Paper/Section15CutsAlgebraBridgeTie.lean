module

public import SymPlGH.Paper.Section15CutsNumberingAlgebra
public import SymPlGH.Evaluation.Odd.Codes.FrobFrameChain

/-!
# Lemma 15.72(iii): passages tied by a map of references, and the sub-bimodule `1 ⊗ K` of the lift `X ⊗ ℛ`

A map `K : Λ₀ → Λ` of references ties a passage `c` through `Λ` to a passage `c₀` through `Λ₀` when
`c (K ⊗ 1) = (1 ⊗ K) c₀` (`Tie`). Then the inverse passages are tied (`Tie.cinv`); the left action carried past the
lift by the passage, and the right action, are carried by `1 ⊗ K` to those of `Λ₀` as soon as the multiplications
are (`Tie.conj_leftMul`, `Tie.rightMul`); ties are kept by the cable of two passages and by the trivial passage, so
ties of the letters give ties of the words (`Tie.cable`, `Tie.trivial`, `Tie.wordPassage`).

On the lift `X ⊗ ℛ` of Lemma 15.72(iii) (`printLeft`, `printRight`): `printLeft_tie`, `printRight_tie`, and
`print_agree_of_tie`: with `K^* K = c`, `c ≠ 0`, agreement of the two actions on maps into the sub-bimodule `1 ⊗ K`
gives agreement of the two actions over `Λ₀`.

Paper: paragraph after Lemma 15.67 (the lift `X^♮_c ⊗ ℛ`); Lemma 15.72(iii).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Codes
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

section Tie

variable {Λ Λ₀ : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Λ₀] [DecidableEq Λ₀] (K : Matrix Λ Λ₀ ℂ)

/-- **A passage through `Λ` tied to a passage through `Λ₀` by `K`**: `c (K ⊗ 1) = (1 ⊗ K) c₀`. -/
def Tie {Y : Type} [Fintype Y] [DecidableEq Y] (c : Matrix (Y × Λ) (Λ × Y) ℂ) (c₀ : Matrix (Y × Λ₀) (Λ₀ × Y) ℂ) :
    Prop :=
  c * (K ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ K) * c₀

variable {K}

theorem Tie.apply {Y : Type} [Fintype Y] [DecidableEq Y] {c : Matrix (Y × Λ) (Λ × Y) ℂ}
    {c₀ : Matrix (Y × Λ₀) (Λ₀ × Y) ℂ} (h : Tie K c c₀) (y : Y) (t : Λ) (u : Λ₀) (z : Y) :
    ∑ q, c (y, t) (q, z) * K q u = ∑ s, K t s * c₀ (y, s) (u, z) := by
  have e := congrFun (congrFun h (y, t)) (u, z)
  rwa [FrameChain.mul_kronecker_one_entry, FrameChain.one_kronecker_mul_entry] at e

/-- **The inverse passages are tied.** -/
theorem Tie.cinv {Y : Type} [Fintype Y] [DecidableEq Y] {P : RefPassage Λ Y ℂ} {P₀ : RefPassage Λ₀ Y ℂ}
    (h : Tie K P.c P₀.c) :
    P.cinv * ((1 : Matrix Y Y ℂ) ⊗ₖ K) = (K ⊗ₖ (1 : Matrix Y Y ℂ)) * P₀.cinv := by
  calc P.cinv * ((1 : Matrix Y Y ℂ) ⊗ₖ K)
      = P.cinv * (((1 : Matrix Y Y ℂ) ⊗ₖ K) * P₀.c) * P₀.cinv := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, P₀.c_cinv, Matrix.mul_one]
    _ = P.cinv * P.c * (K ⊗ₖ (1 : Matrix Y Y ℂ)) * P₀.cinv := by
        rw [← h]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [P.cinv_c, Matrix.one_mul]

/-- **The left action carried past the lift by the passage** is carried by `1 ⊗ K` to that of `Λ₀`, as soon as the
left multiplications are: `L K = K L₀`. -/
theorem Tie.conj_leftMul {Y : Type} [Fintype Y] [DecidableEq Y] {P : RefPassage Λ Y ℂ} {P₀ : RefPassage Λ₀ Y ℂ}
    (h : Tie K P.c P₀.c) {L : Matrix Λ Λ ℂ} {L₀ : Matrix Λ₀ Λ₀ ℂ} (hL : L * K = K * L₀) :
    P.c * (L ⊗ₖ (1 : Matrix Y Y ℂ)) * P.cinv * ((1 : Matrix Y Y ℂ) ⊗ₖ K) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ K) * (P₀.c * (L₀ ⊗ₖ (1 : Matrix Y Y ℂ)) * P₀.cinv) := by
  have k1 : ∀ {A B D : Type} [Fintype B] (X : Matrix A B ℂ) (Z : Matrix B D ℂ),
      (X ⊗ₖ (1 : Matrix Y Y ℂ)) * (Z ⊗ₖ (1 : Matrix Y Y ℂ)) = (X * Z) ⊗ₖ (1 : Matrix Y Y ℂ) := by
    intro A B D _ X Z
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  calc P.c * (L ⊗ₖ (1 : Matrix Y Y ℂ)) * P.cinv * ((1 : Matrix Y Y ℂ) ⊗ₖ K)
      = P.c * ((L ⊗ₖ (1 : Matrix Y Y ℂ)) * (K ⊗ₖ (1 : Matrix Y Y ℂ))) * P₀.cinv := by
        rw [Matrix.mul_assoc _ P.cinv, h.cinv]; simp only [Matrix.mul_assoc]
    _ = P.c * (K ⊗ₖ (1 : Matrix Y Y ℂ)) * (L₀ ⊗ₖ (1 : Matrix Y Y ℂ)) * P₀.cinv := by
        rw [k1, hL, ← k1]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [h]; simp only [Matrix.mul_assoc]

/-- **The right action** is carried by `1 ⊗ K` to that of `Λ₀`, as soon as the right multiplications are. -/
theorem Tie.rightMul {Y : Type} [Fintype Y] [DecidableEq Y] {Rm : Matrix Λ Λ ℂ} {R₀ : Matrix Λ₀ Λ₀ ℂ}
    (hR : Rm * K = K * R₀) :
    ((1 : Matrix Y Y ℂ) ⊗ₖ Rm) * ((1 : Matrix Y Y ℂ) ⊗ₖ K) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ K) * ((1 : Matrix Y Y ℂ) ⊗ₖ R₀) := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hR]

/-- **The cable of two tied passages is tied.** -/
theorem Tie.cable {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] {P : RefPassage Λ Y ℂ}
    {P' : RefPassage Λ Y' ℂ} {P₀ : RefPassage Λ₀ Y ℂ} {P₀' : RefPassage Λ₀ Y' ℂ} (h : Tie K P.c P₀.c)
    (h' : Tie K P'.c P₀'.c) : Tie K (P.cable P').c (P₀.cable P₀').c := by
  ext ⟨⟨y, y'⟩, v⟩ ⟨u, ⟨z, z'⟩⟩
  rw [FrameChain.mul_kronecker_one_entry, FrameChain.one_kronecker_mul_entry]
  simp only [RefPassage.cable_c_apply]
  calc ∑ q, (∑ t, P.c (y, t) (q, z) * P'.c (y', v) (t, z')) * K q u
      = ∑ t, P'.c (y', v) (t, z') * ∑ q, P.c (y, t) (q, z) * K q u := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun q _ => ?_
        ring
    _ = ∑ t, P'.c (y', v) (t, z') * ∑ s, K t s * P₀.c (y, s) (u, z) := by
        simp only [h.apply]
    _ = ∑ s, P₀.c (y, s) (u, z) * ∑ t, P'.c (y', v) (t, z') * K t s := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
        ring
    _ = ∑ s, P₀.c (y, s) (u, z) * ∑ r, K v r * P₀'.c (y', r) (s, z') := by
        simp only [h'.apply]
    _ = _ := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
        ring

/-- **The trivial passages are tied.** -/
theorem Tie.trivial : Tie K (RefPassage.trivial Λ ℂ).c (RefPassage.trivial Λ₀ ℂ).c := by
  ext ⟨⟨⟩, v⟩ ⟨u, ⟨⟩⟩
  rw [FrameChain.mul_kronecker_one_entry, FrameChain.one_kronecker_mul_entry]
  simp [RefPassage.trivial]

/-- **Ties of the letters give ties of the words.** -/
theorem Tie.wordPassage {n : ℕ} {dim : Fin n → ℕ} (P : ∀ a, RefPassage Λ (Fin (dim a)) ℂ)
    (P₀ : ∀ a, RefPassage Λ₀ (Fin (dim a)) ℂ) (h : ∀ a, Tie K (P a).c (P₀ a).c) :
    ∀ w, Tie K (wordPassage P w).c (wordPassage P₀ w).c
  | [] => Tie.trivial
  | a :: w => Tie.cable (h a) (Tie.wordPassage P P₀ h w)

end Tie

/-! ### The lift `X ⊗ ℛ` contains the lift over the smaller reference -/

section Print

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws) {Λ₀ : Type} [Fintype Λ₀] [DecidableEq Λ₀]
  {K : Matrix R.Reg Λ₀ ℂ} {u : List (Fin R.letters)} {P₀ : RefPassage Λ₀ (WordIdx R.letterDim u) ℂ}

/-- **The left action of `ℛ` on the lift `X ⊗ ℛ`, on the sub-bimodule `1 ⊗ K`**, is the left action over `Λ₀`
carried past the lift by the tied passage. -/
theorem printLeft_tie (h : Tie K (R.wordPassC laws u).c P₀.c) {z : R.Reg → L.K} {L₀ : Matrix Λ₀ Λ₀ ℂ}
    (hL : R.leftMulC z * K = K * L₀) :
    printLeft laws u z * ((1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) ℂ) ⊗ₖ K) =
      ((1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) ℂ) ⊗ₖ K) *
        (P₀.c * (L₀ ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) ℂ)) * P₀.cinv) :=
  Tie.conj_leftMul h hL

/-- **The right action of `ℛ` on the lift `X ⊗ ℛ`, on the sub-bimodule `1 ⊗ K`**, is the right action over `Λ₀`. -/
theorem printRight_tie {z : R.Reg → L.K} {R₀ : Matrix Λ₀ Λ₀ ℂ}
    (hR : rightMulR (R.regC laws) (R.vecC z) * K = K * R₀) :
    printRight laws u z * ((1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) ℂ) ⊗ₖ K) =
      ((1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) ℂ) ⊗ₖ K) *
        ((1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) ℂ) ⊗ₖ R₀) :=
  Tie.rightMul hR

/-- **Agreement on the lift `X ⊗ ℛ` gives agreement over `Λ₀`** (Lemma 15.72(iii)): if `K^* K = c`, `c ≠ 0`, and the
two actions of `z` agree on a map into the sub-bimodule `1 ⊗ K`, the two actions over `Λ₀` agree on the map. -/
theorem print_agree_of_tie (h : Tie K (R.wordPassC laws u).c P₀.c) {c : ℂ} (hc : c ≠ 0) (hK : Kᴴ * K = c • 1)
    {z : R.Reg → L.K} {L₀ R₀ : Matrix Λ₀ Λ₀ ℂ} (hL : R.leftMulC z * K = K * L₀)
    (hR : rightMulR (R.regC laws) (R.vecC z) * K = K * R₀) {Z : Type} [Fintype Z]
    (V₀ : Matrix (WordIdx R.letterDim u × Λ₀) Z ℂ)
    (hag : printLeft laws u z * (((1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) ℂ) ⊗ₖ K) * V₀) =
      printRight laws u z * (((1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) ℂ) ⊗ₖ K) * V₀)) :
    P₀.c * (L₀ ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) ℂ)) * P₀.cinv * V₀ =
      ((1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) ℂ) ⊗ₖ R₀) * V₀ := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, printLeft_tie laws h hL, printRight_tie laws hR,
    Matrix.mul_assoc, Matrix.mul_assoc] at hag
  have e := congrArg (fun M => ((1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) ℂ) ⊗ₖ Kᴴ) * M) hag
  simp only [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hK, Matrix.kronecker_smul,
    Matrix.one_kronecker_one, Matrix.smul_mul] at e
  exact smul_right_injective _ hc e

end Print

end SymPlGH.Paper.Section15Steps
