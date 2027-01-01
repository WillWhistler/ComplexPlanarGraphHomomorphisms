module

public import SymPlGH.Paper.Section15LoopsProjectionShore
public import SymPlGH.Paper.Section15StepsSymmetryPassages
public import SymPlGH.Paper.Section15PairsOfLoopsProduct

/-!
# Lemma 15.66: the doubled wire under complex conjugation

Complex conjugation acts on the maps between strings of the fine classes entrywise in the bases `(e_φ)`, `(e_ψ)`
(`entryConj`). It respects products, Kronecker products, adjoints and the rearrangements of coordinates. The product of
the doubled wire, the passage of a string through a string, the maps `λ`, `A`, `𝔴`, `B` and the projection `Λ` of the
loops are composed of the passages of Step 1 and of the projection of the part of grade zero; read as functions of a
family `fp` of passages and of a projection `P` (`loopMulOf`, `stringCrossOf`, `loopLamOf`, `loopCupOf`, `loopRightOf`,
`loopProjOf`), they are carried by conjugation to the same constructions at `(fp̄, P̄)`.

* `entryConj_mul`, `entryConj_kronecker`, `entryConj_conjTranspose`, `entryConj_smul`, `entryConj_submatrix`.
* `entryConj_stringPass`, `entryConj_carrierString`: the passages of strings, letter by letter.
* `loopMul_eq_loopMulOf`, `entryConj_loopMulOf`; `stringCross_eq_stringCrossOf`, `entryConj_stringCrossOf`.
* `loopProj_eq_loopProjOf`, `entryConj_loopProjOf`; `pairLoopsProj_eq_pairLoopsProjOf`, `entryConj_pairLoopsProjOf`;
  `pairsMul_eq_pairsMulOf`, `entryConj_pairsMulOf`.

Paper: Lemma 15.66; Section 13 (complex conjugation of realisable tensors).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Conj

variable {m n p : Type}

/-- **Complex conjugation of a matrix**, entrywise. -/
def entryConj (A : Matrix m n ℂ) : Matrix m n ℂ := A.map (starRingEnd ℂ)

@[simp] theorem entryConj_apply (A : Matrix m n ℂ) (i : m) (j : n) : entryConj A i j = star (A i j) := rfl

theorem entryConj_entryConj (A : Matrix m n ℂ) : entryConj (entryConj A) = A := by
  ext i j; simp

theorem entryConj_mul [Fintype n] (A : Matrix m n ℂ) (B : Matrix n p ℂ) :
    entryConj (A * B) = entryConj A * entryConj B := by
  ext i j; simp [Matrix.mul_apply, star_sum]

theorem entryConj_add (A B : Matrix m n ℂ) : entryConj (A + B) = entryConj A + entryConj B := by
  ext i j; simp

theorem entryConj_sum {ι : Type} (s : Finset ι) (A : ι → Matrix m n ℂ) :
    entryConj (∑ i ∈ s, A i) = ∑ i ∈ s, entryConj (A i) := by
  ext a b; simp [Matrix.sum_apply, star_sum]

theorem entryConj_smul (c : ℂ) (A : Matrix m n ℂ) : entryConj (c • A) = star c • entryConj A := by
  ext i j; simp

theorem entryConj_ofReal_smul (c : ℝ) (A : Matrix m n ℂ) : entryConj ((c : ℂ) • A) = (c : ℂ) • entryConj A := by
  rw [entryConj_smul, Complex.star_def, Complex.conj_ofReal]

theorem entryConj_conjTranspose (A : Matrix m n ℂ) : entryConj Aᴴ = (entryConj A)ᴴ := by
  ext i j; simp

theorem entryConj_one [DecidableEq m] : entryConj (1 : Matrix m m ℂ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]

theorem entryConj_kronecker {m' n' : Type} (A : Matrix m n ℂ) (B : Matrix m' n' ℂ) :
    entryConj (A ⊗ₖ B) = entryConj A ⊗ₖ entryConj B := by
  ext i j; simp [Matrix.kroneckerMap_apply]

theorem entryConj_submatrix {m' n' : Type} (A : Matrix m n ℂ) (f : m' → m) (g : n' → n) :
    entryConj (A.submatrix f g) = (entryConj A).submatrix f g := rfl

theorem entryConj_mulVec [Fintype n] (A : Matrix m n ℂ) (v : n → ℂ) :
    star (A *ᵥ v) = entryConj A *ᵥ star v := by
  funext i; simp [Matrix.mulVec, dotProduct, star_sum]

end Conj

section Passages

variable {Y U S' : Type} [Fintype U] [Fintype Y] [DecidableEq Y]

theorem entryConj_passageBlock (P : Matrix (Y × U) (U × Y) ℂ) (a b : U) :
    entryConj (passageBlock P a b) = passageBlock (entryConj P) a b := rfl

theorem entryConj_successiveCablePassage [Fintype S'] (left : Matrix (Y × U) (U × Y) ℂ)
    (right : Matrix (Y × S') (S' × Y) ℂ) :
    entryConj (successiveCablePassage left right) =
      successiveCablePassage (entryConj left) (entryConj right) := by
  ext a b
  simp only [entryConj_apply, successiveCablePassage]
  rw [← entryConj_apply, entryConj_mul]
  rfl

theorem entryConj_successiveCarrierPassage {X' : Type} [Fintype X'] [DecidableEq X'] [DecidableEq U]
    (left : Matrix (X' × U) (U × X') ℂ) (right : Matrix (Y × U) (U × Y) ℂ) :
    entryConj (successiveCarrierPassage left right) =
      successiveCarrierPassage (entryConj left) (entryConj right) := by
  unfold successiveCarrierPassage
  rw [entryConj_conjTranspose, entryConj_successiveCablePassage, entryConj_conjTranspose, entryConj_conjTranspose]

end Passages

section Fine

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

/-- A family of passages of the fine classes of one side through those of another, `F_i ⊗ F_j → F_j ⊗ F_i`, in the
shape of the passages of Step 1. -/
abbrev PassFamily := ∀ i j : Bool, Matrix (fineWire d j × fineWire d i) (fineWire d i × fineWire d j) ℂ

/-- The family conjugated entrywise. -/
def PassFamily.conj (fp : PassFamily d) : PassFamily d := fun i j => entryConj (fp i j)

theorem entryConj_letterPassDual {Tw D : Type} (c : Matrix (Tw × D) (D × Tw) ℂ) :
    entryConj (letterPassDual c) = letterPassDual (entryConj c) := by
  ext p r; simp [letterPassDual]

theorem entryConj_letterPass {Tw : Type} (c : ∀ b : Bool, Matrix (Tw × fineWire d b) (fineWire d b × Tw) ℂ)
    (l : FineLetter) : entryConj (letterPass d c l) = letterPass d (fun b => entryConj (c b)) l := by
  unfold letterPass
  split_ifs
  · exact entryConj_letterPassDual _
  · rfl

theorem entryConj_stringPass {Tw : Type} [Fintype Tw] [DecidableEq Tw]
    (c : ∀ b : Bool, Matrix (Tw × fineWire d b) (fineWire d b × Tw) ℂ) :
    ∀ L : List FineLetter, entryConj (stringPass d c L) = stringPass d (fun b => entryConj (c b)) L
  | [] => by
      ext p r
      simp only [entryConj_apply, stringPass, Matrix.of_apply]
      split_ifs <;> simp
  | l :: L => by
      show entryConj (successiveCablePassage (letterPass d c l) (stringPass d c L)) =
        successiveCablePassage (letterPass d (fun b => entryConj (c b)) l)
          (stringPass d (fun b => entryConj (c b)) L)
      rw [entryConj_successiveCablePassage, entryConj_letterPass, entryConj_stringPass c L]

theorem entryConj_carrierString {D : Type} [Fintype D] [DecidableEq D]
    (f : ∀ j : Bool, Matrix (fineWire d j × D) (D × fineWire d j) ℂ) :
    ∀ L : List FineLetter, entryConj (carrierString d f L) = carrierString d (fun j => entryConj (f j)) L
  | [] => by
      ext p r
      show star (if p.2 = r.1 then (1 : ℂ) else 0) = if p.2 = r.1 then 1 else 0
      split_ifs <;> simp
  | l :: L => by
      show entryConj (successiveCarrierPassage (f l.1) (carrierString d f L)) =
        successiveCarrierPassage (entryConj (f l.1)) (carrierString d (fun j => entryConj (f j)) L)
      rw [entryConj_successiveCarrierPassage, entryConj_carrierString f L]

/-- **The passage of a string `L` through a string `L'`** built from a family `fp` of passages: the letters of `L`
pass the wire `L'`, which the fine classes pass by `fp` through its letters. -/
def stringCrossOf (fp : PassFamily d) (L L' : List FineLetter) :
    Matrix (stringWire d L' × stringWire d L) (stringWire d L × stringWire d L') ℂ :=
  stringPass d (fun b => carrierString d (fun j => fp b j) L') L

theorem stringCross_eq_stringCrossOf (L L' : List FineLetter) :
    stringCross d L L' = stringCrossOf d (fun i j => finePass d i j) L L' := rfl

theorem entryConj_stringCrossOf (fp : PassFamily d) (L L' : List FineLetter) :
    entryConj (stringCrossOf d fp L L') = stringCrossOf d fp.conj L L' := by
  unfold stringCrossOf
  rw [entryConj_stringPass]
  congr 1
  funext b
  rw [entryConj_carrierString]
  rfl

/-- **The product of the doubled wire** built from a passage `τ` of `F_{!b}` through `F_b`. -/
def loopMulOf (b : Bool) (τ : Matrix (fineWire d b × fineWire d (!b)) (fineWire d (!b) × fineWire d b) ℂ) :
    Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b) × stringWire d (loopWord b)) ℂ :=
  Matrix.of fun z p => if (loopPair d b z).1 = (loopPair d b p.1).1 ∧ (loopPair d b z).2 = (loopPair d b p.2).2 then
    τ (loopPair d b z) ((loopPair d b p.1).2, (loopPair d b p.2).1) else 0

theorem loopMul_eq_loopMulOf (b : Bool) : loopMul d b = loopMulOf d b (finePass d (!b) b) := rfl

theorem entryConj_loopMulOf (b : Bool)
    (τ : Matrix (fineWire d b × fineWire d (!b)) (fineWire d (!b) × fineWire d b) ℂ) :
    entryConj (loopMulOf d b τ) = loopMulOf d b (entryConj τ) := by
  ext z p
  simp only [entryConj_apply, loopMulOf, Matrix.of_apply]
  split_ifs <;> simp

variable (fp : PassFamily d) (b : Bool) (P : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ)

/-- `λ = m (P ⊗ 1)` from `fp` and a projection `P`. -/
def loopLamOf : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b) × stringWire d (loopWord b)) ℂ :=
  loopMulOf d b (fp (!b) b) * (P ⊗ₖ (1 : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ))

/-- The cup `𝔴 = λ* 𝟙`. -/
def loopCupOf : stringWire d (loopWord b) × stringWire d (loopWord b) → ℂ :=
  (loopLamOf d fp b P)ᴴ *ᵥ fun _ => 1

/-- The product on the right after the passage, `m c`. -/
def loopRightMulOf : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b) × stringWire d (loopWord b)) ℂ :=
  loopMulOf d b (fp (!b) b) * stringCrossOf d fp (loopWord b) (loopWord b)

/-- `B x = Σ 𝔴₁ ⊗ (x ◁ 𝔴₂)`. -/
def loopRightOf : Matrix (stringWire d (loopWord b) × stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ :=
  Matrix.of fun k x => ∑ y, loopCupOf d fp b P (k.1, y) * loopRightMulOf d fp b k.2 (y, x)

/-- `Λ = t⁻¹ λ B` for a real scale `t`. -/
def loopProjOf (t : ℝ) : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ :=
  ((t : ℝ) : ℂ)⁻¹ • (loopLamOf d fp b P * loopRightOf d fp b P)

theorem loopProj_eq_loopProjOf :
    loopProj d b = loopProjOf d (fun i j => finePass d i j) b (gradeZeroProj d (loopWord b)) (loopScale d b) := by
  rw [loopProj, loopLeft, Matrix.conjTranspose_conjTranspose]
  rfl

theorem entryConj_loopLamOf : entryConj (loopLamOf d fp b P) = loopLamOf d fp.conj b (entryConj P) := by
  unfold loopLamOf
  rw [entryConj_mul, entryConj_loopMulOf, entryConj_kronecker, entryConj_one]
  rfl

theorem entryConj_loopCupOf : star (loopCupOf d fp b P) = loopCupOf d fp.conj b (entryConj P) := by
  unfold loopCupOf
  rw [entryConj_mulVec, entryConj_conjTranspose, entryConj_loopLamOf]
  congr 1
  funext _; simp

theorem entryConj_loopRightMulOf : entryConj (loopRightMulOf d fp b) = loopRightMulOf d fp.conj b := by
  unfold loopRightMulOf
  rw [entryConj_mul, entryConj_loopMulOf, entryConj_stringCrossOf]
  rfl

theorem entryConj_loopRightOf : entryConj (loopRightOf d fp b P) = loopRightOf d fp.conj b (entryConj P) := by
  ext k x
  simp only [entryConj_apply, loopRightOf, Matrix.of_apply, star_sum, star_mul']
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← entryConj_loopCupOf, ← entryConj_loopRightMulOf]
  simp

theorem entryConj_loopProjOf (t : ℝ) :
    entryConj (loopProjOf d fp b P t) = loopProjOf d fp.conj b (entryConj P) t := by
  unfold loopProjOf
  rw [show ((t : ℂ))⁻¹ = (((t⁻¹ : ℝ)) : ℂ) by push_cast; rfl, entryConj_ofReal_smul, entryConj_mul,
    entryConj_loopLamOf, entryConj_loopRightOf]


/-- **The projection `E_J = P (Λ ⊗ Λ)` of the pairs of loops** from `fp`, the projections `P₂` of grade zero of
`𝖢` and `P₄` of `𝖢 𝖢`, and the scale `t`. -/
def pairLoopsProjOf (P₂ : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ)
    (P₄ : Matrix (stringWire d (pairWord b)) (stringWire d (pairWord b)) ℂ) (t : ℝ) :
    Matrix (stringWire d (pairWord b)) (stringWire d (pairWord b)) ℂ :=
  P₄ * (loopProjOf d fp b P₂ t ⊗ₖ loopProjOf d fp b P₂ t).submatrix (stringAppendEquiv d (loopWord b) (loopWord b))
    (stringAppendEquiv d (loopWord b) (loopWord b))

theorem pairLoopsProj_eq_pairLoopsProjOf :
    pairLoopsProj d b = pairLoopsProjOf d (fun i j => finePass d i j) b (gradeZeroProj d (loopWord b))
      (gradeZeroProj d (pairWord b)) (loopScale d b) := by
  rw [pairLoopsProj, loopPairProj, loopProj_eq_loopProjOf]
  rfl

theorem entryConj_pairLoopsProjOf (P₂ : Matrix (stringWire d (loopWord b)) (stringWire d (loopWord b)) ℂ)
    (P₄ : Matrix (stringWire d (pairWord b)) (stringWire d (pairWord b)) ℂ) (t : ℝ) :
    entryConj (pairLoopsProjOf d fp b P₂ P₄ t) = pairLoopsProjOf d fp.conj b (entryConj P₂) (entryConj P₄) t := by
  unfold pairLoopsProjOf
  rw [entryConj_mul, entryConj_submatrix, entryConj_kronecker, entryConj_loopProjOf]

/-- **The product of pairs** from `fp`: `v((x₁ ⊗ y₁) ⊗ (x₂ ⊗ y₂)) = x₂ x₁ ⊗ y₁ y₂` after the passage of the pair through
the letter `x₂`. -/
def pairsMulOf : Matrix (stringWire d (pairWord b)) (stringWire d (pairWord b) × stringWire d (pairWord b)) ℂ :=
  Matrix.of fun z p => ∑ x : stringWire d (loopWord b), ∑ r : stringWire d (pairWord b),
    stringCrossOf d fp (pairWord b) (loopWord b) (x, r) (p.1, (pairSplit d b p.2).1) *
      loopMulOf d b (fp (!b) b) (pairSplit d b z).1 (x, (pairSplit d b r).1) *
      loopMulOf d b (fp (!b) b) (pairSplit d b z).2 ((pairSplit d b r).2, (pairSplit d b p.2).2)

theorem pairsMul_eq_pairsMulOf : pairsMul d b = pairsMulOf d (fun i j => finePass d i j) b := rfl

theorem entryConj_pairsMulOf : entryConj (pairsMulOf d fp b) = pairsMulOf d fp.conj b := by
  ext z p
  simp only [entryConj_apply, pairsMulOf, Matrix.of_apply, star_sum, star_mul']
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun r _ => ?_
  rw [← entryConj_apply, ← entryConj_apply, ← entryConj_apply, entryConj_stringCrossOf, entryConj_loopMulOf]
  rfl

end Fine

end SymPlGH.Paper.Section15Steps
