module

public import SymPlGH.Paper.Section15PiecesPrintedFamily

/-!
# The right action of `𝒩` on a string of doubled wires

At the family of Lemma 15.67(a), with one numbering `𝒩` of the whole family adjoined (coordinates `Cs` and a
resolution `R` of the regular frame).

* `afterString m X`: an operator `X` on `𝒩 ⊗ T` placed after `m` doubled wires, `𝒩` being carried past them one
  after the other by its passage through the doubled wire.
* `numRightString n z`: **the right action of `z ∈ 𝒩` on `𝒩 ⊗ (Vᵛ V)^n`**, through the passage of `𝒩` through the
  whole string, one doubled wire after the other; it is a right action (`numRightString_sub`, `numRightString_unit`,
  `numRightString_prod`), it is the right action on one doubled wire for `n = 1` (`numRightString_one`), and for two
  strings side by side it is the right action on the second string carried past the first
  (`numRightString_append`).
* `pieceString_rightCut`: the right cut `Tz` of a string of pieces `T = Y₁ ⊗_𝒩 T'` is `Y₁ ⊗_𝒩 (T'z)`; for one piece
  it is the right cut `Gz` of the piece (`pieceString_singleton_rightCut`).

Paper: Section 15.4 (strings of pieces); Lemma 15.72 (the cuts `eT₁ = T₁ẽ`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "cP" => R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)

/-! ### An operator placed after a doubled wire -/

section After

variable {T T' : Type} [Fintype T] [DecidableEq T] [Fintype T'] [DecidableEq T']

theorem kronecker_sub_right' {m n m' n' : Type} (A : Matrix m n ℂ) (B B' : Matrix m' n' ℂ) :
    A ⊗ₖ (B - B') = A ⊗ₖ B - A ⊗ₖ B' := by
  ext ⟨a, b⟩ ⟨c, e⟩
  simp [Matrix.kroneckerMap_apply, mul_sub]

theorem submatrix_sub' {m n m' n' : Type} (A B : Matrix m n ℂ) (r : m' → m) (c : n' → n) :
    (A - B).submatrix r c = A.submatrix r c - B.submatrix r c := rfl

theorem kronecker_sub_left' {m n m' n' : Type} (A A' : Matrix m n ℂ) (B : Matrix m' n' ℂ) :
    (A - A') ⊗ₖ B = A ⊗ₖ B - A' ⊗ₖ B := by
  ext ⟨a, b⟩ ⟨c, e⟩
  simp [Matrix.kroneckerMap_apply, sub_mul]

theorem afterDoubled_apply (X : Matrix (Fin k × T) (Fin k × T) ℂ) (a a' : Fin k)
    (y y' : strType q [false, true]) (t t' : T) :
    afterDoubled M xfer roots conj keep positive d lxfer hpc R X ((a, y), t) ((a', y'), t') =
      ∑ y₁, ∑ b, ∑ b', star (cP (y₁, b) (a, y)) * X (b, t) (b', t') * cP (y₁, b') (a', y') := by
  simp only [afterDoubled, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.submatrix_apply,
    Matrix.conjTranspose_apply, Matrix.one_apply, Fintype.sum_prod_type, Equiv.prodAssoc_apply]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y₁ _ => ?_
  rw [Finset.sum_comm, Finset.sum_eq_single y₁ (fun c _ hc => by simp [hc]) (by simp)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
  simp

theorem afterDoubled_mul (X X' : Matrix (Fin k × T) (Fin k × T) ℂ) :
    afterDoubled M xfer roots conj keep positive d lxfer hpc R (X * X') =
      afterDoubled M xfer roots conj keep positive d lxfer hpc R X *
        afterDoubled M xfer roots conj keep positive d lxfer hpc R X' := by
  have hc : cP * (cP)ᴴ = 1 := (R.carrierPass_unitary _).2
  have h1 : (cP ⊗ₖ (1 : Matrix T T ℂ)) * ((cP)ᴴ ⊗ₖ (1 : Matrix T T ℂ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, hc, Matrix.mul_one, Matrix.one_kronecker_one]
  have h2 : ((1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ) ⊗ₖ (X * X')).submatrix
      (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) =
      ((1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ) ⊗ₖ X).submatrix
        (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
      ((1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ) ⊗ₖ X').submatrix
        (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) := by
    rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  unfold afterDoubled
  rw [h2]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (cP ⊗ₖ (1 : Matrix T T ℂ)), h1, Matrix.one_mul]

theorem afterDoubled_one :
    afterDoubled M xfer roots conj keep positive d lxfer hpc R (1 : Matrix (Fin k × T) (Fin k × T) ℂ) = 1 := by
  have hc : (cP)ᴴ * cP = 1 := (R.carrierPass_unitary _).1
  unfold afterDoubled
  rw [Matrix.one_kronecker_one, Matrix.submatrix_one_equiv, Matrix.mul_one, ← Matrix.mul_kronecker_mul, hc,
    Matrix.mul_one, Matrix.one_kronecker_one]

theorem afterDoubled_sub (X X' : Matrix (Fin k × T) (Fin k × T) ℂ) :
    afterDoubled M xfer roots conj keep positive d lxfer hpc R (X - X') =
      afterDoubled M xfer roots conj keep positive d lxfer hpc R X -
        afterDoubled M xfer roots conj keep positive d lxfer hpc R X' := by
  unfold afterDoubled
  rw [kronecker_sub_right', submatrix_sub', Matrix.mul_sub, Matrix.sub_mul]

/-- An operator reindexed on its second factor is placed after a doubled wire reindexed in the same way. -/
theorem afterDoubled_submatrix (X : Matrix (Fin k × T') (Fin k × T') ℂ) (g : T → T') :
    afterDoubled M xfer roots conj keep positive d lxfer hpc R
        (X.submatrix (Prod.map id g) (Prod.map id g)) =
      (afterDoubled M xfer roots conj keep positive d lxfer hpc R X).submatrix (Prod.map id g)
        (Prod.map id g) := by
  ext ⟨⟨a, y⟩, t⟩ ⟨⟨a', y'⟩, t'⟩
  simp only [Matrix.submatrix_apply, Prod.map_apply, id_eq, afterDoubled_apply]

/-- **The passage of `𝒩` through the doubled wire, followed by the right action on `𝒩`**, is the right action on
`𝒩 ⊗ Vᵛ V`: `(c^* ⊗ 1)(1 ⊗ R_z ⊗ 1)(c ⊗ 1) = (c^* (1 ⊗ R_z) c) ⊗ 1`. -/
theorem afterDoubled_rightMulR (z : Fin k → ℂ) :
    afterDoubled M xfer roots conj keep positive d lxfer hpc R
        (rightMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix T T ℂ)) =
      numRight M xfer roots conj keep positive d lxfer hpc R z ⊗ₖ (1 : Matrix T T ℂ) := by
  have hL := passLeft_of_passMul (frobRegAlg R) _
    (frobRefPass_productLaw R (doubledCarrier M xfer roots conj keep positive d lxfer hpc))
  have hU := frobRefPass_unit R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
  have e := SymPlGH.Paper.passRightAct_eq_numbered (frobRegAlg R) (frobRegAlg_assoc R) (frobRegAlg_mul_unit R)
    _ hL hU z
  simp only [numRight, ← e]
  unfold SymPlGH.Evaluation.Odd.Record.passRightAct afterDoubled
  have hS : ((1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ) ⊗ₖ
      (rightMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix T T ℂ))).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) =
      ((1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ) ⊗ₖ rightMulR (frobRegAlg R) z) ⊗ₖ
        (1 : Matrix T T ℂ) := by
    ext ⟨⟨y, b⟩, t⟩ ⟨⟨y', b'⟩, t'⟩
    simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.prodAssoc_apply, mul_assoc]
  rw [hS, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one]
  rfl

end After

/-! ### An operator placed after a string of doubled wires -/

/-- The coordinates of `𝒩 ⊗ ((Vᵛ V)^(m+1) ⊗ T)` as `(𝒩 ⊗ Vᵛ V) ⊗ ((Vᵛ V)^m ⊗ T)`. -/
def stringStep {T : Type} (m : ℕ) :
    Fin k × (strType q (doubledWord (m + 1)) × T) ≃
      (Fin k × strType q [false, true]) × (strType q (doubledWord m) × T) :=
  (Equiv.prodCongr (Equiv.refl _) ((Equiv.prodCongr (strAppendEquiv [false, true] (doubledWord m))
    (Equiv.refl T)).trans (Equiv.prodAssoc _ _ _))).trans (Equiv.prodAssoc _ _ _).symm

/-- **An operator `X` on `𝒩 ⊗ T` placed after `m` doubled wires**: `𝒩` is carried past the doubled wires one after
the other by its passage through the doubled wire, and `X` acts on `𝒩 ⊗ T`. -/
def afterString {T : Type} [Fintype T] [DecidableEq T] :
    (m : ℕ) → Matrix (Fin k × T) (Fin k × T) ℂ →
      Matrix (Fin k × (strType q (doubledWord m) × T)) (Fin k × (strType q (doubledWord m) × T)) ℂ
  | 0, X => X.submatrix (fun p => (p.1, p.2.2)) (fun p => (p.1, p.2.2))
  | m + 1, X => (afterDoubled M xfer roots conj keep positive d lxfer hpc R (afterString m X)).submatrix
      (stringStep m) (stringStep m)

/-- The coordinates of a string of `n + m` doubled wires as the string of the first `m` followed by the string of the
last `n`. -/
def doubledAppend (n : ℕ) : (m : ℕ) → strType q (doubledWord (n + m)) ≃
    strType q (doubledWord m) × strType q (doubledWord n)
  | 0 => (Equiv.punitProd _).symm
  | m + 1 => (strAppendEquiv [false, true] (doubledWord (n + m))).trans
      ((Equiv.prodCongr (Equiv.refl _) (doubledAppend n m)).trans
        ((Equiv.prodAssoc _ _ _).symm.trans
          (Equiv.prodCongr (strAppendEquiv [false, true] (doubledWord m)).symm (Equiv.refl _))))

/-! ### The right action on a string -/

/-- **The right action of `z ∈ 𝒩` on `𝒩 ⊗ (Vᵛ V)^n`**: `𝒩` is carried through the whole string, one doubled wire
after the other, by its passage through the doubled wire, and `z` multiplies it from the right. -/
def numRightString : (n : ℕ) → (Fin k → ℂ) →
    Matrix (Fin k × strType q (doubledWord n)) (Fin k × strType q (doubledWord n)) ℂ
  | 0, z => rightMulR (frobRegAlg R) z ⊗ₖ
      (1 : Matrix (strType q (doubledWord 0)) (strType q (doubledWord 0)) ℂ)
  | n + 1, z => (afterDoubled M xfer roots conj keep positive d lxfer hpc R (numRightString n z)).submatrix
      (doubledSplit n) (doubledSplit n)

theorem numRightString_sub (n : ℕ) (z z' : Fin k → ℂ) :
    numRightString M xfer roots conj keep positive d lxfer hpc R n (z - z') =
      numRightString M xfer roots conj keep positive d lxfer hpc R n z -
        numRightString M xfer roots conj keep positive d lxfer hpc R n z' := by
  induction n with
  | zero => simp only [numRightString, rightMulR_sub', kronecker_sub_left']
  | succ n ih => simp only [numRightString, ih, afterDoubled_sub, submatrix_sub']

theorem numRightString_unit (n : ℕ) :
    numRightString M xfer roots conj keep positive d lxfer hpc R n (frobRegAlg R).unit = 1 := by
  induction n with
  | zero => simp only [numRightString, rightMulR_unit' _ (frobRegAlg_mul_unit R), Matrix.one_kronecker_one]
  | succ n ih => simp only [numRightString, ih, afterDoubled_one, Matrix.submatrix_one_equiv]

/-- **The right action is antimultiplicative**: `(·)(z z′) = ((·) z) z′`. -/
theorem numRightString_prod (n : ℕ) (z z' : Fin k → ℂ) :
    numRightString M xfer roots conj keep positive d lxfer hpc R n (regAlgProd (frobRegAlg R) z z') =
      numRightString M xfer roots conj keep positive d lxfer hpc R n z' *
        numRightString M xfer roots conj keep positive d lxfer hpc R n z := by
  induction n with
  | zero =>
    simp only [numRightString]
    rw [rightMulR_regAlgProd _ (frobRegAlg_assoc R), ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  | succ n ih =>
    simp only [numRightString, ih, afterDoubled_mul, Matrix.submatrix_mul_equiv]

/-- **On one doubled wire the right action on the string is the right action `numRight`.** -/
theorem numRightString_one (z : Fin k → ℂ) :
    numRightString M xfer roots conj keep positive d lxfer hpc R 1 z =
      numRight M xfer roots conj keep positive d lxfer hpc R z := by
  simp only [numRightString]
  rw [afterDoubled_rightMulR]
  ext ⟨i, a, b, u⟩ ⟨j, a', b', u'⟩
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  have h : ((doubledSplit 0) (i, a, b, u)).2 = ((doubledSplit 0) (j, a', b', u')).2 := rfl
  simp only [h, ite_true, mul_one]
  rfl

/-- **The right action on the string of `m + 1` doubled wires** is the right action on the last `m` carried past the
first doubled wire. -/
theorem numRightString_succ (n : ℕ) (z : Fin k → ℂ) :
    numRightString M xfer roots conj keep positive d lxfer hpc R (n + 1) z =
      (afterDoubled M xfer roots conj keep positive d lxfer hpc R
        (numRightString M xfer roots conj keep positive d lxfer hpc R n z)).submatrix
        (doubledSplit n) (doubledSplit n) := rfl

/-- **The right action on two strings side by side**: on the string of the first `m` doubled wires followed by the
string of the last `n`, it is the right action on the last `n` carried past the first `m`. -/
theorem numRightString_append (n m : ℕ) (z : Fin k → ℂ) :
    numRightString M xfer roots conj keep positive d lxfer hpc R (n + m) z =
      (afterString M xfer roots conj keep positive d lxfer hpc R m
        (numRightString M xfer roots conj keep positive d lxfer hpc R n z)).submatrix
        (Prod.map id (doubledAppend n m)) (Prod.map id (doubledAppend n m)) := by
  induction m with
  | zero =>
    ext ⟨i, s⟩ ⟨j, s'⟩
    rfl
  | succ m ih =>
    change (afterDoubled M xfer roots conj keep positive d lxfer hpc R
        (numRightString M xfer roots conj keep positive d lxfer hpc R (n + m) z)).submatrix
        (doubledSplit (n + m)) (doubledSplit (n + m)) = _
    rw [ih, afterDoubled_submatrix]
    simp only [afterString, Matrix.submatrix_submatrix]
    congr 1

/-! ### The right cut of a string of pieces -/

/-- **The right cut of a string of pieces**: for `T = Y₁ ⊗_𝒩 T'`, `Tz = Y₁ ⊗_𝒩 (T′z)`; the right action passes
through the first piece to the rest of the string. -/
theorem pieceString_rightCut (x : Cs.X pieceSort) (xs : List (Cs.X pieceSort)) (z : Fin k → ℂ) :
    pieceString M xfer roots conj keep positive d lxfer hpc R (x :: xs) *
        numRightString M xfer roots conj keep positive d lxfer hpc R (x :: xs).length z =
      ((pieceProj M xfer roots conj keep positive d lxfer hpc R x ⊗ₖ
          (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)) *
        afterDoubled M xfer roots conj keep positive d lxfer hpc R
          (pieceString M xfer roots conj keep positive d lxfer hpc R xs *
            numRightString M xfer roots conj keep positive d lxfer hpc R xs.length z)).submatrix
        (doubledSplit xs.length) (doubledSplit xs.length) := by
  change ((pieceProj M xfer roots conj keep positive d lxfer hpc R x ⊗ₖ
        (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)) *
      afterDoubled M xfer roots conj keep positive d lxfer hpc R
        (pieceString M xfer roots conj keep positive d lxfer hpc R xs)).submatrix
      (doubledSplit xs.length) (doubledSplit xs.length) *
    (afterDoubled M xfer roots conj keep positive d lxfer hpc R
        (numRightString M xfer roots conj keep positive d lxfer hpc R xs.length z)).submatrix
      (doubledSplit xs.length) (doubledSplit xs.length) = _
  rw [Matrix.submatrix_mul_equiv, Matrix.mul_assoc, ← afterDoubled_mul]

/-- **The right cut of one piece**: the string of one piece cut by `z` from the right is the right cut `Gz` of the
piece. -/
theorem pieceString_singleton_rightCut (x : Cs.X pieceSort) (z : Fin k → ℂ) :
    pieceString M xfer roots conj keep positive d lxfer hpc R [x] *
        numRightString M xfer roots conj keep positive d lxfer hpc R 1 z =
      (rightCut M xfer roots conj keep positive d lxfer hpc R z
          (pieceProj M xfer roots conj keep positive d lxfer hpc R x) ⊗ₖ
        (1 : Matrix (strType q (doubledWord 0)) (strType q (doubledWord 0)) ℂ)).submatrix
        (doubledSplit 0) (doubledSplit 0) := by
  refine (pieceString_rightCut M xfer roots conj keep positive d lxfer hpc R x [] z).trans ?_
  change ((pieceProj M xfer roots conj keep positive d lxfer hpc R x ⊗ₖ
      (1 : Matrix (strType q (doubledWord 0)) (strType q (doubledWord 0)) ℂ)) *
    afterDoubled M xfer roots conj keep positive d lxfer hpc R
      (1 * (rightMulR (frobRegAlg R) z ⊗ₖ
        (1 : Matrix (strType q (doubledWord 0)) (strType q (doubledWord 0)) ℂ)))).submatrix
    (doubledSplit 0) (doubledSplit 0) = _
  rw [Matrix.one_mul, afterDoubled_rightMulR, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rfl

end SymPlGH.Paper.Section15Steps
