module

public import SymPlGH.Problem.Ordinary.OrdinaryThreeSlotUnitPadding
public import SymPlGH.Problem.Ordinary.OrdinaryAnchoredUnitary

/-!
# The two actual anchored three-slot operators

The two triple products have the same read on each relevant
unit-padded cut. Their relative unitary and the conjugated
square are placed in the original graph palette.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open SymPlGH
open scoped Matrix Classical Kronecker

variable {C K : Type} [Fintype C] [DecidableEq C] [Nonempty C] [Field K]
  {M : Matrix C C K} {L : OrderedTensorLibrary C K} {embed : K →+* ℂ}

local notation "Pair" => C × C
local notation "Triple" => C × (C × C)
local notation "head" => ordinaryHeadPairEquiv C
local notation "e" => finTwoArrowEquiv C
local notation "P₀" => ordinaryFirstUnitPad (C := C)
local notation "P₁" => ordinaryMiddleUnitPad (C := C)
local notation "P₂" => ordinaryLastUnitPad (C := C)

omit [Nonempty C] [Field K] in
private theorem unitary_mul {I : Type} [Fintype I] [DecidableEq I]
    (A B : Matrix I I ℂ) (ai : Aᴴ * A = 1) (ac : A * Aᴴ = 1)
    (bi : Bᴴ * B = 1) (bc : B * Bᴴ = 1) :
    (A*B)ᴴ * (A*B) = 1 ∧ (A*B) * (A*B)ᴴ = 1 := by
  constructor
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc Bᴴ, ← Matrix.mul_assoc Aᴴ, ai, Matrix.one_mul, bi]
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc A, ← Matrix.mul_assoc B, bc, Matrix.one_mul, ac]

omit [Fintype C] [Nonempty C] [Field K] in
/-- The relative product of the two orders of adjacent crossings. -/
def ordinaryBraidDefect (R : Matrix Pair Pair ℂ) : Matrix Triple Triple ℂ :=
  let A := ordinaryFirstTwo R
  let B := ordinaryLastTwo R
  (B*A*B)ᴴ * (A*B*A)

omit [Fintype C] [Nonempty C] [Field K] in
/-- The conjugate of the square on the last adjacent pair. -/
def ordinaryConjugatedSquare (R : Matrix Pair Pair ℂ) : Matrix Triple Triple ℂ :=
  let A := ordinaryFirstTwo R
  let B := ordinaryLastTwo R
  A * (B*B) * Aᴴ

private theorem anchoredHostRead_of_pads (T : Matrix Triple Triple ℂ)
    (initial : T*P₀ = P₀) (final : T*P₂ = P₂) :
    (∀ w : Pair → ℂ, T *ᵥ (fun p => w p.2) = fun p => w p.2) ∧
      ∃ xi : Pair → ℂ, xi ≠ 0 ∧
        ∀ v : C → ℂ, T *ᵥ (fun p => v p.1 * xi p.2) = fun p => v p.1 * xi p.2 := by
  constructor
  · intro w
    rw [← ordinaryFirstUnitPad_mulVec w, Matrix.mulVec_mulVec, initial]
  · let x : C := Classical.choice ‹Nonempty C›
    have live : (fun _ : Pair => (1 : ℂ)) ≠ 0 :=
      fun zero => one_ne_zero (congrFun zero (x,x))
    refine ⟨fun _ => 1, live, ?_⟩
    intro v
    simp only [mul_one]
    rw [← ordinaryLastUnitPad_mulVec (fun p : Pair => v p.1), Matrix.mulVec_mulVec, final]

variable (R : Matrix (C × C) (C × C) ℂ)
  (first : ∀ b c d : C, (∑ a : C, R (c,d) (a,b)) = if b = c then 1 else 0)
  (last : ∀ a c d : C, (∑ b : C, R (c,d) (a,b)) = if a = d then 1 else 0)
  (iso : Rᴴ * R = 1) (coiso : R * Rᴴ = 1)
  (wire : OrdinaryScaledPlacement {M} embed (1 : Matrix (Fin 1 → C) (Fin 1 → C) ℂ))
  (cross : OrdinaryScaledPlacement {M} embed (R.submatrix (finTwoArrowEquiv C) (finTwoArrowEquiv C)))
  (m : ℂ) (mLive : m ≠ 0) (H : Matrix C C ℂ) {period : ℕ} (large : 2 ≤ period)
  (block : ∀ i j, embed (M i j) = m * H i j) (torsion : ∀ i j, H i j ^ period = 1)

omit [Nonempty C] in
include first last iso coiso in
private theorem braidDefect_unitary_pads :
    let T := ordinaryBraidDefect R
    Tᴴ*T = 1 ∧ T*Tᴴ = 1 ∧ T*P₀ = P₀ ∧ T*P₂ = P₂ := by
  dsimp only [ordinaryBraidDefect]
  let A := ordinaryFirstTwo R
  let B := ordinaryLastTwo R
  let L := A*B*A
  let W := B*A*B
  have a := ordinaryFirstTwo_unitary R iso coiso
  have b := ordinaryLastTwo_unitary R iso coiso
  have ab := unitary_mul A B a.1 a.2 b.1 b.2
  have ba := unitary_mul B A b.1 b.2 a.1 a.2
  have l := unitary_mul (A*B) A ab.1 ab.2 a.1 a.2
  have w := unitary_mul (B*A) B ba.1 ba.2 b.1 b.2
  have unit := unitary_mul Wᴴ L
    (by simpa only [Matrix.conjTranspose_conjTranspose] using w.2)
    (by simpa only [Matrix.conjTranspose_conjTranspose] using w.1) l.1 l.2
  have a0 : A * P₀ = P₁ := ordinaryFirstTwo_firstUnit R first
  have a1 : A * P₁ = P₀ := ordinaryFirstTwo_middleUnit R last
  have a2 : A * P₂ = P₂ * R := ordinaryFirstTwo_lastUnit R
  have b0 : B * P₀ = P₀ * R := ordinaryLastTwo_firstUnit R
  have b1 : B * P₁ = P₂ := ordinaryLastTwo_middleUnit R first
  have b2 : B * P₂ = P₁ := ordinaryLastTwo_lastUnit R last
  have start : L*P₀ = W*P₀ := by
    calc
      _ = A * (B * (A * P₀)) := by simp only [L, Matrix.mul_assoc]
      _ = P₂ * R := by rw [a0, b1, a2]
      _ = B * (A * (B * P₀)) := by
        rw [b0, ← Matrix.mul_assoc A P₀ R, a0, ← Matrix.mul_assoc B P₁ R, b1]
      _ = _ := by simp only [W, Matrix.mul_assoc]
  have ending : L*P₂ = W*P₂ := by
    calc
      _ = A * (B * (A * P₂)) := by simp only [L, Matrix.mul_assoc]
      _ = P₀ * R := by
        rw [a2, ← Matrix.mul_assoc B P₂ R, b2, ← Matrix.mul_assoc A P₁ R, a1]
      _ = B * (A * (B * P₂)) := by rw [b2, a1, b0]
      _ = _ := by simp only [W, Matrix.mul_assoc]
  refine ⟨unit.1,unit.2,?_,?_⟩
  · change (Wᴴ*L)*P₀ = P₀
    rw [Matrix.mul_assoc, start, ← Matrix.mul_assoc, w.1, Matrix.one_mul]
  · change (Wᴴ*L)*P₂ = P₂
    rw [Matrix.mul_assoc, ending, ← Matrix.mul_assoc, w.1, Matrix.one_mul]

include first last iso coiso in
/-- The relative triple passage has both anchored unit actions
without any assumption on its placement. -/
theorem ordinaryBraidDefect_anchors :
    let T := ordinaryBraidDefect R
    Tᴴ*T = 1 ∧ T*Tᴴ = 1 ∧
      (∀ w : Pair → ℂ, T *ᵥ (fun p => w p.2) = fun p => w p.2) ∧
      ∃ xi : Pair → ℂ, xi ≠ 0 ∧
        ∀ v : C → ℂ, T *ᵥ (fun p => v p.1 * xi p.2) = fun p => v p.1 * xi p.2 := by
  intro T
  obtain ⟨source,target,firstPad,lastPad⟩ := braidDefect_unitary_pads R first last iso coiso
  exact ⟨source,target,anchoredHostRead_of_pads T firstPad lastPad⟩

omit [Fintype C] [Nonempty C] in
private theorem mirror_pad_first :
    Matrix.submatrix P₂ (ordinaryReverseThree C) (Equiv.prodComm C C) = P₀ := by
  ext p u
  simp only [Matrix.submatrix_apply, ordinaryLastUnitPad_apply, ordinaryFirstUnitPad_apply,
    ordinaryReverseThree_apply, Matrix.one_apply]
  change (if (Equiv.prodComm C C) p.2 = (Equiv.prodComm C C) u then _ else _) =
    if p.2 = u then _ else _
  exact if_congr (Equiv.prodComm C C).injective.eq_iff rfl rfl

omit [Fintype C] [Nonempty C] in
private theorem mirror_pad_last :
    Matrix.submatrix P₀ (ordinaryReverseThree C) (Equiv.prodComm C C) = P₂ := by
  ext p u
  simp only [Matrix.submatrix_apply, ordinaryLastUnitPad_apply, ordinaryFirstUnitPad_apply,
    ordinaryReverseThree_apply, Matrix.one_apply]
  change (if (Equiv.prodComm C C) (p.1,p.2.1) = (Equiv.prodComm C C) u then _ else _) =
    if (p.1,p.2.1) = u then _ else _
  exact if_congr (Equiv.prodComm C C).injective.eq_iff rfl rfl

omit [Nonempty C] in
include first last iso coiso in
private theorem conjugatedSquareMirror_unitary_pads :
    let T := (ordinaryConjugatedSquare R).submatrix (ordinaryReverseThree C) (ordinaryReverseThree C)
    Tᴴ*T = 1 ∧ T*Tᴴ = 1 ∧ T*P₀ = P₀ ∧ T*P₂ = P₂ := by
  dsimp only
  let A := ordinaryFirstTwo R
  let B := ordinaryLastTwo R
  let T := ordinaryConjugatedSquare R
  let mirror := ordinaryReverseThree C
  have a := ordinaryFirstTwo_unitary R iso coiso
  have b := ordinaryLastTwo_unitary R iso coiso
  have bb := unitary_mul B B b.1 b.2 b.1 b.2
  have abb := unitary_mul A (B*B) a.1 a.2 bb.1 bb.2
  have full := unitary_mul (A*(B*B)) Aᴴ abb.1 abb.2
    (by simpa only [Matrix.conjTranspose_conjTranspose] using a.2)
    (by simpa only [Matrix.conjTranspose_conjTranspose] using a.1)
  have fixedFirst : T*P₀ = P₀ := by
    have inverse : Aᴴ * P₀ = P₁ := by
      rw [← ordinaryFirstTwo_middleUnit R last, ← Matrix.mul_assoc, a.1, Matrix.one_mul]
    change (A*(B*B)*Aᴴ)*P₀ = P₀
    simp only [Matrix.mul_assoc, inverse, B, ordinaryLastTwo_middleUnit R first, ordinaryLastTwo_lastUnit R last,
      A, ordinaryFirstTwo_middleUnit R last]
  have fixedLast : T*P₂ = P₂ := by
    have inverse : Aᴴ * P₂ = P₂ * Rᴴ := by
      calc
        _ = Aᴴ * (P₂ * (R*Rᴴ)) := by rw [coiso, Matrix.mul_one]
        _ = (Aᴴ * (P₂ * R)) * Rᴴ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [← ordinaryFirstTwo_lastUnit R, ← Matrix.mul_assoc, a.1, Matrix.one_mul]
    change (A*(B*B)*Aᴴ)*P₂ = P₂
    rw [Matrix.mul_assoc, inverse]
    calc
      _ = (A * (B * (B * P₂))) * Rᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by
        change (ordinaryFirstTwo R * (ordinaryLastTwo R * (ordinaryLastTwo R * P₂))) * Rᴴ = P₂
        rw [ordinaryLastTwo_lastUnit R last, ordinaryLastTwo_middleUnit R first,
          ordinaryFirstTwo_lastUnit R, Matrix.mul_assoc, coiso, Matrix.mul_one]
  refine ⟨?_,?_,?_,?_⟩
  · rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      show Tᴴ*T = 1 from full.1, Matrix.submatrix_one_equiv]
  · rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      show T*Tᴴ = 1 from full.2, Matrix.submatrix_one_equiv]
  · rw [← mirror_pad_first (C := C), Matrix.submatrix_mul_equiv, fixedLast]
  · rw [← mirror_pad_last (C := C), Matrix.submatrix_mul_equiv, fixedFirst]

include first last iso coiso in
/-- The mirrored square has both unit anchors at the third
original site. This coefficient calculation is placement-independent. -/
theorem ordinaryConjugatedSquare_mirror_anchors :
    let T := (ordinaryConjugatedSquare R).submatrix (ordinaryReverseThree C) (ordinaryReverseThree C)
    Tᴴ*T = 1 ∧ T*Tᴴ = 1 ∧
      (∀ w : Pair → ℂ, T *ᵥ (fun p => w p.2) = fun p => w p.2) ∧
      ∃ xi : Pair → ℂ, xi ≠ 0 ∧
        ∀ v : C → ℂ, T *ᵥ (fun p => v p.1 * xi p.2) = fun p => v p.1 * xi p.2 := by
  intro T
  obtain ⟨left,right,start,finish⟩ := conjugatedSquareMirror_unitary_pads R first last iso coiso
  exact ⟨left,right,anchoredHostRead_of_pads T start finish⟩

end SymPlGH
