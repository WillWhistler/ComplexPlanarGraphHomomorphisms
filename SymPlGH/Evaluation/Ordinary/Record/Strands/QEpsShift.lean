module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBitPatterns

/-!
# The port laws at fixed sectors of a second kind

See Lemmas 17.26 and 17.27 (on the corners of `A` the sign of the corner twist; the tags and labels, hence these
sectors, are fixed before the bits are summed).

When the sector of a letter is the sum of two sectors `sec` and `secA`, and a matrix vanishes except on the pairs of
matrix parts whose sectors `secA` at the positions are fixed values `tO`, `tI`, the sign of `secA` that the generator
carrying it picks up at a port is a constant. So the port laws of the matrix at the summed sector are the port laws at
`sec` with the exponents shifted by twice these sectors at the ports where the generator carries the sign
(`shiftRel`, `kHolds_shift_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Ordinary.TypedRecord
open Matrix
open scoped Matrix Kronecker BigOperators

/-- **The sector a generator picks up**: the sector when the generator carries the sign, `0` otherwise. -/
def secCarry (P r : Bool) (s : Fin 2) : Fin 2 := if P = r then s else 0

/-- The diagonal sign as a power of `i` through the sector carry. -/
theorem qdAt_eq_iPow_carry (P r : Bool) (s : Fin 2) : qdAt P r s = iPow (2 * f4 (secCarry P r s)) := by
  rw [qdAt_eq_iPow]
  unfold secCarry
  split_ifs
  · rfl
  · simp [f4]

/-- The diagonal signs are multiplicative in the sector. -/
theorem qdAt_add (P r : Bool) (s t : Fin 2) : qdAt P r (s + t) = qdAt P r s * qdAt P r t := by
  unfold qdAt
  split_ifs
  · exact sgnOf_add s t
  · simp

/-- The position sector of a sum of sectors is the sum. -/
theorem posSec_add {n : ℕ} {dim₀ : Fin n → ℕ} (sec secA : ∀ x, Fin (dim₀ x) → Fin 2) :
    ∀ (w : List (Fin n)) (m : ℕ) (j : WordIdx dim₀ w),
      posSec (fun x t => sec x t + secA x t) w m j = posSec sec w m j + posSec secA w m j
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: w, m + 1, j => posSec_add sec secA w m j.2

section Shift

variable {n : ℕ} (rS : Fin n → Bool)

/-- **The port law with the exponent shifted** by twice the sectors `tO`, `tI` at its ports where the generator
carries the sign. -/
def shiftRel (wo wi : List (Fin n)) (tO tI : ℕ → Fin 2) : QRel → QRel
  | .comm P Q e z m m' => .comm P Q (e + 2 * f4 (secCarry P (posRS rS wo m) (tO m)) +
      2 * f4 (secCarry Q (posRS rS wi m') (tI m'))) z m m'
  | .out P Q e m m' => .out P Q (e + 2 * f4 (secCarry P (posRS rS wo m) (tO m)) +
      2 * f4 (secCarry Q (posRS rS wo m') (tO m'))) m m'
  | .inn P Q e m m' => .inn P Q (e + 2 * f4 (secCarry P (posRS rS wi m) (tI m)) +
      2 * f4 (secCarry Q (posRS rS wi m') (tI m'))) m m'

end Shift

section Holds

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {n : ℕ} {K : KronCoords n J₀} (C : QCoordsK K)
  (sec secA : ∀ x, Fin (C.dim₀ x) → Fin 2) (rS : Fin n → Bool)

/-- **Matrices are equal when their bit blocks are.** -/
theorem bitBlk_ext {u v : List (Fin n)} {X Y : Matrix (WordIdx K.dim v) (WordIdx K.dim u) ℂ}
    (h : ∀ j i, bitBlk C.sp X j i = bitBlk C.sp Y j i) : X = Y := by
  ext a b
  have e := congrFun (congrFun (h (splitW C.sp v a).1 (splitW C.sp u b).1) (splitW C.sp v a).2) (splitW C.sp u b).2
  simpa [bitBlk] using e

/-- An even power of `i` squares to `1`. -/
theorem iPow_two_mul_self (a : Fin 2) : iPow (2 * f4 a) * iPow (2 * f4 a) = 1 := by
  rw [← sgnOf_eq_iPow]
  exact sgnOf_mul_self a

/-- `i` to a sum of three exponents is the product of the powers. -/
theorem iPow_shift3 (e a b : Fin 4) : iPow (e + a + b) = iPow e * iPow a * iPow b := by
  rw [iPow_add, iPow_add]

variable {wo wi : List (Fin n)} (tO tI : ℕ → Fin 2)

/-- **The port laws at the summed sectors are the shifted port laws at the first sectors** on a matrix whose nonzero
bit blocks have the sectors `tO`, `tI` of the second kind at the positions. -/
theorem kHolds_shift_iff (X : Matrix (WordIdx K.dim wo) (WordIdx K.dim wi) ℂ)
    (hX : ∀ j i, bitBlk C.sp X j i ≠ 0 → (∀ m, posSec secA wo m j = tO m) ∧ ∀ m, posSec secA wi m i = tI m)
    (r : QRel) :
    KHolds C (fun x t => sec x t + secA x t) rS X r ↔ KHolds C sec rS X (shiftRel rS wo wi tO tI r) := by
  classical
  cases r with
  | comm P Q e z m m' =>
    simp only [KHolds, shiftRel]
    constructor
    · intro h
      refine bitBlk_ext C fun j i => ?_
      have e0 := congrArg (fun Y => bitBlk C.sp Y j i) h
      simp only [bitBlk_smul C, posOp_single_qOp C, bitBlk_krW_diag_mul, posDiag_qd C] at e0 ⊢
      ext b' b
      have e1 := congrFun (congrFun e0 b') b
      simp only [Matrix.smul_apply, smul_eq_mul, bitBlk_mul_zPos_apply C, posOp_single_qOp C, bitBlk_mul_krW_diag,
        posDiag_qd C] at e1 ⊢
      by_cases h0 : bitBlk C.sp X j i = 0
      · simp [h0]
      · obtain ⟨hO, hI⟩ := hX j i h0
        simp only [posSec_add, qdAt_add, hO, hI, qdAt_eq_iPow_carry _ _ (tO m),
          qdAt_eq_iPow_carry _ _ (tI m')] at e1
        rw [iPow_shift3]
        have ha := iPow_two_mul_self (secCarry P (posRS rS wo m) (tO m))
        linear_combination iPow (2 * f4 (secCarry P (posRS rS wo m) (tO m))) * e1 -
          (qdAt P (posRS rS wo m) (posSec sec wo m j) *
            ((1 : Matrix (WordIdx C.μx wo) (WordIdx C.μx wo) ℂ).submatrix (togAt C.μx wo m) id *
              bitBlk C.sp X j i) b' b) * ha
    · intro h
      refine bitBlk_ext C fun j i => ?_
      have e0 := congrArg (fun Y => bitBlk C.sp Y j i) h
      simp only [bitBlk_smul C, posOp_single_qOp C, bitBlk_krW_diag_mul, posDiag_qd C] at e0 ⊢
      ext b' b
      have e1 := congrFun (congrFun e0 b') b
      simp only [Matrix.smul_apply, smul_eq_mul, bitBlk_mul_zPos_apply C, posOp_single_qOp C, bitBlk_mul_krW_diag,
        posDiag_qd C] at e1 ⊢
      by_cases h0 : bitBlk C.sp X j i = 0
      · simp [h0]
      · obtain ⟨hO, hI⟩ := hX j i h0
        simp only [posSec_add, qdAt_add, hO, hI, qdAt_eq_iPow_carry _ _ (tO m), qdAt_eq_iPow_carry _ _ (tI m')]
        rw [iPow_shift3] at e1
        have ha := iPow_two_mul_self (secCarry P (posRS rS wo m) (tO m))
        linear_combination iPow (2 * f4 (secCarry P (posRS rS wo m) (tO m))) * e1 +
          (iPow e * iPow (2 * f4 (secCarry Q (posRS rS wi m') (tI m'))) *
            qdAt Q (posRS rS wi m') (posSec sec wi m' i) *
            (bitBlk C.sp X j i * (1 : Matrix (WordIdx C.μx wi) (WordIdx C.μx wi) ℂ).submatrix
              (togAt C.μx wi m') id) b' b *
            (if z = true then sgnOf (fin2 (bitAt wi m' b)) else 1)) * ha
  | out P Q e m m' =>
    simp only [KHolds, shiftRel]
    constructor
    · intro h
      refine bitBlk_ext C fun j i => ?_
      have e0 := congrArg (fun Y => bitBlk C.sp Y j i) h
      simp only [bitBlk_smul C, posOp_single_qOp C, bitBlk_krW_diag_mul, posDiag_qd C] at e0 ⊢
      ext b' b
      have e1 := congrFun (congrFun e0 b') b
      simp only [Matrix.smul_apply, smul_eq_mul] at e1 ⊢
      by_cases h0 : bitBlk C.sp X j i = 0
      · simp [h0]
      · obtain ⟨hO, hI⟩ := hX j i h0
        simp only [posSec_add, qdAt_add, hO, qdAt_eq_iPow_carry _ _ (tO m),
          qdAt_eq_iPow_carry _ _ (tO m')] at e1
        generalize ((1 : Matrix (WordIdx C.μx wo) (WordIdx C.μx wo) ℂ).submatrix (togAt C.μx wo m) id *
          bitBlk C.sp X j i) b' b = L at e1 ⊢
        generalize ((1 : Matrix (WordIdx C.μx wo) (WordIdx C.μx wo) ℂ).submatrix (togAt C.μx wo m') id *
          bitBlk C.sp X j i) b' b = R at e1 ⊢
        have ha := iPow_two_mul_self (secCarry P (posRS rS wo m) (tO m))
        rw [iPow_shift3]
        linear_combination iPow (2 * f4 (secCarry P (posRS rS wo m) (tO m))) * e1 - (qdAt P _ _ * L) * ha
    · intro h
      refine bitBlk_ext C fun j i => ?_
      have e0 := congrArg (fun Y => bitBlk C.sp Y j i) h
      simp only [bitBlk_smul C, posOp_single_qOp C, bitBlk_krW_diag_mul, posDiag_qd C] at e0 ⊢
      ext b' b
      have e1 := congrFun (congrFun e0 b') b
      simp only [Matrix.smul_apply, smul_eq_mul] at e1 ⊢
      by_cases h0 : bitBlk C.sp X j i = 0
      · simp [h0]
      · obtain ⟨hO, hI⟩ := hX j i h0
        simp only [posSec_add, qdAt_add, hO, qdAt_eq_iPow_carry _ _ (tO m), qdAt_eq_iPow_carry _ _ (tO m')]
        generalize ((1 : Matrix (WordIdx C.μx wo) (WordIdx C.μx wo) ℂ).submatrix (togAt C.μx wo m) id *
          bitBlk C.sp X j i) b' b = L at e1 ⊢
        generalize ((1 : Matrix (WordIdx C.μx wo) (WordIdx C.μx wo) ℂ).submatrix (togAt C.μx wo m') id *
          bitBlk C.sp X j i) b' b = R at e1 ⊢
        have ha := iPow_two_mul_self (secCarry P (posRS rS wo m) (tO m))
        rw [iPow_shift3] at e1
        linear_combination iPow (2 * f4 (secCarry P (posRS rS wo m) (tO m))) * e1 +
          (iPow e * iPow (2 * f4 (secCarry Q _ _)) * qdAt Q _ _ * R) * ha
  | inn P Q e m m' =>
    simp only [KHolds, shiftRel]
    constructor
    · intro h
      refine bitBlk_ext C fun j i => ?_
      have e0 := congrArg (fun Y => bitBlk C.sp Y j i) h
      simp only [bitBlk_smul C, posOp_single_qOp C, bitBlk_mul_krW_diag, posDiag_qd C] at e0 ⊢
      ext b' b
      have e1 := congrFun (congrFun e0 b') b
      simp only [Matrix.smul_apply, smul_eq_mul] at e1 ⊢
      by_cases h0 : bitBlk C.sp X j i = 0
      · simp [h0]
      · obtain ⟨hO, hI⟩ := hX j i h0
        simp only [posSec_add, qdAt_add, hI, qdAt_eq_iPow_carry _ _ (tI m),
          qdAt_eq_iPow_carry _ _ (tI m')] at e1
        generalize (bitBlk C.sp X j i * (1 : Matrix (WordIdx C.μx wi) (WordIdx C.μx wi) ℂ).submatrix
          (togAt C.μx wi m) id) b' b = L at e1 ⊢
        generalize (bitBlk C.sp X j i * (1 : Matrix (WordIdx C.μx wi) (WordIdx C.μx wi) ℂ).submatrix
          (togAt C.μx wi m') id) b' b = R at e1 ⊢
        have ha := iPow_two_mul_self (secCarry P (posRS rS wi m) (tI m))
        rw [iPow_shift3]
        linear_combination iPow (2 * f4 (secCarry P (posRS rS wi m) (tI m))) * e1 - (qdAt P _ _ * L) * ha
    · intro h
      refine bitBlk_ext C fun j i => ?_
      have e0 := congrArg (fun Y => bitBlk C.sp Y j i) h
      simp only [bitBlk_smul C, posOp_single_qOp C, bitBlk_mul_krW_diag, posDiag_qd C] at e0 ⊢
      ext b' b
      have e1 := congrFun (congrFun e0 b') b
      simp only [Matrix.smul_apply, smul_eq_mul] at e1 ⊢
      by_cases h0 : bitBlk C.sp X j i = 0
      · simp [h0]
      · obtain ⟨hO, hI⟩ := hX j i h0
        simp only [posSec_add, qdAt_add, hI, qdAt_eq_iPow_carry _ _ (tI m), qdAt_eq_iPow_carry _ _ (tI m')]
        generalize (bitBlk C.sp X j i * (1 : Matrix (WordIdx C.μx wi) (WordIdx C.μx wi) ℂ).submatrix
          (togAt C.μx wi m) id) b' b = L at e1 ⊢
        generalize (bitBlk C.sp X j i * (1 : Matrix (WordIdx C.μx wi) (WordIdx C.μx wi) ℂ).submatrix
          (togAt C.μx wi m') id) b' b = R at e1 ⊢
        have ha := iPow_two_mul_self (secCarry P (posRS rS wi m) (tI m))
        rw [iPow_shift3] at e1
        linear_combination iPow (2 * f4 (secCarry P (posRS rS wi m) (tI m))) * e1 +
          (iPow e * iPow (2 * f4 (secCarry Q _ _)) * qdAt Q _ _ * R) * ha

end Holds

section Mask

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {n : ℕ} {K : KronCoords n J₀} (C : QCoordsK K)
  (sec : ∀ x, Fin (C.dim₀ x) → Fin 2) (rS : Fin n → Bool)

open Classical in
/-- **The part of a matrix on the pairs of matrix parts with a property.** -/
def secMaskW {wo wi : List (Fin n)} (f : WordIdx C.dim₀ wo → WordIdx C.dim₀ wi → Prop)
    (X : Matrix (WordIdx K.dim wo) (WordIdx K.dim wi) ℂ) : Matrix (WordIdx K.dim wo) (WordIdx K.dim wi) ℂ :=
  fun y' y => if f (splitW C.sp wo y').1 (splitW C.sp wi y).1 then X y' y else 0

open Classical in
/-- The bit block of a sector-masked matrix. -/
theorem bitBlk_secMaskW {wo wi : List (Fin n)} (f : WordIdx C.dim₀ wo → WordIdx C.dim₀ wi → Prop)
    (X : Matrix (WordIdx K.dim wo) (WordIdx K.dim wi) ℂ) (j : WordIdx C.dim₀ wo) (i : WordIdx C.dim₀ wi) :
    bitBlk C.sp (secMaskW C f X) j i = if f j i then bitBlk C.sp X j i else 0 := by
  ext b' b
  simp only [bitBlk, secMaskW, Equiv.apply_symm_apply]
  split_ifs <;> rfl

open Classical in
/-- Sector masking commutes with left multiplication by a split Kronecker product. -/
theorem secMaskW_krW_mul {wo wi : List (Fin n)} (f : WordIdx C.dim₀ wo → WordIdx C.dim₀ wi → Prop)
    (d : WordIdx C.dim₀ wo → ℂ) (P : Matrix (WordIdx C.μx wo) (WordIdx C.μx wo) ℂ)
    (X : Matrix (WordIdx K.dim wo) (WordIdx K.dim wi) ℂ) :
    secMaskW C f (krW C.sp (diagonal d) P * X) = krW C.sp (diagonal d) P * secMaskW C f X := by
  refine bitBlk_ext C fun j i => ?_
  rw [bitBlk_secMaskW, bitBlk_krW_diag_mul, bitBlk_krW_diag_mul, bitBlk_secMaskW]
  split_ifs <;> simp

open Classical in
/-- Sector masking commutes with right multiplication by a split Kronecker product. -/
theorem secMaskW_mul_krW {wo wi : List (Fin n)} (f : WordIdx C.dim₀ wo → WordIdx C.dim₀ wi → Prop)
    (d : WordIdx C.dim₀ wi → ℂ) (P : Matrix (WordIdx C.μx wi) (WordIdx C.μx wi) ℂ)
    (X : Matrix (WordIdx K.dim wo) (WordIdx K.dim wi) ℂ) :
    secMaskW C f (X * krW C.sp (diagonal d) P) = secMaskW C f X * krW C.sp (diagonal d) P := by
  refine bitBlk_ext C fun j i => ?_
  rw [bitBlk_secMaskW, bitBlk_mul_krW_diag, bitBlk_mul_krW_diag, bitBlk_secMaskW]
  split_ifs <;> simp

/-- Sector masking is homogeneous. -/
theorem secMaskW_smul {wo wi : List (Fin n)} (f : WordIdx C.dim₀ wo → WordIdx C.dim₀ wi → Prop) (z : ℂ)
    (X : Matrix (WordIdx K.dim wo) (WordIdx K.dim wi) ℂ) : secMaskW C f (z • X) = z • secMaskW C f X := by
  classical
  ext y' y
  simp only [secMaskW, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- Sector masking commutes with the parity at a position. -/
theorem secMaskW_mul_zPos {wo wi : List (Fin n)} (f : WordIdx C.dim₀ wo → WordIdx C.dim₀ wi → Prop) (z : Bool) (m : ℕ)
    (X : Matrix (WordIdx K.dim wo) (WordIdx K.dim wi) ℂ) :
    secMaskW C f (X * zPos C wi z m) = secMaskW C f X * zPos C wi z m := by
  cases z
  · simp [zPos]
  · simp only [zPos, ↓reduceIte, posOp_single_parOp]
    exact secMaskW_mul_krW C f _ _ X

/-- **The port laws hold on the part of a matrix on the pairs of matrix parts with a property.** -/
theorem kHolds_secMaskW {wo wi : List (Fin n)} (f : WordIdx C.dim₀ wo → WordIdx C.dim₀ wi → Prop)
    (X : Matrix (WordIdx K.dim wo) (WordIdx K.dim wi) ℂ) (r : QRel) (h : KHolds C sec rS X r) :
    KHolds C sec rS (secMaskW C f X) r := by
  cases r with
  | comm P Q e z m m' =>
    have e1 := congrArg (secMaskW C f) h
    simp only [KHolds, posOp_single_qOp C sec rS] at e1 ⊢
    rw [secMaskW_krW_mul, secMaskW_smul, secMaskW_mul_zPos, secMaskW_mul_krW] at e1
    exact e1
  | out P Q e m m' =>
    have e1 := congrArg (secMaskW C f) h
    simp only [KHolds, posOp_single_qOp C sec rS] at e1 ⊢
    rw [secMaskW_krW_mul, secMaskW_smul, secMaskW_krW_mul] at e1
    exact e1
  | inn P Q e m m' =>
    have e1 := congrArg (secMaskW C f) h
    simp only [KHolds, posOp_single_qOp C sec rS] at e1 ⊢
    rw [secMaskW_mul_krW, secMaskW_smul, secMaskW_mul_krW] at e1
    exact e1

end Mask

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
