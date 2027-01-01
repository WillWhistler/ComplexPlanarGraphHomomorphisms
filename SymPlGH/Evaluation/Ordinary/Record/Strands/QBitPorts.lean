module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBitToggles

/-!
# The bit relations of the port laws of an atom of type Q

At the blocks of type Q, left and right multiplication by the two odd generators are commuting odd involutions
$l,r$, and in coordinates $(\sigma,c,u)$, $l$ toggles $c$ and $r$ toggles it with sign $(-1)^\sigma$; if the left
and right input generators go to $i(-1)^{u'}$ and $i(-1)^{v'}$ times the right and left generators, equality forces
$\sigma_{\rm out}=\sigma_{\rm in}+u'+v'$, and at odd input the extra minus cancels $i^2$ (Lemma 17.27).

In the bit coordinates `C` of type Q the odd generators act on a letter as the toggle of its bit, the right one with
the sign of the sector of the matrix part (`qOp`). A **port law** (`QRel`) of an atom says that the generators at two
ports, an output and an input, commute with its Kronecker form up to the fourth root of unity `i ^ e` and, when its
flag `z` is set, the parity of the bit at the input port acting first (`parOp`); or that two generators at outputs, or
at inputs, act alike on it up to `i ^ e` (`KHolds`). Every port law gives a signed move of the bit pairs of a bit block
(`qMove`, `qSign`, `zSign`, `bitBlk_qMove`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Ordinary.TypedRecord
open Matrix
open scoped Matrix Kronecker BigOperators

/-- **A port law of an atom**: the generators `P`, `Q` (`false` the left one, `true` the right one) at an output port
`m` and an input port `m'` commute with the atom up to the scalar `i ^ e`, with the parity of the input bit when `z`
is set (`comm`), or act alike on it up to `i ^ e` at two output ports (`out`) or after it at two input ports
(`inn`). -/
inductive QRel where
  | comm (P Q : Bool) (e : Fin 4) (z : Bool) (m m' : ℕ)
  | out (P Q : Bool) (e : Fin 4) (m m' : ℕ)
  | inn (P Q : Bool) (e : Fin 4) (m m' : ℕ)

/-- **The fourth root of unity** `i ^ e`. -/
def iPow (e : Fin 4) : ℂ := Complex.I ^ e.val

/-- `i ^ 0 = 1`. -/
theorem iPow_zero : iPow 0 = 1 := by simp [iPow]

/-- Powers of `i` are nonzero. -/
theorem iPow_ne_zero (e : Fin 4) : iPow e ≠ 0 := pow_ne_zero _ Complex.I_ne_zero

/-- Powers of `i` depend only on the exponent modulo four. -/
theorem I_pow_mod (k : ℕ) : Complex.I ^ (k % 4) = Complex.I ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k 4]
  rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]

/-- Powers of `i` multiply by adding exponents. -/
theorem iPow_add (e f : Fin 4) : iPow (e + f) = iPow e * iPow f := by
  unfold iPow
  rw [Fin.val_add, I_pow_mod, pow_add]

/-- A natural number as a bit, modulo two. -/
def fin2 (k : ℕ) : Fin 2 := ⟨k % 2, Nat.mod_lt _ (by norm_num)⟩

/-- **The parity of the bit of a letter**: the sign of its bit. -/
def parM {n : ℕ} (μ : Fin n → ℕ) : ∀ x, Matrix (Fin (μ x)) (Fin (μ x)) ℂ :=
  fun _ => diagonal fun c => sgnOf (fin2 c.val)

section Ops

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {n : ℕ} {K : KronCoords n J₀} (C : QCoordsK K)
  (sec : ∀ x, Fin (C.dim₀ x) → Fin 2) (rS : Fin n → Bool)

/-- The sign of a generator at a matrix part: the sign of the sector for the generator `rS x` of the letter that
carries it (`true` the right one, `false` the left one), `1` for the other. -/
def qd (P : Bool) (x : Fin n) (t : Fin (C.dim₀ x)) : ℂ := if P = rS x then sgnOf (sec x t) else 1

/-- **The odd generator of type Q on a letter** in bit coordinates: the toggle of the bit, with the sign of the sector
for the generator that carries it (Lemma 17.27, type Q; on the reversed wire the left and right generators exchange). -/
def qOp (P : Bool) : ∀ x, Matrix (Fin (K.dim x)) (Fin (K.dim x)) ℂ :=
  letterKr C.sp (fun x => diagonal (qd C sec rS P x)) (togM C.μx)

/-- **The parity of the bit of a letter** in bit coordinates (`1` on the matrix part). -/
def parOp : ∀ x, Matrix (Fin (K.dim x)) (Fin (K.dim x)) ℂ :=
  letterKr C.sp (fun _ => diagonal fun _ => 1) (parM C.μx)

/-- **The parity at the input port of a port law**, when its flag is set. -/
def zPos (wi : List (Fin n)) (z : Bool) (m' : ℕ) : Matrix (WordIdx K.dim wi) (WordIdx K.dim wi) ℂ :=
  if z then posOp wi (PosFam.single m' (parOp C)) else 1

/-- **A port law holds** at a Kronecker form of an atom. -/
def KHolds {wo wi : List (Fin n)} (X : Matrix (WordIdx K.dim wo) (WordIdx K.dim wi) ℂ) : QRel → Prop
  | .comm P Q e z m m' => posOp wo (PosFam.single m (qOp C sec rS P)) * X =
      iPow e • (X * posOp wi (PosFam.single m' (qOp C sec rS Q)) * zPos C wi z m')
  | .out P Q e m m' => posOp wo (PosFam.single m (qOp C sec rS P)) * X =
      iPow e • (posOp wo (PosFam.single m' (qOp C sec rS Q)) * X)
  | .inn P Q e m m' => X * posOp wi (PosFam.single m (qOp C sec rS P)) =
      iPow e • (X * posOp wi (PosFam.single m' (qOp C sec rS Q)))

/-- The generator at one position of a word, in the bit coordinates. -/
theorem posOp_single_qOp (w : List (Fin n)) (m : ℕ) (P : Bool) :
    posOp w (PosFam.single m (qOp C sec rS P)) =
      krW C.sp (diagonal (posDiag (qd C sec rS P) w m)) ((1 : Matrix _ _ ℂ).submatrix (togAt C.μx w m) id) := by
  rw [qOp, posOp_single_letterKr, posOp_single_diagonal, posOp_single_togM]

/-- The parity at one position of a word, in the bit coordinates. -/
theorem posOp_single_parOp (w : List (Fin n)) (m : ℕ) :
    posOp w (PosFam.single m (parOp C)) =
      krW C.sp (diagonal (posDiag (fun _ _ => (1 : ℂ)) w m))
        (diagonal (posDiag (fun _ c => sgnOf (fin2 c.val)) w m)) := by
  rw [parOp, posOp_single_letterKr, posOp_single_diagonal]
  unfold parM
  rw [posOp_single_diagonal]

/-- The sign of a generator at a sector, on a letter whose sign is carried by the generator `r`. -/
def qdAt (P r : Bool) (s : Fin 2) : ℂ := if P = r then sgnOf s else 1

/-- **The generator carrying the sign at a position of a word** (`false` past its end). -/
def posRS : List (Fin n) → ℕ → Bool
  | [], _ => false
  | x :: _, 0 => rS x
  | _ :: w, m + 1 => posRS w m

/-- The position diagonal of the diagonal sign family. -/
theorem posDiag_qd (P : Bool) : ∀ (w : List (Fin n)) (m : ℕ) (j : WordIdx C.dim₀ w),
    posDiag (qd C sec rS P) w m j = qdAt P (posRS rS w m) (posSec sec w m j)
  | [], _, _ => by simp [posDiag, posRS, posSec, qdAt, sgnOf]
  | _ :: _, 0, _ => rfl
  | _ :: w, m + 1, j => posDiag_qd P w m j.2

/-- The diagonal signs square to `1`. -/
theorem qdAt_mul_self (P r : Bool) (s : Fin 2) : qdAt P r s * qdAt P r s = 1 := by
  unfold qdAt
  split_ifs
  · exact sgnOf_mul_self s
  · simp

end Ops

/-! ## The signed moves of the port laws -/

section Moves

variable {n : ℕ} {μ : Fin n → ℕ}

/-- **The move of the bit pairs of a port law**: the toggles at its two ports. -/
def qMove (wo wi : List (Fin n)) : QRel → WordIdx μ wo × WordIdx μ wi → WordIdx μ wo × WordIdx μ wi
  | .comm _ _ _ _ m m', x => (togAt μ wo m x.1, togAt μ wi m' x.2)
  | .out _ _ _ m m', x => (togAt μ wo m ((togAt μ wo m').symm x.1), x.2)
  | .inn _ _ _ m m', x => (x.1, (togAt μ wi m).symm (togAt μ wi m' x.2))

/-- **The sign of the move of a port law** for the generators `rO`, `rI` carrying the signs and the sectors `sO`, `sI`
at the outputs and the inputs, with its scalar `i ^ e`. -/
def qSign (rO rI : ℕ → Bool) (sO sI : ℕ → Fin 2) : QRel → ℂ
  | .comm P Q e _ m m' => iPow e * (qdAt Q (rI m') (sI m') * qdAt P (rO m) (sO m))
  | .out P Q e m m' => iPow e * (qdAt Q (rO m') (sO m') * qdAt P (rO m) (sO m))
  | .inn P Q e m m' => iPow e * (qdAt Q (rI m') (sI m') * qdAt P (rI m) (sI m))

/-- **The parity sign of the move of a port law** at a bit pair: the sign of the input bit after the move, when the
flag of a commuting port law is set (the parity acts first on the input), `1` otherwise. -/
def zSign (wo wi : List (Fin n)) : QRel → WordIdx μ wo × WordIdx μ wi → ℂ
  | .comm _ _ _ z _ m', x => if z then sgnOf (fin2 (bitAt wi m' (togAt μ wi m' x.2))) else 1
  | .out _ _ _ _ _, _ => 1
  | .inn _ _ _ _ _, _ => 1

end Moves

section Block

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {n : ℕ} {K : KronCoords n J₀} (C : QCoordsK K)
  (sec : ∀ x, Fin (C.dim₀ x) → Fin 2) (rS : Fin n → Bool)

/-- The bit block of a scalar multiple is the scalar multiple of the bit block. -/
theorem bitBlk_smul {u v : List (Fin n)} (z : ℂ) (X : Matrix (WordIdx K.dim v) (WordIdx K.dim u) ℂ)
    (j : WordIdx C.dim₀ v) (i : WordIdx C.dim₀ u) : bitBlk C.sp (z • X) j i = z • bitBlk C.sp X j i := by
  ext b' b
  rfl

/-- The position diagonal of the parities. -/
theorem posDiag_par : ∀ (w : List (Fin n)) (m : ℕ) (b : WordIdx C.μx w),
    posDiag (fun x (c : Fin (C.μx x)) => sgnOf (fin2 c.val)) w m b = sgnOf (fin2 (bitAt w m b))
  | [], _, _ => by simp [posDiag, bitAt, fin2, sgnOf]
  | _ :: _, 0, _ => rfl
  | _ :: w, m + 1, b => posDiag_par w m b.2

/-- **The parity at the input port acts on the bit blocks** by the signs of the input bits. -/
theorem bitBlk_mul_zPos_apply {wo wi : List (Fin n)} (z : Bool) (m' : ℕ)
    (Y : Matrix (WordIdx K.dim wo) (WordIdx K.dim wi) ℂ) (j : WordIdx C.dim₀ wo) (i : WordIdx C.dim₀ wi)
    (b' : WordIdx C.μx wo) (b : WordIdx C.μx wi) :
    bitBlk C.sp (Y * zPos C wi z m') j i b' b =
      bitBlk C.sp Y j i b' b * (if z then sgnOf (fin2 (bitAt wi m' b)) else 1) := by
  cases z
  · simp [zPos]
  · simp only [zPos, ↓reduceIte]
    rw [posOp_single_parOp, bitBlk_mul_krW_diag, posDiag_one, one_smul, Matrix.mul_diagonal, posDiag_par C]

/-- **A port law moves the bit block of a matrix part pair with its sign** (Lemma 17.27, type Q). -/
theorem bitBlk_qMove {wo wi : List (Fin n)} (X : Matrix (WordIdx K.dim wo) (WordIdx K.dim wi) ℂ)
    (r : QRel) (h : KHolds C sec rS X r) (j : WordIdx C.dim₀ wo) (i : WordIdx C.dim₀ wi)
    (x : WordIdx C.μx wo × WordIdx C.μx wi) :
    bitBlk C.sp X j i (qMove wo wi r x).1 (qMove wo wi r x).2 =
      qSign (posRS rS wo) (posRS rS wi) (fun m => posSec sec wo m j) (fun m => posSec sec wi m i) r *
        zSign wo wi r x * bitBlk C.sp X j i x.1 x.2 := by
  obtain ⟨y', y⟩ := x
  cases r with
  | comm P Q e z m m' =>
    have e2 := congrArg (fun Y => bitBlk C.sp Y j i y' (togAt C.μx wi m' y)) h
    simp only [bitBlk_smul C, Matrix.smul_apply, smul_eq_mul, bitBlk_mul_zPos_apply C, posOp_single_qOp C sec rS,
      bitBlk_krW_diag_mul, bitBlk_mul_krW_diag, togMat_mul_apply, mul_togMat_apply, Equiv.symm_apply_apply,
      posDiag_qd C sec rS] at e2
    simp only [qMove, qSign, zSign]
    calc bitBlk C.sp X j i (togAt C.μx wo m y') (togAt C.μx wi m' y) =
          (qdAt P (posRS rS wo m) (posSec sec wo m j) * qdAt P (posRS rS wo m) (posSec sec wo m j)) *
            bitBlk C.sp X j i (togAt C.μx wo m y') (togAt C.μx wi m' y) := by rw [qdAt_mul_self, one_mul]
      _ = _ := by rw [mul_assoc, e2]; ring
  | out P Q e m m' =>
    have e0 := congrArg (fun Y => bitBlk C.sp Y j i) h
    simp only [bitBlk_smul C, posOp_single_qOp C sec rS, bitBlk_krW_diag_mul] at e0
    have e2 := congrFun (congrFun e0 ((togAt C.μx wo m').symm y')) y
    simp only [Matrix.smul_apply, smul_eq_mul, togMat_mul_apply, Equiv.apply_symm_apply, posDiag_qd C sec rS] at e2
    simp only [qMove, qSign, zSign]
    calc bitBlk C.sp X j i (togAt C.μx wo m ((togAt C.μx wo m').symm y')) y =
          (qdAt P (posRS rS wo m) (posSec sec wo m j) * qdAt P (posRS rS wo m) (posSec sec wo m j)) *
            bitBlk C.sp X j i (togAt C.μx wo m ((togAt C.μx wo m').symm y')) y := by rw [qdAt_mul_self, one_mul]
      _ = _ := by rw [mul_assoc, e2]; ring
  | inn P Q e m m' =>
    have e0 := congrArg (fun Y => bitBlk C.sp Y j i) h
    simp only [bitBlk_smul C, posOp_single_qOp C sec rS, bitBlk_mul_krW_diag] at e0
    have e2 := congrFun (congrFun e0 y') (togAt C.μx wi m' y)
    simp only [Matrix.smul_apply, smul_eq_mul, mul_togMat_apply, Equiv.symm_apply_apply, posDiag_qd C sec rS] at e2
    simp only [qMove, qSign, zSign]
    calc bitBlk C.sp X j i y' ((togAt C.μx wi m).symm (togAt C.μx wi m' y)) =
          (qdAt P (posRS rS wi m) (posSec sec wi m i) * qdAt P (posRS rS wi m) (posSec sec wi m i)) *
            bitBlk C.sp X j i y' ((togAt C.μx wi m).symm (togAt C.μx wi m' y)) := by rw [qdAt_mul_self, one_mul]
      _ = _ := by rw [mul_assoc, e2]; ring

end Block

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
