module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBlindLift
public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitPortKeys

/-!
# Keyed matrix parts of the roles of a type Q record

See Lemma 17.27.

On the matrix parts of a record of type Q, slots (`IdxShift` on the matrix parts), index tuples and sets of matrix
parts give the conditions of the matrix-unit calculation (`SlotKeeps₀`, `IdxStrand₀`, `TupInj₀`, `WordIn₀`). Lifted to
the coordinates of the fibre (`liftShifts`, `liftTup`, `LiftQSet`, with the bit `0` on every letter, `zeroW`) they
are the conditions of the matrix-unit calculation of the fibre for the Kronecker product of the matrix of matrix parts
with the single bit entry at the zero bits (`krW … (bitSingle (zeroW …) (zeroW …))`), whose units intertwine it as they
intertwine the matrix of matrix parts. So the keyed blocks of the even matrix-unit calculation of the roles
(`split_keyedM`, `copy_keyedM`, …) give keyed matrices of matrix parts, with the strand lists of their matrix parts
(`split_keyedQ`, `copy_keyedQ`, …).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Ribbon Strand
open Matrix
open scoped Matrix Kronecker BigOperators

/-! ## The conditions on the matrix parts -/

section Conds

variable {n : ℕ} {dim₀ : Fin n → ℕ} {k : ℕ} {s : Fin n → ℕ} (tup₀ : ∀ x, Fin (dim₀ x) → Fin (s x) → Fin k)
  {Blk : Type} {B : ℕ}

/-- **The matrix parts of a word in sets given by position.** -/
def WordIn₀ (Q : ℕ → ∀ x : Fin n, Fin (dim₀ x) → Prop) : ∀ w : List (Fin n), WordIdx dim₀ w → Prop
  | [], _ => True
  | x :: w, o => Q 0 x o.1 ∧ WordIn₀ (fun m => Q (m + 1)) w o.2

/-- **A slot of the matrix parts keeps the strands off its own.** -/
def SlotKeeps₀ (x : Fin n) (S : IdxShift (Fin (dim₀ x)) Blk B) (j : Fin (s x)) : Prop :=
  ∀ t r (j' : Fin (s x)), j' ≠ j → tup₀ x (S.set t r) j' = tup₀ x t j'

/-- **A slot of the matrix parts fixes a strand on a set**: the matrix parts of the set are live for it, and two of
them with one index of the slot have one index on the strand. -/
def IdxStrand₀ (x : Fin n) (S : IdxShift (Fin (dim₀ x)) Blk B) (j : Fin (s x)) (Q : Fin (dim₀ x) → Prop) : Prop :=
  (∀ t, Q t → S.live t = true) ∧ ∀ t t', Q t → Q t' → S.idx t = S.idx t' → tup₀ x t j = tup₀ x t' j

/-- **The tuple fixes the matrix part on a set.** -/
def TupInj₀ (x : Fin n) (Q : Fin (dim₀ x) → Prop) : Prop :=
  ∀ t t', Q t → Q t' → tup₀ x t = tup₀ x t' → t = t'

/-- **A strand of a letter is constant on its matrix parts.** -/
def UnitConst₀ (x : Fin n) (j : Fin (s x)) : Prop := ∀ t t', tup₀ x t j = tup₀ x t' j

/-- Every index satisfies the trivial word condition. -/
theorem wordIn₀_true : ∀ (w : List (Fin n)) (o : WordIdx dim₀ w), WordIn₀ (fun _ _ _ => True) w o
  | [], _ => trivial
  | _ :: w, o => ⟨trivial, wordIn₀_true w o.2⟩

variable {μ : Fin n → ℕ}

/-- The zero bit of every letter of a word. -/
def zeroW (hμ : ∀ x, 0 < μ x) : ∀ w : List (Fin n), WordIdx μ w
  | [] => ()
  | x :: w => (⟨0, hμ x⟩, zeroW hμ w)

end Conds

/-! ## Lifting the conditions to the coordinates -/

section Lift

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {n : ℕ} {σ : Fin n → L} (C : QCoords Φ σ)
  {k : ℕ} {s : Fin n → ℕ} (tup₀ : ∀ x, Fin (C.dim₀ x) → Fin (s x) → Fin k) {Blk : Type} {B : ℕ}
  (hμ : ∀ x, 0 < C.μx x)

/-- **The coordinates of the sets of matrix parts at the zero bit.** -/
def LiftQSet (Q : ℕ → ∀ x : Fin n, Fin (C.dim₀ x) → Prop) : ℕ → ∀ x : Fin n, Fin (pdim Φ σ x) → Prop :=
  fun m x t => Q m x (C.sp x t).1 ∧ (C.sp x t).2 = ⟨0, hμ x⟩

variable {u v : List (Fin n)}

/-- Lifted shifts keep the slots kept by the original shifts. -/
theorem slotKeeps_liftQ (x : Fin n) (S : IdxShift (Fin (C.dim₀ x)) Blk B) (j : Fin (s x))
    (h : SlotKeeps₀ tup₀ x S j) : SlotKeeps (liftTup Φ σ C s tup₀) x (liftShift (C.sp x) S) j :=
  slotKeeps_lift C tup₀ x S j h

/-- Lifted shifts act on the index strands as the original shifts. -/
theorem idxStrand_liftQ (x : Fin n) (S : IdxShift (Fin (C.dim₀ x)) Blk B) (j : Fin (s x))
    (Q : ℕ → ∀ x : Fin n, Fin (C.dim₀ x) → Prop) (m : ℕ) (h : IdxStrand₀ tup₀ x S j (Q m x)) :
    IdxStrand (liftTup Φ σ C s tup₀) x (liftShift (C.sp x) S) j (LiftQSet C hμ Q m x) :=
  idxStrand_lift C tup₀ x S j (Q m x) _ (fun _ ht => by exact ht.1) h.1 h.2

/-- Lifted tuple data are injective where the original data are. -/
theorem tupInj_liftQ (x : Fin n) (Q : ℕ → ∀ x : Fin n, Fin (C.dim₀ x) → Prop) (m : ℕ)
    (h : TupInj₀ tup₀ x (Q m x)) : TupInj (liftTup Φ σ C s tup₀) x (LiftQSet C hμ Q m x) :=
  tupInj_lift C tup₀ x (Q m x) _ ⟨0, hμ x⟩ (fun _ ht => ht) h

variable {G : Type} [DecidableEq G] {sd : ℕ} [NeZero sd] (crd : G × Fin k ↪ Fin sd)
  (gr₀ : ∀ x, Fin (C.dim₀ x) → G)

end Lift

/-! ## The keyed matrix parts of the roles -/

section Roles

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {n : ℕ} {σ : Fin n → L} (C : QCoords Φ σ)
  {G : Type} [DecidableEq G] {k sd : ℕ} [NeZero k] [NeZero sd] (crd : G × Fin k ↪ Fin sd)
  {s : Fin n → ℕ} (gr₀ : ∀ x, Fin (C.dim₀ x) → G) (tup₀ : ∀ x, Fin (C.dim₀ x) → Fin (s x) → Fin k)
  {Blk : Type} [DecidableEq Blk] {B : ℕ} {Acts : Fin n → Prop} [DecidablePred Acts]
  (Srow Scol : ∀ x, Acts x → IdxShift (Fin (C.dim₀ x)) Blk B) (hμ : ∀ x, 0 < C.μx x)

/-- The unit laws of a lifted matrix from those of its matrix of matrix parts. -/
local macro "liftU" h:term : term =>
  `(fun i r r' => by simp only [posOp_letterOps_lift, krW_one_mul_krW, krW_mul_krW_one]; rw [$h i r r'])

set_option hygiene false in
local notation "SKL" h:max => slotKeeps_liftQ C tup₀ _ _ _ h

set_option hygiene false in
local notation "LR" => liftShifts C.sp Acts Srow

set_option hygiene false in
local notation "LC" => liftShifts C.sp Acts Scol

set_option hygiene false in
local notation "KW" M:max => krW C.sp M (bitSingle (zeroW hμ _) (zeroW hμ _))

set_option hygiene false in
local notation "IS" x:max Q:max h:max => fun m => idxStrand_liftQ C tup₀ hμ x _ _ Q m (h m)

set_option hygiene false in
local notation "IS2" x:max Q:max Q':max h:max =>
  fun m => ⟨idxStrand_liftQ C tup₀ hμ x _ _ Q m (h m).1, idxStrand_liftQ C tup₀ hμ x _ _ Q' m (h m).2⟩

set_option hygiene false in
local notation "TI" x:max Q:max h:max => fun m => tupInj_liftQ C tup₀ hμ x Q m (h m)

set_option hygiene false in
local notation "TI2" x:max Q:max Q':max h:max =>
  fun m => ⟨tupInj_liftQ C tup₀ hμ x Q m (h m).1, tupInj_liftQ C tup₀ hμ x Q' m (h m).2⟩

end Roles

end SymPlGH.Evaluation.Ordinary.TypedRecord
