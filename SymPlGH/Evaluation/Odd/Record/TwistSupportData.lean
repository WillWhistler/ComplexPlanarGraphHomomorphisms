module

public import SymPlGH.Evaluation.Odd.Record.Support.SupportPreservation
public import SymPlGH.Evaluation.Odd.Record.LegRoot
public import SymPlGH.Evaluation.Odd.Record.MoritaWords
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotLegs
public import SymPlGH.Evaluation.Odd.Record.LiftedDiagram
public import SymPlGH.Evaluation.Odd.Record.TwistedRecord

/-!
# The data of the support witness in the labelled frame: terms with lifts, permitted lists, `Z_*`

Lemmas 14.35 and 14.36 and Section 14, read in its labelled frame
(with global coordinates): every node of twist `t` reads its resolution through the twist `A_t`
(`twistedResolution`), the record is read at the lift `1`, the native tests live on the pairs `(λ, γ)` of a lift and a
block, and a list of a twisted node is the permutation `α_g A_t` of the global slots, which may change the sort of a
slot.

At a record datum `R` with lifted letters `T`, coupon matrices `mat` of an untyped signature, a twist `A` and readers
`Θ` at the lifts:

* `twTerm`, `twX`, `twRecord`, `twTopLabel`: the term with lifts at a right lift, its value at the unit, the record of a
  closed expression at the lift `1`, and the list of the top node;
* `twColMat`, `twRootMat`, `twGramAt`, `twGramRoot`: the Gram operator of a state at the column of a block at a lift
  and at the root;
* `selectedAt`: the selected word of a word of letters of the datum at positions;
* `twColumnNonzero`, `twSlotList`: **the permitted lists of Section 14**: at an occurrence of a coupon at a
  right lift, the lists with a nonzero right column at a block, and their stored lists `α_g A_t` on the global slots.

The record domain `Z_*` with lists on the global slots, read through the positions, is `TwistLayout` with its
preservation (`TwistLayout.zstar_preserved`, `TwistLayout.pullback_preserved`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped Kronecker
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.Record.Direct

/-! ## The term with lifts and its Gram operators -/

section Terms

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws) {n : ℕ} {H : Type} [Group H]
  (T : LiftedLetters R n H) {S : CouponSignature n}
  (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) (readers : Fin n → ℕ)
  (Θ : H → ∀ a, Fin (readers a) → Matrix (R.Reg × WordIdx T.dim [a]) (R.Reg × WordIdx T.dim [a]) L.K)

/-- **The term with lifts** at the right lift `ρ` (Section 14): the passages of the lifted letters, the
twisted resolution `Π^t_g` at every node of twist `t`, the readers at their lifts. -/
abbrev twTerm (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e) :
    Matrix (R.Reg × WordIdx T.dim v) ((R.Reg × R.Reg) × WordIdx T.dim u) L.K :=
  Expr.liftTerm (R.regAlgebra laws) T.dim T.σ (T.passage laws) mat (twistedResolution R A) readers Θ ρ e ℓ

/-- The value at the unit of the term with lifts (the map of `F(u)` into `F(v)` at the lift `ρ`). -/
def twX (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e) :
    Matrix (R.Reg × WordIdx T.dim v) (R.Reg × WordIdx T.dim u) L.K :=
  atUnit (R.regAlgebra laws) (twTerm R laws T mat A readers Θ ρ e ℓ)

/-- **The record of a closed expression in the labelled frame** (Lemma 13.25: the root at the lift `1`). -/
def twRecord (E : Expr S [] []) (ℓ : Expr.Labels R.Perms readers E) : L.K :=
  Expr.readRoot R.comul R.root R.reading (twTerm R laws T mat A readers Θ 1 E ℓ)

/-- The list of the top node of an expression. -/
def twTopLabel {G : Type} : ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels G readers e → G
  | _, _, .coupon _, g => g
  | _, _, .id _, g => g
  | _, _, .read _, ℓ => ℓ.1
  | _, _, .comp _ _, ℓ => ℓ.1
  | _, _, .tensor _ _, ℓ => ℓ.1

variable {R laws T} in
/-- The left multiplication by the first matrix unit of a block on the reference of a state of the untyped alphabet. -/
def twColMat (M : MoritaLines R laws) (c : Fin M.blocks) :
    Matrix (R.Reg × WordIdx T.dim []) (R.Reg × WordIdx T.dim []) L.K :=
  Matrix.of fun p r => R.leftMul (M.unit c ⟨0, M.size_pos c⟩ ⟨0, M.size_pos c⟩) p.1 r.1

/-- **The Gram operator of a state at the pair `(ρ, c)`**: its value at the unit at the right lift `ρ`, read at the
first matrix unit of the block `c`. -/
def twGramAt (M : MoritaLines R laws) (ρ : H) (c : Fin M.blocks) {w : List (Fin n)} (P : Expr S [] w)
    (ℓ : Expr.Labels R.Perms readers P) : Matrix (R.Reg × WordIdx T.dim w) (R.Reg × WordIdx T.dim w) ℂ :=
  ((twX R laws T mat A readers Θ ρ P ℓ * twColMat (T := T) M c).map L.complexEmbedding) *
    ((twX R laws T mat A readers Θ ρ P ℓ * twColMat (T := T) M c).map L.complexEmbedding)ᴴ

/-! ## The selected words of the lifted graph -/

variable {R} in
/-- The selected word of a word of letters of the datum at positions. -/
def selectedAt (w : List (Fin R.letters)) (pos : (i : Fin w.length) → Fin (R.readerCount (w.get i))) : SelWord R :=
  List.ofFn fun i => ⟨w.get i, pos i⟩

/-! ## The permitted lists of the labelled frame -/

/-- **A right column of an occurrence is nonzero** (Section 14: `f̂(π_g^* ⊗ 1_{F(Y)})` has a nonzero right column
at `β`): the coupon `k` at the right lift `ρ` with the list `g`, read at the first matrix unit of the block `β` of its
input. -/
def twColumnNonzero (M : MoritaLines R laws) (k : Fin S.coupons) (ρ : H) (g : R.Perms) (β : Fin M.blocks) : Prop :=
  twX R laws T mat A readers Θ ρ (Expr.coupon (S := S) k) g *
      (R.leftMul (M.unit β ⟨0, M.size_pos β⟩ ⟨0, M.size_pos β⟩) ⊗ₖ
        (1 : Matrix (WordIdx T.dim (S.input k)) (WordIdx T.dim (S.input k)) L.K)) ≠ 0

variable {R} in
/-- **The stored list of a twisted node on the global slots** (Section 14): the slots moved by the twist
`τ t` of the copies, then by the slot permutation `g` within each sort, `α_g A_t`. -/
def twSlotList (τ : H → Equiv.Perm (Σ s, Fin (R.slots s))) (g : R.Perms) (t : H) :
    Equiv.Perm (Σ s, Fin (R.slots s)) :=
  (τ t).trans (Equiv.sigmaCongrRight fun s => g s)

end Terms

end SymPlGH.Evaluation.Odd.Record
