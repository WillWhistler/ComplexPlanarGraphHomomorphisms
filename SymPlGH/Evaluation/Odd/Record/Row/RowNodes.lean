module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalLifted
public import SymPlGH.Evaluation.Odd.Record.RowsEvalEq
public import SymPlGH.Evaluation.Odd.Record.Row.RowShared

/-!
# The nodes of the text and the supports of their rows

Lemma 12.9 (at every node `v` and every column `gamma` the support is `R_(v,gamma) := {z in Z_* : the row
or scalar of v at gamma is nonzero}`, and the direction fibres are `R_(v,gamma,s) := {z : x_(v,gamma)(z) is a nonzero
multiple of v_s}`), Lemma 15.23 (the rows of the nodes), read in the labelled frame of Lemmas 13.25 and 13.27.

The rows of the nodes are their own rows, at the label and the twist `1`, at their right lifts (Lemma 12.9: the
supports of the port trace are read in the independent readings of `v`). A node is read at a tuple
through the codes of its variables,
the turns of its word coordinates read from an oracle at its offset, and the selected word at its input:

* `rowNZ`: **the row of a node at a column does not vanish** at a consistent labelling of its expansion agreeing with
  the codes and the turns, on its input selected word; `rowDir`: the row is a nonzero multiple of a representative;
* `RowVisit` and its arms (`compL`, `compR`, `tensorL`, `tensorR`): a node with its offset, right lift, codes and input
  selection as functions of the tuple; the second arm of a composite reads the output of the first, and the left arm of
  a tensor product, at the left lift of the output of the right arm, reads its part of the input moved by the top label
  of the right arm with its twist (the label of the input split off, `fullRowOfL_split`); `RowVisits`: the nodes reached
  from the root, the composites recognised by the island test and the occurrences read at their outputs being leaves;
* `RowVisit.supp`, `RowVisit.dirFib`: the supports `R(v, c)` and the direction fibres `R(v, c, r)` on a domain.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr)

section Rows

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  (W : WordLines M) {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H) (readers : Fin n → ℕ)
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) {S : CouponSignature n}
  (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) (act : H → R.Perms → R.Perms)
  (couponOutL : H → Fin S.coupons → R.Perms → TSel readers → TSel readers) (hsize : ∀ b, 0 < M.size b)
  {d : ℕ} (code : R.Perms ↪ Fin d) (hrL : ∀ a, readers a ≤ d) (X : CompressedExpansion S)
  (ws : SymPlGH.Record.Direct.WordProgram) (wp : CExpr S → List ℕ)

/-- **The row of a node at a column does not vanish** (Section 12): at a consistent labelling of its expansion
at the right lift `ρ` agreeing with the codes `y` at its variables and with the turns `τ` at its word coordinates, its
full row at the label and the twist `1` on the input selected word `tu` is nonzero at the column. -/
def rowNZ (ρ : H) (c : CExpr S) (y τ : List (Fin d)) (tu : TSel readers) (col : Fin M.blocks) : Prop :=
  ∃ (E : Σ u v, OExpr S u v) (ps : List ℕ) (_ : CExpr.expandVars X ws c = some (E, ps))
    (ℓ : Expr.Labels R.Perms readers E.2.2) (eu : tu.letters = E.1)
    (ev : (T.outSelL readers hreaders couponOutL ρ E.2.2 ℓ
      (T.moveSel readers hreaders 1 (leftLift T.σ E.1 ρ) tu)).letters = E.2.1),
    R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ E.2.2 ℓ ∧
      Agrees code hrL E.2.2 ℓ ps y ∧ Agrees code hrL E.2.2 ℓ (wordCoords ws X wp c) τ ∧
      W.fullRowOfL T readers hreaders mat A hsize ρ E.2.2 ℓ 1 1 tu _ eu ev col ≠ 0

end Rows

/-! ## The nodes reached from the root -/

section Visits

/-- **A node of the text read at the tuples** (Lemma 14.36): its subterm, the offset of its word
nodes in the oracle, its
right lift, the codes of its variables and its input selection as functions of the tuple. -/
structure RowVisit {n : ℕ} (S : CouponSignature n) (H Z : Type) (Sel : Z → Type) (d : ℕ) where
  node : CExpr S
  off : ℕ
  ρ : H
  y : Z → List (Fin d)
  σ : (z : Z) → Sel z

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  {readers : Fin n → ℕ} {d : ℕ} (code : R.Perms ↪ Fin d) (act : H → R.Perms → R.Perms) (inProgram outP : CExpr S → H)
  (ws : SymPlGH.Record.Direct.WordProgram)
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {Z : Type} (AL : Z → LiftSelAlg n readers R.Perms H mv)
  (HoutL : (z : Z) → CExpr S → List (Fin d) → ℕ → H → (AL z).Sel → (AL z).Sel)

namespace RowVisit

variable (v : RowVisit S H Z (fun z => (AL z).Sel) d) (f g : CExpr S)

/-- The first arm of a composite: at the input of the composite. -/
def compL : RowVisit S H Z (fun z => (AL z).Sel) d :=
  ⟨f, v.off, v.ρ, fun z => (v.y z).take (nVars f), v.σ⟩

/-- The second arm of a composite: after the word nodes of the first, on the output of the first. -/
def compR : RowVisit S H Z (fun z => (AL z).Sel) d :=
  ⟨g, v.off + nWord f, v.ρ, fun z => (v.y z).drop (nVars f), fun z =>
    outOL code act inProgram outP ws (AL z) (HoutL z) f ((v.y z).take (nVars f)) v.off v.ρ
      ((AL z).move 1 (permLift (inProgram f) v.ρ) (v.σ z))⟩

/-- The left arm of a tensor product: at the left lift of the output of the right arm, on its part of the input moved
by the top label of the right arm with its twist. -/
def tensorL : RowVisit S H Z (fun z => (AL z).Sel) d :=
  ⟨f, v.off, permLift (outP g) v.ρ, fun z => (v.y z).take (nVars f), fun z =>
    (AL z).move (topCL code act inProgram outP g ((v.y z).drop (nVars f)) v.ρ * act (permTwist (inProgram g) (outP g) v.ρ) 1)
      (permLift (inProgram f) (permLift (outP g) v.ρ)) ((AL z).take (inLen ws f) (v.σ z))⟩

/-- The right arm of a tensor product: after the word nodes of the left arm, on the rest of the input. -/
def tensorR : RowVisit S H Z (fun z => (AL z).Sel) d :=
  ⟨g, v.off + nWord f, v.ρ, fun z => (v.y z).drop (nVars f), fun z => (AL z).drop (inLen ws f) (v.σ z)⟩

end RowVisit

variable (carries : Fin S.coupons → Bool) (island : CExpr S → Bool)

/-- **The nodes of the text reached from a root** (Lemma 14.36): the arms of its composites off the island cores and the
occurrences read at their outputs, and of its tensor products. -/
inductive RowVisits (v₀ : RowVisit S H Z (fun z => (AL z).Sel) d) : RowVisit S H Z (fun z => (AL z).Sel) d → Prop
  | root : RowVisits v₀ v₀
  | compL {v : RowVisit S H Z (fun z => (AL z).Sel) d} {f g : CExpr S} : RowVisits v₀ v → v.node = .comp f g →
      (island (.comp f g) || occReadNode carries f g) = false → RowVisits v₀ (v.compL AL f)
  | compR {v : RowVisit S H Z (fun z => (AL z).Sel) d} {f g : CExpr S} : RowVisits v₀ v → v.node = .comp f g →
      (island (.comp f g) || occReadNode carries f g) = false →
        RowVisits v₀ (v.compR code act inProgram outP ws AL HoutL f g)
  | tensorL {v : RowVisit S H Z (fun z => (AL z).Sel) d} {f g : CExpr S} : RowVisits v₀ v → v.node = .tensor f g →
      RowVisits v₀ (v.tensorL code act inProgram outP ws AL f g)
  | tensorR {v : RowVisit S H Z (fun z => (AL z).Sel) d} {f g : CExpr S} : RowVisits v₀ v → v.node = .tensor f g →
      RowVisits v₀ (v.tensorR ws AL f g)

end Visits

/-! ## The supports and the direction fibres of the nodes -/

section Supports

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  (W : WordLines M) {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H) (readers : Fin n → ℕ)
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) {S : CouponSignature n}
  (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) (act : H → R.Perms → R.Perms)
  (couponOutL : H → Fin S.coupons → R.Perms → TSel readers → TSel readers) (hsize : ∀ b, 0 < M.size b)
  {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (hrL : ∀ a, readers a ≤ d)
  (X : CompressedExpansion S) (ws : SymPlGH.Record.Direct.WordProgram) (wp : CExpr S → List ℕ)
  (Asel : SelAlg R) {Z : Type} (O : Z → ℕ → Asel.Sel)
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  (AL : Z → LiftSelAlg n readers R.Perms H mv) (D : Z → Prop)

namespace RowVisit

variable (v : RowVisit S H Z (fun z => (AL z).Sel) d)

/-- **The support of the row of a node at a column** on the domain (Lemma 12.9: `R(v, c)`): its
codes, the turns read from
the oracle at its offset, and its input selection. -/
def supp (col : Fin M.blocks) (z : Z) : Prop :=
  D z ∧ rowNZ W T readers hreaders mat A act couponOutL hsize code hrL X ws wp v.ρ v.node (v.y z)
    (oracleTurns hr Asel (O z) v.node v.off) ((AL z).den (v.σ z)) col

end RowVisit

end Supports

end SymPlGH.Evaluation.Odd.Record
