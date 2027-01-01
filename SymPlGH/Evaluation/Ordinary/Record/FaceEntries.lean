module

public import SymPlGH.Evaluation.Ordinary.Record.Assembly
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibrePaths

/-!
# The entries at the face labels

Lemma 17.27 and Theorem 17.23. A typed record evaluation with its entries at the face labels (`FaceEntries`): a finite
set `Λ` of face labels enumerated by `Fin nJ`, a closed plane expression of every input whose atoms carry, at every
tuple of tags, blocks between label paths, and

* the entry `F_b(z)` at a face label `b` (`FaceEntries.face`): the value at `b`, in the outer face, of the labelled
  evaluation of the expression with the blocks at the tuple `z` (`lvalB` at the free label `b`), in a ring `K'`
  embedded in `ℂ`;
* one costed program computing, for every input `G`, tuple `z` and face label `b`, a number of the record field whose
  complex value is `F_b(z)` (`faceProgram`, `faceProgram_eq`);
* the record entry `F(z)` of the evaluation is the mean of the `F_b(z)` over the face labels (`record_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen
open SymPlGH.Evaluation.Odd.Record LabelProp

/-- **A typed record evaluation with its entries at the face labels.** -/
structure FaceEntries {q : ℕ} (P : Presentation q) where
  /-- The typed record evaluation. -/
  eval : TypedRecordEvaluation P
  /-- The face labels, enumerated. -/
  Λ : Type
  [fintype : Fintype Λ]
  [decEq : DecidableEq Λ]
  nJ : ℕ
  eJ : Λ ≃ Fin nJ
  /-- The letters, atoms and coordinates of the labelled expressions, and the ring of their blocks. -/
  n : ℕ
  A : Type
  inp : A → List (Fin n)
  out : A → List (Fin n)
  dim : Fin n → ℕ
  K' : Type
  [commRing : CommRing K']
  κ : K' →+* ℂ
  /-- The closed plane expression of every input. -/
  pexpr : NonemptyConnectedPublicGraphInput → LabelProp.PExpr A inp out [] []
  /-- The blocks of the atoms at every tuple of tags. -/
  blk : ∀ G, (Fin (tagCount (eval.expr G)) → Fin eval.d) →
    ∀ a, Path Λ (inp a) → Path Λ (out a) → Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) K'
  /-- The program of the entries at the face labels. -/
  faceProgram : Program (RecordEntryQuery NonemptyConnectedPublicGraphInput eval.d × Fin nJ) eval.L.K
    (prodBitEncoding (recordEntryQueryBits nonemptyConnectedPublicGraphBits) (finBitEncoding nJ))
    eval.L.toValueCodecPresentation.bitEncoding
  /-- It computes the entry at every face label. -/
  faceProgram_eq : ∀ G (z : Fin (tagCount (eval.expr G)) → Fin eval.d) (b : Λ),
    eval.L.complexEmbedding (faceProgram.run ((G, List.ofFn z), eJ b)) =
      κ (lvalB (blk G z) (pexpr G) (atLabel b, ()) (atLabel b, ()))
  /-- The record entry is the mean of the entries at the face labels. -/
  record_eq : ∀ G (z : Fin (tagCount (eval.expr G)) → Fin eval.d),
    eval.L.complexEmbedding (eval.tables.tupleRecord (d := eval.d) (eval.expr G) z) =
      (Fintype.card Λ : ℂ)⁻¹ * ∑ b : Λ, κ (lvalB (blk G z) (pexpr G) (atLabel b, ()) (atLabel b, ()))

namespace FaceEntries

variable {q : ℕ} {P : Presentation q} (E : FaceEntries P)

attribute [instance] FaceEntries.fintype FaceEntries.decEq FaceEntries.commRing

/-- **The entry `F_b(z)` at the face label `b`**: the value at `b`, in the outer face, of the labelled evaluation of
the expression of `G` with the blocks at the tuple `z`. -/
def face (G : NonemptyConnectedPublicGraphInput) (z : Fin (tagCount (E.eval.expr G)) → Fin E.eval.d) (b : E.Λ) : ℂ :=
  E.κ (lvalB (E.blk G z) (E.pexpr G) (atLabel b, ()) (atLabel b, ()))

/-- **The entry `F(z)`**: the mean of the entries at the face labels. -/
def mean (G : NonemptyConnectedPublicGraphInput) (z : Fin (tagCount (E.eval.expr G)) → Fin E.eval.d) : ℂ :=
  (Fintype.card E.Λ : ℂ)⁻¹ * ∑ b : E.Λ, E.face G z b

theorem faceProgram_run (G : NonemptyConnectedPublicGraphInput) (z : Fin (tagCount (E.eval.expr G)) → Fin E.eval.d)
    (b : E.Λ) : E.eval.L.complexEmbedding (E.faceProgram.run ((G, List.ofFn z), E.eJ b)) = E.face G z b :=
  E.faceProgram_eq G z b

/-- The record entry of the evaluation, over `ℂ`, is `F(z)`. -/
theorem record_eq_mean (G : NonemptyConnectedPublicGraphInput) (z : Fin (tagCount (E.eval.expr G)) → Fin E.eval.d) :
    E.eval.L.complexEmbedding (E.eval.tables.tupleRecord (d := E.eval.d) (E.eval.expr G) z) = E.mean G z :=
  E.record_eq G z

/-- The entry program of the evaluation computes `F(z)`. -/
theorem entry_run_mean (G : NonemptyConnectedPublicGraphInput) (z : Fin (tagCount (E.eval.expr G)) → Fin E.eval.d) :
    E.eval.L.complexEmbedding (E.eval.entry.run (G, List.ofFn z)) = E.mean G z := by
  rw [E.eval.entry_eq G z]
  exact E.record_eq G z

/-- The typed record evaluation of face entries. -/
theorem nonempty_eval (h : Nonempty (FaceEntries P)) : Nonempty (TypedRecordEvaluation P) :=
  h.map FaceEntries.eval

end FaceEntries

end SymPlGH.Evaluation.Ordinary.TypedRecord
