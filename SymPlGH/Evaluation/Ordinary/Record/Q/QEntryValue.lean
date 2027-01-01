module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QLayerTemplate
public import SymPlGH.Evaluation.Ordinary.Record.Q.QSysPrint

/-!
# The value of a Q template of layers

Lemma 17.27 (Clifford summands) and Lemma 17.27 (one affine binary sum with quadratic phase and one strand evaluation
per complete entry).
The Q template of a closed expression lists the flagged local entries of its layers (`qLayerEntries`), and its bit data
are printed into a bit system by a program `sysP`. When that system is a print of the bit system of the expression
whose occurrences are enumerated in the order of the layers, the value of the Q template (`qValue`, with the bit
program `qBitOfSystem` after `sysP`) is the value of the expression at the Q coordinates (`qValue_layers_of_print`):
the bit program returns the phase sum and the codes of `value_of_print`, and the strand value of the coded template is
the value of the expression coded by them (`strandValue_qLayerEntries`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Core SymPlGH.Evaluation.Odd.Record PlanarCounting.Statement SymPlGH.Complexity.Structured
open SymPlGH.Complexity SymPlGH.Evaluation.Ordinary LabelProp Strand
open scoped BigOperators

variable {n : ℕ} {A : Type} {inp out : A → List (Fin n)}

variable {nb : Fin n → ℕ} {e : PExpr A inp out [] []} {T : QBitTable A} {Qg : (WireBit nb e → ZMod 2) → ZMod 4}
  {κ : POcc e → ZMod 4} {s : QSystem}

/-- **The codes of the bit program at the numbers of the occurrences** of a print enumerating the occurrences in the
order of the layers are the printed codes. -/
theorem getD_qBitOfSystem {q : ℕ} (P : SymPlGH.Statement.Presentation q) (ι : P.K) (H : QPrintsG nb e T Qg κ s)
    (hocc : ∀ k, ((H.occ.symm k : Fin _) : ℕ) = PExpr.occEquiv e k) (k : POcc e) :
    ((((qBitOfSystem P ι).run s).2.getD (PExpr.occEquiv e k) 0 : Fin 4) : ZMod 4) = qPrintedCode P ι H k := by
  have hlen : (H.occ.symm k : ℕ) < ((qBitOfSystem P ι).run s).2.length := by
    rw [qBitOfSystem_run]
    simp
  rw [← hocc k, List.getD_eq_getElem _ _ hlen, qPrintedCode]
  exact (ZMod.natCast_zmod_val (n := 4) _).symm

variable {m : ℕ} {E : Type} (shiftE : ℕ → E → E) (atomQ : A → List (E × Bool)) (inst : E → MoveCode m)
  (codeLetter : Fin m → Fin 4 → Fin m) (sc : Fin n → ℕ)
  (L : ExactFieldPresentation) {sd : ℕ} [NeZero sd] (par : Fin sd → ZMod 2)
  (Tab : Fin m → Matrix (Fin sd) (Fin sd) L.K)

end SymPlGH.Evaluation.Ordinary.TypedRecord
