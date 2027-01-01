module

public import SymPlGH.Evaluation.Odd.Record.CombStaticAt
public import SymPlGH.Evaluation.Odd.Record.Member.MemberLabels

/-!
# The comb of a word at a member is the same for every list of labels, but for its vector tables

Lemma 15.24 (the vector tables of a node are computed from those of
its children by the vector schemes, the tables and the labels from the tables).

At a member of a family over an abstract action, the static data of the combs over words differ between two lists of
labels only in their vectors, their vector schemes and the vector tables of the first letter, so the folds of the combs
agree on tables, labels and records (`PhaseFamily.forgetV_combTreeKAt`, by `JoinProg.forgetV_joinValX`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Statement
open RecordDatum JoinProg

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseFamily

variable {V : VerShared R laws} {A : PhaseAction V} (Wa : PhaseWire A) (F : PhaseFamily A) {d : ℕ}
  (Xs : (b : Fin V.pieces) → Fin d →
    Matrix (R.Reg × WordIdx R.letterDim ([b].map V.base)) (R.Reg × WordIdx R.letterDim ([b].map V.base)) L.K)
  (Pi : (W : List (Fin V.pieces)) → Fin V.pieces → Fin d → Fin d →
    Matrix (R.Reg × WordIdx R.letterDim (W.map V.base)) (R.Reg × WordIdx R.letterDim (W.map V.base)) L.K)
  {Cl : Type} [Fintype Cl] [DecidableEq Cl]

/-- **The fold of the comb of a word at a member agrees on tables, labels and records for any two lists of labels and
lengths** (Section 15): only the vector tables differ. -/
theorem forgetV_combTreeKAt (hA : A.Laws) (hF : F.Laws) (hW : Wa.Laws) (hC : Wa.CutLaws F)
    (hlive : F.LivePropagates) (hAL : ∀ i, (F.F i).ActionLaws) (labs labs' : List (List (ℕ × ℕ))) (N N' : ℕ)
    (i₀ : F.ι) (code : Cl → ℕ) (hcode : Function.Injective code) (a : ℕ → Fin V.pieces) (cl : ℕ → Cl) : ∀ k,
      forgetV ((combTreeK (combStaticAt Wa F Xs Pi hA hF hW hC hlive hAL labs N i₀ code hcode) a cl k).eval R.conj
        (Fintype.card R.Reg) (CombExt.combX (recPres L) R.conj (Fintype.card R.Reg) d V.pieces)) =
      forgetV ((combTreeK (combStaticAt Wa F Xs Pi hA hF hW hC hlive hAL labs' N' i₀ code hcode) a cl k).eval R.conj
        (Fintype.card R.Reg) (CombExt.combX (recPres L) R.conj (Fintype.card R.Reg) d V.pieces))
  | 0 => rfl
  | 1 => rfl
  | k + 2 => forgetV_joinValX _ _ _ _ _ _ _ _
      (forgetV_combTreeKAt hA hF hW hC hlive hAL labs labs' N N' i₀ code hcode a cl (k + 1)) rfl

end PhaseFamily

end SymPlGH.Evaluation.Odd.Record
