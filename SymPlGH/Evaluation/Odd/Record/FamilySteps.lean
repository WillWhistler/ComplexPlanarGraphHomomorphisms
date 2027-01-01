module

public import SymPlGH.Evaluation.Odd.Record.RecordFamily

/-!
# The transport of a family of verification components is a left-to-right fold

Lemma 15.17 (the transport of the supports through a piece, `h Y = Y k`), Theorem 15.20 (a
juxtaposition reads its second factor at the support reached at the right end of the first).

A family is *stepwise* (`VerFamily.Stepwise`) when the member reached after a word is obtained by transporting the
member through its pieces one by one: a partial step per member and piece with `trm i [] = some i` and
`trm i (a :: U) = (step i a).bind (trm · U)`. Then the member reached after a concatenation is reached from the member
reached after the first part (`VerFamily.trm_append`), so the member at every interval of a word is the transport along
the word to its left, computed by a left-to-right fold over the letters. The members of a verification input are
transported through one piece by `VerificationInput.trmStep`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace VerFamily

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {S : VerLetters R laws}

/-- **The transport of a family is a left-to-right fold over the pieces of a word.** -/
def Stepwise (F : VerFamily S) : Prop :=
  ∃ step : F.ι → Fin S.pieces → Option F.ι,
    ∀ i, F.trm i [] = some i ∧ ∀ a U, F.trm i (a :: U) = (step i a).bind fun k => F.trm k U

/-- **The member reached after a concatenation** is reached from the member reached after the first part. -/
theorem trm_append {F : VerFamily S} (hF : F.Stepwise) (i : F.ι) (A B : List (Fin S.pieces)) :
    F.trm i (A ++ B) = (F.trm i A).bind fun k => F.trm k B := by
  obtain ⟨step, h⟩ := hF
  induction A generalizing i with
  | nil => rw [(h i).1]; rfl
  | cons a A ih =>
    rw [List.cons_append, (h i).2, (h i).2, Option.bind_assoc]
    congr 1
    funext k
    exact ih k

end VerFamily

namespace VerificationInput

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {I : VerificationInput R laws}
variable (P : I.FamilyInput) (hfinite : ∀ i : {e // P.Mem e}, I.FiniteTypeAt i.1)

open Classical in
/-- The transport of a member of the record family through one piece (Lemma 15.17). -/
def trmStep (i : {e // P.Mem e}) (a : Fin I.pieces) : Option {e // P.Mem e} :=
  if h : P.trans i.1 a = 0 then none else some ⟨P.trans i.1 a, P.trans_mem _ i.2 a h⟩

end VerificationInput

end SymPlGH.Evaluation.Odd.Record
