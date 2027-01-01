module

public import SymPlGH.Paper.AbsorbMomentsAtZero

/-!
# Moving the couplings `± i` into the Hadamard factor, with the profile law at the bit vector `0`

A block with a presentation (the factorisation of Theorem 22.8 with the sign law, or of
Theorem 24.2 with the sign law when it is ordinary) has one with the sign law and no coupling
equal to `± i`, namely `GridPresentation.absorb`; ordinary presentations stay ordinary; and if
the moments of the classes with bit vector `0` satisfy the profile law before the step, they
do after it, on the rows and on the columns.

* `GridPresentation.absorb_lemma`: the lemma for the step `absorb` itself.
* `exists_reduced_gridPresentation`: the lemma for rectangular blocks.
* `exists_reduced_ordinaryPresentation`: the lemma for square blocks, ordinary kept.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open SymPlGH.Structure

namespace GridPresentation

variable {l r : ℕ} {A : Fin l → Fin r → ℂ} (P : GridPresentation A)

/-- **The step `absorb`.** After the step no coupling is `± i`; the sign law
holds on both sides (it is a field of every presentation); and the profile law for the moments
at the bit vector `0` is kept on the rows and on the columns. -/
theorem absorb_lemma :
    P.absorb.Reduced ∧
      (ProfileLawAtZero P.leftCore P.leftWord P.leftPhase →
        ProfileLawAtZero P.absorb.leftCore P.absorb.leftWord P.absorb.leftPhase) ∧
      (ProfileLawAtZero P.rightCore P.rightWord P.rightPhase →
        ProfileLawAtZero P.absorb.rightCore P.absorb.rightWord P.absorb.rightPhase) :=
  ⟨P.absorb_reduced, GridPresentation.absorb_leftProfileLawAtZero P,
    GridPresentation.absorb_rightProfileLawAtZero P⟩

end GridPresentation

/-- **No coupling `± i`, with the profile law at the bit vector `0`.** If a block has a presentation with the
sign law, it has one with the sign law and no coupling equal to `± i`; if the moments of the
classes with bit vector `0` satisfy the profile law before, they do after, on the rows and on
the columns. -/
theorem exists_reduced_gridPresentation {l r : ℕ} {A : Fin l → Fin r → ℂ}
    (P : GridPresentation A) :
    ∃ Q : GridPresentation A, Q.Reduced ∧
      (ProfileLawAtZero P.leftCore P.leftWord P.leftPhase →
        ProfileLawAtZero Q.leftCore Q.leftWord Q.leftPhase) ∧
      (ProfileLawAtZero P.rightCore P.rightWord P.rightPhase →
        ProfileLawAtZero Q.rightCore Q.rightWord Q.rightPhase) :=
  ⟨P.absorb, GridPresentation.absorb_lemma P⟩

/-- **No coupling `± i`, ordinary form, with the profile law at the bit vector `0`** (the factorisation of Theorem 24.2 for a nonbipartite
block): an ordinary presentation with the sign law gives an ordinary one with the sign law and
no coupling equal to `± i`, and the profile law at the bit vector `0` is kept. -/
theorem exists_reduced_ordinaryPresentation {q : ℕ} {A : Fin q → Fin q → ℂ}
    (P : GridPresentation A) (ordinary : P.IsOrdinary) :
    ∃ Q : GridPresentation A, Q.IsOrdinary ∧ Q.Reduced ∧
      (ProfileLawAtZero P.leftCore P.leftWord P.leftPhase →
        ProfileLawAtZero Q.leftCore Q.leftWord Q.leftPhase) ∧
      (ProfileLawAtZero P.rightCore P.rightWord P.rightPhase →
        ProfileLawAtZero Q.rightCore Q.rightWord Q.rightPhase) :=
  ⟨P.absorb, P.absorb_isOrdinary ordinary, GridPresentation.absorb_lemma P⟩

end SymPlGH.Paper
