module

public import SymPlGH.Structure.Fields
public import SymPlGH.Structure.Tools.Specialization

/-!
# The structural steps at every passing datum

The reductions of the structural steps hold
at **any** passing datum, not only at the ones chosen in the existential
statements of `Fields`, so that a computed run can apply them at its own
choices. Each failed test, read as a predicate on the edge, implies
hardness, independently of any choice.

* `specialization_transfers_both`, `sortedSpecialization_transfers_both`:
  for every specialization of the edge with an inverse specialization on its
  image (Section 40), the transfers hold.
* `zeroSheet_transfers`: for every reduced presentation in the mode of a
  lifted edge, the zero sheet is a sheet with transfers both ways (Corollary 4.6 and Theorem 25.5), from the two
  directions `ZeroSheetForward`, `ZeroSheetReverse`.
* `hard_of_not_rankTest`, `hard_of_not_profileLaw`, `hard_of_not_m2Pass`:
  each failed test implies hardness (Section 40).
-/

@[expose] public section

namespace SymPlGH.Assembly

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure SymPlGH.Structure.Tools

/-- Lemma 18.4, ordinary mode: every specialization of the table with an
inverse specialization on its image gives transfers both ways. -/
theorem specialization_transfers_both {q : ℕ} (P : Presentation q)
    (N : SymmetricInteraction P.field.K q)
    (forward : IsZeroPreservingSpecialization
      (fun p : Fin q × Fin q => P.interaction.table p.1 p.2) (fun p => N.table p.1 p.2))
    (backward : IsZeroPreservingSpecialization
      (fun p : Fin q × Fin q => N.table p.1 p.2) (fun p => P.interaction.table p.1 p.2)) :
    Transfers (.ordinary P) (.ordinary { P with interaction := N }) :=
  ⟨(specialization_transfers { P with interaction := N } P.interaction backward).1,
    (specialization_transfers P N forward).2⟩

/-- Lemma 18.4, sorted mode, on the symmetric blocks. -/
theorem sortedSpecialization_transfers_both {l r : ℕ} (F : ExactFieldPresentation)
    (B B' : Fin l → Fin r → F.K)
    (forward : IsZeroPreservingSpecialization
      (fun p : Fin (l + r) × Fin (l + r) => SymPlGH.TwoSorted.symmetricBlock B p.1 p.2)
      (fun p => SymPlGH.TwoSorted.symmetricBlock B' p.1 p.2))
    (backward : IsZeroPreservingSpecialization
      (fun p : Fin (l + r) × Fin (l + r) => SymPlGH.TwoSorted.symmetricBlock B' p.1 p.2)
      (fun p => SymPlGH.TwoSorted.symmetricBlock B p.1 p.2)) :
    Transfers (.sorted F B) (.sorted F B') :=
  specialization_transfers_both (EdgeProblem.sorted F B).member.2
    (EdgeProblem.sorted F B').member.2.interaction forward backward

/-- Corollary 4.6 and Theorem 25.5: at every reduced presentation in the mode of a lifted edge,
the zero sheet is a sheet with transfers both ways. -/
theorem zeroSheet_transfers (forward : ZeroSheetForward) (reverse : ZeroSheetReverse)
    (D : EdgeProblem) (G : GridPresentation D.entry) (lifted : D.Lifted) (mode : D.InMode G)
    (reduced : G.Reduced) : (D.zeroSheet G).IsSheet ∧ Transfers D (D.zeroSheet G) :=
  ⟨EdgeProblem.zeroSheet_isSheet D G lifted mode,
    forward D G lifted mode reduced, reverse D G lifted mode reduced⟩

/-- Theorem 20.2, both modes: at a specialized zero-free edge failing the class
tests, the edge is hard. -/
theorem hard_of_not_m1Pass (rank : RectangularRank) (profile : ProfileNecessity)
    (S : EdgeProblem) (inhabited : S.Inhabited) (zeroFree : S.ZeroFree)
    (specialized : S.Specialized) (fail : ¬ S.M1Pass) : IsTuringHard S.member.2 := by
  by_contra notHard
  exact fail (m1Pass_of_notHard rank profile S inhabited zeroFree specialized notHard)

/-- Lemma 25.1 with the Grid theorem Theorem 24.2: at a lifted edge without a reduced
presentation in its mode, the edge is hard. -/
theorem hard_of_not_m2Pass (grid : GridStructure) (D : EdgeProblem) (lifted : D.Lifted)
    (fail : ¬ D.M2Pass) : IsTuringHard D.member.2 := by
  by_contra notHard
  exact fail (EdgeProblem.m2Pass_of_hasPresentation
    (EdgeProblem.hasPresentation_of_hasGrid (grid D lifted notHard)))

end SymPlGH.Assembly
