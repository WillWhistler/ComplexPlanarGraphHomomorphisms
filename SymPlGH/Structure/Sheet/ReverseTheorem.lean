module

public import SymPlGH.Structure.Sheet.Reverse
public import SymPlGH.Structure.Fields

@[expose] public section

attribute [local simp] Function.swap

/-!
# The reverse zero-sheet transfer

Corollary 4.6 and Theorem 25.5: at a lifted edge with a reduced
presentation in its mode, hardness of the zero sheet gives hardness of the
edge. In ordinary mode the matched-word mask is paid by a positive rational
word probe in the binary graph closure (`OrdinaryWordProbe`, the content of
Lemma 25.3 with the square `N Nᵀ` of its proof), and
the zero block is extracted by `isTuringHard_of_wordZero_ordinary_of_probe`.
`SortedZeroSheetReverse` is the statement in sorted mode (Corollary 4.6 and Theorem 25.5 with the
cross mask of `N` and Lemma 18.7 on both sides).
-/

namespace SymPlGH.Assembly

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure

/-- Section 40, ordinary mode: at a reduced ordinary
presentation of a lifted ordinary edge, a positive rational table whose
exponent vanishes exactly on pairs of equal words lies in the binary graph
closure of the edge. -/
def OrdinaryWordProbe : Prop :=
  ∀ {q : ℕ} (P : Presentation q) (G : GridPresentation (EdgeProblem.entry (.ordinary P))),
    (EdgeProblem.ordinary P).Lifted → G.IsOrdinary → G.Reduced →
    ∃ base : ℚ, 0 < base ∧ base ≠ 1 ∧ ∃ distance : Fin q → Fin q → ℕ,
      (∀ i j, distance i j = 0 ↔ G.leftWord i = G.leftWord j) ∧
      (fun ij : Fin q × Fin q => ((base ^ distance ij.1 ij.2 : ℚ) : ℂ)) ∈ P.binaryGraphClosure

/-- Corollary 4.6 and Theorem 25.5, sorted mode: hardness of the zero sheet of a reduced
presentation of a lifted sorted edge gives hardness of the edge. -/
def SortedZeroSheetReverse : Prop :=
  ∀ {l r : ℕ} (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
    (G : GridPresentation (EdgeProblem.entry (.sorted F B))),
    (EdgeProblem.sorted F B).Lifted → G.Reduced →
    IsTuringHard (EdgeProblem.zeroSheet (.sorted F B) G).member.2 →
    IsTuringHard (EdgeProblem.sorted F B).member.2

/-- Theorem 25.5 mode, from the word probe. -/
theorem isTuringHard_of_zeroSheet_ordinary (probe : OrdinaryWordProbe) {q : ℕ}
    (P : Presentation q) (G : GridPresentation (EdgeProblem.entry (.ordinary P)))
    (lifted : (EdgeProblem.ordinary P).Lifted) (ordinary : G.IsOrdinary) (reduced : G.Reduced)
    (hard : IsTuringHard (EdgeProblem.zeroSheet (.ordinary P) G).member.2) : IsTuringHard P := by
  obtain ⟨base, positive, active, distance, zero, member⟩ := probe P G lifted ordinary reduced
  have live : ∀ i j, P.interaction.table i j ≠ 0 := fun i j h =>
    lifted.2.2.1 i j (by simp [EdgeProblem.entry, h])
  obtain ⟨x, -, hx⟩ := G.left_onto (G.leftCore ⟨0, lifted.1⟩) (fun _ => false)
  obtain ⟨i0, -⟩ := EdgeProblem.zeroRow_onto (S := .ordinary P) G x hx
  exact isTuringHard_of_wordZero_ordinary_of_probe P G live
    (EdgeProblem.zeroRow (S := .ordinary P) G) (EdgeProblem.zeroRow_injective (S := .ordinary P) G)
    (EdgeProblem.zeroRow_word (S := .ordinary P) G) (EdgeProblem.zeroRow_onto (S := .ordinary P) G)
    i0 base positive active distance zero member hard

/-- Corollary 4.6 and Theorem 25.5: the field `ZeroSheetReverse` from the ordinary word probe
and the sorted statement. -/
theorem zeroSheetReverse_of (probe : OrdinaryWordProbe) (sorted : SortedZeroSheetReverse) :
    ZeroSheetReverse := by
  intro D G lifted mode reduced hard
  cases D with
  | ordinary P => exact isTuringHard_of_zeroSheet_ordinary probe P G lifted mode reduced hard
  | sorted F B => exact sorted F B G lifted reduced hard

end SymPlGH.Assembly
