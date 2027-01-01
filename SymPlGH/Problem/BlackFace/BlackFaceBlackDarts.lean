module

public import SymPlGH.Problem.BlackFace.BlackFaceCheckerboardCorrect
public import SymPlGH.Problem.BlackFace.BlackFacePublicOccurrences
public import SymPlGH.Problem.Public.PublicBoundaryDiscCheckerboard

/-!
# Black darts and the original signed edge occurrences

Every physical public edge has one computed black dart. Its
original address supplies the signed edge and the face occurrence.
The pairwise comparison uses literal edge occurrences rather than
endpoint pairs, so it includes parallel edges.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.TwoSorted

variable (input : PlaneInput)

/-- The black half of the computed physical dart set. -/
abbrev PublicBlackDart := {d : Fin (publicBlockFaceMap input).dartCount //
  computedCheckerboardBit (publicBlockFaceMap input) d = true}

variable (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (publicBlockFaceMap input))).1 = true)

private theorem publicBlockFaceEdge_eq_iff (d e : Fin (publicBlockFaceMap input).dartCount) :
    publicBlockFaceEdge input d = publicBlockFaceEdge input e ↔ (publicBlockFaceMap input).SamePhysicalEdge d e := by
  unfold publicBlockFaceEdge
  exact (input.val.edgeEquiv.symm.injective.eq_iff).trans (publicDiscDartEdge_eq_iff input.toOrdinaryInput d e)

include success in
/-- The original occurrence addresses bijectively enumerate the
black darts. The proof uses only the computed edge-flip law. -/
theorem publicBlackDart_bijective : Function.Bijective
    (fun d : PublicBlackDart input => publicBlockFaceEdge input d.val) := by
  have flip := (computedCheckerboardBit_sound (publicBlockFaceMap input) success).2
  constructor
  · intro d e same
    rcases (publicBlockFaceEdge_eq_iff input d.val e.val).mp same with equal | paired
    · exact Subtype.ext equal
    · have oppose := flip e.val
      exact False.elim (oppose (by rw [← paired,d.property,e.property]))
  · intro e
    obtain ⟨dart,atEdge⟩ := publicDiscDartEdge_surjective input.toOrdinaryInput (input.val.edgeEquiv e)
    have actual : publicBlockFaceEdge input dart = e := by
      unfold publicBlockFaceEdge
      rw [atEdge,Equiv.symm_apply_apply]
    by_cases black : computedCheckerboardBit (publicBlockFaceMap input) dart = true
    · exact ⟨⟨dart,black⟩,actual⟩
    · have paired : computedCheckerboardBit (publicBlockFaceMap input) ((publicBlockFaceMap input).pairing dart) = true := by
        have other := flip dart
        cases h : computedCheckerboardBit (publicBlockFaceMap input) dart <;>
          simp_all [Bool.eq_true_of_ne_false]
      refine ⟨⟨(publicBlockFaceMap input).pairing dart,paired⟩,?_⟩
      exact ((publicBlockFaceEdge_eq_iff input _ _).mpr (Or.inr rfl)).trans actual

/-- Use the genuine representative of each unchanged public edge. -/
def publicBlackDartEquiv : PublicBlackDart input ≃ Fin input.val.edges.length :=
  Equiv.ofBijective _ (publicBlackDart_bijective input success)

/-- A negative edge has its black dart on the right-to-left walk. -/
def computedPublicNegativeEdge (e : Fin input.val.edges.length) : Bool :=
  decide (((publicBlackDartEquiv input success).symm e).val.val % 2 = 0)

end SymPlGH.Record
