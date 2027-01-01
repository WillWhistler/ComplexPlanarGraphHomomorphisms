module

public import SymPlGH.Evaluation.Odd.Record.FoldAssemblyAt
public import SymPlGH.Evaluation.Odd.Record.LeafFamilies

/-!
# The families of the leaves of a tree of intervals at a member

See Section 15.

The leaves of the tree of intervals of a tree state have at most one piece. At a member `C` of the phase calculation
over an abstract action, a word of at most one piece has no class three-cycle, so its corner does not depend on the
class map (`PhaseComp.eq_pieceClassCorner`, on a word of read pieces); on a word that is not read at the member the
corner of the pieces is the zero state, which acts as zero. Its family is fixed once for each word and member: the
flagged members, for the trace Gram, of the projected ambient vectors of all labels of the word
(`VerShared.leafAllLabels`). The family of all labels is the family of the node (`isNodeFamily_leafAll`), and
so is its flagged part (`isNodeFamily_leafLabels`), which is linearly independent (`linearIndependent_leafLabels`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum RightLinVec JoinAlg JoinCore JoinProg
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

open VerificationData (ambVec_single letterBasisVec_code isNodeFamily_reindex)
open VerShared (classAverageOp_of_length_le_one mem_leafAllLabels_single length_of_mem_leafAllLabels)
open VerShared (classAverageOp opCoords)

variable {V : VerShared R laws} {A : PhaseAction V}

variable (C : PhaseComp A)

open Classical in
/-- **The corner of a word at a member for the class map of its pieces**; the zero state on a word that is not read
at the member. -/
def pieceClassCorner (U : List (Fin V.pieces)) : C.NMor [] U :=
  if hU : C.LiveWord U then Classical.choose (C.cornerFacts U (Fin V.pieces) U.get (fun _ _ h => h) hU)
  else (⟨0, Submodule.zero_mem _⟩ : C.NMor [] U)

variable {C}

/-- On a live word, the coordinates of the piece class corner are those of the class average operator. -/
theorem pieceClassCorner_ω {U : List (Fin V.pieces)} (hU : C.LiveWord U) :
    (C.pieceClassCorner U).ω = opCoords U (V.classAverageOp U U.get) := by
  simp only [pieceClassCorner, hU, ↓reduceDIte]
  exact Classical.choose_spec (C.cornerFacts U (Fin V.pieces) U.get (fun _ _ h => h) hU)

/-- **On a word that is not read at the member the corner of the pieces acts as zero.** -/
theorem stateMat_pieceClassCorner_of_not {U : List (Fin V.pieces)} (hU : ¬ C.LiveWord U) :
    stateMat U (C.pieceClassCorner U) = 0 := by
  simp only [pieceClassCorner, hU, ↓reduceDIte]
  show atUnit (R.regAlgebra laws) (A.act U 0) = 0
  rw [map_zero]
  ext p q
  simp [atUnit]

/-- **On a word of at most one read piece every corner is the corner of the pieces.** -/
theorem eq_pieceClassCorner {U : List (Fin V.pieces)} (hU : U.length ≤ 1) (hl : C.LiveWord U) {Cl : Type}
    [DecidableEq Cl] (cls : Fin U.length → Cl) (D : C.NMor [] U) (hD : D.ω = opCoords U (V.classAverageOp U cls)) :
    D = C.pieceClassCorner U := by
  apply NMor.ω_injective
  rw [hD, pieceClassCorner_ω hl, classAverageOp_of_length_le_one hU, classAverageOp_of_length_le_one hU]

/-! ## The labels of a leaf -/

/-- **On one piece the projected ambient vectors of all labels form a corner family** (`leaf_family`); on a piece that
is not read at the member the corner and its family are zero. -/
theorem isCornerFamily_leafAll (hA : A.Laws) (hAL : C.ActionLaws) (P : Fin V.pieces) :
    IsCornerFamily laws (stateMat [P] (C.pieceClassCorner [P]))
      (labelFamily [P] (C.pieceClassCorner [P]) (V.leafAllLabels [P])) := by
  by_cases hP : C.LiveWord [P]
  swap
  · have h0 := stateMat_pieceClassCorner_of_not hP
    refine ⟨fun k => ⟨rightLinVec_stateMat_mul hA _ (rightLinVec_ambVec laws _ _), ?_⟩, fun X _ => ?_⟩
    · change _ * (_ * _) = _ * _
      rw [h0, Matrix.zero_mul, Matrix.zero_mul]
    · rw [h0]
      convert Submodule.zero_mem _ using 1
      exact Matrix.zero_mul X
  have hl := leaf_family hA hAL [P] hP [P].get (fun _ _ h => h) (C.pieceClassCorner [P]) (pieceClassCorner_ω hP)
  refine ⟨fun k => ⟨rightLinVec_stateMat_mul hA _ (rightLinVec_ambVec laws _ _), ?_⟩, fun X hX => ?_⟩
  · change _ * (_ * _) = _ * _
    rw [← Matrix.mul_assoc, stateMat_corner_idem hAL hP [P].get (fun _ _ h => h) _ (pieceClassCorner_ω hP)]
  · refine (Submodule.span_le.mpr ?_) (hl.2 X hX)
    rintro _ ⟨⟨s, j, ⟨⟩⟩, rfl⟩
    obtain ⟨k, hk⟩ := List.mem_iff_get.mp (mem_leafAllLabels_single (V := V) P (Fintype.equivFin R.Reg s).isLt j.isLt)
    refine Submodule.subset_span ⟨k, ?_⟩
    have e : ambVec laws ([P].map V.base) ((V.leafAllLabels [P]).get k) =
        RightLinVec.extend laws (wordPassage (R.refPassage laws) ([P].map V.base)) (Pi.single (s, (j, ())) 1) := by
      rw [hk]
      exact (ambVec_single (V.base P) _).trans (letterBasisVec_code (V.base P) s j)
    exact congrArg (fun Y => stateMat [P] (C.pieceClassCorner [P]) * Y) e

/-- **The projected ambient vectors of all labels of a word of at most one piece form the family of its node.** -/
theorem isNodeFamily_leafAll (hA : A.Laws) (hAL : C.ActionLaws) :
    ∀ {U : List (Fin V.pieces)}, U.length ≤ 1 →
      IsNodeFamily laws (stateMat U (C.pieceClassCorner U))
        (labelFamily U (C.pieceClassCorner U) (V.leafAllLabels U))
  | [], _ => isNodeFamily_labelFamily_nil hA hAL [].get (fun _ _ h => h) _ (pieceClassCorner_ω C.liveWord_nil)
  | [P], _ => (isCornerFamily_leafAll hA hAL P).nodeFamily
  | _ :: _ :: _, h => absurd h (by simp)

variable (C) in
/-- **The flagged labels of a leaf** at a member: the labels of the flagged members, for the trace Gram, of the
projected ambient vectors of all labels of its word. -/
def leafLabels (U : List (Fin V.pieces)) : List (List (ℕ × ℕ)) :=
  (flagSel (gramMat R (labelFamily U (C.pieceClassCorner U) (V.leafAllLabels U)))).map (V.leafAllLabels U).get

/-- The leaf labels of a word are as many as the flagged selection of the Gram matrix of its label family. -/
theorem length_leafLabels (U : List (Fin V.pieces)) :
    (C.leafLabels U).length =
      (flagSel (gramMat R (labelFamily U (C.pieceClassCorner U) (V.leafAllLabels U)))).length :=
  List.length_map _

/-- **The family of the flagged labels is the flagged part of the family of all labels.** -/
theorem labelFamily_leafLabels (U : List (Fin V.pieces)) (s : Fin (C.leafLabels U).length) :
    labelFamily U (C.pieceClassCorner U) (C.leafLabels U) s =
      labelFamily U (C.pieceClassCorner U) (V.leafAllLabels U)
        ((flagSel (gramMat R (labelFamily U (C.pieceClassCorner U) (V.leafAllLabels U)))).get
          (Fin.cast (length_leafLabels U) s)) := by
  have e : (C.leafLabels U).get s = (V.leafAllLabels U).get
      ((flagSel (gramMat R (labelFamily U (C.pieceClassCorner U) (V.leafAllLabels U)))).get
        (Fin.cast (length_leafLabels U) s)) := by
    simp only [List.get_eq_getElem]
    simp [leafLabels]
    rfl
  exact congrArg (fun ℓ => stateMat U (C.pieceClassCorner U) * ambVec laws (U.map V.base) ℓ) e

/-- Every leaf label of a word has one entry per piece of the word. -/
theorem length_of_mem_leafLabels {U : List (Fin V.pieces)} {ℓ : List (ℕ × ℕ)} (h : ℓ ∈ C.leafLabels U) :
    ℓ.length = U.length := by
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp h
  exact length_of_mem_leafAllLabels (List.get_mem _ _)

/-- **The family of the flagged labels of a leaf is the family of its node.** -/
theorem isNodeFamily_leafLabels (hA : A.Laws) (hAL : C.ActionLaws) {U : List (Fin V.pieces)} (hU : U.length ≤ 1) :
    IsNodeFamily laws (stateMat U (C.pieceClassCorner U)) (labelFamily U (C.pieceClassCorner U) (C.leafLabels U)) :=
  isNodeFamily_reindex (length_leafLabels U).symm _ _ _ (fun _ => (labelFamily_leafLabels U _).trans rfl)
    (isNodeFamily_leafAll hA hAL hU).flagged

/-- **The family of the flagged labels of a leaf is linearly independent.** -/
theorem linearIndependent_leafLabels (U : List (Fin V.pieces)) :
    LinearIndependent L.K (labelFamily U (C.pieceClassCorner U) (C.leafLabels U)) := by
  have h := linearIndependent_flagSel (labelFamily U (C.pieceClassCorner U) (V.leafAllLabels U)) _ rfl
  have e : labelFamily U (C.pieceClassCorner U) (C.leafLabels U) =
      (fun s => labelFamily U (C.pieceClassCorner U) (V.leafAllLabels U)
        ((flagSel (gramMat R (labelFamily U (C.pieceClassCorner U) (V.leafAllLabels U)))).get s)) ∘
          Fin.cast (length_leafLabels U) :=
    funext fun s => labelFamily_leafLabels U s
  rw [e]
  exact h.comp _ (Fin.cast_injective _)

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
