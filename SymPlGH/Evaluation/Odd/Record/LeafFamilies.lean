module

public import SymPlGH.Evaluation.Odd.Record.FoldAssembly
public import SymPlGH.Evaluation.Odd.Record.KeyMembers
public import SymPlGH.Evaluation.Odd.Record.VecTrack

/-!
# The families of the leaves of a tree of intervals

See Section 14.

The leaves of the tree of intervals of a tree state have at most one piece (`ITree.SmallLeaves`). A word of at most one
piece has no class three-cycle, so its corner at a member does not depend on the class map (`eq_pieceClassCorner`); on
a word that is not live at the member every state is zero, and the corner is the zero state. Its family is fixed once
for each word and member: the flagged members, for the trace Gram, of the projected ambient
vectors of all labels of the word (`leafAllLabels`: the labels `[(r, q)]` of the letter of one piece, the empty label
on the empty word). The family of all labels is the family of the node (on one piece a corner family by
`leaf_family`, on the empty word `isNodeFamily_labelFamily_nil`), and so is its flagged part (`IsNodeFamily.flagged`),
which is linearly independent (`linearIndependent_leafLabels`).

* `pieceClassCorner`, `stateMat_pieceClassCorner_of_not`, `eq_pieceClassCorner`, `classAverageOp_of_length_le_one`.
* `leafAllLabels`, `leafLabels`, `labelFamily_leafLabels`, `isNodeFamily_leafLabels`, `linearIndependent_leafLabels`,
  `length_of_mem_leafLabels`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum RightLinVec JoinAlg JoinCore JoinProg
open scoped BigOperators

/-- **The flagged members of a node family form a node family.** -/
theorem IsNodeFamily.flagged {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
    {w : List (Fin R.letters)} {n : ℕ}
    {𝔇 : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K}
    {h : Fin n → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K} (hh : IsNodeFamily laws 𝔇 h) :
    IsNodeFamily laws 𝔇 (fun s => h ((flagSel (gramMat R h)).get s)) := by
  refine ⟨fun s => hh.1 _, fun X hX hX0 => ?_⟩
  rw [span_flagSel laws h _ rfl]
  exact hh.2 X hX hX0

namespace VerificationData
open VerShared (classAverageOp opCoords)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-! ## Words of at most one piece -/

/-- **A word of at most one piece has no class three-cycle.** -/
theorem not_mem_classThreeCycles_of_length_le_one {n : ℕ} (hn : n ≤ 1) {C : Type} (cls : Fin n → C)
    (g : Equiv.Perm (Fin n)) : g ∉ classThreeCycles cls := fun hg => by
  have h3 := hg.1.card_supportFinset
  have hle : g.supportFinset.card ≤ n := by simpa using Finset.card_le_univ g.supportFinset
  omega

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
open VerificationData (not_mem_classThreeCycles_of_length_le_one)

/-- **The class average of a word of at most one piece is the identity.** -/
theorem classAverageOp_of_length_le_one {U : List (Fin V.pieces)} (hU : U.length ≤ 1) {C : Type} [DecidableEq C]
    (cls : Fin U.length → C) : V.classAverageOp U cls = 1 :=
  classAverageOp_eq_one U cls (not_mem_classThreeCycles_of_length_le_one hU cls)

end VerShared

namespace VerificationData
open VerShared (classAverageOp_of_length_le_one)

open VerShared (classAverageOp opCoords)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

section Members

variable (Fam : VerFamily V.toLetters)

variable (V) in
open Classical in
/-- **The corner of a word at a member for the class map of its pieces**; the zero state on a word that is not live at
the member. -/
def pieceClassCorner (i : Fam.ι) (U : List (Fin V.pieces)) : (V.memberOf Fam i).NMor [] U :=
  if hU : (V.memberOf Fam i).LiveWord U then
    Classical.choose ((V.memberOf Fam i).cornerFacts U (Fin V.pieces) U.get (fun _ _ h => h) hU)
  else zeroState (V := V.memberOf Fam i) U

/-- On a live word of a member, the coordinates of the piece class corner are those of the class average operator. -/
theorem pieceClassCorner_ω (i : Fam.ι) {U : List (Fin V.pieces)} (hU : (V.memberOf Fam i).LiveWord U) :
    (V.pieceClassCorner Fam i U).ω =
      opCoords (V := (V.memberOf Fam i).toShared) U ((V.memberOf Fam i).classAverageOp U U.get) := by
  rw [pieceClassCorner, dite_eq_left hU]
  exact Classical.choose_spec ((V.memberOf Fam i).cornerFacts U (Fin V.pieces) U.get (fun _ _ h => h) hU)

/-- **On a word that is not live at the member the corner of the pieces acts as zero.** -/
theorem stateMat_pieceClassCorner_of_not (i : Fam.ι) {U : List (Fin V.pieces)}
    (hU : ¬ (V.memberOf Fam i).LiveWord U) : (V.memberOf Fam i).stateMat U (V.pieceClassCorner Fam i U) = 0 := by
  rw [pieceClassCorner, dite_eq_right hU]
  show atUnit (R.regAlgebra laws) (act laws _ U 0) = 0
  rw [act_zero]
  ext p q
  simp [atUnit]

/-- **On a word of at most one piece every corner is the corner of the pieces.** -/
theorem eq_pieceClassCorner (i : Fam.ι) {U : List (Fin V.pieces)} (hU : U.length ≤ 1) {C : Type} [DecidableEq C]
    (cls : Fin U.length → C) (D : (V.memberOf Fam i).NMor [] U)
    (hD : D.ω = opCoords (V := (V.memberOf Fam i).toShared) U ((V.memberOf Fam i).classAverageOp U cls)) :
    D = V.pieceClassCorner Fam i U := by
  by_cases hl : (V.memberOf Fam i).LiveWord U
  · apply NMor.ω_injective
    rw [hD, pieceClassCorner_ω Fam i hl, classAverageOp_of_length_le_one (V := (V.memberOf Fam i).toShared) hU,
      classAverageOp_of_length_le_one (V := (V.memberOf Fam i).toShared) hU]
  · rw [pieceClassCorner, dite_eq_right hl]
    exact Subtype.ext (D.eq_zero_of_not_liveWord_tgt hl)

end Members

/-! ## The labels of a leaf -/

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}

variable (V) in
/-- **All labels of a word of at most one piece**: the empty label on the empty word, the labels `[(r, q)]` of the
letter of one piece. -/
def leafAllLabels : List (Fin V.pieces) → List (List (ℕ × ℕ))
  | [] => [[]]
  | [P] => (List.range (Fintype.card R.Reg)).flatMap fun r =>
      (List.range (R.letterDim (V.base P))).map fun q => [(r, q)]
  | _ :: _ :: _ => []

/-- Every pair of a regular index and a letter index of a piece is a label of the one-piece word. -/
theorem mem_leafAllLabels_single (P : Fin V.pieces) {r q : ℕ} (hr : r < Fintype.card R.Reg)
    (hq : q < R.letterDim (V.base P)) : [(r, q)] ∈ V.leafAllLabels [P] := by
  simp only [leafAllLabels, List.mem_flatMap, List.mem_range, List.mem_map]
  exact ⟨r, hr, q, hq, rfl⟩

/-- Every label of a word has one entry per piece of the word. -/
theorem length_of_mem_leafAllLabels {U : List (Fin V.pieces)} {ℓ : List (ℕ × ℕ)} (h : ℓ ∈ V.leafAllLabels U) :
    ℓ.length = U.length := by
  match U, h with
  | [], h => simp only [leafAllLabels, List.mem_singleton] at h; subst h; rfl
  | [P], h =>
    simp only [leafAllLabels, List.mem_flatMap, List.mem_range, List.mem_map] at h
    obtain ⟨r, -, q, -, rfl⟩ := h
    rfl
  | _ :: _ :: _, h => simp [leafAllLabels] at h

end VerShared

namespace VerificationData
open VerShared (length_of_mem_leafAllLabels)

open VerShared (classAverageOp opCoords)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-- **The ambient vector of a label of one letter** is the letter basis vector `extend δ_(r, q)`. -/
theorem ambVec_single (a : Fin R.letters) (p : ℕ × ℕ) :
    ambVec laws [a] [p] = letterBasisVec laws a p :=
  R.chainComp_one_right_single a _

/-- **The letter basis vector at the code of a basis index** is `extend δ_p`. -/
theorem letterBasisVec_code (a : Fin R.letters) (s : R.Reg) (j : Fin (R.letterDim a)) :
    letterBasisVec laws a (((Fintype.equivFin R.Reg) s).val, j.val) =
      RightLinVec.extend laws (wordPassage (R.refPassage laws) [a]) (Pi.single (s, (j, ())) 1) := by
  unfold letterBasisVec
  congr 1
  funext x
  obtain ⟨x₁, x₂, ⟨⟩⟩ := x
  by_cases h : x₁ = s ∧ x₂ = j
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · have h1 : ¬ (((Fintype.equivFin R.Reg) x₁).val = ((Fintype.equivFin R.Reg) s).val ∧ x₂.val = j.val) := by
      rintro ⟨e1, e2⟩
      exact h ⟨(Fintype.equivFin R.Reg).injective (Fin.ext e1), Fin.ext e2⟩
    have h2 : ((x₁, (x₂, ())) : R.Reg × WordIdx R.letterDim [a]) ≠ (s, (j, ())) := fun e =>
      h ⟨congrArg Prod.fst e, congrArg (fun y => y.2.1) e⟩
    simp [h1, h2]

section Leaves

variable (Fam : VerFamily V.toLetters)

/-- **On one piece the projected ambient vectors of all labels form a corner family** (`leaf_family`); on a piece that
is not live at the member the corner and its family are zero. -/
theorem isCornerFamily_leafAll (i : Fam.ι) (hM : (V.memberOf Fam i).ActMul) (P : Fin V.pieces) :
    IsCornerFamily laws ((V.memberOf Fam i).stateMat [P] (V.pieceClassCorner Fam i [P]))
      ((V.memberOf Fam i).labelFamily [P] (V.pieceClassCorner Fam i [P]) (V.leafAllLabels [P])) := by
  by_cases hP : (V.memberOf Fam i).LiveWord [P]
  swap
  · have h0 := V.stateMat_pieceClassCorner_of_not Fam i hP
    refine ⟨fun k => ⟨rightLinVec_stateMat_mul _ (rightLinVec_ambVec laws _ _), ?_⟩, fun X _ => ?_⟩
    · change _ * (_ * _) = _ * _
      rw [h0, Matrix.zero_mul, Matrix.zero_mul]
    · rw [h0]
      convert Submodule.zero_mem _ using 1
      exact Matrix.zero_mul X
  have hl := (V.memberOf Fam i).leaf_family hM [P] [P].get (fun _ _ h => h)
    (V.pieceClassCorner Fam i [P]) (V.pieceClassCorner_ω Fam i hP)
  refine ⟨fun k => ⟨rightLinVec_stateMat_mul _ (rightLinVec_ambVec laws _ _), ?_⟩, fun X hX => ?_⟩
  · change _ * (_ * _) = _ * _
    rw [← Matrix.mul_assoc, stateMat_corner_idem hM [P].get (fun _ _ h => h) _ (V.pieceClassCorner_ω Fam i hP)]
  · refine (Submodule.span_le.mpr ?_) (hl.2 X hX)
    rintro _ ⟨⟨s, j, ⟨⟩⟩, rfl⟩
    obtain ⟨k, hk⟩ := List.mem_iff_get.mp (V.mem_leafAllLabels_single P (Fintype.equivFin R.Reg s).isLt j.isLt)
    refine Submodule.subset_span ⟨k, ?_⟩
    have e : ambVec laws ([P].map V.base) ((V.leafAllLabels [P]).get k) =
        RightLinVec.extend laws (wordPassage (R.refPassage laws) ([P].map V.base)) (Pi.single (s, (j, ())) 1) := by
      rw [hk]
      exact (ambVec_single (V.base P) _).trans (letterBasisVec_code (V.base P) s j)
    exact congrArg (fun Y => (V.memberOf Fam i).stateMat [P] (V.pieceClassCorner Fam i [P]) * Y) e

/-- **The projected ambient vectors of all labels of a word of at most one piece form the family of its node.** -/
theorem isNodeFamily_leafAll (i : Fam.ι) (hM : (V.memberOf Fam i).ActMul) :
    ∀ {U : List (Fin V.pieces)}, U.length ≤ 1 →
      IsNodeFamily laws ((V.memberOf Fam i).stateMat U (V.pieceClassCorner Fam i U))
        ((V.memberOf Fam i).labelFamily U (V.pieceClassCorner Fam i U) (V.leafAllLabels U))
  | [], _ => (V.memberOf Fam i).isNodeFamily_labelFamily_nil hM [].get (fun _ _ h => h) _
      (V.pieceClassCorner_ω Fam i (VerComp.liveWord_nil _))
  | [P], _ => (V.isCornerFamily_leafAll Fam i hM P).nodeFamily
  | _ :: _ :: _, h => absurd h (by simp)

variable (V) in
/-- **The flagged labels of a leaf**: the labels of the flagged members, for the trace Gram, of the projected ambient
vectors of all labels of its word. -/
def leafLabels (i : Fam.ι) (U : List (Fin V.pieces)) : List (List (ℕ × ℕ)) :=
  (flagSel (gramMat R ((V.memberOf Fam i).labelFamily U (V.pieceClassCorner Fam i U) (V.leafAllLabels U)))).map
    (V.leafAllLabels U).get

/-- The leaf labels of a word at a member are as many as the flagged selection of the Gram matrix of its label family.
-/
theorem length_leafLabels (i : Fam.ι) (U : List (Fin V.pieces)) :
    (V.leafLabels Fam i U).length =
      (flagSel (gramMat R ((V.memberOf Fam i).labelFamily U (V.pieceClassCorner Fam i U) (V.leafAllLabels U)))).length :=
  List.length_map _

/-- **The family of the flagged labels is the flagged part of the family of all labels.** -/
theorem labelFamily_leafLabels (i : Fam.ι) (U : List (Fin V.pieces)) (s : Fin (V.leafLabels Fam i U).length) :
    (V.memberOf Fam i).labelFamily U (V.pieceClassCorner Fam i U) (V.leafLabels Fam i U) s =
      (V.memberOf Fam i).labelFamily U (V.pieceClassCorner Fam i U) (V.leafAllLabels U)
        ((flagSel (gramMat R ((V.memberOf Fam i).labelFamily U (V.pieceClassCorner Fam i U) (V.leafAllLabels U)))).get
          (Fin.cast (V.length_leafLabels Fam i U) s)) := by
  have e : (V.leafLabels Fam i U).get s = (V.leafAllLabels U).get
      ((flagSel (gramMat R ((V.memberOf Fam i).labelFamily U (V.pieceClassCorner Fam i U) (V.leafAllLabels U)))).get
        (Fin.cast (V.length_leafLabels Fam i U) s)) := by
    simp only [List.get_eq_getElem]
    simp [leafLabels]
    rfl
  exact congrArg (fun ℓ => (V.memberOf Fam i).stateMat U (V.pieceClassCorner Fam i U) * ambVec laws (U.map V.base) ℓ) e

/-- Every leaf label of a word at a member has one entry per piece of the word. -/
theorem length_of_mem_leafLabels (i : Fam.ι) {U : List (Fin V.pieces)} {ℓ : List (ℕ × ℕ)}
    (h : ℓ ∈ V.leafLabels Fam i U) : ℓ.length = U.length := by
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp h
  exact length_of_mem_leafAllLabels (List.get_mem _ _)

/-- **The family of the flagged labels of a leaf is the family of its node.** -/
theorem isNodeFamily_leafLabels (i : Fam.ι) (hM : (V.memberOf Fam i).ActMul) {U : List (Fin V.pieces)}
    (hU : U.length ≤ 1) :
    IsNodeFamily laws ((V.memberOf Fam i).stateMat U (V.pieceClassCorner Fam i U))
      ((V.memberOf Fam i).labelFamily U (V.pieceClassCorner Fam i U) (V.leafLabels Fam i U)) :=
  isNodeFamily_reindex (V.length_leafLabels Fam i U).symm _ _ _
    (fun _ => (V.labelFamily_leafLabels Fam i U _).trans rfl)
    (V.isNodeFamily_leafAll Fam i hM hU).flagged

/-- **The family of the flagged labels of a leaf is linearly independent.** -/
theorem linearIndependent_leafLabels (i : Fam.ι) (U : List (Fin V.pieces)) :
    LinearIndependent L.K ((V.memberOf Fam i).labelFamily U (V.pieceClassCorner Fam i U) (V.leafLabels Fam i U)) := by
  have h := linearIndependent_flagSel
    ((V.memberOf Fam i).labelFamily U (V.pieceClassCorner Fam i U) (V.leafAllLabels U)) _ rfl
  have e : (V.memberOf Fam i).labelFamily U (V.pieceClassCorner Fam i U) (V.leafLabels Fam i U) =
      (fun s => (V.memberOf Fam i).labelFamily U (V.pieceClassCorner Fam i U) (V.leafAllLabels U)
        ((flagSel (gramMat R ((V.memberOf Fam i).labelFamily U (V.pieceClassCorner Fam i U)
          (V.leafAllLabels U)))).get s)) ∘ Fin.cast (V.length_leafLabels Fam i U) :=
    funext fun s => labelFamily_leafLabels Fam i U s
  rw [e]
  exact h.comp _ (Fin.cast_injective _)

end Leaves

end VerificationData

end SymPlGH.Evaluation.Odd.Record
