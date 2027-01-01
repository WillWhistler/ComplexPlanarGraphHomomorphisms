module

public import SymPlGH.Problem.RouteSOddSupportEntrance
public import SymPlGH.Problem.Cyclic.CyclicCheckerboardRawType

/-!
# The odd entrance: one support pair at the original local palette

Section 15 (a nonzero field of residue `1` modulo the shore modulus,
after at most a transposition) and the support pair `(S,T,w) = (supp w, supp Uw, w)`,
with either support allowed to be full; Lemma 15.8 (Section 15)
for the flat normalizations.

The pair is built on the local palette `localPalette D period`, on which the cyclic
query reads its value (`C.toLocalFiniteQuery`) and on which cyclic finite raw type gives
finite rays at every word (`finite_markedRays_of_rawType`). No properness of either
support is required, and no expanded palette is used.

* `OddSupportPair R`: the two selected original unaries: the field `w` of grade one and
  its one-edge response `H w` (or the transposed pair), with their exact tables.
* `exists_oddSupportPair`: a tag-one word and an invertible block give such a pair.
* `OddSupportPair.flatSupportResources`: one-port finite rays give the neutral masks,
  opposite-charge inverses, norms and conjugations of both normalized unaries.
* `exists_oddEntrance`: the entrance for a framed cyclic
  presentation with finite raw type and a local tag-one word.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd

open SymPlGH.TwoSorted
open SymPlGH.TwoSorted.TwinPhaseCompletionData (HasLocalTagOneWord)
open SymPlGH.TwoSorted.UnmarkedUnary (Colour)
open scoped Classical Matrix BigOperators

variable {q : ℕ} {P : Presentation q q} (R : ResiduePalette P)

/-- The support pair of Section 15 at a palette: the unit-charge field `w` and its
one-edge response, as two selected original unaries with exact tables. The first
alternative is a left field (the pair `(w, wH)`), the second a right field (`(Hw, w)`).
Either table may have full support. -/
structure OddSupportPair where
  left : SelectedUnary R false
  right : SelectedUnary R true
  original :
    (∃ word : List (Fin P.leftFields.length), (word.map R.left_grade).sum ≡ 1 [MOD R.leftOrder] ∧
      left.grade = 1 ∧ right.grade = -1 ∧
      (∀ x, left.gadget.tensor (fun _ => x.val) = gradedProductTable P.leftFields word (leftUnaryIndex x)) ∧
      (∀ y, right.gadget.tensor (fun _ => y.val) =
        ∑ x, gradedProductTable P.leftFields word x * P.block x (rightUnaryIndex y))) ∨
    (∃ word : List (Fin P.rightFields.length), (word.map R.right_grade).sum ≡ 1 [MOD R.rightOrder] ∧
      right.grade = 1 ∧ left.grade = -1 ∧
      (∀ y, right.gadget.tensor (fun _ => y.val) = gradedProductTable P.rightFields word (rightUnaryIndex y)) ∧
      (∀ x, left.gadget.tensor (fun _ => x.val) =
        ∑ y, gradedProductTable P.rightFields word y * P.block (leftUnaryIndex x) y))

private theorem exists_selected {side : Bool} {A : Type}
    (index : Colour q q side → A) (onto : Function.Surjective index) (f : A → P.field.K)
    (live : f ≠ 0) (G : ResidueBoundaryGadget R (fun _ : Fin 1 => side))
    (read : ∀ x, G.tensor (fun _ => x.val) = f (index x)) :
    ∃ selected : SelectedUnary R side, selected.gadget = G := by
  obtain ⟨a,nonzero⟩ : ∃ a, f a ≠ 0 := by
    by_contra! absent
    exact live (funext absent)
  obtain ⟨base,rfl⟩ := onto a
  exact ⟨⟨G,base,fun dead => nonzero ((read base).symm.trans dead)⟩,rfl⟩

private theorem markGrade_one {n : ℕ} (grades : List ℕ) (legal : grades.sum ≡ 1 [MOD n]) :
    ((grades.sum : ℕ) : ZMod n) = 1 := by
  rw [← Nat.cast_one]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr legal

/-- Lemma 15.5: a nonzero word of grade one on either shore and an invertible block
give the support pair at the same palette. -/
theorem exists_oddSupportPair
    (regular : IsUnit (show Matrix (Fin q) (Fin q) P.field.K from P.block))
    (tagOne : HasLocalTagOneWord R) : Nonempty (OddSupportPair R) := by
  let leftColour (x : Fin q) : Colour q q false := ⟨.inl x,rfl⟩
  let rightColour (y : Fin q) : Colour q q true := ⟨.inr y,rfl⟩
  have leftOnto : Function.Surjective (leftUnaryIndex (l := q) (r := q)) := fun x => ⟨leftColour x,rfl⟩
  have rightOnto : Function.Surjective (rightUnaryIndex (l := q) (r := q)) := fun y => ⟨rightColour y,rfl⟩
  let B : Matrix (Fin q) (Fin q) P.field.K := P.block
  rcases tagOne with ⟨word,legal,live⟩ | ⟨word,legal,live⟩
  · let g := PlacedUnaryField.ofWord R false word
    let h := MarkedParallelLeaf.ofLeftWord R 1 word legal
    have leftRead : ∀ x : Colour q q false,
        g.gadget.tensor (fun _ => x.val) = gradedProductTable P.leftFields word (leftUnaryIndex x) := by
      rintro ⟨v,fits⟩
      rcases v with i | j
      · refine (g.read ⟨.inl i,fits⟩).trans ?_
        change 1 * shoreWordValue P false word ⟨.inl i,fits⟩ = _
        rw [one_mul]
        exact shoreWordValue_left word i
      · cases fits
    have rightRead : ∀ y : Colour q q true, h.tensor (fun _ => y.val) =
        ∑ x, gradedProductTable P.leftFields word x * P.block x (rightUnaryIndex y) := by
      rintro ⟨v,fits⟩
      rcases v with i | j
      · cases fits
      · refine (MarkedParallelLeaf.ofLeftWord_tensor R 1 word legal j).trans ?_
        simp only [pow_one]
        rfl
    have response : gradedProductTable P.leftFields word ᵥ* B ≠ 0 :=
      ((Matrix.vecMul_injective_of_isUnit regular).ne live).trans_eq (Matrix.zero_vecMul _)
    obtain ⟨left,whichLeft⟩ := exists_selected R leftUnaryIndex leftOnto _ live g.gadget leftRead
    obtain ⟨right,whichRight⟩ := exists_selected R rightUnaryIndex rightOnto
      (gradedProductTable P.leftFields word ᵥ* B) response h (fun y => (rightRead y).trans rfl)
    have left_grade : left.grade = 1 := by
      rw [SelectedUnary.grade,whichLeft,g.compensated]
      exact markGrade_one _ legal
    have right_grade : right.grade = -1 := by
      have read := right.grade_of_unmarked (whichRight.symm ▸ MarkedParallelLeaf.ofLeftWord_unmarked R 1 word legal)
      rw [whichRight,MarkedParallelLeaf.ofLeftWord_degree] at read
      simpa only [Nat.cast_one] using read
    exact ⟨⟨left,right,.inl ⟨word,legal,left_grade,right_grade,
      fun x => whichLeft ▸ leftRead x,fun y => whichRight ▸ rightRead y⟩⟩⟩
  · let g := PlacedUnaryField.ofWord R true word
    let h := MarkedParallelLeaf.ofRightWord R 1 word legal
    have rightRead : ∀ y : Colour q q true,
        g.gadget.tensor (fun _ => y.val) = gradedProductTable P.rightFields word (rightUnaryIndex y) := by
      rintro ⟨v,fits⟩
      rcases v with i | j
      · cases fits
      · refine (g.read ⟨.inr j,fits⟩).trans ?_
        change 1 * shoreWordValue P true word ⟨.inr j,fits⟩ = _
        rw [one_mul]
        exact shoreWordValue_right word j
    have leftRead : ∀ x : Colour q q false, h.tensor (fun _ => x.val) =
        ∑ y, gradedProductTable P.rightFields word y * P.block (leftUnaryIndex x) y := by
      rintro ⟨v,fits⟩
      rcases v with i | j
      · refine (MarkedParallelLeaf.ofRightWord_tensor R 1 word legal i).trans ?_
        simp only [pow_one]
        rfl
      · cases fits
    have response : B *ᵥ gradedProductTable P.rightFields word ≠ 0 :=
      ((Matrix.mulVec_injective_of_isUnit regular).ne live).trans_eq (Matrix.mulVec_zero _)
    obtain ⟨right,whichRight⟩ := exists_selected R rightUnaryIndex rightOnto _ live g.gadget rightRead
    obtain ⟨left,whichLeft⟩ := exists_selected R leftUnaryIndex leftOnto
      (B *ᵥ gradedProductTable P.rightFields word) response h (fun x => (leftRead x).trans (by
        simp only [Matrix.mulVec,dotProduct,mul_comm]
        rfl))
    have right_grade : right.grade = 1 := by
      rw [SelectedUnary.grade,whichRight,g.compensated]
      exact markGrade_one _ legal
    have left_grade : left.grade = -1 := by
      have read := left.grade_of_unmarked (whichLeft.symm ▸ MarkedParallelLeaf.ofRightWord_unmarked R 1 word legal)
      rw [whichLeft,MarkedParallelLeaf.ofRightWord_degree] at read
      simpa only [Nat.cast_one] using read
    exact ⟨⟨left,right,.inr ⟨word,legal,right_grade,left_grade,
      fun y => whichRight ▸ rightRead y,fun x => whichLeft ▸ leftRead x⟩⟩⟩

/-- Lemma 15.8 at both shores: finite one-port rays give the flat normalizations of
both selected unaries. -/
theorem OddSupportPair.flatSupportResources {R : ResiduePalette P} (pair : OddSupportPair R)
    (finite : ∀ side, (ResidueBoundaryGadget.rays R (fun _ : Fin 1 => side)).Finite) :
    pair.left.FlatSupportResources ∧ pair.right.FlatSupportResources :=
  ⟨pair.left.flatSupportResources_of_finiteRawType (finite false),
    pair.right.flatSupportResources_of_finiteRawType (finite true)⟩

/-- The original block of a framed cyclic presentation is invertible: its unitary
normalization is. -/
theorem cyclicBlock_isUnit {R : ResiduePalette P} {D : FramedProductData P R}
    {period : ℕ} (C : FramedCyclicPresentation D period) :
    IsUnit (show Matrix (Fin q) (Fin q) D.presentation.field.K from D.presentation.block) := by
  let B : Matrix (Fin q) (Fin q) D.presentation.field.K := D.presentation.block
  have normalized := Spectator.unitary_block_isUnit C
  have scaled : (show Matrix (Fin q) (Fin q) C.field.K from
      ((D.presentation.coefficientExtend C.embed.toRingHom).edgeScaled C.root⁻¹).block) =
      C.root⁻¹ • C.embed.toRingHom.mapMatrix B := by
    ext i j
    rfl
  rw [scaled,Matrix.isUnit_iff_isUnit_det,Matrix.det_smul,← RingHom.map_det] at normalized
  apply (Matrix.isUnit_iff_isUnit_det B).mpr
  apply isUnit_iff_ne_zero.mpr
  intro dead
  rw [dead,map_zero,mul_zero] at normalized
  exact not_isUnit_zero normalized

/-- **The odd entrance** (for Theorem 15.1). A framed cyclic
presentation with finite raw type and a local tag-one word has a support pair at its
local palette, with the flat normalizations of both unaries. Either support may be full. -/
theorem exists_oddEntrance {R : ResiduePalette P} {D : FramedProductData P R}
    {period : ℕ} (C : FramedCyclicPresentation D period)
    (tagOne : HasLocalTagOneWord (FramedCyclicPresentation.localPalette D period))
    (finite : C.HasFiniteRawType) :
    ∃ pair : OddSupportPair (FramedCyclicPresentation.localPalette D period),
      pair.left.FlatSupportResources ∧ pair.right.FlatSupportResources := by
  obtain ⟨pair⟩ := exists_oddSupportPair _ (cyclicBlock_isUnit C) tagOne
  exact ⟨pair,pair.flatSupportResources (fun side => C.finite_markedRays_of_rawType finite _)⟩

end SymPlGH.Evaluation.Odd
