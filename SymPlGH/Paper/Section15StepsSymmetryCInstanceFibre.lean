module

public import SymPlGH.Paper.Section15StepsSymmetryCInstanceWords
public import SymPlGH.Paper.Section15CutsTwoLetterEmbedding

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.44(iii): the generating wire of the calculus, with its units and the embeddings of the letters

The letters of the generating wire are the parts of grade zero of the two-letter strings `F_L F_L` and `F_R F_R`
(`genLetter`). The juxtaposition of words is the juxtaposition of their strings (`wordString_append`,
`wordStringEquiv_append`), and the object of a juxtaposed word is the product of the objects (`wordPartProj_append`);
so every juxtaposition of parts of grade zero of two-letter strings (`PairProj`) is the object of a word in the
letters of the generating wire (`exists_word_of_pairProj`). Hence:

* the two units `𝟙 ⊗ 𝟙` give a unit of every letter of the generating wire, a map between the words that has a lift,
  with the Gram `|F_b|² 1` (`isF0WordMap_genUnit`, `genUnit_gram`);
* every letter is carried into a word in the letters of the generating wire by a map between the words that has a lift
  and is an isometry up to a positive factor (`exists_genEmbedding`, from the embedding of the proof of
  Lemma 15.44(iii)).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Codes MarkedRectangularOperator
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Words

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

/-- **The letter of the generating wire of the side `b`**: the part of grade zero of the string `F_b F_b`. -/
abbrev genLetter (b : Bool) : Bool × List Bool := (b, [false, false])

theorem strCast_consLetter (l : FineLetter) {K L : List FineLetter} (h : K = L) (u : fineWire d l.1) (z : stringWire d K) :
    strCast d (congrArg (l :: ·) h) ((u, z) : stringWire d (l :: K)) = ((u, strCast d h z) : stringWire d (l :: L)) := by
  subst h; rfl

/-- **The juxtaposition of strings is associative** on the coordinates. -/
theorem stringAppendEquiv_assoc : ∀ (A B C : List FineLetter) (x : stringWire d A) (y : stringWire d (B ++ C)),
    stringAppendEquiv d (A ++ B) C (strCast d (List.append_assoc A B C).symm ((stringAppendEquiv d A (B ++ C)).symm (x, y))) =
      ((stringAppendEquiv d A B).symm (x, (stringAppendEquiv d B C y).1), (stringAppendEquiv d B C y).2)
  | [], B, C, x, y => rfl
  | l :: A, B, C, x, y => by
    obtain ⟨u, xA⟩ := x
    have e : strCast d (List.append_assoc (l :: A) B C).symm ((stringAppendEquiv d (l :: A) (B ++ C)).symm ((u, xA), y)) =
        ((u, strCast d (List.append_assoc A B C).symm ((stringAppendEquiv d A (B ++ C)).symm (xA, y))) :
          stringWire d (l :: (A ++ B ++ C))) :=
      strCast_consLetter d l (List.append_assoc A B C).symm u _
    rw [e]
    have ih := stringAppendEquiv_assoc A B C xA y
    change ((u, (stringAppendEquiv d (A ++ B) C (strCast d (List.append_assoc A B C).symm
        ((stringAppendEquiv d A (B ++ C)).symm (xA, y)))).1),
      (stringAppendEquiv d (A ++ B) C (strCast d (List.append_assoc A B C).symm
        ((stringAppendEquiv d A (B ++ C)).symm (xA, y)))).2) = _
    rw [ih]
    rfl

theorem wordString_append : ∀ U U' : List (Bool × List Bool), wordString (U ++ U') = wordString U ++ wordString U'
  | [], _ => rfl
  | a :: U, U' => by
    show sideString a.1 a.2 ++ wordString (U ++ U') = (sideString a.1 a.2 ++ wordString U) ++ wordString U'
    rw [wordString_append U U', List.append_assoc]

/-- **The coordinates of a juxtaposed word are those of the juxtaposed strings.** -/
theorem wordStringEquiv_append : ∀ (U U' : List (Bool × List Bool)) (w : wordOf (famX d) (U ++ U')),
    stringAppendEquiv d (wordString U) (wordString U') (strCast d (wordString_append U U') (wordStringEquiv d (U ++ U') w)) =
      (wordStringEquiv d U (wordAppend (famX d) U U' w).1, wordStringEquiv d U' (wordAppend (famX d) U U' w).2)
  | [], U', w => rfl
  | a :: U, U', w => by
    obtain ⟨x, w'⟩ := w
    have hsplit : strCast d (wordString_append (a :: U) U') (wordStringEquiv d (a :: U ++ U') (x, w')) =
        strCast d (List.append_assoc (sideString a.1 a.2) (wordString U) (wordString U')).symm
          (strCast d (congrArg (sideString a.1 a.2 ++ ·) (wordString_append U U'))
            ((stringAppendEquiv d (sideString a.1 a.2) (wordString (U ++ U'))).symm
              (x, wordStringEquiv d (U ++ U') w'))) := by
      rw [strCast_trans]
      rfl
    rw [hsplit, stringAppendEquiv_cast_right d _ (wordString_append U U')]
    refine (stringAppendEquiv_assoc d (sideString a.1 a.2) (wordString U) (wordString U') x _).trans ?_
    rw [wordStringEquiv_append U U' w']
    rfl

theorem wordPartProj_append : ∀ U U' : List (Bool × List Bool),
    wordPartProj d (U ++ U') =
      (wordPartProj d U ⊗ₖ wordPartProj d U').submatrix (wordAppend (famX d) U U') (wordAppend (famX d) U U')
  | [], U' => by
    ext w w'
    show _ = (1 : Matrix Unit Unit ℂ) () () * wordPartProj d U' w w'
    rw [Matrix.one_apply_eq, one_mul]
    rfl
  | a :: U, U' => by
    ext ⟨x, w⟩ ⟨x', w'⟩
    show (famProj d a ⊗ₖ wordPartProj d (U ++ U')) (x, w) (x', w') = _
    rw [wordPartProj_append U U']
    show famProj d a x x' * (wordPartProj d U ((wordAppend (famX d) U U') w).1 ((wordAppend (famX d) U U') w').1 *
        wordPartProj d U' ((wordAppend (famX d) U U') w).2 ((wordAppend (famX d) U U') w').2) =
      (famProj d a x x' * wordPartProj d U ((wordAppend (famX d) U U') w).1 ((wordAppend (famX d) U U') w').1) *
        wordPartProj d U' ((wordAppend (famX d) U U') w).2 ((wordAppend (famX d) U U') w').2
    ring

/-- The string of a one-letter word. -/
theorem wordString_one (a : Bool × List Bool) : wordString [a] = sideString a.1 a.2 := List.append_nil _

/-- The coordinates of a word read on a string equal to its string. -/
def wordTo (U : List (Bool × List Bool)) {v : List FineLetter} (h : wordString U = v) : wordOf (famX d) U ≃ stringWire d v :=
  (wordStringEquiv d U).trans (strCast d h)

theorem wordTo_one (a : Bool × List Bool) (x : famX d a) :
    wordTo d [a] (wordString_one a) (x, ()) = x := by
  have h := stringAppendEquiv_nil d (sideString a.1 a.2) ((stringAppendEquiv d (sideString a.1 a.2) []).symm (x, ()))
  rw [Equiv.apply_symm_apply] at h
  exact (congrArg Prod.fst h).symm

/-- **The object of a one-letter word is the part of grade zero of the string of the letter.** -/
theorem gradeZeroProj_wordTo_one (a : Bool × List Bool) :
    (gradeZeroProj d (sideString a.1 a.2)).submatrix (wordTo d [a] (wordString_one a)) (wordTo d [a] (wordString_one a)) =
      wordPartProj d [a] := by
  ext ⟨x, ⟨⟩⟩ ⟨x', ⟨⟩⟩
  change gradeZeroProj d (sideString a.1 a.2) (wordTo d [a] (wordString_one a) (x, ()))
    (wordTo d [a] (wordString_one a) (x', ())) = famProj d a x x' * (1 : Matrix Unit Unit ℂ) () ()
  rw [wordTo_one, wordTo_one, Matrix.one_apply_eq, mul_one]


end Words

section Lifts

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}

/-- **Every juxtaposition of parts of grade zero of two-letter strings is the object of a word in the letters of the
generating wire.** -/
theorem exists_word_of_pairProj {v : List FineLetter} {Q : Matrix (stringWire d v) (stringWire d v) ℂ}
    (hQ : PairProj d v Q) :
    ∃ (U : List (Bool × List Bool)) (l : List Bool), U = l.map genLetter ∧ ∃ h : wordString U = v,
      Q.submatrix (wordTo d U h) (wordTo d U h) = wordPartProj d U := by
  induction hQ with
  | two b => exact ⟨[genLetter b], [b], rfl, wordString_one (genLetter b), gradeZeroProj_wordTo_one d (genLetter b)⟩
  | @juxt v v' Q Q' _ _ ih ih' =>
    obtain ⟨U, l, rfl, h, hU⟩ := ih
    obtain ⟨U', l', rfl, h', hU'⟩ := ih'
    subst h; subst h'
    refine ⟨l.map genLetter ++ l'.map genLetter, l ++ l', (List.map_append ..).symm, wordString_append _ _, ?_⟩
    ext w w'
    simp only [Matrix.submatrix_apply, wordTo, Equiv.trans_apply]
    rw [wordStringEquiv_append, wordStringEquiv_append, wordPartProj_append, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply, ← hU, ← hU']
    rfl

variable (d) in
/-- **The unit of a letter of the generating wire**: the two units `𝟙 ⊗ 𝟙`, the vector `𝟙` of the word. -/
def genUnit (b : Bool) : Matrix (wordOf (famX d) [genLetter b]) (wordOf (famX d) []) ℂ := Matrix.of fun _ _ => 1

/-- The coordinates of the empty word. -/
def nilWordEquiv : wordOf (famX d) [] ≃ stringWire d [] := Equiv.refl _

theorem genUnit_eq (b : Bool) :
    genUnit d b = (twoUnits d b).submatrix (wordTo d [genLetter b] (wordString_one (genLetter b))) nilWordEquiv := rfl

theorem proj_genUnit (b : Bool) : wordPartProj d [genLetter b] * genUnit d b = genUnit d b := by
  rw [← gradeZeroProj_wordTo_one d (genLetter b), genUnit_eq]
  refine (Matrix.submatrix_mul_equiv _ _ _ _ _).trans ?_
  exact congrArg (fun A => A.submatrix (wordTo d [genLetter b] (wordString_one (genLetter b))) (Equiv.refl Unit))
    (twoUnits_proj (d := d) b)

/-- **The unit of a letter of the generating wire has a lift.** -/
theorem isF0WordMap_genUnit (b : Bool) : IsF0WordMap M d sort pc FP [] [genLetter b] (genUnit d b) := by
  have hf := FineMap.cast M d sort pc FP (rfl : ([] : List FineLetter) = []) (wordString_one (genLetter b)).symm
    (fineMap_twoUnits (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) b)
  refine ⟨_, hf, ?_, ?_⟩
  · show genUnit d b * wordPartProj d [] = wordPartProj d [genLetter b] * genUnit d b
    rw [proj_genUnit]
    exact Matrix.mul_one _
  · show genUnit d b = wordPartProj d [genLetter b] * genUnit d b * wordPartProj d []
    rw [proj_genUnit]
    exact (Matrix.mul_one _).symm

/-- **The Gram of the unit of a letter of the generating wire** is `|F_b F_b| 1`, nonzero. -/
theorem genUnit_gram (b : Bool) :
    ∃ c : ℂ, c ≠ 0 ∧ (genUnit d b)ᴴ * genUnit d b = c • (1 : Matrix (wordOf (famX d) []) (wordOf (famX d) []) ℂ) := by
  refine ⟨(Fintype.card (stringWire d [(b, false), (b, false)]) : ℂ), ?_, ?_⟩
  · have := stringWire_nonempty d [(b, false), (b, false)]
    exact_mod_cast (Fintype.card_pos (α := stringWire d [(b, false), (b, false)])).ne'
  · rw [genUnit_eq, Matrix.conjTranspose_submatrix]
    refine (Matrix.submatrix_mul_equiv _ _ _ _ _).trans ?_
    rw [twoUnits_gram]
    rfl

/-- **Every letter is carried into a word in the letters of the generating wire** by a map between the words that has
a lift and is an isometry up to a positive factor (Lemma 15.44(iii), the generating wire). -/
theorem exists_genEmbedding (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
    (a : Bool × List Bool) :
    ∃ (l : List Bool) (f : Matrix (wordOf (famX d) (l.map genLetter)) (wordOf (famX d) [a]) ℂ) (r : ℂ), r ≠ 0 ∧
      IsF0WordMap M d sort pc FP [a] (l.map genLetter) f ∧ fᴴ * f = r • wordPartProj d [a] := by
  obtain ⟨v, Q, g, hQ, hg1, hg2, hg3, r, hr, hg4⟩ :=
    exists_emb (M := M) (sort := sort) (pc := pc) (FP := FP) xfer (sideString a.1 a.2)
  obtain ⟨U, l, rfl, h, hU⟩ := exists_word_of_pairProj hQ
  have h0 : wordString [a] = sideString a.1 a.2 := List.append_nil _
  have hf := FineMap.cast M d sort pc FP h0.symm h.symm hg1
  set gW := g.submatrix (wordTo d (l.map genLetter) h) (wordTo d [a] h0) with hgW
  have hW : (g.submatrix (strCast d h.symm).symm (strCast d h0.symm).symm).submatrix
      (wordStringEquiv d (l.map genLetter)) (wordStringEquiv d [a]) = gW := by
    rw [strCast_symm, strCast_symm, hgW]
    rfl
  have hP := gradeZeroProj_wordTo_one d a
  have eQ : wordPartProj d (l.map genLetter) * gW = gW := by
    rw [← hU, hgW, Matrix.submatrix_mul_equiv, hg2]
  have eP : gW * wordPartProj d [a] = gW := by
    rw [← hP, hgW, Matrix.submatrix_mul_equiv, hg3]
  refine ⟨l, gW, (r : ℂ), by exact_mod_cast hr.ne', ⟨_, hf, ?_, ?_⟩, ?_⟩
  · rw [hW, eP, eQ]
  · rw [hW, Matrix.mul_assoc, eP, eQ]
  · rw [← hP, hgW, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hg4]
    rfl

end Lifts

end SymPlGH.Paper.Section15Steps
