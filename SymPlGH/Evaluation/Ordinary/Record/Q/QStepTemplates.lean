module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QStepsProgram

/-!
# The templates of the steps as templates of expressions

See Lemmas 17.27 and 17.26. The printed templates of the tests and
of the last step are the Q templates of the expressions whose values the links of the prefix witness read, with the
code of an atom its reflection flag and its labelled coupon, read at the first or the second tuple:

* the test of the prefix through a group (`qTestTOf_eq`): the decorated prefix state followed by its reflected copy;
* the last test (`qTestLast_eq`): the decorated expression of all the groups;
* the last comparison (`qCmpLast_eq`): its copy reading the second tuple followed by the reflected copy reading the
  first;
* the empty first comparison (`qCmp0_eq`): the empty expression.

The tables of the codes agree with the atoms of these expressions (`qTestOc_agree`, `qCopyOc_agree`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Strand LabelProp

namespace Ribbon

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W) [NeZero T.letters] (s nb : Fin T.letters → ℕ) (hs : ∀ x, 0 < s x) {m R : ℕ}
  (qT : Bool × Fin ((withReaders T.signature).coupons + T.letters) → List (LocalEntry m R × Bool))

/-- The words of a coupon code, swapped when reflected. -/
theorem qCodeWords_coupon (b : Bool) (k : Fin (withReaders T.signature).coupons) :
    qCodeWords ρ (b, Fin.castAdd T.letters k) = if b then ((withReaders T.signature).output k,
      (withReaders T.signature).input k) else
        ((withReaders T.signature).input k, (withReaders T.signature).output k) := by
  simp only [qCodeWords, Fin.addCases_left]

/-- The code of an atom or of its reflection. -/
def qTestOc : (Fin (withReaders T.signature).coupons × TagRefsL (1 + 2 * N)) ⊕
    (Fin (withReaders T.signature).coupons × TagRefsL (1 + 2 * N)) →
      QCode (withReaders T.signature).coupons T.letters (1 + 2 * N)
  | Sum.inl a => (false, qLiftAtom a)
  | Sum.inr a => (true, qLiftAtom a)

/-- The code of a copy of an atom or of its reflection, reading the tuple of the copy. -/
def qCopyOc : (Bool × (Fin (withReaders T.signature).coupons × TagRefsL (1 + 2 * N))) ⊕
    (Bool × (Fin (withReaders T.signature).coupons × TagRefsL (1 + 2 * N))) →
      QCode (withReaders T.signature).coupons T.letters (1 + 2 * N)
  | Sum.inl a => (false, qLiftAtom (qWhichAtom a.1 a.2))
  | Sum.inr a => (true, qLiftAtom (qWhichAtom a.1 a.2))

/-- The code tables agree with the test atoms. -/
theorem qTestOc_agree :
    CodeTablesAgree (qCodeInW ρ s) (qCodeOffs ρ s nb) (qCodeBits ρ nb) nb s
      (inp := inpR (fun a : Fin (withReaders T.signature).coupons × TagRefsL (1 + 2 * N) =>
        (withReaders T.signature).input a.1) (fun a => (withReaders T.signature).output a.1))
      (out := outR (fun a : Fin (withReaders T.signature).coupons × TagRefsL (1 + 2 * N) =>
        (withReaders T.signature).input a.1) (fun a => (withReaders T.signature).output a.1)) (qTestOc (N := N)) := by
  refine ⟨fun a => ?_, fun a => ?_, fun a => ?_⟩ <;> rcases a with a | a <;>
    simp only [qTestOc, qCodeInW, qCodeOffs, qCodeBits, qLiftAtom] <;> rw [qCodeWords_coupon] <;> rfl

/-- The code tables agree with the copy atoms. -/
theorem qCopyOc_agree :
    CodeTablesAgree (qCodeInW ρ s) (qCodeOffs ρ s nb) (qCodeBits ρ nb) nb s
      (inp := inpR (fun a : Bool × (Fin (withReaders T.signature).coupons × TagRefsL (1 + 2 * N)) =>
        (withReaders T.signature).input a.2.1) (fun a => (withReaders T.signature).output a.2.1))
      (out := outR (fun a : Bool × (Fin (withReaders T.signature).coupons × TagRefsL (1 + 2 * N)) =>
        (withReaders T.signature).input a.2.1) (fun a => (withReaders T.signature).output a.2.1))
      (qCopyOc (N := N)) := by
  refine ⟨fun a => ?_, fun a => ?_, fun a => ?_⟩ <;> rcases a with a | a <;>
    simp only [qCopyOc, qCodeInW, qCodeOffs, qCodeBits, qLiftAtom, qWhichAtom] <;> rw [qCodeWords_coupon] <;> rfl

/-- The code tables agree with the lifted atoms. -/
theorem qLiftOc_agree :
    CodeTablesAgree (qCodeInW ρ s) (qCodeOffs ρ s nb) (qCodeBits ρ nb) nb s
      (inp := fun a : Fin (withReaders T.signature).coupons × TagRefsL (1 + 2 * N) =>
        (withReaders T.signature).input a.1) (out := fun a => (withReaders T.signature).output a.1)
      (fun a => ((false, qLiftAtom a) : QCode (withReaders T.signature).coupons T.letters (1 + 2 * N))) :=
  ⟨fun a => by simp only [qCodeInW, qLiftAtom]; rw [qCodeWords_coupon]; rfl,
    fun a => by simp only [qCodeOffs, qLiftAtom]; rw [qCodeWords_coupon]; rfl,
    fun a => by simp only [qCodeBits, qLiftAtom]; rw [qCodeWords_coupon]; rfl⟩

include hs in
/-- **The template of the test of the prefix through a group** is the Q template of the decorated prefix state
followed by its reflected copy. -/
theorem qTestTOf_eq (groups : List (Group N W)) (j : ℕ) {w : List (CompiledLetter N)}
    (eb : Expr T.signature ([CompiledLetter.even].map ρ.letter) (w.map ρ.letter))
    (hb : buildLayers ρ [.even] ((groups.take (j + 1)).flatMap (Group.layers ρ.words)) = some ⟨w, eb⟩) :
    qTestTOf ρ s nb qT groups j = qTemplateOf nb s (fun a => qAtomQC qT (qTestOc a)) qTestOc
      (.comp (PExpr.embedR (decorateL (compiledRefsL ρ (stdConfig ρ.words) groups)
        (compiledReaderRefsL ρ (stdConfig ρ.words) groups) (prefixExpr ρ eb) 0 0))
        (PExpr.reflectR (decorateL (compiledRefsL ρ (stdConfig ρ.words) groups)
          (compiledReaderRefsL ρ (stdConfig ρ.words) groups) (prefixExpr ρ eb) 0 0))) := by
  rw [qTemplateOf_eq_codes nb s (qAtomQC qT) _ _ _ hs qTestOc (qTestOc_agree ρ s nb), slotAtoms_test s _
    (padded_decorateL_prefixExpr ρ _ _ groups (j + 1) eb hb 0 0), ← qPrefixSlots_eq ρ s groups (j + 1) eb hb]
  simp only [qTestTOf, qTmpl, qTestCodes, qCopyCodes, qFlipCodes, List.map_append, List.map_map, Function.comp_def,
    List.map_reverse, qTestOc, id, Bool.not_false]

include hs in
/-- **The template of the last test** is the Q template of the decorated expression of all the groups. -/
theorem qTestLast_eq (groups : List (Group N W))
    (eb : Expr T.signature ([CompiledLetter.even].map ρ.letter) (([] : List (CompiledLetter N)).map ρ.letter))
    (hb : buildLayers ρ [.even] (groups.flatMap (Group.layers ρ.words)) = some ⟨[], eb⟩) :
    qTmpl ρ s nb qT (qLastTestCodes (qPrefixSlots ρ s groups groups.length)) =
      qTemplateOf nb s (fun a => qAtomQC qT ((false, qLiftAtom a) : QCode _ T.letters _))
        (fun a => (false, qLiftAtom a))
        (decorateL (compiledRefsL ρ (stdConfig ρ.words) groups) (compiledReaderRefsL ρ (stdConfig ρ.words) groups)
          (prefixExpr ρ eb) 0 0) := by
  have hb' : buildLayers ρ [.even] ((groups.take groups.length).flatMap (Group.layers ρ.words)) = some ⟨[], eb⟩ := by
    rw [List.take_length]; exact hb
  rw [qTemplateOf_eq_codes nb s (qAtomQC qT) _ _ _ hs _ (qLiftOc_agree ρ s nb),
    ← qPrefixSlots_eq ρ s groups groups.length eb hb']
  rfl

include hs in
/-- **The template of the last comparison** is the Q template of the copy of the decorated expression of all the
groups reading the second tuple followed by the reflected copy reading the first. -/
theorem qCmpLast_eq (groups : List (Group N W))
    (eb : Expr T.signature ([CompiledLetter.even].map ρ.letter) (([] : List (CompiledLetter N)).map ρ.letter))
    (hb : buildLayers ρ [.even] (groups.flatMap (Group.layers ρ.words)) = some ⟨[], eb⟩) :
    qTmpl ρ s nb qT (qLastCmpCodes (qPrefixSlots ρ s groups groups.length)) =
      qTemplateOf nb s (fun a => qAtomQC qT (qCopyOc a)) qCopyOc
        (.comp (PExpr.embedR (PExpr.copyAt true (decorateL (compiledRefsL ρ (stdConfig ρ.words) groups)
          (compiledReaderRefsL ρ (stdConfig ρ.words) groups) (prefixExpr ρ eb) 0 0)))
          (PExpr.reflectR (PExpr.copyAt false (decorateL (compiledRefsL ρ (stdConfig ρ.words) groups)
            (compiledReaderRefsL ρ (stdConfig ρ.words) groups) (prefixExpr ρ eb) 0 0)))) := by
  have hb' : buildLayers ρ [.even] ((groups.take groups.length).flatMap (Group.layers ρ.words)) = some ⟨[], eb⟩ := by
    rw [List.take_length]; exact hb
  have hP := padded_decorateL_prefixExpr ρ (compiledRefsL ρ (stdConfig ρ.words) groups)
    (compiledReaderRefsL ρ (stdConfig ρ.words) groups) groups groups.length eb hb' 0 0
  rw [qTemplateOf_eq_codes nb s (qAtomQC qT) _ _ _ hs qCopyOc (qCopyOc_agree ρ s nb), slotAtoms_comp,
    slotAtoms_embedR, slotAtoms_reflectR s _ ((padded_copyAt false _).2 hP), slotAtoms_copyAt, slotAtoms_copyAt,
    ← qPrefixSlots_eq ρ s groups groups.length eb hb']
  simp only [qTmpl, qLastCmpCodes, qCopyCodes, qFlipCodes, List.map_append, List.map_map, Function.comp_def,
    List.map_reverse, qCopyOc, Bool.not_false]

include hs in
/-- **The empty first comparison** is the Q template of the empty expression. -/
theorem qCmp0_eq {A : Type} {inp out : A → List (Fin T.letters)} (ocOf : A → QCode _ T.letters (1 + 2 * N))
    (H : CodeTablesAgree (qCodeInW ρ s) (qCodeOffs ρ s nb) (qCodeBits ρ nb) nb s (inp := inp) (out := out) ocOf) :
    qTmpl ρ s nb qT [] = qTemplateOf nb s (fun a => qAtomQC qT (ocOf a)) ocOf (PExpr.id (A := A) (inp := inp)
      (out := out) []) := by
  rw [qTemplateOf_eq_codes nb s (qAtomQC qT) _ _ _ hs ocOf H]
  rfl

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
