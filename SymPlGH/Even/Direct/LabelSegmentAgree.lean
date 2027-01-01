module

public import SymPlGH.Even.Direct.TermSegment
public import SymPlGH.Complexity.Structured.ProofErasedSubtype

/-!
# Label segments read along a map of the contexts

Lemma 14.36 with the quotient lemma of Lemma 12.4.

A segment of labels on the contexts `C'` agrees with a segment on the contexts `Context` along a map `f : C' → Context`
when its number of labels, its readings and its labels at every context are those of the other at the image
(`LabelSegment.Agree`). Agreement passes to segments one after the other (`LabelSegment.Agree.append`) and to the
labels and the readings of three segments (`labelsLab_agree`, `labelsRds_agree`). A segment restricted to a
predicate on the contexts agrees with it along the inclusion (`LabelSegment.restrictCtx`, `restrictCtx_agree`), and
the segment of the terms agrees with the segment of the terms of programs read at the image
(`termSegment_agree`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured

section Agree

variable {Context C' : Type} {bits : BitEncoding Context} {bits' : BitEncoding C'} {q r : ℕ}
  {arity : Context → ℕ} (f : C' → Context)

/-- **A segment on `C'` agrees with a segment on `Context` along `f`**: the same number of labels, the same readings
and the same labels at the image of every context. -/
def LabelSegment.Agree (S : LabelSegment bits q r arity) (S' : LabelSegment bits' q r fun x => arity (f x)) : Prop :=
  ∀ x, S'.lenP.run x = S.lenP.run (f x) ∧ S'.rdsProgram.run x = S.rdsProgram.run (f x) ∧ ∀ ℓ a, S'.lab x ℓ a = S.lab (f x) ℓ a

variable {f}

/-- **Agreement passes to two segments one after the other.** -/
theorem LabelSegment.Agree.append {S₁ S₂ : LabelSegment bits q r arity}
    {S₁' S₂' : LabelSegment bits' q r fun x => arity (f x)} (h₁ : S₁.Agree f S₁') (h₂ : S₂.Agree f S₂') :
    (S₁.append S₂).Agree f (S₁'.append S₂') := fun x =>
  ⟨by rw [LabelSegment.append_lenP_run, LabelSegment.append_lenP_run, (h₁ x).1, (h₂ x).1],
    by rw [LabelSegment.append_rdsP_run, LabelSegment.append_rdsP_run, (h₁ x).1, (h₁ x).2.1, (h₂ x).2.1],
    fun ℓ a => by
      show S₁'.appendLab S₂' x ℓ a = S₁.appendLab S₂ (f x) ℓ a
      simp only [LabelSegment.appendLab, (h₁ x).1, (h₁ x).2.2, (h₂ x).2.2]⟩

/-- **The labels of three agreeing segments agree.** -/
theorem labelsLab_agree {W K F : LabelSegment bits q r arity} {W' K' F' : LabelSegment bits' q r fun x => arity (f x)}
    (hW : W.Agree f W') (hK : K.Agree f K') (hF : F.Agree f F') (x : C') (ℓ : ℕ) (a : Fin (arity (f x)) → Fin q) :
    labelsLab W' K' F' x ℓ a = labelsLab W K F (f x) ℓ a := by
  simp only [labelsLab, (hW x).1, (hK x).1, (hW x).2.2, (hK x).2.2, (hF x).2.2]

/-- **The readings of three agreeing segments agree.** -/
theorem labelsRds_agree {W K F : LabelSegment bits q r arity} {W' K' F' : LabelSegment bits' q r fun x => arity (f x)}
    (hW : W.Agree f W') (hK : K.Agree f K') (hF : F.Agree f F') (x : C') :
    labelsRds W' K' F' x = labelsRds W K F (f x) := by
  simp only [labelsRds, (hW x).1, (hK x).1, (hW x).2.1, (hK x).2.1, (hF x).2.1]

end Agree

section Restrict

variable {Context : Type} {bits : BitEncoding Context} {q r : ℕ} {arity : Context → ℕ}

/-- **A segment on the contexts satisfying a predicate**: its programs and labels read at the underlying context. -/
def LabelSegment.restrictCtx (S : LabelSegment bits q r arity) (pr : Context → Prop) :
    LabelSegment (BitEncoding.restrict bits pr) q r fun x => arity x.1 where
  lenP := S.lenP.restrictInput
  rdsProgram := S.rdsProgram.restrictInput
  lab x := S.lab x.1
  queryP := S.queryP.comp (((((Program.identity bits).restrictInput (predicate := pr)).comp
    ((projectFirst _ _).comp (projectFirst _ _))).fanout ((projectSecond _ _).comp (projectFirst _ _))).fanout
      (projectSecond _ _))
  read x ℓ a := by
    simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
      Program.restrictInput_run, Program.identity_run]
    exact S.read x.1 ℓ a
  rds_lt x lv h := S.rds_lt x.1 lv h

/-- **A restricted segment agrees with the segment along the inclusion.** -/
theorem restrictCtx_agree (S : LabelSegment bits q r arity) (pr : Context → Prop) :
    S.Agree Subtype.val (S.restrictCtx pr) := fun _ => ⟨rfl, rfl, fun _ _ => rfl⟩

end Restrict

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (Tok)

section Terms

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {n : ℕ} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT n H) (readers : Fin n → ℕ) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
  (un : Fin RT.letters → Fin n) (hun : ∀ x, RT.readerCount x = readers (un x)) {r : ℕ}
  (slotVal : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) → Fin r) {Context C' : Type} {bits : BitEncoding Context}
  {bits' : BitEncoding C'} {q : ℕ} (arity : Context → ℕ) (f : C' → Context)
  (rangeTP : Program Context (List ℕ) bits (listBitEncoding NB))
  (wordP : Program (Context × ℕ) Bool (prodBitEncoding bits NB) BB)
  (visP : Program ((Context × List (Fin q)) × ℕ) (H × List (Tok RT × (H × H)) × List (Tok RT × (H × H)))
    (prodBitEncoding (prodBitEncoding bits (listBitEncoding (finBitEncoding q))) NB)
    (prodBitEncoding (liftBits H) (prodBitEncoding (aToksBits RT H) (aToksBits RT H))))
  (z0P : Program Context (List (Fin q)) bits (listBitEncoding (finBitEncoding q)))
  (tabP : Program Context (List (H × H)) bits (liftTableBits H))
  (lensP : Program Context (List ℕ) bits (listBitEncoding NB))
  (memLabProgram : Program (Context × (((ℕ × Bool) × H) × (RT.Perms × H))) (Fin r)
    (prodBitEncoding bits (memDataBits RT H)) (finBitEncoding r))
  (rangeTP' : Program C' (List ℕ) bits' (listBitEncoding NB))
  (wordP' : Program (C' × ℕ) Bool (prodBitEncoding bits' NB) BB)
  (visP' : Program ((C' × List (Fin q)) × ℕ) (H × List (Tok RT × (H × H)) × List (Tok RT × (H × H)))
    (prodBitEncoding (prodBitEncoding bits' (listBitEncoding (finBitEncoding q))) NB)
    (prodBitEncoding (liftBits H) (prodBitEncoding (aToksBits RT H) (aToksBits RT H))))
  (z0P' : Program C' (List (Fin q)) bits' (listBitEncoding (finBitEncoding q)))
  (tabP' : Program C' (List (H × H)) bits' (liftTableBits H))
  (lensP' : Program C' (List ℕ) bits' (listBitEncoding NB))
  (memLabP' : Program (C' × (((ℕ × Bool) × H) × (RT.Perms × H))) (Fin r)
    (prodBitEncoding bits' (memDataBits RT H)) (finBitEncoding r))
  (refVals : List (Fin r)) (dflt : Fin r)

/-- **The segment of the terms of programs read at the image agrees with the segment of the terms** (`termSegment`),
when the positions of the tokens are their range. -/
theorem termSegment_agree (hr : ∀ x, rangeTP.run x = List.range (rangeTP.run x).length)
    (hr' : ∀ x, rangeTP'.run x = List.range (rangeTP'.run x).length)
    (hrange : ∀ x, rangeTP'.run x = rangeTP.run (f x)) (hword : ∀ x p, wordP'.run (x, p) = wordP.run (f x, p))
    (hvis : ∀ x l p, visP'.run ((x, l), p) = visP.run ((f x, l), p)) (hz : ∀ x, z0P'.run x = z0P.run (f x))
    (htab : ∀ x, tabP'.run x = tabP.run (f x)) (hlens : ∀ x, lensP'.run x = lensP.run (f x))
    (hmem : ∀ x d, memLabP'.run (x, d) = memLabProgram.run (f x, d)) :
    (termSegment T readers hreaders un hun slotVal arity rangeTP wordP visP z0P tabP lensP memLabProgram refVals
      dflt).Agree f
      (termSegment T readers hreaders un hun slotVal (fun x => arity (f x)) rangeTP' wordP' visP' z0P' tabP' lensP'
        memLabP' refVals dflt) := fun x =>
  ⟨by
    rw [termSegment_lenP_run (hr := hr'), termSegment_lenP_run (hr := hr)]
    simp only [allAtoms, termPbAt, hrange, hword, hvis, hz, htab, hlens],
  by
    rw [termSegment_rdsP_run (hr := hr'), termSegment_rdsP_run (hr := hr)]
    simp only [allAtoms, termPbAt, hrange, hword, hvis, hz, htab, hlens],
  fun ℓ a => by
    rw [termSegment_lab, termSegment_lab]
    simp only [termLabels, termLabAt, hrange, hword, hvis, htab, hlens, hmem]⟩

end Terms

end SymPlGH.Record.Direct
