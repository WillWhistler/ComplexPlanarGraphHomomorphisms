module

public import SymPlGH.Even.Direct.TD.TDOracleMoved

/-!
# The shapes of the oracle values at the read caps off the rails

Lemma 14.34 (the turns of a word node are read from its oracle value, a read cap reading the typed word
of its port at its left lift), Lemmas 14.36 and 14.37 (the rails are never selected at a block), at the typed
datum of
Lemmas 14.24 and 14.37.

Where the values of a table have the shapes of the oracle values at every word node (`ShapeAt`), the read caps accepted
by `capOK` included, the oracle read at the lifts of the turn coordinates has the shape of the oracle values at the
typed datum at every such cap (`wordNodesFit_oracleShapeT_capOK`). The shape at a cap does not read the input
oracle, so it holds at every input oracle; the input condition at a cap reads the oracle only at the offset of the cap
(`inputCT_cap_of_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Caps

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}

/-- **The oracle values at the read caps accepted by `capOK` have the shape of the oracle values at the typed datum**
(Lemmas 14.34, 14.36 and 14.37; `OracleShapeT` at the caps, from `wordNodesFit_turnLettersT_oracleShapeT`):
where the
values of the table have the shapes of `ShapeAt` at every word node, at every cap of the expression read at its right
lift accepted by `capOK` the oracle value is the cap list of segments spelling the typed word of its port at its left
lift, at every input oracle `Ir'`. -/
theorem wordNodesFit_oracleShapeT_capOK (tl : Letter → H → Letter) (X : CompressedExpansion R₀.signature)
    (hmate : ∀ x, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (X.letterOf x) * l) = dualLetter (tl x l)) (trLabel : ℕ)
    (capOK : ℕ × Bool → Prop) (Ir Ir' : ℕ → DecoSel RT RT.Perms) (P : DecoProgram) (D : DecoReading RT)
    (wp : CExpr R₀.signature → List ℕ) (Ob : ℕ → DecoSel R₀ RT.Perms) (c : CExpr R₀.signature)
    (hshape : WordNodesFit T X (eraseDecorated P) (ShapeAt (T := T) X tl P wp trLabel capOK Ob Ir) 1 c 0) :
    WordNodesFit T X (eraseDecorated P) (fun ρ J off => ∀ q, J = .cap q → capOK q →
      OracleShapeT T X.letterOf tl (eraseDecorated P) (typedDecoProgram T X.letterOf tl P) trLabel (fun _ => false)
        Ir' (.cap q) ρ off (tdOracleL T X.letterOf hreaders P Ob
          (slotLiftsC T X (eraseDecorated P) wp (EvenProg.outPC T X (eraseDecorated P)) 1 c) off)) 1 c 0 := by
  have h := wordNodesFit_turnLettersT_oracleShapeT (T := T) (hreaders := hreaders) tl X hmate hdual trLabel capOK Ir
    P D wp Ob c hshape
  refine WordNodesFit.mono (fun ρ J off h' q hJ hq => ?_) 1 c 0 h
  subst hJ
  have hs := (h' (fun q' hq' => by cases hq'; exact hq)).2
  exact hs

omit [Fintype H] in
omit [RT.PrincipalReaders] in
/-- **The input condition at a read cap reads the oracle only at the offset of the cap**: it passes to an oracle with
the same value there, at every input oracle. -/
theorem inputCT_cap_of_eq (PT : DecoProgram) (DT : DecoReading RT) (trLabel : ℕ)
    {Or Or' Ir Ir' : ℕ → DecoSel RT RT.Perms} (q : ℕ × Bool) (off : ℕ) (h : RT.Perms) (σ : DecoSel RT RT.Perms)
    (heq : Or off = Or' off)
    (hin : InputCT (R₀ := R₀) PT DT trLabel Or Ir (.cap q) off h σ) :
    InputCT (R₀ := R₀) PT DT trLabel Or' Ir' (.cap q) off h σ := by
  show DecoSel.den PT DT σ = SelWord.move h⁻¹ (DecoSel.den PT DT (Or' off))
  rw [← heq]
  exact hin

end Caps

end SymPlGH.Record.Direct
