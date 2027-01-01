module

public import SymPlGH.Even.Direct.SharedPositions
public import SymPlGH.Even.Direct.Route.RouteTypedOracle
public import SymPlGH.Even.Direct.PositionsStrips
public import SymPlGH.Even.Direct.Typed.TypedDecoProgram

/-!
# The compact oracle

See Section 14. An output with sharing of an instrumented elimination over
the program `P` (`PositionsSharedAt`, off the summed letters `sm` and the rails `rail`) places its standalone nodes
after `P` (`compactProg`) and moves the node references of its compact values by `|P|` (`compactTurns`). At every key
the compact value reads, over the extended program, the selected letters of the value of the elimination off the
summed letters (`den_compact`); at every island strip it is the pair of the two runs of one node under the unit
(`strip_compact`), the node reading the far word of the strip value when that value has the mirror shape and no letter
of the two is summed (`letters_compact`). So the typed oracle of the compact table reads every strip of the typed
expression by reference (`fitsQ_compact`), as soon as the far word of every strip value is the strip word of its entry
and the strip nodes and the far words carry no summed letter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The compact table -/

section Compact

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The compact oracle values placed after `n` nodes**: the node references of every compact value moved by `n`. -/
def compactTurns (S : SharedPositions R) (n : ℕ) : List (ℕ × DecoSel R ℕ) :=
  S.turns.map fun t => (t.1, t.2.shiftRefs n)

/-- **The program with the standalone nodes placed after it.** -/
def compactProg (S : SharedPositions R) (P : DecoProgram) : DecoProgram := P ++ S.extra.shiftRefs P.length

/-- The compact turn at an offset is the original turn with references shifted by `n`. -/
theorem lookup_compactTurns (S : SharedPositions R) (n off : ℕ) :
    (compactTurns S n).lookup off = (S.turns.lookup off).map (DecoSel.shiftRefs n) :=
  lookup_map_snd _ off S.turns

/-- The compact program has the original nodes followed by the extra nodes. -/
theorem length_compactProg (S : SharedPositions R) (P : DecoProgram) :
    (compactProg S P).length = P.length + S.extra.length := by
  simp [compactProg]

variable {rail : Letter → Bool} {sm : Fin R.letters → Bool} {P : DecoProgram} {W : NodeW R} {isStrip : ℕ → Bool}
  {inp : List (ℕ × DecoSel R AccTerm)} {S : SharedPositions R}

end Compact

/-! ## The typed oracle of the compact table -/

section Typed

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a} {outP : CExpr R₀.signature → H}
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (ws : WordProgram) {wsT : WordProgram} {DT : DecoReading RT} {stripL : ℕ → Bool}
  {stripOfT : ℕ → Word → Word → Option (List (Fin RT.letters))}
  {stripOfB : ℕ → Word → Word → Option (List (Fin R₀.letters))}

variable {P : DecoProgram} {W : NodeW R₀} {inp : List (ℕ × DecoSel R₀ AccTerm)} {S : SharedPositions R₀}

end Typed

end SymPlGH.Record.Direct
