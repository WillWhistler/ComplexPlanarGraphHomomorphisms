module

public import SymPlGH.Even.Direct.Typed.TypedDecoProgramP
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkEnvBase

/-!
# The reading of the typed decorated word program as a program

Lemmas 14.34 and 14.37, at the lifts of the letters (Lemma 13.25). The environment of the
walk reads a decorated program with the values of its decorations and the selected letters of its letter nodes. At the
typed datum the program is the typed decorated program and the reading is the typed reading (`typedDecoReading`): the
selected letter of a typed letter node at a lift is the selected letter of the node typed at that lift, its dual typed
at the lift after the letter (`tdSlotsAt`, `letterSlots_typed`), and the value of a decoration of the typed program
is the value of the decoration of its node mapped by the map of the slot permutations and read at the twist
accumulated above it (`tdVals`). So the nodes of the typed program with their selected letters are computed from those
of the untyped program, as the typed program is (`typedXsProgram`, `typedXsProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (letterSlots lsBits Slot)

section Slots

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)

/-- The selected letter of a letter at a lift: the typed letter, its reader slot kept. -/
def tdSlotAt (l : H) (sl : Slot R₀) : Slot RT := ⟨T.lo l sl.1, Fin.cast (hreaders l sl.1).symm sl.2⟩

/-- **The selected letters of a letter node at a lift**: the selected letter typed at the lift, and its dual typed at
the lift after the letter. -/
def tdSlotsAt (l : H) : Option (Slot R₀ × Slot R₀) → Option (Slot RT × Slot RT) :=
  Option.map fun p => (tdSlotAt T hreaders l p.1, tdSlotAt T hreaders ((T.σ p.2.1)⁻¹ * l) p.2)

omit [Fintype H] in
/-- Two selected letters with the same letter and the same reader slot are equal. -/
theorem slot_ext {R : RecordDatum L} {a b : Fin R.letters} {i : Fin (R.readerCount a)} {j : Fin (R.readerCount b)}
    (h1 : a = b) (h2 : (i : ℕ) = j) : (⟨a, i⟩ : Slot R) = ⟨b, j⟩ := by
  subst h1
  exact congrArg _ (Fin.ext h2)

/-- **The selected letters of a typed letter node are those of the node typed at the lift** (Lemma 13.25): the
typed letter reads the datum letter of the lifted letters and the starting slot of its untyped letter, and the dual of
the typed letter is the typed dual at the lift after the letter. -/
theorem letterSlots_typed (D₀ : DecoReading R₀) {loT : Letter → Fin RT.letters}
    {untyped : Fin RT.letters → Fin R₀.letters} (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
    (permMap : R₀.Perms → RT.Perms) (Pd : DecoProgram) (act : H → RT.Perms → RT.Perms) (κ : ℕ → H)
    {tl : Letter → H → Letter} (hlo : ∀ x l, loT (tl x l) = T.lo l (D₀.lo x))
    (hunt : ∀ l a, untyped (T.lo l a) = a)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (D₀.lo x) * l) = dualLetter (tl x l))
    (hmate : ∀ x, T.σ (D₀.lo (dualLetter x)) = (T.σ (D₀.lo x))⁻¹) (table : List (H × H)) (i : ℕ) (nd : DecoNode)
    (l : H) :
    tdSlotsAt T hreaders l (letterSlots D₀ nd) =
      letterSlots (typedDecoReading D₀ loT untyped hcount permMap Pd act κ) (typedDecoNodeT tl table i nd l) := by
  have hst : ∀ (lab : ℕ × ℕ) (a b : Fin R₀.letters), a = b → ((D₀.start lab a : ℕ) = D₀.start lab b) := by
    rintro lab a b rfl
    rfl
  have one₀ : ∀ (a : Fin R₀.letters) (i : Fin (R₀.readerCount a)), ((R₀.readerAct 1 a i : Fin _) : ℕ) = i :=
    fun a i => by rw [RecordDatum.readerAct_one]
  have oneT : ∀ (a : Fin RT.letters) (i : Fin (RT.readerCount a)), ((RT.readerAct 1 a i : Fin _) : ℕ) = i :=
    fun a i => by rw [RecordDatum.readerAct_one]
  rcases nd with _ | ⟨x, lab⟩ | ⟨j, k⟩ | j | ⟨h, j⟩
  · rfl
  · have hdl : (dualLetter (tl x l)) = tl (dualLetter x) (T.σ (D₀.lo x) * l) := (hdual x l).symm
    simp only [letterSlots, typedDecoNodeT, tdSlotsAt, Option.map_some, Option.some.injEq, Prod.mk.injEq,
      DecoReading.selOf, typedDecoReading, DecoLetter.dual, List.map_nil, List.prod_nil, mul_one, tdSlotAt]
    constructor
    · refine slot_ext (hlo x l).symm ?_
      simp only [Fin.val_cast]
      refine (one₀ _ _).trans (Eq.trans ?_ (oneT (loT (tl x l))
        (Fin.cast (hcount _) (D₀.start lab (untyped (loT (tl x l)))))).symm)
      simp only [Fin.val_cast]
      exact hst lab _ _ (by rw [hlo, hunt])
    · have hd : ((tl x l).1, !(tl x l).2) = tl (dualLetter x) (T.σ (D₀.lo x) * l) := hdl
      have hd₀ : (x.1, !x.2) = dualLetter x := rfl
      refine slot_ext ?_ ?_
      · rw [hd, hlo, hd₀, hmate, inv_inv]
      · simp only [Fin.val_cast]
        refine (one₀ _ _).trans (Eq.trans ?_ (oneT (loT ((tl x l).1, !(tl x l).2))
          (Fin.cast (hcount _) (D₀.start lab (untyped (loT ((tl x l).1, !(tl x l).2)))))).symm)
        simp only [Fin.val_cast]
        exact hst lab _ _ (by rw [hd, hlo, hunt, hd₀])
  · rfl
  · rfl
  · rfl

end Slots

/-! ## The program -/

section Program

open SymPlGH.Record.Direct.CompileProg (NB PB eraseProgram eraseProgram_run)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  (X : CompressedExpansion R₀.signature) (letterP : Program (ℕ × Bool) ℕ PB NB)
  (letter_run : ∀ x, letterP.run x = (X.letterOf x).val) (tl : Letter → H → Letter)
  (tlP : Program (Letter × H) Letter (prodBitEncoding PB (liftBits H)) PB) (htl : ∀ x l, tlP.run (x, l) = tl x l)

/-- The encoding of an enumerated node with its selected letters and the table. -/
local notation "XEB" => prodBitEncoding (prodBitEncoding NB (prodBitEncoding decoNodeBits (lsBits (R := R₀))))
  (liftTableBits H)

/-- **The typed copy of an enumerated node with its selected letters at a lift.** -/
def xsEntryProgram : Program (H × ((ℕ × (DecoNode × Option (Slot R₀ × Slot R₀))) × List (H × H)))
    (DecoNode × Option (Slot RT × Slot RT)) (prodBitEncoding (liftBits H) XEB)
    (prodBitEncoding decoNodeBits (lsBits (R := RT))) :=
  let I := prodBitEncoding (liftBits H) XEB
  let lProgram : Program _ H I (liftBits H) := projectFirst _ _
  let rest : Program _ ((ℕ × (DecoNode × Option (Slot R₀ × Slot R₀))) × List (H × H)) I XEB := projectSecond _ _
  let eP : Program _ (ℕ × (DecoNode × Option (Slot R₀ × Slot R₀))) I
      (prodBitEncoding NB (prodBitEncoding decoNodeBits (lsBits (R := R₀)))) := (projectFirst _ _).comp rest
  let iP : Program _ ℕ I NB := (projectFirst _ _).comp eP
  let ndP : Program _ DecoNode I decoNodeBits := (projectFirst _ _).comp ((projectSecond _ _).comp eP)
  let slP : Program _ (Option (Slot R₀ × Slot R₀)) I (lsBits (R := R₀)) :=
    (projectSecond _ _).comp ((projectSecond _ _).comp eP)
  let tabP : Program _ (List (H × H)) I (liftTableBits H) := (projectSecond _ _).comp rest
  ((typedNodeProgram tl tlP htl).comp (lProgram.fanout ((iP.fanout ndP).fanout tabP))).fanout
    ((ofFiniteDomain (prodBitEncoding (lsBits (R := R₀)) (liftBits H)) (lsBits (R := RT))
      fun z : Option (Slot R₀ × Slot R₀) × H => tdSlotsAt T hreaders z.2 z.1).comp (slP.fanout lProgram))

/-- **The typed copies of an enumerated node with its selected letters at every lift.** -/
def xsBlockProgram : Program ((ℕ × (DecoNode × Option (Slot R₀ × Slot R₀))) × List (H × H))
    (List (DecoNode × Option (Slot RT × Slot RT))) XEB (listBitEncoding (prodBitEncoding decoNodeBits lsBits)) :=
  (mapFramedList (xsEntryProgram T hreaders tl tlP htl)).comp
    ((attachRetainedToFramedList (liftBits H) XEB).comp
      ((constant _ (listBitEncoding (liftBits H)) (liftsList H)).fanout (Program.identity _)))

/-- **The nodes of the typed decorated program with their selected letters, as a program**, from the nodes of the
untyped program with their selected letters. -/
def typedXsProgram : Program (List (DecoNode × Option (Slot R₀ × Slot R₀))) (List (DecoNode × Option (Slot RT × Slot RT)))
    (listBitEncoding (prodBitEncoding decoNodeBits lsBits)) (listBitEncoding (prodBitEncoding decoNodeBits lsBits)) :=
  (consFramedList _).comp ((constant _ (prodBitEncoding decoNodeBits lsBits) (.empty, none)).fanout
    ((flattenFramedList _).comp ((mapFramedList (xsBlockProgram T hreaders tl tlP htl)).comp
      ((attachRetainedToFramedList _ (liftTableBits H)).comp
        ((enumerateFramedList _).fanout ((wordPermTableProgram T X letterP letter_run).comp
          (eraseProgram.comp (mapFramedList (projectFirst decoNodeBits (lsBits (R := R₀)))))))))))

/-- **The program gives the nodes of the typed decorated program with their selected letters** at the typed reading,
when the untyped nodes carry their selected letters at the untyped reading. -/
theorem typedXsProgram_run (D₀ : DecoReading R₀) {loT : Letter → Fin RT.letters}
    {untyped : Fin RT.letters → Fin R₀.letters} (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
    (permMap : R₀.Perms → RT.Perms) (Pd : DecoProgram) (act : H → RT.Perms → RT.Perms) (κ : ℕ → H)
    (hlo : ∀ x l, loT (tl x l) = T.lo l (D₀.lo x))
    (hunt : ∀ l a, untyped (T.lo l a) = a) (hdual : ∀ x l, tl (dualLetter x) (T.σ (D₀.lo x) * l) = dualLetter (tl x l))
    (hmate : ∀ x, T.σ (D₀.lo (dualLetter x)) = (T.σ (D₀.lo x))⁻¹)
    (xs₀ : List (DecoNode × Option (Slot R₀ × Slot R₀))) (hxs2 : ∀ x ∈ xs₀, x.2 = letterSlots D₀ x.1) :
    (typedXsProgram T hreaders X letterP letter_run tl tlP htl).run xs₀ =
      (typedDecoProgram T X.letterOf tl (xs₀.map Prod.fst)).map
        fun nd => (nd, letterSlots (typedDecoReading D₀ loT untyped hcount permMap Pd act κ) nd) := by
  rw [typedDecoProgram_eq T X tl (xs₀.map Prod.fst)]
  simp only [typedXsProgram, Program.comp_run, Program.fanout_run, constant_run, consFramedList_run,
    flattenFramedList_run, mapFramedList_run, attachRetainedToFramedList_run, enumerateFramedList_run,
    wordPermTableProgram_run, eraseProgram_run, List.map_cons, List.map_flatten, List.map_map]
  refine congrArg₂ List.cons rfl (congrArg List.flatten ?_)
  rw [List.mapIdx_eq_zipIdx_map, List.mapIdx_eq_zipIdx_map, List.zipIdx_map]
  simp only [List.map_map]
  refine List.map_congr_left fun x hx => ?_
  have hx2 := hxs2 x.1 (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hx))
  simp only [Function.comp_apply, xsBlockProgram, liftsList, Program.comp_run, Program.fanout_run, constant_run,
    mapFramedList_run, attachRetainedToFramedList_run, Program.identity_run, List.map_map]
  refine List.map_congr_left fun l _ => Prod.ext rfl ?_
  simp only [Function.comp_apply, xsEntryProgram, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, ofFiniteDomain_run]
  rw [hx2]
  exact letterSlots_typed T hreaders D₀ hcount permMap Pd act κ hlo hunt hdual hmate _ _ _ _

end Program

end SymPlGH.Record.Direct
