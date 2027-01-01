module

public import SymPlGH.Even.Direct.WordTabOkP
public import SymPlGH.Even.Direct.Replay.ReplayLiveStarts

/-!
# The labels of the readings of the word tables as a program

Lemmas 14.36 and 14.37: the query program of the support fold reads the labels of the readings
of the word tables (`tabLab`) at a tuple: at a letter the code of the start slot of its letter at the typed reading,
at a decoration the code of the value of its group word.

* `queryW`: **the labels of the readings of the word tables as a program** (`queryW_run`), from programs of the
  datum letters of the typed letters, of the start numbers of the labels at their untyped letters at the tuple and of
  the values of the group words at the tuple;
* `startNum`, `startNumProgram`: the start number of a label, the code of the tuple at the variable of its first start
  mark (`marksSlot_nil`: the slot of the marks without turn tuple);
* `startFits`, `guardStarts`, `fitStartNumProgram`: the starts at the letters fitting the start of their label, `0` at the
  others, and their start numbers as a program (`guardStarts_start_fitStartNumP`);
* `pvTupleProgram`: the values of the group words at the leaves read at the tuple, as pairs (`pvTupleProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run natPairP natPairP_run
  lookupDP lookupDP_run find?_map_eq_lookup)
open SymPlGH.Evaluation.Odd.Record.EvenProg (isNatProgram isNatProgram_run getDP getDP_run subP subP_run addP addP_run andBP
  andBP_run ltP ltP_run notP notP_run)
open PlanarCounting.Statement (ExactFieldPresentation)

/-- The encoding of a label in a context with a tuple. -/
abbrev labelTupleBits {C : Type} (bits : BitEncoding C) (q : ℕ) : BitEncoding ((C × ℕ) × List (Fin q)) :=
  prodBitEncoding (prodBitEncoding bits NB) (listBitEncoding (finBitEncoding q))

/-! ## The program -/

section Query

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {φ : H →* MulAut RT.Perms} {C : Type} {bits : BitEncoding C} {q r : ℕ}
  (PP PTP : Program C DecoProgram bits decoProgramBits)
  (LTP : Program Letter (Fin RT.letters) (prodBitEncoding NB BB) (finBitEncoding RT.letters))
  (SNP : Program (((C × (ℕ × ℕ)) × Fin R₀.letters) × List (Fin q)) ℕ
    (prodBitEncoding (prodBitEncoding (prodBitEncoding bits (prodBitEncoding NB NB)) (finBitEncoding R₀.letters))
      (listBitEncoding (finBitEncoding q))) NB)
  {eA : BitEncoding (RT.Perms × H)} (PVP : Program ((C × ℕ) × List (Fin q)) (RT.Perms × H) (labelTupleBits bits q) eA)
  (untyped : Fin RT.letters → Fin R₀.letters)
  (slotValW : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) → Fin r) (ι : RT.Perms × H ≃ RT.Perms ⋊[φ] H)
  (pairValW : RT.Perms ⋊[φ] H → Fin r) (dflt : Fin r)

/-- The codes of the slots of a datum letter, in the order of the slots. -/
def letterSlotCodes (a : Fin RT.letters) : List (Fin r) :=
  (List.finRange (RT.readerCount a)).map fun j => slotValW ⟨a, j⟩

/-- **The labels of the readings of the word tables as a program** (`tabLab`): at the reading `3 i + k` of a letter
node, `k < 2`, the code of the slot of the start number of the label of the letter, taken in the slots of the datum
letter of the letter in the orientation `k = 1`; at the reading `3 i + 2` of a decoration node, the code of the value
of the group word of the decoration read off the untyped program; `dflt` elsewhere. -/
def queryW : Program ((C × ℕ) × List (Fin q)) (Fin r) (labelTupleBits bits q) (finBitEncoding r) :=
  let xP : Program ((C × ℕ) × List (Fin q)) C (labelTupleBits bits q) bits := (projectFirst _ _).comp (projectFirst _ _)
  let ℓP : Program ((C × ℕ) × List (Fin q)) ℕ (labelTupleBits bits q) NB := (projectSecond _ _).comp (projectFirst _ _)
  let zsP : Program ((C × ℕ) × List (Fin q)) (List (Fin q)) (labelTupleBits bits q)
      (listBitEncoding (finBitEncoding q)) :=
    projectSecond _ _
  let kP := natModProgram ℓP 3
  let code : Program ((C × ℕ) × List (Fin q)) (ℕ × ℕ × ℕ × ℕ × Bool) (labelTupleBits bits q) CompileProg.dCB :=
    CompileProg.decoCodeProgram.comp (getDP (natDivProgram ℓP 3) (PTP.comp xP) .empty)
  let tag : Program ((C × ℕ) × List (Fin q)) ℕ (labelTupleBits bits q) NB := (projectFirst _ _).comp code
  let c₁ : Program ((C × ℕ) × List (Fin q)) ℕ (labelTupleBits bits q) NB :=
    (projectFirst _ _).comp ((projectSecond _ _).comp code)
  let c₂ : Program ((C × ℕ) × List (Fin q)) ℕ (labelTupleBits bits q) NB :=
    (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp code))
  let c₃ : Program ((C × ℕ) × List (Fin q)) ℕ (labelTupleBits bits q) NB :=
    (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp code)))
  let o : Program ((C × ℕ) × List (Fin q)) Bool (labelTupleBits bits q) BB :=
    (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp code)))
  let aP : Program ((C × ℕ) × List (Fin q)) (Fin RT.letters) (labelTupleBits bits q) (finBitEncoding RT.letters) :=
    LTP.comp (c₁.fanout (ifProgram (isNatProgram kP 1) o (notP o)))
  let uP : Program ((C × ℕ) × List (Fin q)) (Fin R₀.letters) (labelTupleBits bits q) (finBitEncoding R₀.letters) :=
    (ofFiniteDomain _ (finBitEncoding R₀.letters) untyped).comp aP
  let nP : Program ((C × ℕ) × List (Fin q)) ℕ (labelTupleBits bits q) NB :=
    (projectSecond NB NB).comp (naturalDivMod.comp ((SNP.comp (((xP.fanout (c₂.fanout c₃)).fanout uP).fanout
      zsP)).fanout ((ofFiniteDomain _ NB R₀.readerCount).comp uP)))
  let letterV : Program ((C × ℕ) × List (Fin q)) (Fin r) (labelTupleBits bits q) (finBitEncoding r) :=
    getDP nP ((ofFiniteDomain _ (listBitEncoding (finBitEncoding r)) (letterSlotCodes slotValW)).comp aP) dflt
  let dcode : Program ((C × ℕ) × List (Fin q)) (ℕ × ℕ × ℕ × ℕ × Bool) (labelTupleBits bits q) CompileProg.dCB :=
    CompileProg.decoCodeProgram.comp (getDP (natDivProgram (subP c₁ (natProgram 1)) (Fintype.card H)) (PP.comp xP) .empty)
  let gP : Program ((C × ℕ) × List (Fin q)) ℕ (labelTupleBits bits q) NB :=
    ifProgram (isNatProgram ((projectFirst _ _).comp dcode) 4) ((projectFirst _ _).comp ((projectSecond _ _).comp dcode)) (natProgram 0)
  let decoV : Program ((C × ℕ) × List (Fin q)) (Fin r) (labelTupleBits bits q) (finBitEncoding r) :=
    (ofFiniteDomain eA (finBitEncoding r) fun y => pairValW (ι y)).comp (PVP.comp ((xP.fanout gP).fanout zsP))
  ifProgram (andBP (isNatProgram tag 1) (ltP kP (natProgram 2))) letterV
    (ifProgram (andBP (isNatProgram tag 4) (isNatProgram kP 2)) decoV (constant _ _ dflt))

end Query

/-! ## The run of the program -/

section Run

/-- The code at a position of the codes of the slots of a datum letter: the code of the slot at the position. -/
theorem getD_letterSlotCodes {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {r : ℕ}
    (slotValW : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) → Fin r) (untyped : Fin RT.letters → Fin R₀.letters)
    (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a) (dflt : Fin r) (a : Fin RT.letters)
    (s : Fin (R₀.readerCount (untyped a))) {n : ℕ} (hn : (s : ℕ) = n) :
    (letterSlotCodes slotValW a).getD n dflt = slotValW ⟨a, Fin.cast (hcount a) s⟩ := by
  subst hn
  have hlt : (s : ℕ) < RT.readerCount a := by
    rw [← hcount a]
    exact s.isLt
  unfold letterSlotCodes
  rw [List.getD_eq_getElem _ _ (by simpa using hlt), List.getElem_map, List.getElem_finRange]
  rfl

/-- The untyped decoration of a typed address, read off the code of the node. -/
theorem decoOfAddr_eq_code (H : Type) [Group H] [Fintype H] (P : DecoProgram) (k : ℕ) :
    decoOfAddr H P k = if (decoNodeCode (P.getD ((k - 1) / Fintype.card H) .empty)).1 = 4 then
      (decoNodeCode (P.getD ((k - 1) / Fintype.card H) .empty)).2.1 else 0 := by
  unfold decoOfAddr
  change _ = if (decoNodeCode (P.node ((k - 1) / Fintype.card H))).1 = 4 then
    (decoNodeCode (P.node ((k - 1) / Fintype.card H))).2.1 else 0
  cases P.node ((k - 1) / Fintype.card H) <;> rfl

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K}
  {act : H → RT.Perms → RT.Perms} {readers : Fin R₀.letters → ℕ}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a} {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))}
  (hτ : SlotTwist T A act readers hreaders τ) (P : DecoProgram) (untyped : Fin RT.letters → Fin R₀.letters)
  (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a) (κ : ℕ → H) {N q : ℕ}
  (D₀ : (Fin N → Fin q) → DecoReading R₀) (pv : (Fin N → Fin q) → ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H)

/-- **The start slot of a letter at the typed reading**: the datum letter of the letter in the orientation, and the
start of its label at the untyped reading in the slots of its untyped letter. -/
theorem typedRd_startSlot_letterAt (z : Fin N → Fin q) (y : ℕ) (o : Bool) (lab : ℕ × ℕ) (b : Bool) :
    (typedRd loT hτ P untyped hcount κ D₀ pv z).startSlot (letterAt ((y, o), lab) b) =
      ⟨loT (y, if b then o else !o),
        Fin.cast (hcount _) ((D₀ z).start lab (untyped (loT (y, if b then o else !o))))⟩ := by
  cases b <;> rfl

/-- **The program computes the labels of the readings of the word tables** (`tabLab`) at a tuple, with the typed
reading, when the programs compute the datum letters of the letters, the start numbers of the labels whose remainders
are the starts of the untyped reading, and the values of the group words. -/
theorem queryW_run {C : Type} {bits : BitEncoding C} {r : ℕ} (PP PTP : Program C DecoProgram bits decoProgramBits)
    (LTP : Program Letter (Fin RT.letters) (prodBitEncoding NB BB) (finBitEncoding RT.letters))
    (SNP : Program (((C × (ℕ × ℕ)) × Fin R₀.letters) × List (Fin q)) ℕ
      (prodBitEncoding (prodBitEncoding (prodBitEncoding bits (prodBitEncoding NB NB)) (finBitEncoding R₀.letters))
        (listBitEncoding (finBitEncoding q))) NB)
    {eA : BitEncoding (RT.Perms × H)} (PVP : Program ((C × ℕ) × List (Fin q)) (RT.Perms × H) (labelTupleBits bits q) eA)
    (slotValW : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) → Fin r)
    (ι : RT.Perms × H ≃ RT.Perms ⋊[actHom hτ.act hτ.mul] H) (pairValW : RT.Perms ⋊[actHom hτ.act hτ.mul] H → Fin r)
    (dflt : Fin r) (x : C) (z : Fin N → Fin q) (hPP : PP.run x = P) (hLT : ∀ y, LTP.run y = loT y)
    (hSN : ∀ lab a, ((D₀ z).start lab a : ℕ) = SNP.run (((x, lab), a), List.ofFn z) % R₀.readerCount a)
    (hPV : ∀ g, PVP.run ((x, g), List.ofFn z) = ι.symm (pv z g)) (ℓ : ℕ) :
    (queryW PP PTP LTP SNP PVP untyped slotValW ι pairValW dflt).run ((x, ℓ), List.ofFn z) =
      tabLab (PTP.run x) slotValW pairValW (typedRd loT hτ P untyped hcount κ D₀ pv)
        (fun h' z => pv z (decoOfAddr H P h')) dflt ℓ z := by
  have hnode : (PTP.run x).getD (ℓ / 3) .empty = (PTP.run x).node (ℓ / 3) := rfl
  simp only [queryW, ifProgram_run, andBP_run, isNatProgram_run, ltP_run, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, getDP_run, CompileProg.decoCodeProgram_run, natDivProgram_run, natModProgram_run,
    natProgram_run, constant_run, ofFiniteDomain_run, notP_run, naturalDivMod_run, subP_run, hnode, hLT, hPV, hPP,
    Equiv.apply_symm_apply]
  unfold tabLab
  cases hn : (PTP.run x).node (ℓ / 3) with
  | empty => simp [decoNodeCode]
  | letter p =>
      obtain ⟨⟨y₁, o⟩, ⟨y₂, y₃⟩⟩ := p
      by_cases hk : ℓ % 3 < 2
      · simp only [decoNodeCode, hk, decide_true, Bool.true_and, ↓reduceIte, typedRd_startSlot_letterAt]
        exact getD_letterSlotCodes slotValW untyped hcount dflt _ _ (hSN _ _)
      · simp [decoNodeCode, hk]
  | cat il ir => simp [decoNodeCode]
  | dual j => simp [decoNodeCode]
  | deco h j =>
      by_cases hk : ℓ % 3 = 2
      · simp only [decoNodeCode, hk, decide_true, Bool.true_and, ↓reduceIte, decoOfAddr_eq_code, Nat.reduceEqDiff,
          decide_false, Bool.false_and, Bool.false_eq_true]
        split_ifs <;> simp_all
      · simp [decoNodeCode, hk]

end Run

/-! ## The start numbers of the labels at a tuple -/

section Starts

variable {d : ℕ}

/-- **The start number of a label at a tuple**: the code of the tuple at the variable of the first start mark of the
label, `0` without a mark. -/
def startNum (marks : List ((ℕ × ℕ) × ℕ)) (y : List (Fin d)) (lab : ℕ × ℕ) : ℕ :=
  match marks.find? (fun s => s.1 == lab) with
  | some s => slotVal y s.2
  | none => 0

/-- **The slot of a label of the marks without a turn tuple is its start number.** -/
theorem marksSlot_nil {L : ExactFieldPresentation} {R : RecordDatum L} (X : CompressedExpansion R.signature)
    (ws : WordProgram) (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
    (mk : StartMarks) (c : CExpr R.signature) (y : List (Fin d)) (lab : ℕ × ℕ) :
    marksSlot X ws letterCup mk c y [] lab = startNum mk.1 y lab := by
  unfold marksSlot startNum
  cases mk.1.find? (fun s => s.1 == lab) with
  | some s => rfl
  | none =>
      cases mk.2.find? (fun s => s.1 == lab) with
      | some s => simp [slotVal]
      | none => rfl

/-- **The start of a label at the reading of the starts without a turn tuple** is the remainder of its start number
by the number of the slots of the letter. -/
theorem startsReading_start_nil {L : ExactFieldPresentation} {R : RecordDatum L}
    (X : CompressedExpansion R.signature) (ws : WordProgram)
    (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
    (hpos : ∀ a, 0 < R.readerCount a) (mk : StartMarks) (c : CExpr R.signature) (y : List (Fin d))
    (decoVal : ℕ → R.Perms) (lab : ℕ × ℕ) (a : Fin R.letters) :
    ((startsReading X ws letterCup hpos mk c y [] decoVal).start lab a : ℕ) =
      startNum mk.1 y lab % R.readerCount a := by
  change marksSlot X ws letterCup mk c y [] lab % R.readerCount a = _
  rw [marksSlot_nil]

variable {C : Type} {bits : BitEncoding C} {q : ℕ}
  (MKP : Program C (List ((ℕ × ℕ) × ℕ)) bits (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB)))
  (CDP : Program (C × List (Fin q)) (List (Fin d)) (prodBitEncoding bits (listBitEncoding (finBitEncoding q)))
    (listBitEncoding (finBitEncoding d)))

/-- **The start numbers of the labels at a tuple as a program** (`startNum`), from the start marks of the context
and the codes of the tuple: the first mark of the label is looked up by the pairing of the label. -/
def startNumProgram : Program ((C × (ℕ × ℕ)) × List (Fin q)) ℕ
    (prodBitEncoding (prodBitEncoding bits (prodBitEncoding NB NB)) (listBitEncoding (finBitEncoding q))) NB :=
  let xP : Program ((C × (ℕ × ℕ)) × List (Fin q)) C
      (prodBitEncoding (prodBitEncoding bits (prodBitEncoding NB NB)) (listBitEncoding (finBitEncoding q))) bits :=
    (projectFirst _ _).comp (projectFirst _ _)
  let labP : Program ((C × (ℕ × ℕ)) × List (Fin q)) (ℕ × ℕ)
      (prodBitEncoding (prodBitEncoding bits (prodBitEncoding NB NB)) (listBitEncoding (finBitEncoding q)))
      (prodBitEncoding NB NB) :=
    (projectSecond _ _).comp (projectFirst _ _)
  let zsP : Program ((C × (ℕ × ℕ)) × List (Fin q)) (List (Fin q))
      (prodBitEncoding (prodBitEncoding bits (prodBitEncoding NB NB)) (listBitEncoding (finBitEncoding q)))
      (listBitEncoding (finBitEncoding q)) :=
    projectSecond _ _
  let entryP : Program (((ℕ × ℕ) × ℕ) × ((C × (ℕ × ℕ)) × List (Fin q))) (ℕ × ℕ)
      (prodBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB)
        (prodBitEncoding (prodBitEncoding bits (prodBitEncoding NB NB)) (listBitEncoding (finBitEncoding q))))
      (prodBitEncoding NB NB) :=
    (natPairP ((projectFirst _ _).comp ((projectFirst _ _).comp (entProgram _)))
      ((projectSecond _ _).comp ((projectFirst _ _).comp (entProgram _)))).fanout
      (addP ((projectSecond _ _).comp (entProgram _)) (natProgram 1))
  let rP := lookupDP (natPairP ((projectFirst _ _).comp labP) ((projectSecond _ _).comp labP))
    (mapWithProgram (MKP.comp xP) entryP) (natProgram 0)
  let valsProgram := mapWithProgram (CDP.comp (xP.fanout zsP)) ((ofFiniteDomain (finBitEncoding d) NB Fin.val).comp (entProgram _))
  ifProgram (isNatProgram rP 0) (natProgram 0) (getDP (subP rP (natProgram 1)) valsProgram 0)

/-- Running the program `startNumProgram MKP CDP` on `((x, lab), zs)` returns `startNum (MKP.run x)
(CDP.run (x, zs)) lab`. -/
theorem startNumProgram_run (x : C) (lab : ℕ × ℕ) (zs : List (Fin q)) :
    (startNumProgram MKP CDP).run ((x, lab), zs) = startNum (MKP.run x) (CDP.run (x, zs)) lab := by
  simp only [startNumProgram, ifProgram_run, isNatProgram_run, lookupDP_run, mapWithProgram_run, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, natPairP_run, addP_run, natProgram_run, entProgram_run, getDP_run, subP_run,
    ofFiniteDomain_run]
  rw [← find?_map_eq_lookup (fun s : (ℕ × ℕ) × ℕ => Nat.pair s.1.1 s.1.2) (fun s => s.2 + 1)]
  have hpred : (fun s : (ℕ × ℕ) × ℕ => decide (Nat.pair s.1.1 s.1.2 = Nat.pair lab.1 lab.2)) =
      fun s => s.1 == lab := by
    funext s
    rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq, Nat.pair_eq_pair, Prod.ext_iff]
  rw [hpred]
  unfold startNum
  cases (MKP.run x).find? (fun s => s.1 == lab) with
  | none => simp
  | some s => simp [slotVal, List.getD_eq_getElem?_getD, List.getElem?_map]

/-- **The program computes the starts of the reading of the starts** at the codes of the tuple, as remainders. -/
theorem startsReading_start_startNumP {L : ExactFieldPresentation} {R : RecordDatum L}
    (X : CompressedExpansion R.signature) (ws : WordProgram)
    (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
    (hpos : ∀ a, 0 < R.readerCount a) (mk : StartMarks) (c : CExpr R.signature) (decoVal : ℕ → R.Perms) (x : C)
    (hMK : MKP.run x = mk.1) (zs : List (Fin q)) (lab : ℕ × ℕ) (a : Fin R.letters) :
    ((startsReading X ws letterCup hpos mk c (CDP.run (x, zs)) [] decoVal).start lab a : ℕ) =
      (startNumProgram MKP CDP).run ((x, lab), zs) % R.readerCount a := by
  rw [startsReading_start_nil, startNumProgram_run, hMK]

end Starts

/-! ## The starts guarded by the readers of the start letters -/

section Guard

variable {n : ℕ} {H : Type} [Group H] (rc : Fin n → ℕ)

/-- **A letter fits the start of a label**: the first mark of the label names a variable read by a letter among the
offsets, and the letter reads as many slots as that letter. -/
def startFits (offs : List (Option (Fin n) × H)) (marks : List ((ℕ × ℕ) × ℕ)) (lab : ℕ × ℕ) (a : Fin n) : Bool :=
  match marks.find? (fun s => s.1 == lab) with
  | some s =>
      match (offs.getD s.2 (none, 1)).1 with
      | some a' => rc a == rc a'
      | none => false
  | none => false

/-- **A letter fitting the start of a label** has a first mark of the label whose variable is read by a letter with as
many slots. -/
theorem startFits_true {offs : List (Option (Fin n) × H)} {marks : List ((ℕ × ℕ) × ℕ)} {lab : ℕ × ℕ} {a : Fin n}
    (h : startFits rc offs marks lab a = true) :
    ∃ s a' π, marks.find? (fun s => s.1 == lab) = some s ∧ offs[s.2]? = some (some a', π) ∧ rc a = rc a' := by
  unfold startFits at h
  split at h
  · rename_i s hs
    split at h
    · rename_i a' ha'
      refine ⟨s, a', (offs.getD s.2 (none, 1)).2, hs, ?_, beq_iff_eq.mp h⟩
      rw [List.getD_eq_getElem?_getD] at ha' ⊢
      cases ho : offs[s.2]? with
      | none => rw [ho] at ha'; cases ha'
      | some o =>
          rw [ho] at ha'
          simp only [Option.getD_some] at ha' ⊢
          rw [← ha']
    · cases h
  · cases h

/-- **The starts guarded by a test**: the start of a label at a letter where the test holds, the slot `0` elsewhere. -/
def guardStarts {L : ExactFieldPresentation} {R : RecordDatum L} (D : DecoReading R)
    (g : ℕ × ℕ → Fin R.letters → Bool) (hpos : ∀ a, 0 < R.readerCount a) : DecoReading R where
  lo := D.lo
  start lab a := if g lab a then D.start lab a else ⟨0, hpos a⟩
  decoVal := D.decoVal

/-- The guarded start of a label, in closed form. -/
theorem guardStarts_start_val {L : ExactFieldPresentation} {R : RecordDatum L} (D : DecoReading R)
    (g : ℕ × ℕ → Fin R.letters → Bool) (hpos : ∀ a, 0 < R.readerCount a) (lab : ℕ × ℕ) (a : Fin R.letters) :
    ((guardStarts D g hpos).start lab a : ℕ) = if g lab a then (D.start lab a : ℕ) else 0 := by
  show ((if g lab a then D.start lab a else ⟨0, hpos a⟩ : Fin (R.readerCount a)) : ℕ) = _
  split_ifs <;> rfl

variable [Fintype H] {C : Type} {bits : BitEncoding C} {q d : ℕ}
  (MKP : Program C (List ((ℕ × ℕ) × ℕ)) bits (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB)))
  (OFP : Program C (List (Option (Fin n) × H)) bits (offsetListBits n H))
  (CDP : Program (C × List (Fin q)) (List (Fin d)) (prodBitEncoding bits (listBitEncoding (finBitEncoding q)))
    (listBitEncoding (finBitEncoding d)))

/-- **Whether a letter fits the start of a label, as a program** (`startFits`). -/
def startFitsProgram : Program ((C × (ℕ × ℕ)) × Fin n) Bool
    (prodBitEncoding (prodBitEncoding bits (prodBitEncoding NB NB)) (finBitEncoding n)) BB :=
  let I := prodBitEncoding (prodBitEncoding bits (prodBitEncoding NB NB)) (finBitEncoding n)
  let xP : Program ((C × (ℕ × ℕ)) × Fin n) C I bits := (projectFirst _ _).comp (projectFirst _ _)
  let labP : Program ((C × (ℕ × ℕ)) × Fin n) (ℕ × ℕ) I (prodBitEncoding NB NB) :=
    (projectSecond _ _).comp (projectFirst _ _)
  let aP : Program ((C × (ℕ × ℕ)) × Fin n) (Fin n) I (finBitEncoding n) := projectSecond _ _
  let entryP : Program (((ℕ × ℕ) × ℕ) × ((C × (ℕ × ℕ)) × Fin n)) (ℕ × ℕ)
      (prodBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB) I) (prodBitEncoding NB NB) :=
    (natPairP ((projectFirst _ _).comp ((projectFirst _ _).comp (entProgram _)))
      ((projectSecond _ _).comp ((projectFirst _ _).comp (entProgram _)))).fanout
      (addP ((projectSecond _ _).comp (entProgram _)) (natProgram 1))
  let rP := lookupDP (natPairP ((projectFirst _ _).comp labP) ((projectSecond _ _).comp labP))
    (mapWithProgram (MKP.comp xP) entryP) (natProgram 0)
  let oP := getDP (subP rP (natProgram 1)) (OFP.comp xP) (none, 1)
  let testP := (ofFiniteDomain (prodBitEncoding (offsetBits n H) (finBitEncoding n)) BB
    fun p : (Option (Fin n) × H) × Fin n => match p.1.1 with
      | some a' => rc p.2 == rc a'
      | none => false).comp (oP.fanout aP)
  andBP (notP (isNatProgram rP 0)) testP

/-- Running the program `startFitsProgram rc MKP OFP` on `((x, lab), a)` returns `startFits rc (OFP.run x)
(MKP.run x) lab a`. -/
theorem startFitsProgram_run (x : C) (lab : ℕ × ℕ) (a : Fin n) :
    (startFitsProgram rc MKP OFP).run ((x, lab), a) = startFits rc (OFP.run x) (MKP.run x) lab a := by
  simp only [startFitsProgram, andBP_run, notP_run, isNatProgram_run, lookupDP_run, mapWithProgram_run, Program.comp_run,
    Program.fanout_run, projectFirst_run, projectSecond_run, natPairP_run, addP_run, natProgram_run, entProgram_run, getDP_run,
    subP_run, ofFiniteDomain_run]
  rw [← find?_map_eq_lookup (fun s : (ℕ × ℕ) × ℕ => Nat.pair s.1.1 s.1.2) (fun s => s.2 + 1)]
  have hpred : (fun s : (ℕ × ℕ) × ℕ => decide (Nat.pair s.1.1 s.1.2 = Nat.pair lab.1 lab.2)) =
      fun s => s.1 == lab := by
    funext s
    rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq, Nat.pair_eq_pair, Prod.ext_iff]
  rw [hpred]
  unfold startFits
  cases (MKP.run x).find? (fun s => s.1 == lab) with
  | none => simp
  | some s => simp

/-- **The start number of a label at a letter that fits its start, `0` at the others, as a program.** -/
def fitStartNumProgram : Program (((C × (ℕ × ℕ)) × Fin n) × List (Fin q)) ℕ
    (prodBitEncoding (prodBitEncoding (prodBitEncoding bits (prodBitEncoding NB NB)) (finBitEncoding n))
      (listBitEncoding (finBitEncoding q))) NB :=
  ifProgram ((startFitsProgram rc MKP OFP).comp (projectFirst _ _)) ((startNumProgram MKP CDP).comp
    (((projectFirst _ _).comp (projectFirst _ _)).fanout (projectSecond _ _))) (natProgram 0)

/-- **The program computes the guarded starts of the reading of the starts** at the codes of the tuple, as
remainders. -/
theorem guardStarts_start_fitStartNumP {L : ExactFieldPresentation} {R : RecordDatum L}
    (X : CompressedExpansion R.signature) (ws : WordProgram)
    (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
    (OFP : Program C (List (Option (Fin R.letters) × H)) bits (offsetListBits R.letters H))
    (hpos : ∀ a, 0 < R.readerCount a) (mk : StartMarks) (c : CExpr R.signature) (decoVal : ℕ → R.Perms) (x : C)
    (hMK : MKP.run x = mk.1) (zs : List (Fin q)) (lab : ℕ × ℕ) (a : Fin R.letters) :
    ((guardStarts (startsReading X ws letterCup hpos mk c (CDP.run (x, zs)) [] decoVal)
        (startFits R.readerCount (OFP.run x) mk.1) hpos).start lab a : ℕ) =
      (fitStartNumProgram R.readerCount MKP OFP CDP).run (((x, lab), a), zs) % R.readerCount a := by
  rw [guardStarts_start_val]
  simp only [fitStartNumProgram, ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    natProgram_run, startFitsProgram_run, hMK]
  split_ifs
  · exact startsReading_start_startNumP MKP CDP X ws letterCup hpos mk c decoVal x hMK zs lab a
  · simp

end Guard

/-! ## The values of the group words at a tuple -/

section PairVals

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (act : H → RT.Perms → RT.Perms) {C : Type} {bits : BitEncoding C} {q : ℕ}
  (LVP : Program (C × List (Fin q)) (List (RT.Perms × H)) (prodBitEncoding bits (listBitEncoding (finBitEncoding q)))
    (listBitEncoding (tdPairBits RT H)))
  (WP : Program C (List GroupWordNode) bits (listBitEncoding EvenProg.gwBits))

/-- **The values of the group words at the leaves of a tuple, as pairs, as a program**: the value of the group word
at the leaves read off the list of the leaves of the tuple. -/
def pvTupleProgram : Program ((C × ℕ) × List (Fin q)) (RT.Perms × H) (labelTupleBits bits q) (tdPairBits RT H) :=
  let xP : Program ((C × ℕ) × List (Fin q)) C (labelTupleBits bits q) bits := (projectFirst _ _).comp (projectFirst _ _)
  let zsP : Program ((C × ℕ) × List (Fin q)) (List (Fin q)) (labelTupleBits bits q)
      (listBitEncoding (finBitEncoding q)) :=
    projectSecond _ _
  getDP ((projectSecond _ _).comp (projectFirst _ _))
    ((pairValsProgram act).comp ((LVP.comp (xP.fanout zsP)).fanout (WP.comp xP))) (1, 1)

/-- Running the pair value tuple program returns the pair value. -/
theorem pvTupleProgram_run (x : C) (g : ℕ) (zs : List (Fin q)) :
    (pvTupleProgram act LVP WP).run ((x, g), zs) =
      (pairValuesFrom act (fun j => (LVP.run (x, zs)).getD j (1, 1)) [] (WP.run x)).getD g (1, 1) := by
  simp only [pvTupleProgram, getDP_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    pairValsProgram_run]

/-- **The program reads the value of the group word in the twisted product**, as the pair of its parts. -/
theorem pvTupleProgram_run_pairValue {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))}
    (hact : ∀ t g, τ t * RT.slotSigma g = RT.slotSigma (act t g) * τ t) (hmul : ∀ t u, τ (t * u) = τ t * τ u)
    (x : C) (g : ℕ) (zs : List (Fin q)) :
    (pvTupleProgram act LVP WP).run ((x, g), zs) =
      SemidirectProduct.equivProd (pairValue hact hmul (WP.run x) (fun j => (LVP.run (x, zs)).getD j (1, 1)) g) := by
  rw [pvTupleProgram_run, pairValuesFrom_getD hact hmul]
  rfl

end PairVals

end SymPlGH.Record.Direct
