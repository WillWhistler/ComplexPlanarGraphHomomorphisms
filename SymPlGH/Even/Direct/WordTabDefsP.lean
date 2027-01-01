module

public import SymPlGH.Even.Direct.WordTabPrograms
public import SymPlGH.Complexity.Structured.NaturalListSum

/-!
# The definitions of the word tables as a program

Lemmas 14.36 and 14.37 (the support fold as a program), for the definitions `tabDefs` of the
word tables (`WordTabDefs`), placed after the fibres of the readings.

* `tabDefsLenP`: the number of the definitions, the number of the nodes times the number of the keys of a node
  (`tabDefsLenP_run`); `lenWP_run_length`: the number of the readings of the word tables;
* `tabDefs_eq_flatMap`: the definitions by nodes and keys;
* `tabDefsProgram`: **the definitions of the word tables as a program** (`tabDefsProgram_run`), from a program of the decorated
  program, a program of the lifts of the class lookup and a program of the condition of the keys. The pieces of a key
  are read off finite tables of the key, the numbers of the keys of the children and the positions of the fibres of
  the readings, the fibres placed by the sums of the numbers of values of the earlier readings.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Summation (FramePiece FoldDefs FoldDef foldDefBits foldDefsBits framePieceBits
  frameDefBits)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (lengthProgram lengthProgram_run mapWithProgram mapWithProgram_run flatMapWithProgram flatMapWithProgram_run
  natMulProgram natMulProgram_run natProgram natProgram_run takeP takeP_run entProgram entProgram_run inProgram inProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (addP addP_run isNatProgram isNatProgram_run getDP getDP_run ltP ltP_run
  singleProgram singleProgram_run consP consP_run rangeOfProgram rangeOfProgram_run)
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The numbers of the definitions and of the readings -/

section Lengths

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {M : MoritaLines R laws} (VC : WordClasses T M) (nH nG : ℕ) {C : Type}
  {bits : BitEncoding C} (PTP : Program C DecoProgram bits decoProgramBits)

end Lengths

/-! ## The definitions by nodes and keys -/

section Flat

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {M : MoritaLines R laws} (VC : WordClasses T M) {G : Type} [Mul G] {nH nG : ℕ}
  (eH : H ≃ Fin nH) (eG : G ≃ Fin nG) (P : DecoProgram) (llift : ℕ → Bool → H → H)
  (ok : ℕ → Bool → H → G → Fin M.blocks → Bool) (left : G → R.Perms) {r : ℕ}
  (slots : List (Σ a : Fin R.letters, Fin (R.readerCount a))) (gs : List G)
  (slotVal : (Σ a : Fin R.letters, Fin (R.readerCount a)) → Fin r) (pairVal : G → Fin r) (L0 : ℕ)

/-- **The definitions of the word tables by nodes and keys**: for every node in order, the definitions of its keys in
the order of their numbers. -/
theorem tabDefs_eq_flatMap :
    tabDefs VC eH eG P llift ok left slots gs slotVal pairVal L0 =
      (List.range P.length).flatMap fun i => (List.finRange (tabWidth VC nH nG)).map fun k =>
        tabDef VC eH eG P llift ok left slots gs slotVal pairVal L0 i ((tabKeyEquiv VC eH eG).symm k).1
          ((tabKeyEquiv VC eH eG).symm k).2.1 ((tabKeyEquiv VC eH eG).symm k).2.2.1
          ((tabKeyEquiv VC eH eG).symm k).2.2.2.1 ((tabKeyEquiv VC eH eG).symm k).2.2.2.2 := by
  unfold tabDefs
  rw [List.ofFn_mul, List.flatMap_def, ← List.map_coe_finRange_eq_range, List.map_map, List.ofFn_eq_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  rw [List.ofFn_eq_map]
  refine List.map_congr_left fun j _ => ?_
  obtain ⟨j, hj⟩ := j
  have hW : 0 < tabWidth VC nH nG := Nat.lt_of_le_of_lt (Nat.zero_le _) hj
  have e₁ : ((i : ℕ) * tabWidth VC nH nG + j) / tabWidth VC nH nG = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt hj, Nat.zero_add]
  have e₂ : ((i : ℕ) * tabWidth VC nH nG + j) % tabWidth VC nH nG = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  simp only [e₁, e₂]

end Flat

/-! ## The pieces of the readings -/

section Pieces

variable {L : ExactFieldPresentation} {R : RecordDatum L} {G : Type} (P : DecoProgram) {r : ℕ}
  (slots : List (Σ a : Fin R.letters, Fin (R.readerCount a))) (gs : List G)
  (slotVal : (Σ a : Fin R.letters, Fin (R.readerCount a)) → Fin r) (pairVal : G → Fin r)

/-- **The piece of a start slot at a letter**: the fibre at the position of the value of the slot, after the values
of the earlier readings. -/
theorem readingPiece_tabReadings_letter {i : ℕ} (hi : i < P.length) {p : Letter × (ℕ × ℕ)}
    (hn : P.node i = .letter p) (b : Bool) {s : Σ a : Fin R.letters, Fin (R.readerCount a)} (hs : s ∈ slots) :
    readingPiece (tabReadings P slots gs slotVal pairVal) (3 * i + b.toNat) (slotVal s) =
      ([], [2 + (((tabReadings P slots gs slotVal pairVal).take (3 * i + b.toNat)).map fun lv => lv.2.length).sum +
        (slots.map slotVal).idxOf (slotVal s)]) := by
  have hb := Bool.toNat_le b
  have hlt : 3 * i + b.toNat < (tabReadings P slots gs slotVal pairVal).length := by
    rw [length_tabReadings]
    omega
  have hget : (tabReadings P slots gs slotVal pairVal).getD (3 * i + b.toNat) (0, []) =
      (3 * i + b.toNat, slots.map slotVal) := by
    rw [List.getD_eq_getElem _ _ hlt]
    exact getElem_tabReadings_letter P slots gs slotVal pairVal hi hn b
  unfold readingPiece
  rw [hget]
  simp only [List.mem_map_of_mem hs, ↓reduceIte, fibreIdx]

/-- **The piece of the value of a decoration**: the fibre at the position of the value, after the values of the
earlier readings. -/
theorem readingPiece_tabReadings_deco {i : ℕ} (hi : i < P.length) {h j : ℕ} (hn : P.node i = .deco h j) {v : G}
    (hv : v ∈ gs) :
    readingPiece (tabReadings P slots gs slotVal pairVal) (3 * i + 2) (pairVal v) =
      ([], [2 + (((tabReadings P slots gs slotVal pairVal).take (3 * i + 2)).map fun lv => lv.2.length).sum +
        (gs.map pairVal).idxOf (pairVal v)]) := by
  have hlt : 3 * i + 2 < (tabReadings P slots gs slotVal pairVal).length := by
    rw [length_tabReadings]
    omega
  have hget : (tabReadings P slots gs slotVal pairVal).getD (3 * i + 2) (0, []) = (3 * i + 2, gs.map pairVal) := by
    rw [List.getD_eq_getElem _ _ hlt]
    exact getElem_tabReadings_deco P slots gs slotVal pairVal hi hn
  unfold readingPiece
  rw [hget]
  simp only [List.mem_map_of_mem hv, ↓reduceIte, fibreIdx]

end Pieces

/-! ## The tables of the keys -/

section Tables

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {M : MoritaLines R laws} (VC : WordClasses T M) {G : Type} {nH nG : ℕ}
  (eH : H ≃ Fin nH) (eG : G ≃ Fin nG)

/-- The orientation of a key. -/
def tabKeyB (k : Fin (tabWidth VC nH nG)) : Bool := ((tabKeyEquiv VC eH eG).symm k).1

/-- The orientation of a key as a number. -/
def tabKeyOrient (k : Fin (tabWidth VC nH nG)) : ℕ := ((tabKeyEquiv VC eH eG).symm k).1.toNat

/-- The number of the lift of a key. -/
def tabKeyL (k : Fin (tabWidth VC nH nG)) : Fin nH := eH ((tabKeyEquiv VC eH eG).symm k).2.1

/-- The class condition of a key at the empty node, at the number of a left lift. -/
def tabEmptyTest (x : Fin nH × Fin (tabWidth VC nH nG)) : Bool :=
  decide (VC.classOf (eH.symm x.1) ((tabKeyEquiv VC eH eG).symm x.2).2.2.2.1 =
    some ((tabKeyEquiv VC eH eG).symm x.2).2.2.2.2)

/-- The number of the key of the first child of a concatenation, at a class at the cut. -/
def tabCatFirst (x : Fin (tabWidth VC nH nG) × Fin VC.classes) : ℕ :=
  tabKeyEquiv VC eH eG (((tabKeyEquiv VC eH eG).symm x.1).1, ((tabKeyEquiv VC eH eG).symm x.1).2.1,
    ((tabKeyEquiv VC eH eG).symm x.1).2.2.1, ((tabKeyEquiv VC eH eG).symm x.1).2.2.2.1, x.2)

/-- The number of the key of the second child of a concatenation, at the number of its lift and a class at the
cut. -/
def tabCatSecond (x : (Fin nH × Fin (tabWidth VC nH nG)) × Fin VC.classes) : ℕ :=
  tabKeyEquiv VC eH eG (((tabKeyEquiv VC eH eG).symm x.1.2).1, eH.symm x.1.1,
    ((tabKeyEquiv VC eH eG).symm x.1.2).2.2.1, (VC.rep x.2).2, ((tabKeyEquiv VC eH eG).symm x.1.2).2.2.2.2)

/-- The number of the key of the child of a dual. -/
def tabDualKey (k : Fin (tabWidth VC nH nG)) : ℕ :=
  tabKeyEquiv VC eH eG (!((tabKeyEquiv VC eH eG).symm k).1, ((tabKeyEquiv VC eH eG).symm k).2.1,
    ((tabKeyEquiv VC eH eG).symm k).2.2.1, ((tabKeyEquiv VC eH eG).symm k).2.2.2.1,
    ((tabKeyEquiv VC eH eG).symm k).2.2.2.2)

variable [Mul G] (left : G → R.Perms) {r : ℕ} (slots : List (Σ a : Fin R.letters, Fin (R.readerCount a)))
  (gs : List G) (slotVal : (Σ a : Fin R.letters, Fin (R.readerCount a)) → Fin r) (pairVal : G → Fin r)

/-- The positions of the values of the slots that the member of a key carries into its class, at the number of a
left lift. -/
def tabLetterIdx (x : Fin nH × Fin (tabWidth VC nH nG)) : List ℕ :=
  (slots.filter fun s => (M.leftOf [moveSlot (left ((tabKeyEquiv VC eH eG).symm x.2).2.2.1) s]
      ((tabKeyEquiv VC eH eG).symm x.2).2.2.2.1).bind (VC.classOf (eH.symm x.1)) =
        some ((tabKeyEquiv VC eH eG).symm x.2).2.2.2.2).map fun s => (slots.map slotVal).idxOf (slotVal s)

/-- The positions of the values of the decorations with the numbers of the keys of the child at the key times the
values. -/
def tabDecoIdx (k : Fin (tabWidth VC nH nG)) : List (ℕ × ℕ) :=
  gs.map fun v => ((gs.map pairVal).idxOf (pairVal v), (tabKeyEquiv VC eH eG (((tabKeyEquiv VC eH eG).symm k).1,
    ((tabKeyEquiv VC eH eG).symm k).2.1, ((tabKeyEquiv VC eH eG).symm k).2.2.1 * v,
    ((tabKeyEquiv VC eH eG).symm k).2.2.2.1, ((tabKeyEquiv VC eH eG).symm k).2.2.2.2) : ℕ))

end Tables

/-! ## The program -/

section Program

/-- The encoding of the number of a key at an address in a context. -/
abbrev tabKeyBits {C : Type} (W : ℕ) (bits : BitEncoding C) : BitEncoding (Fin W × (ℕ × C)) :=
  prodBitEncoding (finBitEncoding W) (prodBitEncoding NB bits)

section Bases

variable {L : ExactFieldPresentation} {R : RecordDatum L} {G : Type} {r : ℕ} (W : ℕ)
  (slots : List (Σ a : Fin R.letters, Fin (R.readerCount a))) (gs : List G)
  (slotVal : (Σ a : Fin R.letters, Fin (R.readerCount a)) → Fin r) (pairVal : G → Fin r) {C : Type}
  {bits : BitEncoding C} (PTP : Program C DecoProgram bits decoProgramBits) (L0P : Program C ℕ bits NB)

/-- **The position of the first fibre of a reading**: two plus the numbers of the values of the earlier readings of
the word tables. -/
def tabFibreBaseProgram (i : Program (Fin W × (ℕ × C)) ℕ (tabKeyBits W bits) NB) :
    Program (Fin W × (ℕ × C)) ℕ (tabKeyBits W bits) NB :=
  addP (natProgram 2) (naturalListSum.comp (mapWithProgram (takeP i ((rdsWP PTP slots gs slotVal pairVal).comp
    ((projectSecond _ _).comp (projectSecond _ _)))) (lengthProgram ((projectSecond _ _).comp (entProgram _)))))

/-- Running the fibre base program returns the fibre base. -/
theorem tabFibreBaseProgram_run (i : Program (Fin W × (ℕ × C)) ℕ (tabKeyBits W bits) NB) (k : Fin W) (a : ℕ) (x : C) :
    (tabFibreBaseProgram W slots gs slotVal pairVal PTP i).run (k, (a, x)) =
      2 + (((tabReadings (PTP.run x) slots gs slotVal pairVal).take (i.run (k, (a, x)))).map
        fun lv => lv.2.length).sum := by
  simp only [tabFibreBaseProgram, addP_run, natProgram_run, Program.comp_run, naturalListSum_run, mapWithProgram_run, takeP_run,
    rdsWP_run, projectSecond_run, lengthProgram_run, entProgram_run]

/-- **The index of the first key of a node** among the definitions: the base `L0` plus the node times the number of
the keys of a node. -/
def tabIdxBaseProgram (j : Program (Fin W × (ℕ × C)) ℕ (tabKeyBits W bits) NB) :
    Program (Fin W × (ℕ × C)) ℕ (tabKeyBits W bits) NB :=
  addP (L0P.comp ((projectSecond _ _).comp (projectSecond _ _))) (natMulProgram j (natProgram W))

/-- Running the program `tabIdxBaseProgram W L0P j` on `(k, (a, x))` returns `L0P.run x + j.run (k, (a,
x)) * W`. -/
theorem tabIdxBaseProgram_run (j : Program (Fin W × (ℕ × C)) ℕ (tabKeyBits W bits) NB) (k : Fin W) (a : ℕ) (x : C) :
    (tabIdxBaseProgram W L0P j).run (k, (a, x)) = L0P.run x + j.run (k, (a, x)) * W := by
  simp only [tabIdxBaseProgram, addP_run, Program.comp_run, projectSecond_run, natMulProgram_run, natProgram_run]

end Bases

section Branches

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {M : MoritaLines R laws} (VC : WordClasses T M) {G : Type} [Mul G] {nH nG : ℕ}
  (eH : H ≃ Fin nH) (eG : G ≃ Fin nG) {C : Type} {bits : BitEncoding C} (left : G → R.Perms) {r : ℕ}
  (slots : List (Σ a : Fin R.letters, Fin (R.readerCount a))) (gs : List G)
  (slotVal : (Σ a : Fin R.letters, Fin (R.readerCount a)) → Fin r) (pairVal : G → Fin r)
  (LL : Program (Fin (tabWidth VC nH nG) × (ℕ × C)) (Fin nH) (tabKeyBits (tabWidth VC nH nG) bits)
    (finBitEncoding nH))

/-- The pieces of a key at the empty node, at the number of its left lift. -/
def tabEmptyProgram : Program (Fin (tabWidth VC nH nG) × (ℕ × C)) (List FramePiece) (tabKeyBits (tabWidth VC nH nG) bits)
    frameDefBits :=
  ifProgram ((ofFiniteDomain _ BB (tabEmptyTest VC eH eG)).comp (LL.fanout (projectFirst _ _)))
    (constant _ frameDefBits [([], [0])]) (constant _ frameDefBits [])

omit [Mul G] in
/-- Running the program `tabEmptyProgram VC eH eG LL` on `(k, (a, x))` returns `if tabEmptyTest VC eH eG
(LL.run (k, (a, x)), k) then [([], [0])] else []`. -/
theorem tabEmptyProgram_run (k : Fin (tabWidth VC nH nG)) (a : ℕ) (x : C) :
    (tabEmptyProgram VC eH eG LL).run (k, (a, x)) =
      if tabEmptyTest VC eH eG (LL.run (k, (a, x)), k) then [([], [0])] else [] := by
  simp only [tabEmptyProgram, ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, ofFiniteDomain_run,
    constant_run]
  rfl

/-- The pieces of a key at a letter, at the number of its left lift, from the position of the first fibre of its
reading. -/
def tabLetterProgram (base : Program (Fin (tabWidth VC nH nG) × (ℕ × C)) ℕ (tabKeyBits (tabWidth VC nH nG) bits) NB) :
    Program (Fin (tabWidth VC nH nG) × (ℕ × C)) (List FramePiece) (tabKeyBits (tabWidth VC nH nG) bits)
      frameDefBits :=
  mapWithProgram ((ofFiniteDomain _ (listBitEncoding NB) (tabLetterIdx VC eH eG left slots slotVal)).comp
      (LL.fanout (projectFirst _ _)))
    ((constant _ (listBitEncoding NB) []).fanout (singleProgram (addP (inProgram base) (entProgram NB))))

omit [Mul G] in
/-- Running the table letter program returns the table letter indices. -/
theorem tabLetterProgram_run (base : Program (Fin (tabWidth VC nH nG) × (ℕ × C)) ℕ (tabKeyBits (tabWidth VC nH nG) bits) NB)
    (k : Fin (tabWidth VC nH nG)) (a : ℕ) (x : C) :
    (tabLetterProgram VC eH eG left slots slotVal LL base).run (k, (a, x)) =
      (tabLetterIdx VC eH eG left slots slotVal (LL.run (k, (a, x)), k)).map
        fun j => (([] : List ℕ), [base.run (k, (a, x)) + j]) := by
  simp only [tabLetterProgram, mapWithProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, ofFiniteDomain_run,
    constant_run, singleProgram_run, addP_run, inProgram_run, entProgram_run]

/-- The pieces of a key at a concatenation, from the number of the left lift of its first child and the indices of
the first keys of its children. -/
def tabCatProgram (base₁ base₂ : Program (Fin (tabWidth VC nH nG) × (ℕ × C)) ℕ (tabKeyBits (tabWidth VC nH nG) bits) NB) :
    Program (Fin (tabWidth VC nH nG) × (ℕ × C)) (List FramePiece) (tabKeyBits (tabWidth VC nH nG) bits)
      frameDefBits :=
  mapWithProgram (constant _ (listBitEncoding (finBitEncoding VC.classes)) (List.finRange VC.classes))
    ((constant _ (listBitEncoding NB) []).fanout
      (consP (addP (inProgram base₁) ((ofFiniteDomain _ NB (tabCatFirst VC eH eG)).comp
          ((inProgram (projectFirst _ _)).fanout (entProgram _))))
        (singleProgram (addP (inProgram base₂) ((ofFiniteDomain _ NB (tabCatSecond VC eH eG)).comp
          (((inProgram LL).fanout (inProgram (projectFirst _ _))).fanout (entProgram _)))))))

omit [Mul G] in
/-- Running the concatenation table program returns the concatenation table. -/
theorem tabCatProgram_run (base₁ base₂ : Program (Fin (tabWidth VC nH nG) × (ℕ × C)) ℕ
    (tabKeyBits (tabWidth VC nH nG) bits) NB) (k : Fin (tabWidth VC nH nG)) (a : ℕ) (x : C) :
    (tabCatProgram VC eH eG LL base₁ base₂).run (k, (a, x)) =
      (List.finRange VC.classes).map fun K' => (([] : List ℕ), [base₁.run (k, (a, x)) + tabCatFirst VC eH eG (k, K'),
        base₂.run (k, (a, x)) + tabCatSecond VC eH eG ((LL.run (k, (a, x)), k), K')]) := by
  simp only [tabCatProgram, mapWithProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, ofFiniteDomain_run,
    constant_run, singleProgram_run, consP_run, addP_run, inProgram_run, entProgram_run]

/-- The pieces of a key at a dual, from the index of the first key of its child. -/
def tabDualProgram (base : Program (Fin (tabWidth VC nH nG) × (ℕ × C)) ℕ (tabKeyBits (tabWidth VC nH nG) bits) NB) :
    Program (Fin (tabWidth VC nH nG) × (ℕ × C)) (List FramePiece) (tabKeyBits (tabWidth VC nH nG) bits)
      frameDefBits :=
  singleProgram ((constant _ (listBitEncoding NB) []).fanout
    (singleProgram (addP base ((ofFiniteDomain _ NB (tabDualKey VC eH eG)).comp (projectFirst _ _)))))

omit [Mul G] in
/-- Running the program `tabDualProgram VC eH eG base` on `(k, (a, x))` returns `[([], [base.run (k, (a,
x)) + tabDualKey VC eH eG k])]`. -/
theorem tabDualProgram_run (base : Program (Fin (tabWidth VC nH nG) × (ℕ × C)) ℕ (tabKeyBits (tabWidth VC nH nG) bits) NB)
    (k : Fin (tabWidth VC nH nG)) (a : ℕ) (x : C) :
    (tabDualProgram VC eH eG base).run (k, (a, x)) = [([], [base.run (k, (a, x)) + tabDualKey VC eH eG k])] := by
  simp only [tabDualProgram, singleProgram_run, Program.fanout_run, constant_run, addP_run, Program.comp_run,
    ofFiniteDomain_run, projectFirst_run]

/-- The pieces of a key at a decoration, from the position of the first fibre of its reading and the index of the
first key of its child. -/
def tabDecoProgram (fbase base : Program (Fin (tabWidth VC nH nG) × (ℕ × C)) ℕ (tabKeyBits (tabWidth VC nH nG) bits) NB) :
    Program (Fin (tabWidth VC nH nG) × (ℕ × C)) (List FramePiece) (tabKeyBits (tabWidth VC nH nG) bits)
      frameDefBits :=
  mapWithProgram ((ofFiniteDomain _ (listBitEncoding (prodBitEncoding NB NB)) (tabDecoIdx VC eH eG gs pairVal)).comp
      (projectFirst _ _))
    ((constant _ (listBitEncoding NB) []).fanout (consP (addP (inProgram fbase) ((projectFirst _ _).comp (entProgram _)))
      (singleProgram (addP (inProgram base) ((projectSecond _ _).comp (entProgram _))))))

/-- Running the decoration table program returns the decoration table. -/
theorem tabDecoProgram_run (fbase base : Program (Fin (tabWidth VC nH nG) × (ℕ × C)) ℕ
    (tabKeyBits (tabWidth VC nH nG) bits) NB) (k : Fin (tabWidth VC nH nG)) (a : ℕ) (x : C) :
    (tabDecoProgram VC eH eG gs pairVal fbase base).run (k, (a, x)) =
      (tabDecoIdx VC eH eG gs pairVal k).map fun v => (([] : List ℕ), [fbase.run (k, (a, x)) + v.1,
        base.run (k, (a, x)) + v.2]) := by
  simp only [tabDecoProgram, mapWithProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    ofFiniteDomain_run, constant_run, singleProgram_run, consP_run, addP_run, inProgram_run, entProgram_run]

end Branches

section Assembly

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {M : MoritaLines R laws} (VC : WordClasses T M) {G : Type} [Mul G] {nH nG : ℕ}
  (eH : H ≃ Fin nH) (eG : G ≃ Fin nG) {C : Type} {bits : BitEncoding C}
  (PTP : Program C DecoProgram bits decoProgramBits)
  (LLP : Program (((ℕ × Bool) × Fin nH) × C) (Fin nH)
    (prodBitEncoding (prodBitEncoding (prodBitEncoding NB BB) (finBitEncoding nH)) bits) (finBitEncoding nH))
  (OKP : Program ((ℕ × Fin (tabWidth VC nH nG)) × C) Bool
    (prodBitEncoding (prodBitEncoding NB (finBitEncoding (tabWidth VC nH nG))) bits) BB)
  (left : G → R.Perms) {r : ℕ} (slots : List (Σ a : Fin R.letters, Fin (R.readerCount a))) (gs : List G)
  (slotVal : (Σ a : Fin R.letters, Fin (R.readerCount a)) → Fin r) (pairVal : G → Fin r)
  (L0P : Program C ℕ bits NB)

/-- The number of the lift of the class lookup at a node and an orientation, from the lift of the key. -/
def tabLiftAtProgram (j : Program (Fin (tabWidth VC nH nG) × (ℕ × C)) ℕ (tabKeyBits (tabWidth VC nH nG) bits) NB)
    (b : Program (Fin (tabWidth VC nH nG) × (ℕ × C)) Bool (tabKeyBits (tabWidth VC nH nG) bits) BB) :
    Program (Fin (tabWidth VC nH nG) × (ℕ × C)) (Fin nH) (tabKeyBits (tabWidth VC nH nG) bits) (finBitEncoding nH) :=
  LLP.comp (((j.fanout b).fanout ((ofFiniteDomain _ _ (tabKeyL VC eH eG)).comp (projectFirst _ _))).fanout
    ((projectSecond _ _).comp (projectSecond _ _)))

omit [Mul G] in
/-- Running the program `tabLiftAtProgram VC eH eG LLP j b` on `(k, (a, x))` returns `LLP.run (((j.run (k,
(a, x)), b.run (k, (a, x))), tabKeyL VC eH eG k), x)`. -/
theorem tabLiftAtProgram_run (j : Program (Fin (tabWidth VC nH nG) × (ℕ × C)) ℕ (tabKeyBits (tabWidth VC nH nG) bits) NB)
    (b : Program (Fin (tabWidth VC nH nG) × (ℕ × C)) Bool (tabKeyBits (tabWidth VC nH nG) bits) BB)
    (k : Fin (tabWidth VC nH nG)) (a : ℕ) (x : C) :
    (tabLiftAtProgram VC eH eG LLP j b).run (k, (a, x)) =
      LLP.run (((j.run (k, (a, x)), b.run (k, (a, x))), tabKeyL VC eH eG k), x) := by
  simp only [tabLiftAtProgram, Program.comp_run, Program.fanout_run, ofFiniteDomain_run, projectFirst_run,
    projectSecond_run]

/-- **The pieces of a key at an address**, by the node at the address: read off the tables of the key, from the lifts
of the class lookup, the positions of the fibres of the readings and the indices of the keys of the children. -/
def tabPiecesProgram : Program (Fin (tabWidth VC nH nG) × (ℕ × C)) (List FramePiece) (tabKeyBits (tabWidth VC nH nG) bits)
    frameDefBits :=
  let addr : Program (Fin (tabWidth VC nH nG) × (ℕ × C)) ℕ (tabKeyBits (tabWidth VC nH nG) bits) NB :=
    (projectFirst _ _).comp (projectSecond _ _)
  let code : Program (Fin (tabWidth VC nH nG) × (ℕ × C)) (ℕ × ℕ × ℕ × ℕ × Bool)
      (tabKeyBits (tabWidth VC nH nG) bits) CompileProg.dCB :=
    CompileProg.decoCodeProgram.comp (getDP addr (PTP.comp ((projectSecond _ _).comp (projectSecond _ _))) .empty)
  let tag : Program (Fin (tabWidth VC nH nG) × (ℕ × C)) ℕ (tabKeyBits (tabWidth VC nH nG) bits) NB :=
    (projectFirst _ _).comp code
  let x₁ : Program (Fin (tabWidth VC nH nG) × (ℕ × C)) ℕ (tabKeyBits (tabWidth VC nH nG) bits) NB :=
    (projectFirst _ _).comp ((projectSecond _ _).comp code)
  let x₂ : Program (Fin (tabWidth VC nH nG) × (ℕ × C)) ℕ (tabKeyBits (tabWidth VC nH nG) bits) NB :=
    (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp code))
  let bP : Program (Fin (tabWidth VC nH nG) × (ℕ × C)) Bool (tabKeyBits (tabWidth VC nH nG) bits) BB :=
    (ofFiniteDomain _ BB (tabKeyB VC eH eG)).comp (projectFirst _ _)
  let j₁ := ifProgram bP x₂ x₁
  let j₂ := ifProgram bP x₁ x₂
  let noPieces := constant (tabKeyBits (tabWidth VC nH nG) bits) frameDefBits []
  ifProgram (isNatProgram tag 0) (tabEmptyProgram VC eH eG (tabLiftAtProgram VC eH eG LLP addr bP))
    (ifProgram (isNatProgram tag 1) (tabLetterProgram VC eH eG left slots slotVal (tabLiftAtProgram VC eH eG LLP addr bP)
        (tabFibreBaseProgram _ slots gs slotVal pairVal PTP
          (addP (natMulProgram (natProgram 3) addr) ((ofFiniteDomain _ NB (tabKeyOrient VC eH eG)).comp (projectFirst _ _)))))
      (ifProgram (isNatProgram tag 2)
        (ifProgram (ltP x₁ addr) (ifProgram (ltP x₂ addr) (tabCatProgram VC eH eG (tabLiftAtProgram VC eH eG LLP j₁ bP)
          (tabIdxBaseProgram _ L0P j₁) (tabIdxBaseProgram _ L0P j₂)) noPieces) noPieces)
        (ifProgram (isNatProgram tag 3) (ifProgram (ltP x₁ addr) (tabDualProgram VC eH eG (tabIdxBaseProgram _ L0P x₁)) noPieces)
          (ifProgram (isNatProgram tag 4) (ifProgram (ltP x₂ addr) (tabDecoProgram VC eH eG gs pairVal
            (tabFibreBaseProgram _ slots gs slotVal pairVal PTP (addP (natMulProgram (natProgram 3) addr) (natProgram 2)))
            (tabIdxBaseProgram _ L0P x₂)) noPieces) noPieces))))

/-- **The program computes the pieces of a key** at an address of the program, when the program of the lifts
computes the lifts of the class lookup at the addresses of the program and `L0P` computes `L0`. -/
theorem tabPiecesProgram_run (x : C) (llift : ℕ → Bool → H → H) (L0 : ℕ) (hL0 : L0P.run x = L0)
    (hLL : ∀ a < (PTP.run x).length, ∀ b l, LLP.run (((a, b), eH l), x) = eH (llift a b l))
    {a : ℕ} (ha : a < (PTP.run x).length) (k : Fin (tabWidth VC nH nG)) :
    (tabPiecesProgram VC eH eG PTP LLP left slots gs slotVal pairVal L0P).run (k, (a, x)) =
      tabPieces VC eH eG (PTP.run x) llift left slots gs slotVal pairVal L0 a ((tabKeyEquiv VC eH eG).symm k).1
        ((tabKeyEquiv VC eH eG).symm k).2.1 ((tabKeyEquiv VC eH eG).symm k).2.2.1
        ((tabKeyEquiv VC eH eG).symm k).2.2.2.1 ((tabKeyEquiv VC eH eG).symm k).2.2.2.2 := by
  have hnode : (PTP.run x).getD a .empty = (PTP.run x).node a := rfl
  simp only [tabPiecesProgram, ifProgram_run, isNatProgram_run, ltP_run, Program.comp_run, projectFirst_run, projectSecond_run,
    getDP_run, CompileProg.decoCodeProgram_run, ofFiniteDomain_run, constant_run, hnode, tabEmptyProgram_run,
    tabLetterProgram_run, tabCatProgram_run, tabDualProgram_run, tabDecoProgram_run, tabFibreBaseProgram_run, tabIdxBaseProgram_run, tabLiftAtProgram_run,
    addP_run, natMulProgram_run, natProgram_run, hL0]
  unfold tabPieces
  simp only [tabKeyB, tabKeyL, tabKeyOrient, tabEmptyTest, tabLetterIdx, tabCatFirst, tabCatSecond, tabDualKey,
    tabDecoIdx]
  cases hn : (PTP.run x).node a with
  | empty =>
      simp only [decoNodeCode, ↓reduceIte, hLL a ha, Equiv.symm_apply_apply, decide_eq_true_eq]
  | letter p =>
      obtain ⟨⟨y₁, o⟩, ⟨y₂, y₃⟩⟩ := p
      simp only [decoNodeCode, hLL a ha, Equiv.symm_apply_apply, List.map_map, Nat.one_ne_zero, ↓reduceIte,
        decide_false, decide_true, Bool.false_eq_true]
      refine List.map_congr_left fun s hs => ?_
      rw [Function.comp_apply, readingPiece_tabReadings_letter (PTP.run x) slots gs slotVal pairVal ha hn _
        (List.mem_of_mem_filter hs)]
  | cat il ir =>
      simp only [decoNodeCode]
      by_cases h₁ : il < a <;> by_cases h₂ : ir < a <;> simp only [h₁, h₂, decide_true, decide_false, ↓reduceIte,
        and_true, and_false, Bool.false_eq_true, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
      by_cases hb : ((tabKeyEquiv VC eH eG).symm k).1 = true
      · simp only [hb, ↓reduceIte, hLL ir (h₂.trans ha), Equiv.symm_apply_apply, tabIdx]
      · simp only [Bool.not_eq_true] at hb
        simp only [hb, Bool.false_eq_true, ↓reduceIte, hLL il (h₁.trans ha), Equiv.symm_apply_apply, tabIdx]
  | dual j =>
      simp only [decoNodeCode]
      by_cases h₁ : j < a <;> simp only [h₁, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true,
        OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff, tabIdx]
  | deco h j =>
      simp only [decoNodeCode]
      by_cases h₁ : j < a <;> simp only [h₁, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true,
        OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff]
      rw [List.map_map]
      refine List.map_congr_left fun v hv => ?_
      rw [Function.comp_apply, readingPiece_tabReadings_deco (PTP.run x) slots gs slotVal pairVal ha hn hv]
      simp only [tabIdx, List.cons_append, List.nil_append]

/-- **The definition of the table of a key at an address**: its pieces when the condition holds. -/
def tabDefProgram : Program (Fin (tabWidth VC nH nG) × (ℕ × C)) (FoldDef r) (tabKeyBits (tabWidth VC nH nG) bits)
    (foldDefBits r) :=
  (ifProgram (OKP.comp ((((projectFirst _ _).comp (projectSecond _ _)).fanout (projectFirst _ _)).fanout
      ((projectSecond _ _).comp (projectSecond _ _))))
    (tabPiecesProgram VC eH eG PTP LLP left slots gs slotVal pairVal L0P) (constant _ frameDefBits [])).fanout
    (constant _ _ none)

/-- Running the table definition program returns the table definition. -/
theorem tabDefProgram_run (k : Fin (tabWidth VC nH nG)) (a : ℕ) (x : C) :
    (tabDefProgram VC eH eG PTP LLP OKP left slots gs slotVal pairVal L0P).run (k, (a, x)) =
      (if OKP.run ((a, k), x) then (tabPiecesProgram VC eH eG PTP LLP left slots gs slotVal pairVal L0P).run (k, (a, x))
        else [], none) := by
  simp only [tabDefProgram, Program.fanout_run, ifProgram_run, Program.comp_run, projectFirst_run, projectSecond_run,
    constant_run]
  rfl

/-- **The definitions of the word tables as a program**: for every address of the program and every number of a
key, the definition of the table of the key. -/
def tabDefsProgram : Program C (FoldDefs r) bits (foldDefsBits r) :=
  flatMapWithProgram ((rangeOfProgram decoNodeBits).comp PTP)
    (mapWithProgram (constant _ (listBitEncoding (finBitEncoding (tabWidth VC nH nG))) (List.finRange (tabWidth VC nH nG)))
      (tabDefProgram VC eH eG PTP LLP OKP left slots gs slotVal pairVal L0P))

/-- **The program computes the definitions of the word tables** (`tabDefs`), when `L0P` computes `L0`, the program
of the lifts computes the lifts of the class lookup and the program of the condition computes the condition, at the
addresses of the program. -/
theorem tabDefsProgram_run (x : C) (llift : ℕ → Bool → H → H) (ok : ℕ → Bool → H → G → Fin M.blocks → Bool) (L0 : ℕ)
    (hL0 : L0P.run x = L0)
    (hLL : ∀ a < (PTP.run x).length, ∀ b l, LLP.run (((a, b), eH l), x) = eH (llift a b l))
    (hOK : ∀ a < (PTP.run x).length, ∀ k, OKP.run ((a, k), x) = ok a ((tabKeyEquiv VC eH eG).symm k).1
      ((tabKeyEquiv VC eH eG).symm k).2.1 ((tabKeyEquiv VC eH eG).symm k).2.2.1
      ((tabKeyEquiv VC eH eG).symm k).2.2.2.1) :
    (tabDefsProgram VC eH eG PTP LLP OKP left slots gs slotVal pairVal L0P).run x =
      tabDefs VC eH eG (PTP.run x) llift ok left slots gs slotVal pairVal L0 := by
  rw [tabDefs_eq_flatMap, tabDefsProgram, flatMapWithProgram_run, Program.comp_run, rangeOfProgram_run]
  refine List.flatMap_congr fun a ha => ?_
  rw [List.mem_range] at ha
  rw [mapWithProgram_run, constant_run]
  refine List.map_congr_left fun k _ => ?_
  rw [tabDefProgram_run, hOK a ha k, tabPiecesProgram_run VC eH eG PTP LLP left slots gs slotVal pairVal L0P x llift L0 hL0 hLL
    ha k]
  rfl

end Assembly

end Program

end SymPlGH.Record.Direct
