module

public import SymPlGH.Paper.Section14RecordProgramRotTables
public import SymPlGH.Paper.Section14RecordProgramScan
public import SymPlGH.Complexity.Structured.FixedFiniteValueTable

/-!
# The wire carried by a rotation at the route, by machines (proof of Lemma 14.23)

The letter of the current of a vacuum and the vacuum of a current are fixed finite tables with a default
(`foldVacLetter_of_not_mem`, `foldVacuumOf_of_not_mem`). The table of the transport across the spelled string of a
word is the left fold of the tables of its letters (`wordTableP`), and the wire carried by a rotation is read off the
table (`rotWireT`, `rotWire_eq_rotWireT`), so it is computed by a machine (`rotWireP`) from the word, or from its
table (`rotWireTP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14RecordKit

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Paper.WireSystemRoute SymPlGH.Decision.Even.Exist SymPlGH.Decision.Even.Open
  SymPlGH.Paper.Section14Record SymPlGH.Complexity SymPlGH.Complexity.Structured
  SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run natMulProgram natMulProgram_run mapWithProgram mapWithProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run addP addP_run ltP ltP_run)

/-! ## Finite tables with a default -/

section Tab

theorem fixedTable_run {Key Value : Type} [BEq Key] [LawfulBEq Key] (eK : BitEncoding Key) (eV : BitEncoding Value)
    (keys : List Key) (f : Key → Value) (dflt : Value) (hf : ∀ k, k ∉ keys → f k = dflt) (k : Key) :
    (fixedFiniteValueTableProgram eK eV keys f dflt).run k = f k := by
  by_cases h : k ∈ keys
  · exact fixedFiniteValueTableProgram_mem eK eV keys f dflt k h
  · rw [fixedFiniteValueTableProgram_run, List.getElem?_eq_none (by simp [List.idxOf_eq_length h]), hf k h]
    rfl

end Tab

/-! ## The letters and the vacua -/

section Vacua

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {E : EvenTableLetters D DL DR C} {St : Bool → Type} {Cat : Type} [∀ s, Fintype (St s)] [Fintype Cat]
  (I : EvenTableInputs E St Cat)

/-- The numbers of the vacua of the two banks. -/
def vacKeys (_I : EvenTableInputs E St Cat) : List ℕ :=
  [false, true].flatMap fun s => (Finset.univ : Finset (TableBank DL DR s)).toList.map fun M =>
    TableLabel.number (.vacuum s M : TableLabel (TableBank DL DR) St Cat)

theorem foldVacLetter_of_not_mem {ω : ℕ} (h : ω ∉ vacKeys I) : I.foldVacLetter ω = 0 := by
  unfold EvenTableInputs.foldVacLetter
  split
  · next s M hM =>
      exfalso
      apply h
      unfold EvenTableInputs.tableLabelAt at hM
      split at hM
      · next hx =>
          have e := hx.choose_spec
          rw [Option.some.injEq] at hM
          rw [hM] at e
          simp only [vacKeys, List.mem_flatMap, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
          exact ⟨s, by cases s <;> simp, M, e⟩
      · cases hM
  · rfl

theorem foldVacuumOf_of_not_mem {N : ℕ} (h : N ∉ E.bankLetterList) : I.foldVacuumOf N = I.hostPassLabel := by
  unfold EvenTableInputs.foldVacuumOf EvenTableLetters.bankAt
  rw [dif_neg]
  rintro ⟨p, hp⟩
  exact h (E.mem_bankLetterList.2 ⟨p.1, p.2, hp⟩)

end Vacua

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q}
  {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
      D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
    {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)]
    [DecidableEq (ClassVariant D DL DR C)]

/-- The letter of the current of a vacuum, by a machine. -/
def vacLetterProgram : Program ℕ ℕ NB NB :=
  fixedFiniteValueTableProgram NB NB (vacKeys (routeTableInputs X)) (routeExtraction X).vacLetter 0

theorem vacLetterProgram_run (ω : ℕ) : (vacLetterProgram X).run ω = (routeExtraction X).vacLetter ω :=
  fixedTable_run NB NB _ _ 0 (fun _ h => foldVacLetter_of_not_mem (routeTableInputs X) h) ω

/-- The vacuum of a current, by a machine. -/
def vacuumOfP : Program ℕ ℕ NB NB :=
  fixedFiniteValueTableProgram NB NB (routeLetters X).bankLetterList (routeExtraction X).vacuumOf
    (routeTableInputs X).hostPassLabel

theorem vacuumOfP_run (N : ℕ) : (vacuumOfP X).run N = (routeExtraction X).vacuumOf N :=
  fixedTable_run NB NB _ _ _ (fun _ h => foldVacuumOf_of_not_mem (routeTableInputs X) h) N

/-! ## The table of a word -/

/-- The letters below the bound of the whole letters. -/
def letterKeys : List Letter := (List.range (routeBlocks X).nb).flatMap fun a => [(a, false), (a, true)]

/-- The table of a whole letter, by a machine. -/
def letterTableP : Program Letter (List ℕ) (prodBitEncoding NB BB) LNB :=
  fixedFiniteValueTableProgram (prodBitEncoding NB BB) LNB (letterKeys X) (letterTable X) (idTransTable X)

theorem letterTableP_run (a : Letter) : (letterTableP X).run a = letterTable X a := by
  refine fixedTable_run _ _ _ _ _ (fun k hk => ?_) a
  rcases k with ⟨c, o⟩
  refine letterTable_of_ge X _ ?_
  by_contra hc
  apply hk
  simp only [letterKeys, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_singleton, Prod.mk.injEq,
    List.not_mem_nil, or_false]
  exact ⟨c, by omega, by cases o <;> simp⟩

/-- One step of the fold of the tables: the table of a letter after the table so far, clamped at the bound. -/
def tableStepP : Program (List ℕ × Letter) (List ℕ) (prodBitEncoding LNB (prodBitEncoding NB BB)) LNB :=
  let eE := prodBitEncoding NB (prodBitEncoding LNB (prodBitEncoding NB BB))
  let Tg : Program (ℕ × (List ℕ × Letter)) (List ℕ) eE LNB := (projectFirst LNB _).comp (projectSecond NB _)
  let m : Program (ℕ × (List ℕ × Letter)) ℕ eE NB := projectFirst NB _
  let g : Program (ℕ × (List ℕ × Letter)) ℕ eE NB := ifProgram (ltP m (lengthProgram Tg)) (getDP m Tg 0) m
  mapWithProgram ((letterTableP X).comp (projectSecond LNB _))
    (ifProgram (SymPlGH.Evaluation.Odd.Record.EvenProg.leP g (natProgram (transBound X))) g (natProgram (transBound X)))

theorem tableStepP_run (Tb : List ℕ) (a : Letter) :
    (tableStepP X).run (Tb, a) = (letterTable X a).map fun m => min (Tb.getD m m) (transBound X) := by
  simp only [tableStepP, mapWithProgram_run, Program.comp_run, Function.comp_apply, projectSecond_run,
    letterTableP_run]
  refine List.map_congr_left fun m _ => ?_
  simp only [ifProgram_run, SymPlGH.Evaluation.Odd.Record.EvenProg.leP_run, ltP_run, lengthProgram_run, getDP_run,
    Program.comp_run, Function.comp_apply, projectFirst_run, projectSecond_run, natProgram_run]
  have hg : (if decide (m < Tb.length) = true then Tb.getD m 0 else m) = Tb.getD m m := by
    by_cases h : m < Tb.length
    · simp [h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
    · simp [h, List.getD_eq_getElem?_getD, List.getElem?_eq_none_iff.2 (show Tb.length ≤ m by omega)]
  rw [hg]
  split
  · next h => exact (min_eq_left (of_decide_eq_true h)).symm
  · next h => exact (min_eq_right (Nat.le_of_lt (Nat.lt_of_not_le (fun h' => h (decide_eq_true h'))))).symm

/-- The bound of the size of a table. -/
def tableSizeBound : ℕ := 2 * (transBound X * (transBound X + 1) + 1)

theorem tableStepP_size (Tb : List ℕ) (a : Letter) :
    LNB.size ((tableStepP X).run (Tb, a)) ≤ max (LNB.size Tb) (tableSizeBound X) := by
  rw [tableStepP_run]
  refine le_trans ?_ (le_max_right _ _)
  have h := listBitEncoding_size_le natBitEncoding ((letterTable X a).map fun m => min (Tb.getD m m) (transBound X))
    (transBound X) fun v hv => by
      simp only [List.mem_map] at hv
      obtain ⟨m, -, rfl⟩ := hv
      exact (SymPlGH.Paper.Section14Record.natSize_le_self _).trans (min_le_right _ _)
  rw [List.length_map, letterTable, length_wordTransTable] at h
  exact h

theorem stateAfter_tableStepP : ∀ Q : Word, stateAfter (tableStepP X).run (idTransTable X) Q = wordTable X Q := by
  intro Q
  induction Q using List.reverseRecOn with
  | nil => rfl
  | append_singleton Q a ih =>
      rw [stateAfter, List.foldl_append, List.foldl_cons, List.foldl_nil]
      change (tableStepP X).run (stateAfter (tableStepP X).run (idTransTable X) Q, a) = _
      rw [ih, tableStepP_run, wordTable_snoc]
      refine List.map_congr_left fun m hm => ?_
      have hm' := wordTransTable_lt X _ m hm
      rw [wordTable, wordTransTable_getD X _ hm']
      exact min_eq_left (trW_lt X _ hm').le

/-- **The table of the transport across the spelled string of a word, by a machine.** -/
def wordTableP : Program Word (List ℕ) wordBits LNB :=
  getDP (lengthProgram (Program.identity wordBits))
    (prefixStatesP (Program.identity wordBits) (constant _ LNB (idTransTable X)) (tableStepP X) (tableSizeBound X) [])
    (idTransTable X)

theorem wordTableP_run (Q : Word) : (wordTableP X).run Q = wordTable X Q := by
  rw [wordTableP, getDP_run, prefixStatesP_run _ _ _ _ _ (tableStepP_size X)]
  simp only [lengthProgram_run, Program.identity_run, id, constant_run]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  simp [List.take_length, stateAfter_tableStepP]

/-! ## The wire carried by a rotation -/

/-- **The wire carried by a rotation, read off the table of the word.** -/
def rotWireT (s : Bool) (Tb : List ℕ) (b : ℕ) : ℕ :=
  bankBlock s ((routeExtraction X).vacuumOf
    (if (routeExtraction X).vacLetter (b / 4 / 2) < transBound X then
      Tb.getD ((routeExtraction X).vacLetter (b / 4 / 2)) ((routeExtraction X).vacLetter (b / 4 / 2))
    else (routeExtraction X).vacLetter (b / 4 / 2)))

/-- **The wire carried by a rotation depends on the word only through its table.** -/
theorem rotWire_eq_rotWireT (s : Bool) (Q : Word) (b : ℕ) : rotWire X s Q b = rotWireT X s (wordTable X Q) b := by
  rw [rotWire, rotWireT, routeExtraction_transported, trW_eq_table]
  rfl

/-- The table entry of a number, the number itself off the table. -/
def tabGetP {J : Type} {eJ : BitEncoding J} (Tb : Program J (List ℕ) eJ LNB) (M : Program J ℕ eJ NB) :
    Program J ℕ eJ NB :=
  ifProgram (ltP M (lengthProgram Tb)) (getDP M Tb 0) M

@[simp] theorem tabGetP_run {J : Type} {eJ : BitEncoding J} (Tb : Program J (List ℕ) eJ LNB) (M : Program J ℕ eJ NB)
    (j : J) : (tabGetP Tb M).run j = (Tb.run j).getD (M.run j) (M.run j) := by
  simp only [tabGetP, ifProgram_run, ltP_run, lengthProgram_run, getDP_run]
  by_cases h : M.run j < (Tb.run j).length
  · simp [h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  · simp [h, List.getD_eq_getElem?_getD, List.getElem?_eq_none_iff.2 (show (Tb.run j).length ≤ M.run j by omega)]

/-- The bank wire type of a vacuum of a side. -/
def bankBlockP {J : Type} {eJ : BitEncoding J} (s : Program J Bool eJ BB) (ω : Program J ℕ eJ NB) :
    Program J ℕ eJ NB :=
  addP (natMulProgram (natProgram 4) (addP (natMulProgram (natProgram 2) ω) (ifProgram s (natProgram 1) (natProgram 0)))) (natProgram 2)

@[simp] theorem bankBlockP_run {J : Type} {eJ : BitEncoding J} (s : Program J Bool eJ BB) (ω : Program J ℕ eJ NB)
    (j : J) : (bankBlockP s ω).run j = bankBlock (s.run j) (ω.run j) := by
  simp only [bankBlockP, addP_run, natMulProgram_run, natProgram_run, ifProgram_run, bankBlock]
  cases s.run j <;> rfl

/-- The vacuum letter of a bank wire, read with the input. -/
def vacLetterOfP {J : Type} {eJ : BitEncoding J} (b : Program J ℕ eJ NB) : Program J ℕ eJ NB :=
  (vacLetterProgram X).comp (divTwo.comp (divTwo.comp (divTwo.comp b)))

@[simp] theorem vacLetterOfP_run {J : Type} {eJ : BitEncoding J} (b : Program J ℕ eJ NB) (j : J) :
    (vacLetterOfP X b).run j = (routeExtraction X).vacLetter (b.run j / 4 / 2) := by
  simp only [vacLetterOfP, Program.comp_run, Function.comp_apply, divTwo_run, vacLetterProgram_run]
  congr 1; omega

/-- **The wire carried by a rotation from the table of the word, by a machine.** -/
def rotWireTP : Program (Bool × List ℕ × ℕ) ℕ (prodBitEncoding BB (prodBitEncoding LNB NB)) NB :=
  let s : Program (Bool × List ℕ × ℕ) Bool _ BB := projectFirst BB _
  let Tb : Program (Bool × List ℕ × ℕ) (List ℕ) _ LNB := (projectFirst LNB NB).comp (projectSecond BB _)
  let b : Program (Bool × List ℕ × ℕ) ℕ _ NB := (projectSecond LNB NB).comp (projectSecond BB _)
  let M := vacLetterOfP X b
  bankBlockP s ((vacuumOfP X).comp (ifProgram (ltP M (natProgram (transBound X))) (tabGetP Tb M) M))

theorem rotWireTP_run (s : Bool) (Tb : List ℕ) (b : ℕ) : (rotWireTP X).run (s, Tb, b) = rotWireT X s Tb b := by
  simp only [rotWireTP, bankBlockP_run, Program.comp_run, Function.comp_apply, ifProgram_run, ltP_run, natProgram_run,
    tabGetP_run, vacLetterOfP_run, vacuumOfP_run, projectFirst_run, projectSecond_run, rotWireT]
  congr 2
  split_ifs <;> simp_all

/-- **The wire carried by a rotation across a word, by a machine.** -/
def rotWireP : Program (Bool × Word × ℕ) ℕ (prodBitEncoding BB (prodBitEncoding wordBits NB)) NB :=
  (rotWireTP X).comp ((projectFirst BB _).fanout (((wordTableP X).comp ((projectFirst wordBits NB).comp
    (projectSecond BB _))).fanout ((projectSecond wordBits NB).comp (projectSecond BB _))))

theorem rotWireP_run (s : Bool) (Q : Word) (b : ℕ) : (rotWireP X).run (s, Q, b) = rotWire X s Q b := by
  simp only [rotWireP, Program.comp_run, Function.comp_apply, Program.fanout_run, projectFirst_run,
    projectSecond_run, wordTableP_run, rotWireTP_run, rotWire_eq_rotWireT]

/-! ## The scalar of a rotation -/

/-- The scale of the transport from the current `M` to the current `N`: `σ_M σ_N⁻¹` on the bank of `M`, one off the
banks. -/
def scalePair (M N : ℕ) : (routeLetters X).K.Kˣ :=
  match (routeLetters X).bankAt M with
  | some ⟨s, _⟩ => (routeLetters X).strandScale s M * ((routeLetters X).strandScale s N)⁻¹
  | none => 1

theorem transportScaleOf_eq (W : Word) (M : ℕ) :
    (routeLetters X).transportScaleOf W M = scalePair X M (trW (routeLetters X).letterTr W M) := rfl

theorem scalePair_self (M : ℕ) : scalePair X M M = 1 := by
  unfold scalePair
  split <;> simp

/-- The current of the vacuum of a bank wire and its transport read off a table. -/
def pairOf (Tb : List ℕ) (b : ℕ) : ℕ × ℕ :=
  ((routeExtraction X).vacLetter (b / 4 / 2),
    if (routeExtraction X).vacLetter (b / 4 / 2) < transBound X then
      Tb.getD ((routeExtraction X).vacLetter (b / 4 / 2)) ((routeExtraction X).vacLetter (b / 4 / 2))
    else (routeExtraction X).vacLetter (b / 4 / 2))

theorem rotScaleOf_eq (Q : Word) (b : ℕ) :
    rotScaleOf X Q b = ((scalePair X (pairOf X (wordTable X Q) b).1 (pairOf X (wordTable X Q) b).2 :
      (routeLetters X).K.Kˣ) : (routeLetters X).K.K) := by
  have h2 : (pairOf X (wordTable X Q) b).2 =
      trW (routeLetters X).letterTr (expandW (routeBlocks X).wl Q) ((routeExtraction X).vacLetter (b / 4 / 2)) := by
    rw [trW_eq_table]; rfl
  rw [h2]
  unfold rotScaleOf
  split
  · next h =>
      rw [h]; simp only [trW]
      rw [show (pairOf X (wordTable X Q) b).1 = (routeExtraction X).vacLetter (b / 4 / 2) from rfl, scalePair_self]
      rfl
  · rfl

/-- **The index of the scalar of a rotation, read off the currents and their transports.** -/
def rotConstT (oR oL : Option (ℕ × ℕ)) : ℕ :=
  rotPairIdx X (oR.elim 1 fun p => ((scalePair X p.1 p.2 : (routeLetters X).K.Kˣ) : (routeLetters X).K.K))
    (oL.elim 1 fun p => ((scalePair X p.1 p.2 : (routeLetters X).K.Kˣ) : (routeLetters X).K.K))

theorem rotConst_eq_rotConstT (R L : Option ℕ) (Q : Word) :
    rotConst X R L Q = rotConstT X (R.map (pairOf X (wordTable X Q))) (L.map (pairOf X (wordTable X Q))) := by
  unfold rotConst rotConstT
  congr 1
  · cases R <;> simp [rotScaleOf_eq]
  · cases L <;> simp [rotScaleOf_eq]

/-- The currents that the letters of the vacua take, and zero. -/
def currentKeys : List ℕ := 0 :: (routeLetters X).bankLetterList

theorem vacLetter_mem (ω : ℕ) : (routeExtraction X).vacLetter ω ∈ currentKeys X := by
  change (routeTableInputs X).foldVacLetter ω ∈ _
  unfold EvenTableInputs.foldVacLetter
  split
  · next s M _ => exact List.mem_cons_of_mem _ ((routeLetters X).mem_bankLetterList.2 ⟨s, M, rfl⟩)
  · exact List.mem_cons_self

theorem pairOf_mem (b : ℕ) (Q : Word) :
    (pairOf X (wordTable X Q) b).1 ∈ currentKeys X ∧ (pairOf X (wordTable X Q) b).2 ∈ currentKeys X := by
  refine ⟨vacLetter_mem X _, ?_⟩
  have h2 : (pairOf X (wordTable X Q) b).2 =
      trW (routeLetters X).letterTr (expandW (routeBlocks X).wl Q) ((routeExtraction X).vacLetter (b / 4 / 2)) := by
    rw [trW_eq_table]; rfl
  rw [h2]
  rcases List.mem_cons.1 (vacLetter_mem X (b / 4 / 2)) with h | h
  · by_cases h0 : (0 : ℕ) ∈ (routeLetters X).bankLetterList
    · rw [h]; exact List.mem_cons_of_mem _ (trW_mem X _ h0)
    · rw [h, trW_fix X _ h0]; exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (trW_mem X _ h)

/-- The keys of the table of the scalars of rotations. -/
def rotConstKeys : List (Option (ℕ × ℕ) × Option (ℕ × ℕ)) :=
  let opts : List (Option (ℕ × ℕ)) :=
    none :: ((currentKeys X).flatMap fun M => (currentKeys X).map fun N => some (M, N))
  opts.flatMap fun a => opts.map fun c => (a, c)

/-- The encoding of an optional pair of numbers. -/
abbrev optPairBits : BitEncoding (Option (ℕ × ℕ)) := optionBitEncoding (prodBitEncoding NB NB)

/-- The pair of a bank wire read off a table, by a machine. -/
def pairOfP {J : Type} {eJ : BitEncoding J} (Tb : Program J (List ℕ) eJ LNB) (b : Program J ℕ eJ NB) :
    Program J (ℕ × ℕ) eJ (prodBitEncoding NB NB) :=
  let M := vacLetterOfP X b
  M.fanout (ifProgram (ltP M (natProgram (transBound X))) (tabGetP Tb M) M)

theorem pairOfP_run {J : Type} {eJ : BitEncoding J} (Tb : Program J (List ℕ) eJ LNB) (b : Program J ℕ eJ NB)
    (j : J) : (pairOfP X Tb b).run j = pairOf X (Tb.run j) (b.run j) := by
  simp only [pairOfP, Program.fanout_run, vacLetterOfP_run, ifProgram_run, ltP_run, natProgram_run, tabGetP_run, pairOf]
  congr 1
  split_ifs <;> simp_all

/-- **The index of the scalar of a rotation across a word, by a machine.** -/
def rotConstP : Program (Option ℕ × Option ℕ × Word) ℕ (prodBitEncoding optNB (prodBitEncoding optNB wordBits)) NB :=
  let eI := prodBitEncoding optNB (prodBitEncoding optNB wordBits)
  let Tb : Program (Option ℕ × Option ℕ × Word) (List ℕ) eI LNB :=
    (wordTableP X).comp ((projectSecond optNB wordBits).comp (projectSecond optNB _))
  let optPair (o : Program (Option ℕ × Option ℕ × Word) (Option ℕ) eI optNB) :
      Program (Option ℕ × Option ℕ × Word) (Option (ℕ × ℕ)) eI optPairBits :=
    SymPlGH.Evaluation.Odd.Record.EvenProg.optMapProgram o Tb (pairOfP X (projectSecond NB LNB) (projectFirst NB LNB))
      0 (0, 0)
  (fixedFiniteValueTableProgram (prodBitEncoding optPairBits optPairBits) NB (rotConstKeys X)
    (fun k => rotConstT X k.1 k.2) 0).comp
    ((optPair (projectFirst optNB _)).fanout (optPair ((projectFirst optNB wordBits).comp (projectSecond optNB _))))

theorem rotConstP_run (R L : Option ℕ) (Q : Word) : (rotConstP X).run (R, L, Q) = rotConst X R L Q := by
  rw [rotConst_eq_rotConstT]
  simp only [rotConstP, Program.comp_run, Function.comp_apply, Program.fanout_run, projectFirst_run,
    projectSecond_run, SymPlGH.Evaluation.Odd.Record.EvenProg.optMapProgram_run, wordTableP_run, pairOfP_run]
  refine fixedFiniteValueTableProgram_mem _ _ _ _ _ _ ?_
  have hk : ∀ o : Option ℕ, o.map (pairOf X (wordTable X Q)) ∈
      (none :: ((currentKeys X).flatMap fun M => (currentKeys X).map fun N => some (M, N)) : List (Option (ℕ × ℕ))) := by
    intro o
    cases o with
    | none => exact List.mem_cons_self
    | some b =>
        obtain ⟨h1, h2⟩ := pairOf_mem X b Q
        refine List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨_, h1, List.mem_map.2 ⟨_, h2, rfl⟩⟩)
  simp only [rotConstKeys]
  exact List.mem_flatMap.2 ⟨_, hk R, List.mem_map.2 ⟨_, hk L, rfl⟩⟩

end Route

end SymPlGH.Paper.Section14RecordKit
