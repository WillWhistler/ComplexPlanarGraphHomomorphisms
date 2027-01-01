module

public import SymPlGH.Paper.Section14PlusFoldLabelsCodes
public import SymPlGH.Paper.Section14PlusFoldSlpEval
public import SymPlGH.Paper.Section14PlusFoldLabelsVal

/-!
# The query of the maps of the fold on `Inv` (Lemma 14.36)

The maps on `Inv` of the fold of Lemma 14.36 are read at a tuple by a program: from the codes of the tuple
(`routeCodesProgram`), the values of the leaves at the codes, the sequence of the multiplications of Lemma 14.47 run
on them in the twisted product (`slpEvalP`), the list of the value on the global slots and the global slot of the image
of the start or the slot of the key.

* `finListCodeP`, `finListCodeP_run`: the code of a tuple of at most `K` values, as a program on the lists;
* `plusAtomVal`, `plusAtomVal_eq`: **the value at one pair computed from the codes**, the values of the leaves and the
  sequence of the multiplications, is the image at the pair on `Inv`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.MovingNames SymPlGH.Paper.Decorations SymPlGH.Evaluation.Summation
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

/-! ## The code of a tuple of at most `K` values -/

section ListCode

variable {d K r : ℕ} (hd : 0 < d) (hK : d ^ K ≤ r)

include hd hK in
theorem finListCode_bound {m : ℕ} (hm : m ≤ K) : d ^ m ≤ r := le_trans (Nat.pow_le_pow_right hd hm) hK

/-- The code of a list of at most `K` values, `0` at the longer lists. -/
def finListCodeK (l : List (Fin d)) : Fin r :=
  if h : l.length ≤ K then finTupleCode (finListCode_bound hd hK h) (fun i => l.get i)
  else ⟨0, lt_of_lt_of_le (Nat.pow_pos hd) hK⟩

/-- The lists of at most `K` values. -/
def finListsUpTo : List (List (Fin d)) :=
  (List.range (K + 1)).flatMap fun m => (Finset.univ : Finset (Fin m → Fin d)).toList.map List.ofFn

theorem mem_finListsUpTo {l : List (Fin d)} (h : l.length ≤ K) : l ∈ finListsUpTo (d := d) (K := K) := by
  refine List.mem_flatMap.mpr ⟨l.length, List.mem_range.mpr (by omega), List.mem_map.mpr
    ⟨fun i => l.get i, Finset.mem_toList.mpr (Finset.mem_univ _), List.ofFn_get l⟩⟩

/-- **The code of a list of at most `K` values as a program**: a lookup in the fixed table of the codes. -/
def finListCodeP : Program (List (Fin d)) (Fin r) (listBitEncoding (finBitEncoding d)) (finBitEncoding r) :=
  fixedFiniteValueTableProgram (listBitEncoding (finBitEncoding d)) (finBitEncoding r) (finListsUpTo (d := d) (K := K))
    (finListCodeK hd hK) ⟨0, lt_of_lt_of_le (Nat.pow_pos hd) hK⟩

/-- **The program computes the code of a tuple of at most `K` values.** -/
theorem finListCodeP_run {m : ℕ} (hm : m ≤ K) (t : Fin m → Fin d) :
    (finListCodeP hd hK).run (List.ofFn t) = finTupleCode (finListCode_bound hd hK hm) t := by
  have hl : (List.ofFn t).length ≤ K := by rw [List.length_ofFn]; exact hm
  rw [finListCodeP, fixedFiniteValueTableProgram_mem _ _ _ _ _ _ (mem_finListsUpTo hl)]
  unfold finListCodeK
  rw [dite_eq_left_of_eq_true (eq_true hl)]
  have e : (fun i => (List.ofFn t).get i) = fun i => t (Fin.cast List.length_ofFn i) := funext fun i => by simp; rfl
  rw [e]
  exact finTupleCode_cast _ _ _ t

theorem length_of_mem_finListsUpTo {l : List (Fin d)} (h : l ∈ finListsUpTo (d := d) (K := K)) : l.length ≤ K := by
  obtain ⟨m, hm, hl⟩ := List.mem_flatMap.mp h
  obtain ⟨f, -, rfl⟩ := List.mem_map.mp hl
  rw [List.length_ofFn]
  exact Nat.lt_succ_iff.mp (List.mem_range.mp hm)

/-- **At a list of more than `K` values the program returns `0`.** -/
theorem finListCodeP_long {l : List (Fin d)} (hl : ¬ l.length ≤ K) :
    (finListCodeP hd hK).run l = ⟨0, lt_of_lt_of_le (Nat.pow_pos hd) hK⟩ := by
  have hn : l ∉ finListsUpTo (d := d) (K := K) := fun h => hl (length_of_mem_finListsUpTo h)
  rw [finListCodeP, fixedFiniteValueTableProgram_run, List.idxOf_eq_length hn]
  simp

end ListCode


/-! ## The value at one pair from the codes -/

section Atom

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false

attribute [local instance] Classical.propDecidable

/-- The typed datum of the expansion. -/
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The twisted product of the slot permutations of the expansion by its lifts. -/
local notation "𝔊" => (𝐓𝐃).Perms ⋊[actHom (concHτ X).act (concHτ X).mul] Equiv.Perm (ClassVariant D DL DR C)
/-- The fixed slots of the expansion. -/
local notation "𝐒𝐥" => ((𝐓𝐃).sortFrame (le_refl _) Finset.univ).Slot
/-- The global slots of the expansion. -/
local notation "𝐆𝐒" => Σ s, Fin ((𝐓𝐃).slots s)

/-- Whether a kind index is the kind of a reader. -/
def plusIsReader (κ : Fin ((𝐓𝐃).letters + 1)) : Bool :=
  match Expr.kindShape κ with
  | .reader _ => true
  | _ => false

/-- **The start of a reader variable read from its kind and its code**: the slot of the code at the sort of the letter
of the reader; the fixed slot of the key otherwise. -/
def plusReaderSlot (p : Fin ((𝐓𝐃).letters + 1) × Fin (textLabelCount (𝐓𝐃)) × 𝐒𝐥) : 𝐆𝐒 :=
  match Expr.kindShape p.1 with
  | .reader a =>
      if h : p.2.1.val < (𝐓𝐃).readerCount a then ⟨(𝐓𝐃).letterSort a, (𝐓𝐃).readerSlot a ⟨p.2.1.val, h⟩⟩
      else (𝐓𝐃).sortFrameSlot (le_refl _) Finset.univ p.2.2
  | _ => (𝐓𝐃).sortFrameSlot (le_refl _) Finset.univ p.2.2

/-- **The value at one pair from the kinds and the codes of a tuple** and the value `g` of the word key: the global
slot of the image under the list of `g` of the start of the reader or of the fixed slot, when the word key is valid and
the start is that of a reader; the slot `0` otherwise. -/
def plusAtomVal (valid : Bool) (kinds : List (Fin ((𝐓𝐃).letters + 1))) (y : List (Fin (textLabelCount (𝐓𝐃))))
    (g : 𝔊) (s : PlusSlotKey X) : Fin (𝐓𝐃).slotWidth :=
  if valid = true ∧ (s.1 = false ∨ plusIsReader X (kinds.getD s.2.1 0) = true) then
    (𝐓𝐃).globalSlot (listHom (concHτ X).act (concHτ X).mul g
      (if s.1 then plusReaderSlot X (kinds.getD s.2.1 0, y.getD s.2.1 (textLabelCode (𝐓𝐃) 1), s.2.2)
        else (𝐓𝐃).sortFrameSlot (le_refl _) Finset.univ s.2.2))
  else plusZeroSlot X

variable (r : Record) {E : OExpr (plusRD X (routeTyping X) (concExtra X)).signature [] []} {ps : List ℕ}
  (hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (runText X Cp r) =
    some (⟨[], [], E⟩, ps)) (words : List GroupWordNode)

/-- The tuples of positions of the text. -/
local notation "𝒵" => Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X (routeTyping X) (concExtra X)) (le_refl _) E
  (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE) j) → Fin (𝐓𝐃).slotWidth

/-- **The value at one pair from the codes is the image at the pair on `Inv`**: at the kinds of the variables of the
text, the codes of the tuple, the validity of the word key and its value at the codes. -/
theorem plusAtomVal_eq (a : PlusWordKey × PlusSlotKey X) (z : 𝒵)
    (hz : plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE words z) (g : 𝔊)
    (hg : ∀ F, plusWordF X Cp r a.1 = some F → g = F (List.ofFn (plusCodes (runWs X Cp r) hE z))) :
    plusAtomVal X (plusWordF X Cp r a.1).isSome
        (List.ofFn fun j : Fin ps.length => ((𝐓𝐋𝐔).liftKindAt 1 E
          (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE j)).kindIndex)
        (List.ofFn (plusCodes (runWs X Cp r) hE z)) g a.2 =
      plusAtom X r hE words a z := by
  obtain ⟨lists, pos, hR, -⟩ := hz.1
  have hpos : ∀ s, 0 < ((𝐓𝐃).sortFrame (le_refl _) Finset.univ).size
      ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE words).code s) :=
    fun s => lt_of_le_of_lt (Nat.zero_le _) (pos s).isLt
  unfold plusAtom
  rw [dite_eq_left_of_eq_true (eq_true hpos)]
  rcases hF : plusWordF X Cp r a.1 with _ | F
  · simp [plusAtomVal]
  · have hgF := hg F hF
    subst hgF
    obtain ⟨w, b, j, x⟩ := a
    cases b with
    | false =>
        simp [plusAtomVal, plusSlotOf, plusWordImage]
    | true =>
        have hkinds : ∀ (hj : j < ps.length),
            (List.ofFn fun j : Fin ps.length => ((𝐓𝐋𝐔).liftKindAt 1 E
              (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE j)).kindIndex).getD j 0 =
              ((𝐓𝐋𝐔).liftKindAt 1 E (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE
                ⟨j, hj⟩)).kindIndex := fun hj => by
          rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_ofFn]
        by_cases hj : ∃ (hj : j < ps.length) (a : Fin (𝐓𝐃).letters), (𝐓𝐋𝐔).liftKindAt 1 E
            (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE ⟨j, hj⟩) = .reader a
        · obtain ⟨hjl, a, ha⟩ := hj
          have hs : plusSlotOf X r hE words (true, j, x) = some (.inl (Fintype.equivFin ((𝐓𝐋𝐔).RdVar E
              (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE)) ⟨⟨j, hjl⟩, ⟨a, ha⟩⟩)) := by
            unfold plusSlotOf
            simp only [ite_true]
            rw [dite_eq_left_of_eq_true (eq_true ⟨hjl, a, ha⟩)]
          rw [hs]
          simp only
          set r0 := Fintype.equivFin ((𝐓𝐋𝐔).RdVar E
            (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE)) ⟨⟨j, hjl⟩, ⟨a, ha⟩⟩ with hr0
          have hrd : (𝐓𝐋𝐔).rdIdx E (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE) r0 =
              ⟨j, hjl⟩ := by
            simp [LiftedLetters.rdIdx, hr0]
          have hlet : (𝐓𝐋𝐔).rdLetter E (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE) r0 =
              a := by
            have h1 := (𝐓𝐋𝐔).liftKindAt_rdIdx E (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE)
              r0
            rw [hrd, ha] at h1
            exact (LabShape.reader.inj h1).symm
          obtain ⟨is, his, hst⟩ := (𝐓𝐋𝐔).textStart_of_decodes _ _ E _ _ _ _ _ _ _ _ _ words _ hR
            (textLabelCode (𝐓𝐃)) (plusCodes_names hz) r0
          have hk := hkinds hjl
          have hsh : Expr.kindShape ((𝐓𝐋𝐔).liftKindAt 1 E
              (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE ⟨j, hjl⟩)).kindIndex =
              .reader a := by
            rw [(𝐓𝐋𝐔).kindShape_kindIndex_liftKindAt, ha]
          have hy : (List.ofFn (plusCodes (runWs X Cp r) hE z)).getD j (textLabelCode (𝐓𝐃) 1) =
              plusCodes (runWs X Cp r) hE z ⟨j, hjl⟩ := by
            rw [List.getD_eq_getElem _ _ (by simpa using hjl), List.getElem_ofFn]
          rw [hrd] at his
          have hsh' : Expr.kindShape ((𝐓𝐋𝐔).liftKindAt 1 E
              (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE ⟨j, hjl⟩)).kindIndex =
              .reader ((𝐓𝐋𝐔).rdLetter E (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE)
                r0) := by
            rw [hlet]; exact hsh
          have hlt : (plusCodes (runWs X Cp r) hE z ⟨j, hjl⟩).val < (𝐓𝐃).readerCount
              ((𝐓𝐋𝐔).rdLetter E (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE) r0) := by
            rw [his]; exact is.isLt
          have hrs : plusReaderSlot X (((𝐓𝐋𝐔).liftKindAt 1 E
              (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE ⟨j, hjl⟩)).kindIndex,
              plusCodes (runWs X Cp r) hE z ⟨j, hjl⟩, x) =
              ⟨(𝐓𝐃).letterSort ((𝐓𝐋𝐔).rdLetter E
                (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE) r0),
                (𝐓𝐃).readerSlot _ is⟩ := by
            unfold plusReaderSlot
            simp only [hsh']
            rw [dite_eq_left_of_eq_true (eq_true hlt)]
            congr 2
            exact Fin.ext his
          have hrdr : plusIsReader X ((𝐓𝐋𝐔).liftKindAt 1 E
              (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE ⟨j, hjl⟩)).kindIndex = true := by
            unfold plusIsReader
            simp only [hsh']
          unfold plusAtomVal plusWordImage
          simp only [Option.isSome_some, true_and, ite_true, hk, hy, hrdr, or_true, hrs]
          rw [← hst]
          rfl
        · have hs : plusSlotOf X r hE words (true, j, x) = none := by
            unfold plusSlotOf
            simp only [ite_true]
            rw [dite_eq_right_of_eq_false (eq_false hj)]
          rw [hs]
          have hrdr : plusIsReader X ((List.ofFn fun j : Fin ps.length => ((𝐓𝐋𝐔).liftKindAt 1 E
              (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE j)).kindIndex).getD j 0) =
              false := by
            by_cases hjl : j < ps.length
            · rw [hkinds hjl]
              unfold plusIsReader
              rw [(𝐓𝐋𝐔).kindShape_kindIndex_liftKindAt]
              cases hsh : (𝐓𝐋𝐔).liftKindAt 1 E
                  (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE ⟨j, hjl⟩) with
              | reader a' => exact absurd ⟨hjl, a', hsh⟩ hj
              | _ => rfl
            · rw [List.getD_eq_default _ _ (by simpa using hjl)]
              rfl
          simp only [plusAtomVal, hrdr]
          simp

/-- **The value of a word key from the sequence of the multiplications**: the pair of the band given, or the run of
the sequence `slp` (followed by `occ` at an occurrence) on the values `lv` of the leaves, read at the register of the
bijection of the occurrence, of the slot or of the leaf. -/
def plusValueOf (w : PlusWordKey) (slp occ : List InstrC) (lv : ℕ → 𝔊) (band : 𝔊) : 𝔊 :=
  if w.1 = 0 then band
  else if w.1 = 1 then
    runInstrs ((slp ++ occ).map Instr.ofCode) (env0 lv) (10, 0, 0, w.2.2.1.length)
  else if w.1 = 2 then runInstrs (slp.map Instr.ofCode) (env0 lv) (8, w.2.1, w.2.2.2.1, 0)
  else if w.1 = 3 then runInstrs (slp.map Instr.ofCode) (env0 lv) (9, w.2.1, 0, 0)
  else 1

theorem map_ofCode_code (L : List Instr) : (L.map Instr.code).map Instr.ofCode = L := by
  rw [List.map_map]
  exact (List.map_congr_left fun i _ => Instr.ofCode_code i).trans (List.map_id L)

/-- **The value from the sequence of the multiplications is the value named by the word key** (Lemma 14.47): at the
sequence of the record, the values of the leaves at the codes and the instructions of the occurrence, and the pair of
the band at a band. -/
theorem plusValueOf_eq (S : Section14Concrete X Cp) {x : Input D} {root : ℕ}
    (hout : (S.pieces.run x).outcome = some (r, root)) (y : List (Fin (textLabelCount (𝐓𝐃)))) (w : PlusWordKey)
    {F : List (Fin (textLabelCount (𝐓𝐃))) → 𝔊} (hF : plusWordF X Cp r w = some F) (lv : ℕ → 𝔊)
    (hlv : ∀ j, lv j = Record.leafVals (concreteCat X) (recordKit X Cp.tagPeriod) r (concTL X) (concHτ X)
      (textLabelCode (𝐓𝐃)) y j) (band : 𝔊) (hband : w.1 = 0 → band = F y) :
    plusValueOf X w ((Record.ribbonDiagram (concreteCat X) (recordKit X Cp.tagPeriod) r).slp.map Instr.code)
      (((Record.ribbonDiagram (concreteCat X) (recordKit X Cp.tagPeriod) r).occCode w.2.1 w.2.2.1 w.2.2.2.1).map
        Instr.code) lv band = F y := by
  have H47 := lemma_14_47_concrete X S hout y
  have L47 := (lemma_14_47_core _ H47.1).2 _ _ _ H47.2.1
  obtain ⟨-, -, -, -, -, -, hb, hl, ho⟩ := L47
  have henv : env0 lv = env0 (Record.leafVals (concreteCat X) (recordKit X Cp.tagPeriod) r
      (concTL X) (concHτ X) (textLabelCode (𝐓𝐃)) y) := by
    funext j
    unfold env0
    split_ifs
    · exact hlv _
    · rfl
  unfold plusWordF at hF
  split_ifs at hF with h0 hi h1 hoc h2 hs h3 hlf h4 <;> cases hF
  · simp only [plusValueOf, h0, ite_true]
    exact hband h0
  · simp only [plusValueOf, h1, ite_true, show w.1 ≠ 0 by omega, ite_false, List.map_append, map_ofCode_code, henv]
    exact (ho _ hoc.1 _ hoc.2).1
  · simp only [plusValueOf, h2, ite_true, show w.1 ≠ 0 by omega, show w.1 ≠ 1 by omega, ite_false,
      map_ofCode_code, henv]
    exact hb _ _ _ hs.1 hs.2
  · simp only [plusValueOf, h3, ite_true, show w.1 ≠ 0 by omega, show w.1 ≠ 1 by omega, show w.1 ≠ 2 by omega,
      ite_false, map_ofCode_code, henv]
    exact hl _ hlf.1 hlf.2.1
  · simp only [plusValueOf, show w.1 ≠ 0 by omega, show w.1 ≠ 1 by omega, show w.1 ≠ 2 by omega,
      show w.1 ≠ 3 by omega, ite_false]

end Atom

/-! ## The value at one pair as a program -/

section AtomProgram

open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run inPC outPC)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false
set_option hygiene false

attribute [local instance] Classical.propDecidable

/-- The typed datum of the expansion. -/
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
/-- The twisted product of the slot permutations of the expansion by its lifts. -/
local notation "𝔊" => (𝐓𝐃).Perms ⋊[actHom (concHτ X).act (concHτ X).mul] Equiv.Perm (ClassVariant D DL DR C)
/-- The fixed slots of the expansion. -/
local notation "𝐒𝐥" => ((𝐓𝐃).sortFrame (le_refl _) Finset.univ).Slot
/-- The global slots of the expansion. -/
local notation "𝐆𝐒" => Σ s, Fin ((𝐓𝐃).slots s)
/-- The codes of the labels of the expansion. -/
local notation "𝐜" => textLabelCount (𝐓𝐃)

/-- The encoding of a word key. -/
abbrev wordKeyB : BitEncoding PlusWordKey :=
  prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding (listBitEncoding (prodBitEncoding NB NB))
    (prodBitEncoding NB NB)))

/-- The encoding of a slot key. -/
abbrev slotKeyB : BitEncoding (PlusSlotKey X) := prodBitEncoding BB (prodBitEncoding NB (finTypeBits 𝐒𝐥))

/-- The encoding of the input of the value at one pair. -/
abbrev atomInB : BitEncoding ((Input D × (PlusWordKey × PlusSlotKey X)) × List (Fin (𝐓𝐃).slotWidth)) :=
  prodBitEncoding (prodBitEncoding (InputBits D) (prodBitEncoding wordKeyB (slotKeyB X)))
    (listBitEncoding (finBitEncoding (𝐓𝐃).slotWidth))

variable (KDP : Program (Input D) (List (Fin ((𝐓𝐃).letters + 1))) (InputBits D) (kindListBits (𝐓𝐃).letters))
  (ribbonCodeP : Program (Input D) DCode (InputBits D) DB)
  (leafP : Program ((Input D × List (Fin 𝐜)) × ℕ) 𝔊
    (prodBitEncoding (prodBitEncoding (InputBits D) (listBitEncoding (finBitEncoding 𝐜))) NB) (finTypeBits 𝔊))
  (occCodeP : Program (DCode × (ℕ × List (ℕ × ℕ) × ℕ)) (List InstrC)
    (prodBitEncoding DB (prodBitEncoding NB (prodBitEncoding (listBitEncoding (prodBitEncoding NB NB)) NB)))
    (listBitEncoding InstrB))
  (bandP : Program ((Input D × (ℕ × ℕ)) × List (Fin 𝐜)) 𝔊
    (prodBitEncoding (prodBitEncoding (InputBits D) (prodBitEncoding NB NB)) (listBitEncoding (finBitEncoding 𝐜)))
    (finTypeBits 𝔊))
  (validP : Program (Input D × PlusWordKey) Bool (prodBitEncoding (InputBits D) wordKeyB) BB)

/-- The final step of the value at one pair: the global slot of the image of the slot under the list of the value, when
the condition holds; the slot `0` otherwise. -/
def plusAtomOut (p : Bool × 𝔊 × 𝐆𝐒) : Fin (𝐓𝐃).slotWidth :=
  if p.1 then (𝐓𝐃).globalSlot (listHom (concHτ X).act (concHτ X).mul p.2.1 p.2.2) else plusZeroSlot X

/-- The slot of a slot key from the kind and the code of its variable. -/
def plusKeySlot (p : Bool × Fin ((𝐓𝐃).letters + 1) × Fin 𝐜 × 𝐒𝐥) : 𝐆𝐒 :=
  if p.1 then plusReaderSlot X (p.2.1, p.2.2.1, p.2.2.2) else (𝐓𝐃).sortFrameSlot (le_refl _) Finset.univ p.2.2.2

/-- The condition of the value at one pair from the validity, the kind of the slot key and the kind of its variable. -/
def plusAtomCond (p : Bool × Bool × Fin ((𝐓𝐃).letters + 1)) : Bool := p.1 && (!p.2.1 || plusIsReader X p.2.2)

/-- **The value at one pair as a program**, from the kinds of the variables of the text (`KDP`), the code of the
sequence of the multiplications of the record (`ribbonCodeP`), the value of a leaf at the codes (`leafP`), the
instructions of an occurrence (`occCodeP`), the pairs of the bands (`bandP`) and the validity of the word keys
(`validP`). -/
def plusAtomP : Program ((Input D × (PlusWordKey × PlusSlotKey X)) × List (Fin (𝐓𝐃).slotWidth)) (Fin (𝐓𝐃).slotWidth)
    (atomInB X) (finBitEncoding (𝐓𝐃).slotWidth) :=
  let xP : Program _ (Input D) (atomInB X) (InputBits D) := (projectFirst _ _).comp (projectFirst _ _)
  let wP : Program _ PlusWordKey (atomInB X) wordKeyB := (projectFirst _ _).comp ((projectSecond _ _).comp
    (projectFirst _ _))
  let sP : Program _ (PlusSlotKey X) (atomInB X) (slotKeyB X) := (projectSecond _ _).comp ((projectSecond _ _).comp
    (projectFirst _ _))
  let zP : Program _ (List (Fin (𝐓𝐃).slotWidth)) (atomInB X) _ := projectSecond _ _
  let tP : Program _ ℕ (atomInB X) NB := (projectFirst _ _).comp wP
  let aP : Program _ ℕ (atomInB X) NB := (projectFirst _ _).comp ((projectSecond _ _).comp wP)
  let lP : Program _ (List (ℕ × ℕ)) (atomInB X) _ :=
    (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp wP))
  let bP : Program _ ℕ (atomInB X) NB :=
    (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp wP)))
  let cP : Program _ ℕ (atomInB X) NB :=
    (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp wP)))
  let codesP := (routeCodesProgram (RecordCodeLegs.ofSlots (𝐓𝐃) (le_refl _) (plusTD_laws X (routeTyping X)
    (concExtra X))) (textLabelCode (𝐓𝐃)) KDP).comp (xP.fanout zP)
  let ctxP := xP.fanout codesP
  let slpP := slpProgram.comp (ribbonCodeP.comp xP)
  let occP := occCodeP.comp ((ribbonCodeP.comp xP).fanout (aP.fanout (lP.fanout bP)))
  let bandV := bandP.comp ((xP.fanout (aP.fanout bP)).fanout codesP)
  let occV := (slpEvalP leafP).comp ((((appendFramedList InstrB).comp (slpP.fanout occP)).fanout ctxP).fanout
    (regP (constant _ NB 10) (constant _ NB 0) (constant _ NB 0) ((lengthFramedList _).comp lP)))
  let slotV := (slpEvalP leafP).comp ((slpP.fanout ctxP).fanout (regP (constant _ NB 8) aP bP (constant _ NB 0)))
  let leafV := (slpEvalP leafP).comp ((slpP.fanout ctxP).fanout (regP (constant _ NB 9) aP (constant _ NB 0) (constant _ NB 0)))
  let valueP := ifProgram (isNatProgram tP 0) bandV (ifProgram (isNatProgram tP 1) occV
    (ifProgram (isNatProgram tP 2) slotV (ifProgram (isNatProgram tP 3) leafV (constant _ _ 1))))
  let jP : Program _ ℕ (atomInB X) NB := (projectFirst _ _).comp ((projectSecond _ _).comp sP)
  let kindP := getDP jP (KDP.comp xP) 0
  let codeP := getDP jP codesP (textLabelCode (𝐓𝐃) 1)
  let flagP : Program _ Bool (atomInB X) BB := (projectFirst _ _).comp sP
  let slotP := (ofFiniteDomain _ (finTypeBits 𝐆𝐒) (plusKeySlot X)).comp
    (flagP.fanout (kindP.fanout (codeP.fanout ((projectSecond _ _).comp ((projectSecond _ _).comp sP)))))
  let condP := (ofFiniteDomain (prodBitEncoding BB (prodBitEncoding BB (finBitEncoding _))) BB (plusAtomCond X)).comp
    ((validP.comp (xP.fanout wP)).fanout (flagP.fanout kindP))
  (ofFiniteDomain (prodBitEncoding BB (prodBitEncoding (finTypeBits 𝔊) (finTypeBits 𝐆𝐒))) _ (plusAtomOut X)).comp
    (condP.fanout (valueP.fanout slotP))

theorem slpEvalP_run_codes {M : Type} [Group M] [Fintype M] [DecidableEq M] {Ctx : Type} {eC : BitEncoding Ctx}
    (lP : Program (Ctx × ℕ) M (prodBitEncoding eC NB) (finTypeBits M)) (Cs : List InstrC) (ctx : Ctx)
    (x : Reg) : (slpEvalP lP).run ((Cs, ctx), x) = runInstrs (Cs.map Instr.ofCode) (env0 fun j => lP.run (ctx, j)) x := by
  have h := slpEvalP_run lP (Cs.map Instr.ofCode) ctx x
  rw [List.map_map] at h
  have e : (Instr.code ∘ Instr.ofCode) = id := funext fun _ => rfl
  rw [e, List.map_id] at h
  exact h

/-- **The program of the value at one pair computes the value from the codes**: at the validity, the kinds, the codes
of the tuple and the value of the word key from the sequence of the multiplications. -/
theorem plusAtomP_run (x : Input D) (w : PlusWordKey) (s : PlusSlotKey X) (zl : List (Fin (𝐓𝐃).slotWidth)) :
    (plusAtomP X KDP ribbonCodeP leafP occCodeP bandP validP).run ((x, (w, s)), zl) =
      plusAtomVal X (validP.run (x, w)) (KDP.run x)
        ((routeCodesProgram (RecordCodeLegs.ofSlots (𝐓𝐃) (le_refl _) (plusTD_laws X (routeTyping X) (concExtra X)))
          (textLabelCode (𝐓𝐃)) KDP).run (x, zl))
        (plusValueOf X w (slpProgram.run (ribbonCodeP.run x))
          (occCodeP.run (ribbonCodeP.run x, (w.2.1, w.2.2.1, w.2.2.2.1)))
          (fun j => leafP.run ((x, (routeCodesProgram (RecordCodeLegs.ofSlots (𝐓𝐃) (le_refl _)
            (plusTD_laws X (routeTyping X) (concExtra X))) (textLabelCode (𝐓𝐃)) KDP).run (x, zl)), j))
          (bandP.run ((x, (w.2.1, w.2.2.2.1)), (routeCodesProgram (RecordCodeLegs.ofSlots (𝐓𝐃) (le_refl _)
            (plusTD_laws X (routeTyping X) (concExtra X))) (textLabelCode (𝐓𝐃)) KDP).run (x, zl)))) s := by
  simp only [plusAtomP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, constant_run,
    ofFiniteDomain_run, ifProgram_run, isNatProgram_run, getDP_run, regP_run, lengthFramedList_run,
    appendFramedList_run, slpEvalP_run_codes]
  unfold plusAtomOut plusAtomCond plusKeySlot plusAtomVal plusValueOf
  obtain ⟨t, a, l, b, c⟩ := w
  obtain ⟨fl, j, xs⟩ := s
  by_cases h0 : t = 0 <;> by_cases h1 : t = 1 <;> by_cases h2 : t = 2 <;> by_cases h3 : t = 3 <;> cases fl <;>
    simp [h0, h1, h2, h3, List.map_append, Bool.and_eq_true, Bool.or_eq_true]


variable {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

/-- At a band the value named by a word key is the pair of the band. -/
theorem plusWordF_band (r : Record) {w : PlusWordKey} {F : List (Fin 𝐜) → 𝔊} (hF : plusWordF X Cp r w = some F)
    (h0 : w.1 = 0) (y : List (Fin 𝐜)) :
    F y = bandPair (concHτ X) (textLabelCode (𝐓𝐃))
      (inProgram := inPC (concTL X) (plusDataKit X (routeBlocks X) (routeBanks X)).X
        (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r))
      (outP := outPC (concTL X) (plusDataKit X (routeBlocks X) (routeBanks X)).X
        (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r))
      (X := (plusDataKit X (routeBlocks X) (routeBanks X)).X)
      (ws := Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r) 1
      (Record.plusD (concreteCat X) (recordKit X Cp.tagPeriod) r) y w.2.1 w.2.2.2.1 := by
  unfold plusWordF at hF
  simp only [h0, ite_true] at hF
  split_ifs at hF
  cases hF
  rfl

/-- **On `Inv` the program of the value at one pair computes the image at the pair** (Lemma 14.36), at every input
whose run ends with a closed record, when the programs of the kinds, of the code of the sequence of the
multiplications, of the values of the leaves, of the instructions of the occurrences, of the pairs of the bands and of
the validity of the word keys compute them there. -/
theorem plusAtomP_eq (S : Section14Concrete X Cp) {x : Input D} {r : Record} {root : ℕ}
    (hout : (S.pieces.run x).outcome = some (r, root))
    {E : OExpr (plusRD X (routeTyping X) (concExtra X)).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (runText X Cp r) =
      some (⟨[], [], E⟩, ps)) (words : List GroupWordNode)
    (hKD : KDP.run x = List.ofFn fun j : Fin ps.length =>
      ((routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))).liftKindAt 1 E
        (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE j)).kindIndex)
    (hrib : ribbonCodeP.run x = (Record.ribbonDiagram (concreteCat X) (recordKit X Cp.tagPeriod) r).code)
    (hlv : ∀ y j, leafP.run ((x, y), j) = Record.leafVals (concreteCat X) (recordKit X Cp.tagPeriod) r
      (concTL X) (concHτ X) (textLabelCode (𝐓𝐃)) y j)
    (hocc : ∀ (Dg : RibbonDiagram) Y s o, occCodeP.run (Dg.code, (Y, s, o)) = (Dg.occCode Y s o).map Instr.code)
    (hband : ∀ i k y, bandP.run ((x, (i, k)), y) = bandPair (concHτ X) (textLabelCode (𝐓𝐃))
      (inProgram := inPC (concTL X) (plusDataKit X (routeBlocks X) (routeBanks X)).X
        (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r))
      (outP := outPC (concTL X) (plusDataKit X (routeBlocks X) (routeBanks X)).X
        (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r))
      (X := (plusDataKit X (routeBlocks X) (routeBanks X)).X)
      (ws := Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r) 1
      (Record.plusD (concreteCat X) (recordKit X Cp.tagPeriod) r) y i k)
    (hvalid : ∀ w, validP.run (x, w) = (plusWordF X Cp r w).isSome)
    (a : PlusWordKey × PlusSlotKey X)
    (z : Fin (∑ j, (routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))).textWidth
        (plusTD_laws X (routeTyping X) (concExtra X)) (le_refl _) E
        (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE) j) → Fin (𝐓𝐃).slotWidth)
    (hz : plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE words z) :
    (plusAtomP X KDP ribbonCodeP leafP occCodeP bandP validP).run ((x, a), List.ofFn z) =
      plusAtom X r hE words a z := by
  obtain ⟨w, s⟩ := a
  rw [plusAtomP_run, hvalid, hKD, plusCodesP_run KDP x hKD hz, hrib, slpProgram_run, hocc]
  refine plusAtomVal_eq X r hE words (w, s) z hz _ fun F hF => ?_
  exact (plusValueOf_eq X r S hout _ w hF _ (hlv _) _ fun h0 => (hband _ _ _).trans
    (plusWordF_band X r hF h0 _).symm)

/-! ## The query of the maps of the fold -/

variable {r' K : ℕ} (hK : (𝐓𝐃).slotWidth ^ K ≤ r')

/-- The input of one pair from a pair with the input and the tuple. -/
def plusAtomArgP : Program ((PlusWordKey × PlusSlotKey X) × (Input D × List (Fin (𝐓𝐃).slotWidth)))
    ((Input D × (PlusWordKey × PlusSlotKey X)) × List (Fin (𝐓𝐃).slotWidth))
    (prodBitEncoding (prodBitEncoding wordKeyB (slotKeyB X))
      (prodBitEncoding (InputBits D) (listBitEncoding (finBitEncoding (𝐓𝐃).slotWidth)))) (atomInB X) :=
  (((projectFirst _ _).comp (projectSecond _ _)).fanout (projectFirst _ _)).fanout
    ((projectSecond _ _).comp (projectSecond _ _))

/-- **The map of a label key as a program**: the code of the values at its pairs. -/
def plusKeyP : Program ((Input D × PlusLabKey X) × List (Fin (𝐓𝐃).slotWidth)) (Fin r')
    (prodBitEncoding (prodBitEncoding (InputBits D) (listBitEncoding (prodBitEncoding wordKeyB (slotKeyB X))))
      (listBitEncoding (finBitEncoding (𝐓𝐃).slotWidth))) (finBitEncoding r') :=
  (finListCodeP (plusTD_slotWidth_pos X (routeTyping X) (concExtra X)) hK).comp
    ((mapFramedList ((plusAtomP X KDP ribbonCodeP leafP occCodeP bandP validP).comp (plusAtomArgP X))).comp
      ((attachRetainedToFramedList (prodBitEncoding wordKeyB (slotKeyB X))
        (prodBitEncoding (InputBits D) (listBitEncoding (finBitEncoding (𝐓𝐃).slotWidth)))).comp
        (((projectSecond _ _).comp (projectFirst _ _)).fanout
          (((projectFirst _ _).comp (projectFirst _ _)).fanout (projectSecond _ _)))))

variable (catP : Program (Input D) (List (PlusLabKey X)) (InputBits D)
    (listBitEncoding (listBitEncoding (prodBitEncoding wordKeyB (slotKeyB X)))))
  (hasTextP : Program (Input D) Bool (InputBits D) BB)

/-- **The query of the maps of the fold** (Lemma 14.36): at a context with a closed text, the map of the key at the
label in the catalogue `catP`; `0` without a closed text. -/
def plusLabQ : Program ((Input D × ℕ) × List (Fin (𝐓𝐃).slotWidth)) (Fin r')
    (prodBitEncoding (prodBitEncoding (InputBits D) NB) (listBitEncoding (finBitEncoding (𝐓𝐃).slotWidth)))
    (finBitEncoding r') :=
  ifProgram (hasTextP.comp ((projectFirst _ _).comp (projectFirst _ _)))
    ((plusKeyP X KDP ribbonCodeP leafP occCodeP bandP validP hK).comp
      ((((projectFirst _ _).comp (projectFirst _ _)).fanout
        (getDP ((projectSecond _ _).comp (projectFirst _ _)) (catP.comp ((projectFirst _ _).comp (projectFirst _ _)))
          [])).fanout (projectSecond _ _)))
    (constant _ _ ⟨0, plusKeyLab_pos X hK⟩)

/-- **The query reads the maps of the fold on the domain of the fold** (Lemma 14.36; the field `read` of the facts of
the fold for the maps of the first part), when the programs compute the kinds, the code of the sequence of the
multiplications, the values of the leaves, the instructions of the occurrences, the pairs of the bands, the validity of
the word keys, the catalogue and the closed texts at every input with a closed record. -/
theorem plusLabQ_read (S : Section14Concrete X Cp) (words : List GroupWordNode) (cat : Input D → List (PlusLabKey X))
    (hKD : ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
      ∀ {E : OExpr (plusRD X (routeTyping X) (concExtra X)).signature [] []} {ps : List ℕ}
        (hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (runText X Cp r) =
          some (⟨[], [], E⟩, ps)),
        KDP.run x = List.ofFn fun j : Fin ps.length =>
          ((routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
            (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))).liftKindAt 1 E
            (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE j)).kindIndex)
    (hrib : ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
      ribbonCodeP.run x = (Record.ribbonDiagram (concreteCat X) (recordKit X Cp.tagPeriod) r).code)
    (hlv : ∀ x r root, (S.pieces.run x).outcome = some (r, root) → ∀ y j,
      leafP.run ((x, y), j) = Record.leafVals (concreteCat X) (recordKit X Cp.tagPeriod) r
        (concTL X) (concHτ X) (textLabelCode (𝐓𝐃)) y j)
    (hocc : ∀ (Dg : RibbonDiagram) Y s o, occCodeP.run (Dg.code, (Y, s, o)) = (Dg.occCode Y s o).map Instr.code)
    (hband : ∀ x r root, (S.pieces.run x).outcome = some (r, root) → ∀ i k y,
      bandP.run ((x, (i, k)), y) = bandPair (concHτ X) (textLabelCode (𝐓𝐃))
        (inProgram := inPC (concTL X) (plusDataKit X (routeBlocks X) (routeBanks X)).X
          (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r))
        (outP := outPC (concTL X) (plusDataKit X (routeBlocks X) (routeBanks X)).X
          (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r))
        (X := (plusDataKit X (routeBlocks X) (routeBanks X)).X)
        (ws := Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r) 1
        (Record.plusD (concreteCat X) (recordKit X Cp.tagPeriod) r) y i k)
    (hvalid : ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
      ∀ w, validP.run (x, w) = (plusWordF X Cp r w).isSome)
    (hcat : ∀ x, catP.run x = cat x) (hhas : ∀ x, hasTextP.run x = (plusFoldText X S x).isSome)
    (x : Input D) (ℓ : ℕ) (z : Fin (plusFoldArity X S x) → Fin (𝐓𝐃).slotWidth) (hz : plusFoldDom X S words x z) :
    (plusLabQ X KDP ribbonCodeP leafP occCodeP bandP validP hK catP hasTextP).run ((x, ℓ), List.ofFn z) =
      plusLabMap X hK S words cat x ℓ z := by
  simp only [plusLabQ, ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    getDP_run, constant_run, hhas, hcat]
  have aux : ∀ (o : Option (Σ r : Record, PlusClosedText X Cp r)), plusFoldText X S x = o →
      ∀ (z : Fin (plusTextArity X o) → Fin (𝐓𝐃).slotWidth), plusTextDom X words o z →
      (if o.isSome = true then
          (plusKeyP X KDP ribbonCodeP leafP occCodeP bandP validP hK).run ((x, (cat x).getD ℓ []), List.ofFn z)
        else ⟨0, plusKeyLab_pos X hK⟩) = plusTextLab X hK words (cat x) o ℓ z := by
    intro o ho z hz
    rcases o with _ | ⟨r, t⟩
    · rfl
    · obtain ⟨root, hout⟩ := plusFoldText_outcome X S ho
      simp only [Option.isSome_some, ite_true]
      show (plusKeyP X KDP ribbonCodeP leafP occCodeP bandP validP hK).run ((x, (cat x).getD ℓ []), List.ofFn z) =
        plusKeyLab X r t.hE words hK ((cat x).getD ℓ []) z
      have hat : ∀ a, (plusAtomP X KDP ribbonCodeP leafP occCodeP bandP validP).run ((x, a), List.ofFn z) =
          plusAtom X r t.hE words a z := fun a =>
        plusAtomP_eq X KDP ribbonCodeP leafP occCodeP bandP validP S hout t.hE words (hKD x r root hout t.hE)
          (hrib x r root hout) (hlv x r root hout) hocc (hband x r root hout) (hvalid x r root hout) a z hz
      generalize (cat x).getD ℓ [] = k
      simp only [plusKeyP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
        attachRetainedToFramedList_run, mapFramedList_run, List.map_map]
      have e : List.map (((plusAtomP X KDP ribbonCodeP leafP occCodeP bandP validP).comp (plusAtomArgP X)).run ∘
          fun entry => (entry, x, List.ofFn z)) k =
          List.ofFn fun i => plusAtom X r t.hE words (k.get i) z := by
        apply List.ext_getElem (by simp)
        intro i h1 h2
        simp only [List.getElem_ofFn, List.getElem_map, Function.comp_apply, Program.comp_run, plusAtomArgP,
          Program.fanout_run, projectFirst_run, projectSecond_run]
        exact hat _
      rw [e]
      unfold plusKeyLab
      split_ifs with hk
      · exact finListCodeP_run _ hK hk _
      · exact finListCodeP_long _ hK (by rw [List.length_ofFn]; exact hk)
  exact aux (plusFoldText X S x) rfl z hz

end AtomProgram

end SymPlGH.Paper.Section14Record
