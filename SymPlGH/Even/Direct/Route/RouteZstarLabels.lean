module

public import SymPlGH.Even.Direct.Route.RouteZstarGate
public import SymPlGH.Complexity.Structured.NaturalDivision

/-!
# The two slots compared by the test of a carried position, as labels

Lemma 14.36 (`Z_*` is a conjunction of polynomially many conditions `g(i) = i` on slot images of group words, each the
pullback of the equality relation, whose fibres Lemma 12.4 computes with the value at a complete assignment as the
label), read at the typed datum (Section 14).

The finite test of a carried position (`crTestF`) compares two global slots: the slot of the label of the variable, in
the sort of its typed letter at its offset, and the image of the slot of the start of its letter under the list of the
member. When its finite guards hold, these are
read as codes in `Fin q` (`crSlotA`, `crSlotB`); off the guards the two codes are distinct constants. So the test passes
exactly when the two codes agree (`crTestF_iff_crSlot`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB ifProgram ifProgram_run decoLetterAtProgram decoLetterAtProgram_run lensProgram
  lensProgram_run LabB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run ltP ltP_run subP subP_run optCaseE optCaseE_run gwBits)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run)

variable {L : ExactFieldPresentation}

section Slots

variable {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))) {d : ℕ}

open Classical in
/-- **The two slots compared by the test of a carried position**, when its finite guards hold: the slot of the label
of the variable in the sort of its typed letter at its offset, and the image of the slot of the start under the list of
the member. -/
def crSlots (z : CrData R₀ RT H d) : Option ((Σ s, Fin (RT.slots s)) × (Σ s, Fin (RT.slots s))) :=
  match z.1 with
  | some (some a₀, π) =>
      if (z.2.2.1.map Fin.val).getD 0 < d then
        if hiv : (z.2.2.1.map Fin.val).getD 0 < RT.readerCount (T.lo π a₀) then
          if his : (z.2.2.2.2.1.map Fin.val).getD 0 % R₀.readerCount a₀ <
              RT.readerCount (T.lo z.2.2.2.1.1 z.2.2.2.1.2) then
            if ∃ u : H, RT.letterSort (T.lo (z.2.2.2.1.1 * u⁻¹) z.2.2.2.1.2) = RT.letterSort (T.lo 1 a₀) then
              some (⟨RT.letterSort (T.lo π a₀), RT.readerSlot _ ⟨_, hiv⟩⟩,
                (RT.slotSigma z.2.2.2.2.2.1 * τ z.2.2.2.2.2.2) ⟨_, RT.readerSlot _ ⟨_, his⟩⟩)
            else none
          else none
        else none
      else none
  | _ => none

set_option linter.unusedSimpArgs false in
/-- **The test of a carried position passes exactly when its guards hold and the two slots agree.** -/
theorem crTestF_iff_crSlots (z : CrData R₀ RT H d) :
    crTestF (T := T) (τ := τ) z = true ↔ ∃ p, crSlots T τ z = some p ∧ p.1 = p.2 := by
  obtain ⟨o1, o2, y, st, sv, m⟩ := z
  rcases o1 with _ | ⟨_ | a₀, π⟩
  all_goals simp only [crTestF, crSlots, Bool.false_eq_true, reduceCtorEq, false_and, exists_false, iff_false,
    not_false_eq_true]
  split_ifs with h1 h2 h3 h4
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Option.some.injEq, exists_eq_left']
    exact and_iff_right h4
  all_goals simp_all

variable {q : ℕ} (hq : RT.slotWidth ≤ q) (h2 : 2 ≤ q)

/-- **The code of the slot of the label of the variable** compared by the test (`0` off its guards). -/
def crSlotA (z : CrData R₀ RT H d) : Fin q :=
  match crSlots T τ z with
  | some p => Fin.castLE hq (RT.globalSlot p.1)
  | none => ⟨0, by omega⟩

/-- **The code of the image of the slot of the start** compared by the test (`1` off its guards). -/
def crSlotB (z : CrData R₀ RT H d) : Fin q :=
  match crSlots T τ z with
  | some p => Fin.castLE hq (RT.globalSlot p.2)
  | none => ⟨1, by omega⟩

/-- **The test of a carried position passes exactly when the two codes agree.** -/
theorem crTestF_iff_crSlot (z : CrData R₀ RT H d) :
    crTestF (T := T) (τ := τ) z = true ↔ crSlotA T τ hq h2 z = crSlotB T τ hq h2 z := by
  rw [crTestF_iff_crSlots]
  unfold crSlotA crSlotB
  cases crSlots T τ z with
  | none => simp [Fin.ext_iff]
  | some p =>
      simp only [Option.some.injEq, exists_eq_left']
      constructor
      · intro h
        rw [h]
      · intro h
        exact RT.globalSlot_injective (Fin.castLE_injective hq h)

end Slots

section Data

variable {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))) {d : ℕ}
  (X : CompressedExpansion R₀.signature) (letterP : Program (ℕ × Bool) ℕ PB NB)
  (letter_run : ∀ x, letterP.run x = (X.letterOf x).val) (code : RT.Perms ↪ Fin d)
  (act : H → RT.Perms → RT.Perms)

/-- **The data of the test of a carried position as a program** of the carried position and the input of the test
(`routeZstarTestP`): its offset, right lift and label, the start reader and the start of the label of its node, and
the value of its member. -/
def crDataProgram : Program ((ℕ × (ℕ × ℕ × Bool) × ℕ) × ((((List CToken × WordProgram) × List (Fin d)) ×
    (SharedPositions R₀ × (DecoProgram × List ((ℕ × ℕ) × ℕ)))) × (DecoProgram × (ℕ × ℕ)))) (CrData R₀ RT H d)
    (prodBitEncoding carriedPosBits (routeZstarBits R₀ d)) crDataBits :=
  let I := routeZstarBits R₀ d
  let ctY : Program _ ((List CToken × WordProgram) × List (Fin d)) I (exprTupleBits d) :=
    (projectFirst _ _).comp (projectFirst _ _)
  let ct : Program _ (List CToken × WordProgram) I _ := (projectFirst _ _).comp ctY
  let y : Program _ (List (Fin d)) I (listBitEncoding (finBitEncoding d)) := (projectSecond _ _).comp ctY
  let sd : Program _ (SharedPositions R₀ × (DecoProgram × List ((ℕ × ℕ) × ℕ))) I (sharedDataBits R₀) :=
    (projectSecond _ _).comp (projectFirst _ _)
  let S : Program _ (SharedPositions R₀) I (sharedPositionsBits R₀) := (projectFirst _ _).comp sd
  let pc : Program _ DecoProgram I decoProgramBits := (projectFirst _ _).comp ((projectSecond _ _).comp sd)
  let mk : Program _ (List ((ℕ × ℕ) × ℕ)) I (listBitEncoding startMarkBits) :=
    (projectSecond _ _).comp ((projectSecond _ _).comp sd)
  let tb : Program _ (DecoProgram × (ℕ × ℕ)) I (prodBitEncoding decoProgramBits (prodBitEncoding NB NB)) :=
    projectSecond _ _
  let tbl : Program _ DecoProgram I decoProgramBits := (projectFirst _ _).comp tb
  let rl : Program _ ℕ I NB := (projectFirst NB NB).comp ((projectSecond _ _).comp tb)
  let fr : Program _ ℕ I NB := (projectSecond NB NB).comp ((projectSecond _ _).comp tb)
  let offs : Program _ (List (Option (Fin R₀.letters) × H)) I (offsetListBits R₀.letters H) :=
    (liftOffsetsProgram T X letterP letter_run).comp ct
  let offsO : Program _ (List (Option (Option (Fin R₀.letters) × H))) I
      (listBitEncoding (optionBitEncoding (offsetBits R₀.letters H))) :=
    (mapFramedList (optionSome (offsetBits R₀.letters H))).comp offs
  let rlsO : Program _ (List (Option H)) I (listBitEncoding (optionBitEncoding (liftBits H))) :=
    (mapFramedList (optionSome (liftBits H))).comp ((rightLiftsProgram T X letterP letter_run).comp ct)
  let yo : Program _ (List (Option (Fin d))) I (listBitEncoding (optionBitEncoding (finBitEncoding d))) :=
    (mapFramedList (optionSome (finBitEncoding d))).comp y
  let leaves : Program _ (List (RT.Perms × H)) I (listBitEncoding (tdPairBits RT H)) :=
    (leafListProgram T code X letterP letter_run).comp ctY
  let words : Program _ (List GroupWordNode) I (listBitEncoding gwBits) :=
    (projectFirst _ _).comp ((projectSecond _ _).comp S)
  let pairs : Program _ (List (RT.Perms × H)) I (listBitEncoding (tdPairBits RT H)) :=
    (pairValsProgram act).comp (leaves.fanout words)
  let srs : Program _ (List (H × Fin R₀.letters)) I (listBitEncoding (startBits R₀ H)) :=
    (startReadersProgram X letterP).comp (offs.fanout (mk.fanout pc))
  let keys : Program _ (List (ℕ × ℕ)) I (listBitEncoding (prodBitEncoding NB NB)) :=
    (mapFramedList (projectFirst (prodBitEncoding NB NB) NB)).comp mk
  let vals : Program _ (List ℕ) I (listBitEncoding NB) :=
    (mapFramedList (projectSecond (prodBitEncoding NB NB) NB)).comp mk
  let EI := prodBitEncoding carriedPosBits I
  let cc : Program _ (ℕ × (ℕ × ℕ × Bool) × ℕ) EI carriedPosBits := entProgram carriedPosBits
  let w : Program _ ℕ EI NB := (projectFirst _ _).comp cc
  let tc : Program _ (ℕ × ℕ × Bool) EI (prodBitEncoding NB (prodBitEncoding NB BB)) :=
    (projectFirst _ _).comp ((projectSecond _ _).comp cc)
  let i : Program _ ℕ EI NB := (projectSecond _ _).comp ((projectSecond _ _).comp cc)
  let a : Program _ ℕ EI NB := (projectFirst _ _).comp tc
  let lab : Program _ (ℕ × ℕ) EI (prodBitEncoding NB NB) := CutGraph.nodeLabelProgram (inProgram tbl) (inProgram rl) (inProgram fr) a
  let z5 : Program _ (H × Fin R₀.letters) EI (startBits R₀ H) :=
    optCaseE ((firstOptionalValueForKey (prodBitEncoding NB NB) (startBits R₀ H)).comp
      (lab.fanout ((inProgram keys).fanout (inProgram srs)))) (entProgram (eI := EI) (startBits R₀ H))
      ((constant _ (liftBits H) 1).fanout ((labelDefaultProgram X letterP).comp ((inProgram pc).fanout lab)))
  let z6 : Program _ (Option (Fin d)) EI (optionBitEncoding (finBitEncoding d)) :=
    optCaseE ((firstOptionalValueForKey (prodBitEncoding NB NB) NB).comp (lab.fanout ((inProgram keys).fanout (inProgram vals))))
      (getDP (entProgram (eI := EI) NB) (inProgram (inProgram yo)) none) (constant _ _ none)
  let data : Program _ (CrData R₀ RT H d) EI crDataBits :=
    (getDP i (inProgram offsO) none).fanout ((getDP i (inProgram rlsO) none).fanout ((getDP i (inProgram yo) none).fanout
      (z5.fanout (z6.fanout (getDP w (inProgram pairs) (1, 1))))))
  data

/-- **The data program computes the data of the test of a carried position** (`crDataOf`) at the offsets and the
right lifts of the variables of `c`, the labels of the nodes read off the replayed program of the starts, the values
of the members at the pairs of the leaves and the letters of the labels of the program. -/
theorem crDataProgram_run (hact : ∀ t g, τ t * RT.slotSigma g = RT.slotSigma (act t g) * τ t)
    (hmul : ∀ t u, τ (t * u) = τ t * τ u) (e : ℕ × (ℕ × ℕ × Bool) × ℕ) (c : CExpr R₀.signature) (ws : WordProgram)
    (y : List (Fin d)) (S : SharedPositions R₀) (Pc : DecoProgram) (mk : List ((ℕ × ℕ) × ℕ)) (tbl : DecoProgram)
    (rl fr : ℕ) :
    (crDataProgram T X letterP letter_run code act).run (e, ((((c.tokens, ws), y), (S, (Pc, mk))), (tbl, (rl, fr)))) =
      crDataOf (CExpr.liftOffsets T X ws c) (CExpr.rightLifts T X ws c) y mk (CutGraph.nodeLabelT tbl rl fr)
        (fun w => ((pairValue hact hmul S.words (liftLeaf T code (EvenProg.outPC T X ws) c y) w).left,
          (pairValue hact hmul S.words (liftLeaf T code (EvenProg.outPC T X ws) c y) w).right)) (labelDefault X Pc)
        e := by
  have hleaf : (fun j => (leafList T code (CExpr.occLifts (EvenProg.outPC T X ws) 1 c) y).getD j (1, 1)) =
      liftLeaf T code (EvenProg.outPC T X ws) c y :=
    funext (leafList_getD T code (EvenProg.outPC T X ws) c y)
  have h1 : (projectFirst (prodBitEncoding NB NB) NB).run = Prod.fst := funext fun _ => rfl
  have h2 : (projectSecond (prodBitEncoding NB NB) NB).run = Prod.snd := funext fun _ => rfl
  simp only [crDataProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, getDP_run, inProgram_run,
    entProgram_run, mapFramedList_run, liftOffsetsProgram_run, rightLiftsProgram_run, leafListProgram_run,
    pairValsProgram_run, startReadersProgram_run X letterP letter_run, hleaf, pairValuesFrom_getD hact hmul,
    CutGraph.nodeLabelProgram_run, optCaseE_run, firstOptionalValueForKey_run, constant_run, h1, h2,
    labelDefaultProgram_run X letterP letter_run]
  unfold crDataOf
  have hsome : ∀ {α : Type} (en : BitEncoding α), (optionSome en).run = some := fun _ => rfl
  simp only [hsome, getD_map_some]
  rw [← CoreProg.lookup_eq_getElem?_idxOf mk, ← find?_fst_map_snd]
  cases mk.find? (fun s => s.1 == CutGraph.nodeLabelT tbl rl fr e.2.1.1) <;> rfl

end Data

section Labels

variable {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))) {d : ℕ}
  (X : CompressedExpansion R₀.signature) (letterP : Program (ℕ × Bool) ℕ PB NB)
  (letter_run : ∀ x, letterP.run x = (X.letterOf x).val) (code : RT.Perms ↪ Fin d)
  (act : H → RT.Perms → RT.Perms)
  (hact : ∀ t g, τ t * RT.slotSigma g = RT.slotSigma (act t g) * τ t) (hmul : ∀ t u, τ (t * u) = τ t * τ u)
  {q : ℕ} (hq : RT.slotWidth ≤ q) (h2 : 2 ≤ q)

/-- **The data of the test at the carried position `k`** of the shared positions `S`, at the tuple `y`. -/
def crDataAt (c : CExpr R₀.signature) (ws : WordProgram) (y : List (Fin d)) (S : SharedPositions R₀)
    (Pc : DecoProgram) (mk : List ((ℕ × ℕ) × ℕ)) (tbl : DecoProgram) (rl fr : ℕ) (k : ℕ) : CrData R₀ RT H d :=
  crDataOf (CExpr.liftOffsets T X ws c) (CExpr.rightLifts T X ws c) y mk (CutGraph.nodeLabelT tbl rl fr)
    (fun w => ((pairValue hact hmul S.words (liftLeaf T code (EvenProg.outPC T X ws) c y) w).left,
      (pairValue hact hmul S.words (liftLeaf T code (EvenProg.outPC T X ws) c y) w).right)) (labelDefault X Pc)
    (S.carried.getD k (0, (0, 0, false), 0))

/-- **The label `l` of the gate**: at the carried position `l / 2`, the code of the slot of the label of its variable
for even `l`, the code of the image of the slot of its start for odd `l`. -/
def crLabel (c : CExpr R₀.signature) (ws : WordProgram) (y : List (Fin d)) (S : SharedPositions R₀)
    (Pc : DecoProgram) (mk : List ((ℕ × ℕ) × ℕ)) (tbl : DecoProgram) (rl fr : ℕ) (l : ℕ) : Fin q :=
  if 0 < l % 2 then crSlotB T τ hq h2 (crDataAt T τ X code act hact hmul c ws y S Pc mk tbl rl fr (l / 2))
  else crSlotA T τ hq h2 (crDataAt T τ X code act hact hmul c ws y S Pc mk tbl rl fr (l / 2))

/-- **The test of the carried positions passes exactly when the two labels of every carried position agree**
(Lemma 14.36). -/
theorem routeZstarTestP_iff_crLabel (c : CExpr R₀.signature) (ws : WordProgram) (y : List (Fin d))
    (S : SharedPositions R₀) (Pc : DecoProgram) (mk : List ((ℕ × ℕ) × ℕ)) (tbl : DecoProgram) (rl fr : ℕ) :
    (routeZstarTestP T τ X letterP letter_run code act).run ((((c.tokens, ws), y), (S, (Pc, mk))), (tbl, (rl, fr))) =
        true ↔
      ∀ k < S.carried.length, crLabel T τ X code act hact hmul hq h2 c ws y S Pc mk tbl rl fr (2 * k) =
        crLabel T τ X code act hact hmul hq h2 c ws y S Pc mk tbl rl fr (2 * k + 1) := by
  rw [routeZstarTestP_run T τ X letterP letter_run code act hact hmul]
  have e0 : ∀ k, ¬ 0 < 2 * k % 2 := fun k => by omega
  have e1 : ∀ k, 0 < (2 * k + 1) % 2 := fun k => by omega
  have d0 : ∀ k, 2 * k / 2 = k := fun k => by omega
  have d1 : ∀ k, (2 * k + 1) / 2 = k := fun k => by omega
  simp only [crLabel, e0, e1, d0, d1, ite_false, ite_true]
  constructor
  · intro h k hk
    have := h _ (List.getElem_mem hk)
    rw [crTestF_iff_crSlot T τ hq h2] at this
    unfold crDataAt
    rw [List.getD_eq_getElem _ _ hk]
    exact this
  · intro h e he
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
    rw [crTestF_iff_crSlot T τ hq h2]
    have := h k hk
    unfold crDataAt at this
    rwa [List.getD_eq_getElem _ _ hk] at this

variable {Xi : Type} {enc : BitEncoding Xi}
  (ctProgram : Program Xi (List CToken × WordProgram) enc
    (prodBitEncoding (listBitEncoding ctokenBits) (listBitEncoding wordNodeBits)))
  (sdP : Program Xi (SharedPositions R₀ × (DecoProgram × List ((ℕ × ℕ) × ℕ))) enc (sharedDataBits R₀))
  (labP : Program Xi (DecoProgram × (ℕ × ℕ)) enc (prodBitEncoding decoProgramBits (prodBitEncoding NB NB)))
  (codesP : Program (Xi × List (Fin q)) (List (Fin d)) (prodBitEncoding enc (listBitEncoding (finBitEncoding q)))
    (listBitEncoding (finBitEncoding d)))

/-- **The query of the labels of the gate** (Lemma 12.4: the label read at a complete assignment), input
`((x, l), a)`: the codes of `a`, the data of the test at the carried position `l / 2` on the data programs at `x`,
and the code of the slot compared by the test, by the parity of `l`. -/
def crLabelP : Program ((Xi × ℕ) × List (Fin q)) (Fin q)
    (prodBitEncoding (prodBitEncoding enc NB) (listBitEncoding (finBitEncoding q))) (finBitEncoding q) :=
  let xi : Program ((Xi × ℕ) × List (Fin q)) Xi _ enc := (projectFirst _ _).comp (projectFirst _ _)
  let l : Program ((Xi × ℕ) × List (Fin q)) ℕ _ NB := (projectSecond _ _).comp (projectFirst _ _)
  let a : Program ((Xi × ℕ) × List (Fin q)) (List (Fin q)) _ _ := projectSecond _ _
  let inp := (((ctProgram.comp xi).fanout (codesP.comp (xi.fanout a))).fanout (sdP.comp xi)).fanout (labP.comp xi)
  let S : Program _ (SharedPositions R₀) _ (sharedPositionsBits R₀) := (projectFirst _ _).comp (sdP.comp xi)
  let carried : Program _ (List (ℕ × (ℕ × ℕ × Bool) × ℕ)) _ (listBitEncoding carriedPosBits) :=
    (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp S)))
  let dm := naturalDivMod.comp (l.fanout (constant _ NB 2))
  let e := getDP ((projectFirst NB NB).comp dm) carried (0, (0, 0, false), 0)
  let D := (crDataProgram T X letterP letter_run code act).comp (e.fanout inp)
  ifProgram (ltP (constant _ NB 0) ((projectSecond NB NB).comp dm))
    ((ofFiniteDomain crDataBits (finBitEncoding q) (crSlotB T τ hq h2)).comp D)
    ((ofFiniteDomain crDataBits (finBitEncoding q) (crSlotA T τ hq h2)).comp D)

/-- **The query reads the labels of the gate.** -/
theorem crLabelProgram_run (x : Xi) (l : ℕ) (a : List (Fin q)) (c : CExpr R₀.signature) (ws : WordProgram)
    (S : SharedPositions R₀) (Pc : DecoProgram) (mk : List ((ℕ × ℕ) × ℕ)) (tbl : DecoProgram) (rl fr : ℕ)
    (hct : ctProgram.run x = (c.tokens, ws)) (hsd : sdP.run x = (S, (Pc, mk))) (hlb : labP.run x = (tbl, (rl, fr))) :
    (crLabelP T τ X letterP letter_run code act hq h2 ctProgram sdP labP codesP).run ((x, l), a) =
      crLabel T τ X code act hact hmul hq h2 c ws (codesP.run (x, a)) S Pc mk tbl rl fr l := by
  by_cases h : 0 < l % 2
  · simp only [crLabelP, ifProgram_run, ltP_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
      constant_run, naturalDivMod_run, getDP_run, ofFiniteDomain_run, hct, hsd, hlb, h, decide_true, ite_true,
      crLabel, crDataAt]
    rw [crDataProgram_run T τ X letterP letter_run code act hact hmul]
  · simp only [crLabelP, ifProgram_run, ltP_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
      constant_run, naturalDivMod_run, getDP_run, ofFiniteDomain_run, hct, hsd, hlb, h, decide_false, ite_false,
      crLabel, crDataAt, Bool.false_eq_true]
    rw [crDataProgram_run T τ X letterP letter_run code act hact hmul]

/-- **The carried positions of the shared positions at the input**, as a program: one equality of the gate each. -/
def crCarriedProgram : Program Xi (List (ℕ × (ℕ × ℕ × Bool) × ℕ)) enc (listBitEncoding carriedPosBits) :=
  (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
    ((projectFirst _ _).comp sdP))))

/-- Running the program `crCarriedProgram sdP` on `x` returns `(sdP.run x).1.carried`. -/
@[simp] theorem crCarriedProgram_run (x : Xi) : (crCarriedProgram sdP).run x = (sdP.run x).1.carried := rfl

include hact hmul in
/-- **The gate passes the codes of a tuple exactly when the two labels read by the query agree at every carried
position** (Lemma 14.36). -/
theorem routeZstarGateP_iff_crLabelP (x : Xi) (a : List (Fin q)) (c : CExpr R₀.signature) (ws : WordProgram)
    (hct : ctProgram.run x = (c.tokens, ws)) :
    (routeZstarGateP T τ X letterP letter_run code act ctProgram sdP labP).run (x, codesP.run (x, a)) = true ↔
      ∀ k < ((crCarriedProgram sdP).run x).length,
        (crLabelP T τ X letterP letter_run code act hq h2 ctProgram sdP labP codesP).run ((x, 2 * k), a) =
          (crLabelP T τ X letterP letter_run code act hq h2 ctProgram sdP labP codesP).run ((x, 2 * k + 1), a) := by
  rcases hsd : sdP.run x with ⟨S, Pc, mk⟩
  rcases hlb : labP.run x with ⟨tbl, rl, fr⟩
  rw [routeZstarGateProgram_run, hct, hsd, hlb, routeZstarTestP_iff_crLabel T τ X letterP letter_run code act hact hmul hq h2,
    crCarriedProgram_run, hsd]
  simp only [crLabelProgram_run T τ X letterP letter_run code act hact hmul hq h2 ctProgram sdP labP codesP x _ a c ws S Pc mk tbl
    rl fr hct hsd hlb]

end Labels

end SymPlGH.Record.Direct
