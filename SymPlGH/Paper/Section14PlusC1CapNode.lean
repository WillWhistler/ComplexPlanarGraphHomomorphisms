module

public import SymPlGH.Paper.Section14PlusC1CapKeys
public import SymPlGH.Paper.Section14PlusC1CupNode
public import SymPlGH.Paper.Section14PlusDiscTextGeometryKeySimple
public import SymPlGH.Paper.Section14RecordPlusDecoProgramPorts
public import SymPlGH.Paper.Section14RecordProgramOpsRerootP

/-!
# The rows of the parts of the pairings of a node as a program (Lemma 14.36)

The program of a node (`capNodeP`) writes the rows of the node at the leaf zero as keys (`capKK`), from the keys of its
children in the table, the leaves of its children and the data of the node (the data of the rows of the cups,
`CupData`, with the leaves of the caps and the first items of a map of a rotated form, `CapData`): `capNodeP_run`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run RB PB)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run natProgram natProgram_run natPairP natPairP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run addP addP_run isNatProgram
  isNatProgram_run singleProgram singleProgram_run)

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)

/-- The keys of a child in the table are its rows at the leaf zero; none for a later node. -/
def CapTabOK (r : Record) (tab : List KK) (i a : ℕ) : Prop :=
  tab.getD a ([], []) = capKK (if a < i then Record.capRows Cat K r leg cands a 0 else ([], []))

theorem cap_child_rows_shift (r : Record) (i a : ℕ) (p : List Step) :
    (if _h : a < i then Record.capRows Cat K r leg cands a (Record.childOff Cat K r i p 0) else ([], [])) =
      capShift2 (Record.childOff Cat K r i p 0)
        (if a < i then Record.capRows Cat K r leg cands a 0 else ([], [])) := by
  by_cases ha : a < i
  · simp only [dite_eq_left ha, ite_eq_left ha]
    have := Record.capRows_add Cat K r leg cands a (Record.childOff Cat K r i p 0) 0
    simpa using this
  · simp only [dite_eq_right ha, ite_eq_right ha]; rfl

/-- **The first items of the map of a rotated form**, at its target split. -/
def Record.rotMapItems (r : Record) (j k : ℕ) : Option (List Item) := Record.rotData K r j k

variable {I : Type} {eI : BitEncoding I} (recP : Program I Record eI recordData)
  (offP : Program (I × (ℕ × List Step)) ℕ (prodBitEncoding eI (prodBitEncoding NB stepsBits)) NB)
  (bodyP : Program (I × (ℕ × ℕ)) (List Item) (prodBitEncoding eI (prodBitEncoding NB NB)) ItemsB)
  (tracesP : Program (I × ℕ) (Option (List (List Step × ℕ))) (prodBitEncoding eI NB)
    (optionBitEncoding (listBitEncoding traceBits)))
  (mcompP : Program (I × ℕ) Bool (prodBitEncoding eI NB) BB)
  (rotItemsP : Program (I × ℕ) (Option (List Item)) (prodBitEncoding eI NB) (optionBitEncoding ItemsB))
  (rotPathP : Program (I × ℕ) (Option (List Step)) (prodBitEncoding eI NB) (optionBitEncoding stepsBits))
  (portLeafP : Program (I × (ℕ × ℕ)) ℕ (prodBitEncoding eI (prodBitEncoding NB NB)) NB)
  (placePortP : Program (I × ℕ) (Option ℕ) (prodBitEncoding eI NB) (optionBitEncoding NB))
  (cupLenP : Program (I × ℕ) ℕ (prodBitEncoding eI NB) NB)
  (closeP : Program (I × ℕ) Bool (prodBitEncoding eI NB) BB)
  (rmItemsP : Program (I × ℕ) (Option (List Item)) (prodBitEncoding eI NB) (optionBitEncoding ItemsB))
  (CP : Cat.Programs)

/-- **The further data of the rows of the parts of the pairings at the node `i`**: the leaves of the caps of a closing,
of a rotation and of a map of a rotated form, and the first items of a map of a rotated form. -/
def CapData (i : ℕ) (x : I) : ENode → Prop
  | .close _ _ _ => KOffOK Cat K offP (recP.run x) x i [Step.compR, Step.tens_r, Step.tens_l]
  | .rotate _ _ => KOffOK Cat K offP (recP.run x) x i [Step.compR, Step.compR, Step.tens_l]
  | .rotMap _ _ j k => KOffOK Cat K offP (recP.run x) x i [Step.compR, Step.compR, Step.compR, Step.tens_l] ∧
      rmItemsP.run (x, i) = Record.rotMapItems K (recP.run x) j k
  | _ => True

/-- The ports of a list of ports as pairs of numbers, as a program. -/
def capPortsEncP {J : Type} {eJ : BitEncoding J} (ps : Program J (List (ℕ × Bool)) eJ RB) :
    Program J (List (ℕ × ℕ)) eJ (listBitEncoding (prodBitEncoding NB NB)) :=
  mapWithProgram ps (((projectFirst NB BB).comp (entProgram (eI := eJ) PB)).fanout
    (boolNatP ((projectSecond NB BB).comp (entProgram (eI := eJ) PB))))

theorem capPortsEncP_run {J : Type} {eJ : BitEncoding J} (ps : Program J (List (ℕ × Bool)) eJ RB) (z : J) :
    (capPortsEncP ps).run z = capPortsEnc (some (ps.run z)) := by
  simp [capPortsEncP, capPortsEnc, mapWithProgram_run, entProgram_run]

/-- The own row of a part of a pairing, with the kind `kind`, the ports `ports` and the leaf `oT`. -/
def capOwnKP (kind : ℕ) (ports : Program (KJ I) (List (ℕ × ℕ)) (kjB eI) (listBitEncoding (prodBitEncoding NB NB)))
    (oT : Program (KJ I) ℕ (kjB eI) NB) : Program (KJ I) (List Step × OccKey) (kjB eI) keyB :=
  (constant _ stepsBits pairPartSteps).fanout ((natProgram kind).fanout (ports.fanout (natPairP oT (natProgram 0))))

theorem capOwnKP_none (oT : Program (KJ I) ℕ (kjB eI) NB) (z : KJ I) :
    (capOwnKP 0 (constant _ _ []) oT).run z = capEncR (pairPartSteps, oT.run z, none) := by
  simp [capOwnKP, capEncR, capKind, capPortsEnc]

theorem capOwnKP_some (ps : Program (KJ I) (List (ℕ × Bool)) (kjB eI) RB) (oT : Program (KJ I) ℕ (kjB eI) NB)
    (z : KJ I) :
    (capOwnKP 2 (capPortsEncP ps) oT).run z = capEncR (pairPartSteps, oT.run z, some (ps.run z)) := by
  simp [capOwnKP, capEncR, capKind, capPortsEncP_run]

/-- **The rows of a juxtaposition or of a tensor product of maps.** -/
def capJuxtP : Program (KJ I) KK (kjB eI) kkB :=
  let oL := kOffP offP [Step.tens_l]
  let oR := kOffP offP [Step.tens_r]
  (appP (kPrefP [Step.tens_l] (kShiftP oL (kFst (kChildP 0))))
      (kPrefP [Step.tens_r, Step.tens_l] (kShiftP oR (kFst (kChildP 1))))).fanout
    (appP (kShiftP oL (kSnd (kChildP 0)))
      (prefKeysP (tensRsP (bodyP.comp (kXP.fanout (kIP.fanout (kArgP 0))))) (kShiftP oR (kSnd (kChildP 1)))))

/-- **The rows of a map applied** (children: the map at the field `0`). -/
def capApplyP : Program (KJ I) KK (kjB eI) kkB :=
  kDiscP (kPrefP [Step.compR] (kShiftP (kOffP offP [Step.compR]) (kSnd (kChildP 0))))

/-- **The rows of a composite**, with the choice read by `mcompP`. -/
def capMcompP : Program (KJ I) KK (kjB eI) kkB :=
  kDiscP (ifProgram (mcompP.comp (kXP.fanout kIP)) (kShiftP (kOffP offP [Step.compL]) (kFst (kChildP 0)))
    (kPrefP [Step.compR] (kShiftP (kOffP offP [Step.compR]) (kSnd (kChildP 1)))))

/-- **The rows of a closing**, where its items split: those of its disc, then its own cap. -/
def capCloseNP : Program (KJ I) KK (kjB eI) kkB :=
  ifProgram (closeP.comp (kXP.fanout kIP))
    (kDiscP (appP (kPrefP [Step.compL] (kShiftP (kOffP offP [Step.compL]) (kFst (kChildP 0))))
      (singleProgram (capOwnKP 0 (constant _ _ []) (kOffP offP [Step.compR, Step.tens_r, Step.tens_l])))))
    (constant _ kkB ([], []))

/-- **The rows of a rotation**, with its first items read by `rotItemsP`: those of its disc, then its own caps. -/
def capRotateP : Program (KJ I) KK (kjB eI) kkB :=
  let it := rotItemsP.comp (kXP.fanout kIP)
  ifProgram ((optionIsSome _).comp it)
    (kDiscP (appP (prefKeysP (appP (constant _ stepsBits [Step.compL]) (p36WrapStepsP ((optionGetD _ []).comp it)))
      (kShiftP (kOffP offP [Step.compR, Step.compL, Step.tens_r, Step.tens_l]) (kFst (kChildP 0))))
      (singleProgram (capOwnKP 2 (capPortsEncP (portsP CP (kWsP recP) ((optionGetD _ []).comp it)))
        (kOffP offP [Step.compR, Step.compR, Step.tens_l])))))
    (constant _ kkB ([], []))

/-- **The rows of a map of a rotated form**, with the path to the disc of the map of the form read by `rotPathP` and
the first items by `rmItemsP`: those of the disc of the map of the form, then its own caps. -/
def capRotMapP : Program (KJ I) KK (kjB eI) kkB :=
  let rp := rotPathP.comp (kXP.fanout kIP)
  let it := rmItemsP.comp (kXP.fanout kIP)
  ifProgram ((optionIsSome _).comp rp)
    (kDiscP (appP (prefKeysP ((optionGetD _ []).comp rp)
      (kShiftP (kOffP offP [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_l]) (kFst (kChildP 2))))
      (singleProgram (capOwnKP 2 (capPortsEncP (portsP CP (kWsP recP) ((optionGetD _ []).comp it)))
        (kOffP offP [Step.compR, Step.compR, Step.compR, Step.tens_l])))))
    (constant _ kkB ([], []))

/-- **The rows of a placed cup**, with the traces read by `tracesP`. -/
def capPlaceP : Program (KJ I) KK (kjB eI) kkB :=
  let tr := tracesP.comp (kXP.fanout kIP)
  let disc : Program (KJ I) KeyList (kjB eI) geomKeysBits :=
    ifProgram ((optionIsSome _).comp tr) (keyTrP ((optionGetD _ []).comp tr)
      (kShiftP (kOffP offP [Step.compL]) (kFst (kChildP 1)))) (constant _ geomKeysBits [])
  kDiscP disc

/-- **The program of a node**: the rows of its kind at a kept node, none otherwise. -/
def capNodeP : Program (KJ I) KK (kjB eI) kkB :=
  let t := kTagP (I := I) (eI := eI)
  let none : Program (KJ I) KK (kjB eI) kkB := constant _ kkB ([], [])
  ifProgram kMarkP
    (ifProgram (isNatProgram t 2) (capJuxtP offP bodyP) <|
      ifProgram (isNatProgram t 11) (capJuxtP offP bodyP) <|
      ifProgram (isNatProgram t 3) (capPlaceP offP tracesP) <|
      ifProgram (isNatProgram t 4) (capRotateP Cat recP offP rotItemsP CP) <|
      ifProgram (isNatProgram t 5) (capCloseNP offP closeP) <|
      ifProgram (isNatProgram t 6) (capApplyP offP) <|
      ifProgram (isNatProgram t 7) (cupScalarP offP) <|
      ifProgram (isNatProgram t 12) (capMcompP offP mcompP) <|
      ifProgram (isNatProgram t 15) (capRotMapP Cat recP offP rotPathP rmItemsP CP) none)
    none

variable (tab : List KK) (bm : Bool) (i : ℕ) (x : I)

theorem capJuxtP_run_juxt {a b : ℕ} (hE : (recP.run x).exprs[i]? = some (.juxt a b))
    (hd : CupData Cat K leg cands recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP cupLenP
      closeP i x (.juxt a b))
    (hA : CapTabOK Cat K leg cands (recP.run x) tab i a) (hB : CapTabOK Cat K leg cands (recP.run x) tab i b) :
    (capJuxtP offP bodyP).run (tab, ((bm, (i, .juxt a b)), x)) =
      capKK (Record.capRows Cat K (recP.run x) leg cands i 0) := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hE
  obtain ⟨hbody, hl, hr⟩ := hd
  unfold KOffOK at hl hr
  rw [Record.capRows, dite_eq_left hi]
  simp only [he]
  unfold CapTabOK at hA hB
  simp only [cap_child_rows_shift Cat K leg cands (recP.run x) i a,
    cap_child_rows_shift Cat K leg cands (recP.run x) i b]
  generalize (if a < i then Record.capRows Cat K (recP.run x) leg cands a 0 else ([], [])) = RA at hA
  generalize (if b < i then Record.capRows Cat K (recP.run x) leg cands b 0 else ([], [])) = RB at hB
  simp only [capJuxtP, Program.fanout_run, appP_run, kPref_run, kShift_run, Program.comp_run, getDP_run,
    projectFirst_run, projectSecond_run, constant_run, enodeFieldsP_run, natProgram_run, ENode.fields,
    List.getD_cons_zero, List.getD_cons_succ, shiftWrapKeysP_run, prefKeysP_run, tensRsP_run, hbody, hl, hr, hA, hB,
    kOffP, kXP, kIP, kArgP, kChildP, kFst, kSnd, kTabP]
  simp [capKK, capEncR, capPrefR, capShiftR, capShift2, shiftWrapKey, prefK, shiftK, Function.comp_def]

theorem capJuxtP_run_mtensor {a b : ℕ} (hE : (recP.run x).exprs[i]? = some (.mtensor a b))
    (hd : CupData Cat K leg cands recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP cupLenP
      closeP i x (.mtensor a b))
    (hA : CapTabOK Cat K leg cands (recP.run x) tab i a) (hB : CapTabOK Cat K leg cands (recP.run x) tab i b) :
    (capJuxtP offP bodyP).run (tab, ((bm, (i, .mtensor a b)), x)) =
      capKK (Record.capRows Cat K (recP.run x) leg cands i 0) := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hE
  obtain ⟨hbody, -, hl, hr⟩ := hd
  unfold KOffOK at hl hr
  rw [Record.capRows, dite_eq_left hi]
  simp only [he]
  unfold CapTabOK at hA hB
  simp only [cap_child_rows_shift Cat K leg cands (recP.run x) i a,
    cap_child_rows_shift Cat K leg cands (recP.run x) i b]
  generalize (if a < i then Record.capRows Cat K (recP.run x) leg cands a 0 else ([], [])) = RA at hA
  generalize (if b < i then Record.capRows Cat K (recP.run x) leg cands b 0 else ([], [])) = RB at hB
  simp only [capJuxtP, Program.fanout_run, appP_run, kPref_run, kShift_run, Program.comp_run, getDP_run,
    projectFirst_run, projectSecond_run, constant_run, enodeFieldsP_run, natProgram_run, ENode.fields,
    List.getD_cons_zero, List.getD_cons_succ, shiftWrapKeysP_run, prefKeysP_run, tensRsP_run, hbody, hl, hr, hA, hB,
    kOffP, kXP, kIP, kArgP, kChildP, kFst, kSnd, kTabP]
  simp [capKK, capEncR, capPrefR, capShiftR, capShift2, shiftWrapKey, prefK, shiftK, Function.comp_def]

theorem capScalarP_run {a c : ℕ} (hE : (recP.run x).exprs[i]? = some (.scalar c a))
    (hd : CupData Cat K leg cands recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP cupLenP
      closeP i x (.scalar c a))
    (hA : CapTabOK Cat K leg cands (recP.run x) tab i a) :
    (cupScalarP offP).run (tab, ((bm, (i, .scalar c a)), x)) =
      capKK (Record.capRows Cat K (recP.run x) leg cands i 0) := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hE
  have hl : offP.run (x, (i, [])) = Record.childOff Cat K (recP.run x) i [] 0 := hd
  rw [Record.capRows, dite_eq_left hi]
  simp only [he]
  unfold CapTabOK at hA
  simp only [cap_child_rows_shift Cat K leg cands (recP.run x) i a]
  generalize (if a < i then Record.capRows Cat K (recP.run x) leg cands a 0 else ([], [])) = RA at hA
  simp only [cupScalarP, Program.fanout_run, kShift_run, Program.comp_run, getDP_run,
    projectFirst_run, projectSecond_run, constant_run, enodeFieldsP_run, natProgram_run, ENode.fields,
    List.getD_cons_zero, List.getD_cons_succ, shiftWrapKeysP_run, hA, hl, kOffP, kXP, kIP, kArgP, kChildP, kFst,
    kSnd, kTabP]
  simp [capKK, capEncR, capShiftR, capShift2, shiftWrapKey, shiftK, Function.comp_def]

theorem capApplyP_run {a m : ℕ} (hE : (recP.run x).exprs[i]? = some (.apply m a))
    (hd : CupData Cat K leg cands recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP cupLenP
      closeP i x (.apply m a))
    (hM : CapTabOK Cat K leg cands (recP.run x) tab i m) :
    (capApplyP offP).run (tab, ((bm, (i, .apply m a)), x)) =
      capKK (Record.capRows Cat K (recP.run x) leg cands i 0) := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hE
  simp only [CupData, KOffOK] at hd
  obtain ⟨-, hr⟩ := hd
  rw [Record.capRows, dite_eq_left hi]
  simp only [he]
  unfold CapTabOK at hM
  simp only [cap_child_rows_shift Cat K leg cands (recP.run x) i m]
  generalize (if m < i then Record.capRows Cat K (recP.run x) leg cands m 0 else ([], [])) = RM at hM
  simp only [capApplyP, Program.fanout_run, kPref_run, kShift_run, Program.comp_run, getDP_run,
    projectFirst_run, projectSecond_run, constant_run, enodeFieldsP_run, natProgram_run, ENode.fields,
    List.getD_cons_zero, List.getD_cons_succ, shiftWrapKeysP_run, prefKeysP_run, hM, hr, kOffP, kXP, kIP, kArgP,
    kChildP, kFst, kSnd, kTabP]
  simp [capKK, capEncR, capPrefR, capShiftR, capShift2, shiftWrapKey, prefK, shiftK, Function.comp_def]

theorem capMcompP_run {a b : ℕ} (hE : (recP.run x).exprs[i]? = some (.mcomp a b))
    (hd : CupData Cat K leg cands recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP cupLenP
      closeP i x (.mcomp a b))
    (hA : CapTabOK Cat K leg cands (recP.run x) tab i a) (hB : CapTabOK Cat K leg cands (recP.run x) tab i b) :
    (capMcompP offP mcompP).run (tab, ((bm, (i, .mcomp a b)), x)) =
      capKK (Record.capRows Cat K (recP.run x) leg cands i 0) := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hE
  simp only [CupData, KOffOK] at hd
  obtain ⟨hm, hl, hr⟩ := hd
  rw [Record.capRows, dite_eq_left hi]
  simp only [he]
  unfold CapTabOK at hA hB
  simp only [cap_child_rows_shift Cat K leg cands (recP.run x) i a,
    cap_child_rows_shift Cat K leg cands (recP.run x) i b]
  generalize (if a < i then Record.capRows Cat K (recP.run x) leg cands a 0 else ([], [])) = RA at hA
  generalize (if b < i then Record.capRows Cat K (recP.run x) leg cands b 0 else ([], [])) = RB at hB
  unfold Record.mcompData' at hm
  generalize (Record.envParts' Cat leg cands K (recP.run x) i a).disc = od at hm ⊢
  generalize (Record.envParts' Cat leg cands K (recP.run x) i b).port = op at hm ⊢
  generalize ((recP.run x).exprLegs K b).map Prod.snd = oT at hm ⊢
  rcases od with _ | Δ <;> rcases op with _ | t <;> rcases oT with _ | T <;> dsimp only at hm ⊢
  all_goals try (by_cases hc : t.atoms = 0 ∧ GapsOK Cat (recP.run x).program Δ T <;>
    simp only [hc, decide_true, decide_false, and_self, ite_true, ite_false] at hm ⊢)
  all_goals simp only [capMcompP, hm, Program.fanout_run, appP_run, kPref_run, kShift_run, Program.comp_run,
    getDP_run, projectFirst_run, projectSecond_run, constant_run, enodeFieldsP_run, natProgram_run, ENode.fields,
    List.getD_cons_zero, List.getD_cons_succ, shiftWrapKeysP_run, prefKeysP_run, ifProgram_run, kOffP, kXP, kIP,
    kArgP, kChildP, kFst, kSnd, kTabP, hA, hB, hl, hr]
  all_goals simp [capKK, capEncR, capPrefR, capShiftR, capShift2, shiftWrapKey, prefK, shiftK, Function.comp_def]

theorem capCloseNP_run {a n p : ℕ} (hE : (recP.run x).exprs[i]? = some (.close a n p))
    (hd : CupData Cat K leg cands recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP cupLenP
      closeP i x (.close a n p))
    (hd' : CapData Cat K recP offP rmItemsP i x (.close a n p))
    (hA : CapTabOK Cat K leg cands (recP.run x) tab i a) :
    (capCloseNP offP closeP).run (tab, ((bm, (i, .close a n p)), x)) =
      capKK (Record.capRows Cat K (recP.run x) leg cands i 0) := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hE
  simp only [CupData, KOffOK] at hd
  simp only [CapData, KOffOK] at hd'
  obtain ⟨hc, hl⟩ := hd
  rw [Record.capRows, dite_eq_left hi]
  simp only [he]
  unfold CapTabOK at hA
  simp only [cap_child_rows_shift Cat K leg cands (recP.run x) i a]
  generalize (if a < i then Record.capRows Cat K (recP.run x) leg cands a 0 else ([], [])) = RA at hA
  generalize ((recP.run x).exprLegs K a).bind (fun la => (splitItems (recP.run x).program n la.2).bind fun c =>
    (splitItems (recP.run x).program (2 * ((recP.run x).program.word p).length) c.2).map fun d => (c, d)) = ocd at hc ⊢
  rcases ocd with _ | cd <;> dsimp only at hc ⊢
  · simp [capCloseNP, ifProgram_run, Program.comp_run, Program.fanout_run, kXP, kIP, projectFirst_run,
      projectSecond_run, hc, constant_run, capKK]
  simp only [capCloseNP, hc, Program.fanout_run, appP_run, kPref_run, kShift_run, Program.comp_run, getDP_run,
    projectFirst_run, projectSecond_run, constant_run, enodeFieldsP_run, natProgram_run, ENode.fields,
    List.getD_cons_zero, List.getD_cons_succ, shiftWrapKeysP_run, prefKeysP_run, ifProgram_run, kOffP, kXP, kIP,
    kArgP, kChildP, kFst, kSnd, kTabP, hA, hl, singleProgram_run, capOwnKP_none, Option.isSome_some, ite_true]
  simp [capKK, capEncR, capPrefR, capShiftR, capShift2, shiftWrapKey, prefK, shiftK, Function.comp_def, hd', capKind,
    capPortsEnc, kOffP, kXP, kIP]

theorem capRotateP_run {a k : ℕ} (hE : (recP.run x).exprs[i]? = some (.rotate a k))
    (hd : CupData Cat K leg cands recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP cupLenP
      closeP i x (.rotate a k))
    (hd' : CapData Cat K recP offP rmItemsP i x (.rotate a k))
    (hA : CapTabOK Cat K leg cands (recP.run x) tab i a) :
    (capRotateP Cat recP offP rotItemsP CP).run (tab, ((bm, (i, .rotate a k)), x)) =
      capKK (Record.capRows Cat K (recP.run x) leg cands i 0) := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hE
  simp only [CupData, KOffOK] at hd
  simp only [CapData, KOffOK] at hd'
  obtain ⟨hit, hl⟩ := hd
  rw [Record.capRows, dite_eq_left hi]
  simp only [he]
  unfold CapTabOK at hA
  simp only [cap_child_rows_shift Cat K leg cands (recP.run x) i a]
  generalize (if a < i then Record.capRows Cat K (recP.run x) leg cands a 0 else ([], [])) = RA at hA
  unfold Record.rotData at hit
  generalize ((recP.run x).exprLegs K a).bind (fun la => splitItems (recP.run x).program k la.2) = oc at hit ⊢
  rcases oc with _ | c <;> dsimp only at hit ⊢
  · simp [capRotateP, ifProgram_run, Program.comp_run, Program.fanout_run, kXP, kIP, projectFirst_run,
      projectSecond_run, hit, constant_run, capKK]
  simp only [capRotateP, hit, Program.fanout_run, appP_run, kPref_run, kShift_run, Program.comp_run, getDP_run,
    projectFirst_run, projectSecond_run, constant_run, enodeFieldsP_run, natProgram_run, ENode.fields,
    List.getD_cons_zero, List.getD_cons_succ, shiftWrapKeysP_run, prefKeysP_run, ifProgram_run, kOffP, kXP, kIP,
    kArgP, kChildP, kFst, kSnd, kTabP, hA, hl, p36WrapStepsP_run, optionGetD_run, optionIsSome_run, rotatePath,
    singleProgram_run, capOwnKP_some, Option.isSome_some, ite_true, Option.map_some, Option.getD_some,
    portsProgram_run, programP_run]
  simp [capKK, capEncR, capPrefR, capShiftR, capShift2, shiftWrapKey, prefK, shiftK, Function.comp_def, hd',
    rotatePath, kOffP, kXP, kIP]

variable {Cat K leg cands} in
/-- **The rows of a map of a rotated form**, through the path to the disc of the map of the form and its first
items. -/
theorem Record.capRows_rotMap {r : Record} {i tR tL j k : ℕ} (hE : r.exprs[i]? = some (.rotMap tR tL j k)) (o : ℕ) :
    Record.capRows Cat K r leg cands i o =
      match Record.rotPathData' Cat K r leg cands i tR tL j k with
      | some pre =>
          let E := capPrefR pre (if _h : j < i then Record.capRows Cat K r leg cands j
            (Record.childOff Cat K r i [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_l] o)
            else ([], [])).1 ++
            [(pairPartSteps, Record.childOff Cat K r i [Step.compR, Step.compR, Step.compR, Step.tens_l] o,
              some (Cat.ports r.program ((Record.rotMapItems K r j k).getD [])))]
          (E, capPrefR [Step.tens_l] E)
      | none => ([], []) := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hE
  rw [Record.capRows, dite_eq_left hi]
  simp only [he, Record.rotPathData', Record.rotMapItems, Record.rotData]
  rcases r.exprLegs K tR with _ | lR <;> rcases r.exprLegs K tL with _ | lL <;>
    rcases r.exprLegs K j with _ | lJ <;> dsimp only
  rcases hJ : splitItems r.program k lJ.2 with _ | cJ <;>
    rcases splitItems r.program ((itemsWord r.program lR.1).length - k) lR.1 with _ | cR <;>
    rcases splitItems r.program ((itemsWord r.program lL.1).length - k) lL.1 with _ | cL <;>
    rcases splitItems r.program k lL.2 with _ | cLt <;> rcases splitItems r.program k lR.2 with _ | cRt <;>
    dsimp only
  rcases rotSidePieces Cat r.program leg K i 0 3 (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1)))
      (itemsWord r.program cR.1) (itemsWord r.program cRt.2) with _ | oR <;>
    rcases rotSidePieces Cat r.program leg K i 1 2 (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1)))
      (itemsWord r.program cL.1) (itemsWord r.program cLt.2) with _ | oL <;> dsimp only
  rcases seamsOf Cat r.program leg cands i oR oL (rotPorts Cat r.program cJ.1) 1
      ((rotPorts Cat r.program cJ.1).length - 1) with _ | ss <;> simp [hJ]

theorem capRotMapP_run {tR tL j k : ℕ} (hE : (recP.run x).exprs[i]? = some (.rotMap tR tL j k))
    (hd : CupData Cat K leg cands recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP cupLenP
      closeP i x (.rotMap tR tL j k))
    (hd' : CapData Cat K recP offP rmItemsP i x (.rotMap tR tL j k))
    (hJ : CapTabOK Cat K leg cands (recP.run x) tab i j) :
    (capRotMapP Cat recP offP rotPathP rmItemsP CP).run (tab, ((bm, (i, .rotMap tR tL j k)), x)) =
      capKK (Record.capRows Cat K (recP.run x) leg cands i 0) := by
  simp only [CupData, KOffOK] at hd
  simp only [CapData, KOffOK] at hd'
  obtain ⟨hrp, hl⟩ := hd
  obtain ⟨hl', hit⟩ := hd'
  rw [Record.capRows_rotMap hE]
  unfold CapTabOK at hJ
  simp only [cap_child_rows_shift Cat K leg cands (recP.run x) i j]
  generalize (if j < i then Record.capRows Cat K (recP.run x) leg cands j 0 else ([], [])) = RJ at hJ
  rcases hpd : Record.rotPathData' Cat K (recP.run x) leg cands i tR tL j k with _ | pre <;> rw [hpd] at hrp <;>
    dsimp only
  · simp [capRotMapP, ifProgram_run, Program.comp_run, Program.fanout_run, kXP, kIP, projectFirst_run,
      projectSecond_run, hrp, constant_run, capKK]
  simp only [capRotMapP, hrp, hit, Program.fanout_run, appP_run, kPref_run, kShift_run, Program.comp_run, getDP_run,
    projectFirst_run, projectSecond_run, constant_run, enodeFieldsP_run, natProgram_run, ENode.fields,
    List.getD_cons_zero, List.getD_cons_succ, shiftWrapKeysP_run, prefKeysP_run, ifProgram_run, kOffP, kXP, kIP,
    kArgP, kChildP, kFst, kSnd, kTabP, hJ, hl, optionGetD_run, optionIsSome_run, singleProgram_run, capOwnKP_some,
    Option.isSome_some, ite_true, Option.getD_some, portsProgram_run, programP_run]
  simp [capKK, capEncR, capPrefR, capShiftR, capShift2, shiftWrapKey, prefK, shiftK, Function.comp_def, hl',
    kOffP, kXP, kIP]

/-- **Rows moved by the cups of the blocks as keys**: on paths of parts of pairings, the keys moved by the traces. -/
theorem capInsR_keys {W A : Type} (KK' : Kinds W A) (d : Disc W A) (n : ℕ) (Xs : List (List W))
    {cs : List CapRow} (hL : ∀ c ∈ cs, ∃ pp, PCap d c.1 pp) :
    (capInsR KK' d n Xs cs).map capEncR = keyTr (cupTraces KK' d n Xs) (cs.map capEncR) := by
  simp only [capInsR, keyTr, List.map_map]
  apply List.map_congr_left
  intro c hc
  obtain ⟨pp, h⟩ := hL c hc
  simp only [Function.comp_apply, capEncR]
  rw [capInsTChain_eq_traces KK' d n Xs h]
  rfl

theorem capPlaceP_run {p a n : ℕ} (hE : (recP.run x).exprs[i]? = some (.placeCup p a n))
    (hd : CupData Cat K leg cands recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP cupLenP
      closeP i x (.placeCup p a n))
    (hA : CapTabOK Cat K leg cands (recP.run x) tab i a)
    (hP : ∀ da, (Record.envParts' Cat leg cands K (recP.run x) i a).disc = some da →
      ∀ c ∈ (if a < i then Record.capRows Cat K (recP.run x) leg cands a 0 else ([], [])).1,
        ∃ pp, PCap da c.1 pp) :
    (capPlaceP offP tracesP).run (tab, ((bm, (i, .placeCup p a n)), x)) =
      capKK (Record.capRows Cat K (recP.run x) leg cands i 0) := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hE
  simp only [CupData, KOffOK] at hd
  obtain ⟨htr, -, -, hl1, -⟩ := hd
  rw [Record.capRows, dite_eq_left hi]
  simp only [he]
  unfold CapTabOK at hA
  simp only [cap_child_rows_shift Cat K leg cands (recP.run x) i a]
  unfold Record.placeData' at htr
  generalize ((recP.run x).exprLegs K a).bind (fun la => splitItems (recP.run x).program n la.2) = oc at htr ⊢
  generalize (Record.envParts' Cat leg cands K (recP.run x) i a).disc = oda at htr hP ⊢
  generalize (if a < i then Record.capRows Cat K (recP.run x) leg cands a 0 else ([], [])) = RA at hA hP
  have hLs : ∀ da, oda = some da → ∀ c ∈ (capShift2 (Record.childOff Cat K (recP.run x) i [Step.compL] 0) RA).1,
      ∃ pp, PCap da c.1 pp := by
    intro da hda c hc
    obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
    exact hP da hda c0 hc0
  have hdisc : (match oc, oda with
      | some c, some da =>
          capInsR (plusKinds Cat (recP.run x).program) da (discLetters Cat (recP.run x).program c.1).length
          (cupBlocks Cat (recP.run x).program p (Record.gapPlan Cat K (recP.run x)))
          (capShift2 (Record.childOff Cat K (recP.run x) i [Step.compL] 0) RA).1
      | _, _ => []).map capEncR =
      (ifProgram ((optionIsSome _).comp (tracesP.comp (kXP.fanout kIP))) (keyTrP ((optionGetD _ []).comp
        (tracesP.comp (kXP.fanout kIP))) (kShiftP (kOffP offP [Step.compL]) (kFst (kChildP 1))))
        (constant _ geomKeysBits [])).run (tab, ((bm, (i, .placeCup p a n)), x)) := by
    simp only [ifProgram_run, Program.comp_run, Program.fanout_run, kXP, kIP, projectFirst_run, projectSecond_run,
      htr, optionIsSome_run, optionGetD_run]
    rcases oc with _ | c
    · simp [constant_run]
    rcases oda with _ | da
    · simp [constant_run]
    simp only [Option.isSome_some, ite_true, Option.getD_some, keyTrP_run]
    rw [capInsR_keys _ _ _ _ (hLs da rfl)]
    simp only [kShift_run, kOffP_run', hl1, kChildP, kFst, getDP_run, kArgP, enodeFieldsP_run, natProgram_run,
      ENode.fields, List.getD_cons_zero, List.getD_cons_succ, kTabP, projectFirst_run, projectSecond_run,
      Program.comp_run, Program.fanout_run, hA, htr, optionGetD_run, Option.getD_some, kXP, kIP]
    simp [constant_run, shiftWrapKeysP_run, hl1, capKK, capShift2, capShiftR, capEncR, shiftWrapKey,
      Function.comp_def]
  simp only [capPlaceP, Program.fanout_run, kPref_run, capKK] at hdisc ⊢
  rw [← hdisc]
  rcases oc with _ | c <;> rcases oda with _ | da <;> simp [prefK_capEnc, prefK, capPrefR, capEncR, Function.comp_def]

theorem capNodeP_false (E : ENode) :
    (capNodeP Cat recP offP bodyP tracesP mcompP rotItemsP rotPathP closeP rmItemsP CP).run
      (tab, ((false, (i, E)), x)) = ([], []) := by
  simp [capNodeP, ifProgram_run, constant_run, kMarkP]

set_option maxHeartbeats 1600000 in
/-- **At a kept node the program writes the rows of the node at the leaf zero.** -/
theorem capNodeP_run {E : ENode} (hE : (recP.run x).exprs[i]? = some E)
    (hd : CupData Cat K leg cands recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP cupLenP
      closeP i x E)
    (hd' : CapData Cat K recP offP rmItemsP i x E)
    (htab : ∀ a p, WrapChild E a p → CapTabOK Cat K leg cands (recP.run x) tab i a)
    (hP : ∀ p a n, E = .placeCup p a n → ∀ da, (Record.envParts' Cat leg cands K (recP.run x) i a).disc = some da →
      ∀ c ∈ (if a < i then Record.capRows Cat K (recP.run x) leg cands a 0 else ([], [])).1,
        ∃ pp, PCap da c.1 pp) :
    (capNodeP Cat recP offP bodyP tracesP mcompP rotItemsP rotPathP closeP rmItemsP CP).run
      (tab, ((true, (i, E)), x)) = capKK (Record.capRows Cat K (recP.run x) leg cands i 0) := by
  have hsel : ∀ n : ℕ, (isNatProgram (kTagP (I := I) (eI := eI)) n).run (tab, ((true, (i, E)), x)) =
      decide (E.fields.1 = n) := by
    intro n; simp [kTagP, isNatProgram_run, enodeFieldsP_run]; exact decide_eq_decide.mpr Iff.rfl
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hE
  simp only [capNodeP, ifProgram_run, hsel, kMarkP, Program.comp_run, projectFirst_run, projectSecond_run, ite_true]
  rcases E with ⟨⟩ | ⟨p⟩ | ⟨a, b⟩ | ⟨p, a, n⟩ | ⟨a, k⟩ | ⟨a, n, p⟩ | ⟨m, a⟩ | ⟨c, a⟩ | ⟨⟩ | ⟨⟩ | ⟨t, w⟩ | ⟨a, b⟩ |
    ⟨a, b⟩ | ⟨a, k⟩ | ⟨⟩ | ⟨tR, tL, j, k⟩
  all_goals simp only [ENode.fields, decide_eq_true_eq]
  · simp [constant_run, Record.capRows, dite_eq_left hi, he, capKK]
  · simp [constant_run, Record.capRows, dite_eq_left hi, he, capKK]
  · simp
    exact capJuxtP_run_juxt Cat K leg cands recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP
      cupLenP closeP tab true i x hE hd (htab a _ .juxtL) (htab b _ .juxtR)
  · simp
    exact capPlaceP_run Cat K leg cands recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP
      cupLenP closeP tab true i x hE hd (htab a _ .placeCup) (hP p a n rfl)
  · simp
    exact capRotateP_run Cat K leg cands recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP
      cupLenP closeP rmItemsP CP tab true i x hE hd hd' (htab a _ .rotate)
  · simp
    exact capCloseNP_run Cat K leg cands recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP
      cupLenP closeP rmItemsP tab true i x hE hd hd' (htab a _ .close)
  · simp
    exact capApplyP_run Cat K leg cands recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP
      cupLenP closeP tab true i x hE hd (htab m _ .applyR)
  · simp
    exact capScalarP_run Cat K leg cands recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP
      cupLenP closeP tab true i x hE hd (htab a _ .scalar)
  · simp [constant_run, Record.capRows, dite_eq_left hi, he, capKK]
  · simp [constant_run, Record.capRows, dite_eq_left hi, he, capKK]
  · simp [constant_run, Record.capRows, dite_eq_left hi, he, capKK]
  · simp
    exact capJuxtP_run_mtensor Cat K leg cands recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP
      cupLenP closeP tab true i x hE hd (htab a _ .mtensorL) (htab b _ .mtensorR)
  · simp
    exact capMcompP_run Cat K leg cands recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP
      cupLenP closeP tab true i x hE hd (htab a _ .mcompL) (htab b _ .mcompR)
  · simp [constant_run, Record.capRows, dite_eq_left hi, he, capKK]
  · simp [constant_run, Record.capRows, dite_eq_left hi, he, capKK]
  · simp
    exact capRotMapP_run Cat K leg cands recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP
      cupLenP closeP rmItemsP CP tab true i x hE hd hd' (htab j _ .rotMap)

end SymPlGH.Paper.Section14Composite
