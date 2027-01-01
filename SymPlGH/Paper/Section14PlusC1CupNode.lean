module

public import SymPlGH.Paper.Section14PlusC1CupKeys

/-!
# The rows of a node as a program (Lemma 14.36)

The program of a node (`cupNodeP`) writes the rows of the node at the leaf zero as keys (`cupKK`), from the keys of its
children in the table, the leaves of its children and the data of the node (`CupData`): `cupNodeP_run`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run natProgram natProgram_run natPairP natPairP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run addP addP_run isNatProgram
  isNatProgram_run singleProgram singleProgram_run)

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)

theorem cupKK_shift (u : ℕ) (R : List CupRow × List CupRow × List CupRow) :
    cupKK (cupShift3 u R) = (shiftK u (cupKK R).1, shiftK u (cupKK R).2) := by
  simp only [cupKK, cupShift3]
  refine Prod.ext (shiftK_enc u 0 R.1).symm ?_
  show _ = List.map _ (_ ++ _)
  rw [List.map_append]
  exact congrArg₂ (· ++ ·) (shiftK_enc u 0 _).symm (shiftK_enc u 1 _).symm

/-- The keys of a child in the table are its rows at the leaf zero; none for a later node. -/
def CTabOK (r : Record) (tab : List KK) (i a : ℕ) : Prop :=
  tab.getD a ([], []) = cupKK (if a < i then Record.cupRows Cat K r leg cands a 0 else ([], [], []))

theorem child_rows_shift (r : Record) (i a : ℕ) (p : List Step) :
    (if h : a < i then Record.cupRows Cat K r leg cands a (Record.childOff Cat K r i p 0) else ([], [], [])) =
      cupShift3 (Record.childOff Cat K r i p 0)
        (if a < i then Record.cupRows Cat K r leg cands a 0 else ([], [], [])) := by
  by_cases ha : a < i
  · simp only [dif_pos ha, if_pos ha]
    have := Record.cupRows_add Cat K r leg cands a (Record.childOff Cat K r i p 0) 0
    simpa using this
  · simp only [dif_neg ha, if_neg ha]; rfl

/-- The keys of a child at a path, moved to its leaf. -/
theorem child_keys {r : Record} {tab : List KK} {i a : ℕ} (h : CTabOK Cat K leg cands r tab i a) (p : List Step) :
    cupKK (if h : a < i then Record.cupRows Cat K r leg cands a (Record.childOff Cat K r i p 0) else ([], [], [])) =
      (shiftK (Record.childOff Cat K r i p 0) (tab.getD a ([], [])).1,
        shiftK (Record.childOff Cat K r i p 0) (tab.getD a ([], [])).2) := by
  rw [child_rows_shift, cupKK_shift, h]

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

/-- An own row of a local tensor in its port, at the path `q`, from the leaf `oT`, the first leaf `lo` and the number
of letters `len` of its cup. -/
def cupOwnKP (q : List Step) (oT lo len : Program (KJ I) ℕ (kjB eI) NB) :
    Program (KJ I) (List Step × OccKey) (kjB eI) keyB :=
  (constant _ stepsBits q).fanout ((natProgram (2 * q.length + 1)).fanout
    ((SymPlGH.Evaluation.Odd.Record.EvenProg.consP (len.fanout (natProgram 0)) (constant _ _ [])).fanout
      (natPairP oT lo)))

theorem cupOwnKP_run (q : List Step) (oT lo len : Program (KJ I) ℕ (kjB eI) NB) (z : KJ I) :
    (cupOwnKP q oT lo len).run z = cupEncR 1 (q, 0, oT.run z, lo.run z, .cup (len.run z) 0) := by
  simp [cupOwnKP, cupEncR, cupPartPair, SymPlGH.Evaluation.Odd.Record.EvenProg.consP_run]

/-- **The rows of the cup of a node.** -/
def cupCupP : Program (KJ I) KK (kjB eI) kkB :=
  (constant _ geomKeysBits []).fanout (singleProgram (cupOwnKP [] (natProgram 0) (natProgram 0)
    (cupLenP.comp (kXP.fanout (kArgP 0)))))

/-- **The rows of a juxtaposition or of a tensor product of maps** (the second without rows of its port). -/
def cupJuxtP (mt : Bool) : Program (KJ I) KK (kjB eI) kkB :=
  let oL := kOffP offP [Step.tens_l]
  let oR := kOffP offP [Step.tens_r]
  let port : Program (KJ I) KeyList (kjB eI) geomKeysBits :=
    if mt then appP (keyPrefPortP [Step.tens_l] (kShiftP oL (keyTagP 1 (kSnd (kChildP 0)))))
      (keyLoffP (portLeafP.comp (kXP.fanout (kIP.fanout (kArgP 0))))
        (keyPrefPortP [Step.tens_r] (kShiftP oR (keyTagP 1 (kSnd (kChildP 1))))))
    else constant _ geomKeysBits []
  (appP (kPrefP [Step.tens_l] (kShiftP oL (kFst (kChildP 0))))
      (kPrefP [Step.tens_r, Step.tens_l] (kShiftP oR (kFst (kChildP 1))))).fanout
    (appP (appP (kShiftP oL (keyTagP 0 (kSnd (kChildP 0))))
      (prefKeysP (tensRsP (bodyP.comp (kXP.fanout (kIP.fanout (kArgP 0)))))
        (kShiftP oR (keyTagP 0 (kSnd (kChildP 1)))))) port)


/-- **The rows of a map applied** (children: the map at the field `0`, the node at the field `1`). -/
def cupApplyP : Program (KJ I) KK (kjB eI) kkB :=
  kDiscP (appP (keyLamP (kShiftP (kOffP offP [Step.compL]) (keyTagP 1 (kSnd (kChildP 1)))))
    (kPrefP [Step.compR] (kShiftP (kOffP offP [Step.compR]) (keyTagP 0 (kSnd (kChildP 0))))))

/-- **The rows of a composite**, with the choice read by `mcompP`. -/
def cupMcompP : Program (KJ I) KK (kjB eI) kkB :=
  kDiscP (ifProgram (mcompP.comp (kXP.fanout kIP)) (kShiftP (kOffP offP [Step.compL]) (kFst (kChildP 0)))
    (appP (keyLamP (kShiftP (kOffP offP [Step.compL]) (keyTagP 1 (kSnd (kChildP 0)))))
      (kPrefP [Step.compR] (kShiftP (kOffP offP [Step.compR]) (keyTagP 0 (kSnd (kChildP 1)))))))

/-- **The rows of a scalar multiple.** -/
def cupScalarP : Program (KJ I) KK (kjB eI) kkB :=
  (kShiftP (kOffP offP []) (kFst (kChildP 1))).fanout (kShiftP (kOffP offP []) (kSnd (kChildP 1)))

/-- **The rows of a closing**, where its items split. -/
def cupCloseNP : Program (KJ I) KK (kjB eI) kkB :=
  ifProgram (closeP.comp (kXP.fanout kIP)) (kDiscP (kPrefP [Step.compL] (kShiftP (kOffP offP [Step.compL])
    (kFst (kChildP 0))))) (constant _ kkB ([], []))

/-- **The rows of a rotation**, with its first items read by `rotItemsP`. -/
def cupRotateP : Program (KJ I) KK (kjB eI) kkB :=
  let it := rotItemsP.comp (kXP.fanout kIP)
  ifProgram ((optionIsSome _).comp it)
    (kDiscP (prefKeysP (appP (constant _ stepsBits [Step.compL]) (p36WrapStepsP ((optionGetD _ []).comp it)))
      (kShiftP (kOffP offP [Step.compR, Step.compL, Step.tens_r, Step.tens_l]) (kFst (kChildP 0)))))
    (constant _ kkB ([], []))

/-- **The rows of a map of a rotated form**, with the path to the disc of the map of the form read by `rotPathP`. -/
def cupRotMapP : Program (KJ I) KK (kjB eI) kkB :=
  let rp := rotPathP.comp (kXP.fanout kIP)
  ifProgram ((optionIsSome _).comp rp)
    (kDiscP (prefKeysP ((optionGetD _ []).comp rp)
      (kShiftP (kOffP offP [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_l]) (kFst (kChildP 2)))))
    (constant _ kkB ([], []))

/-- **The rows of a placed cup**, with the traces read by `tracesP` and the cup placed in an identity by
`placePortP`. -/
def cupPlaceP : Program (KJ I) KK (kjB eI) kkB :=
  let tr := tracesP.comp (kXP.fanout kIP)
  let pp := placePortP.comp (kXP.fanout kIP)
  let disc : Program (KJ I) KeyList (kjB eI) geomKeysBits :=
    ifProgram ((optionIsSome _).comp tr) (keyTrP ((optionGetD _ []).comp tr)
      (kShiftP (kOffP offP [Step.compL]) (kFst (kChildP 1)))) (constant _ geomKeysBits [])
  let port : Program (KJ I) KeyList (kjB eI) geomKeysBits :=
    ifProgram ((optionIsSome _).comp pp) (singleProgram (cupOwnKP [Step.tens_r, Step.tens_l]
      (kOffP offP [Step.compR, Step.tens_r, Step.tens_l]) ((optionGetD NB 0).comp pp)
      (cupLenP.comp (kXP.fanout (kArgP 0))))) (constant _ geomKeysBits [])
  disc.fanout (appP (kPrefP [Step.tens_l] disc) port)

/-- **The program of a node**: the rows of its kind at a kept node, none otherwise. -/
def cupNodeP : Program (KJ I) KK (kjB eI) kkB :=
  let t := kTagP (I := I) (eI := eI)
  let none : Program (KJ I) KK (kjB eI) kkB := constant _ kkB ([], [])
  ifProgram kMarkP
    (ifProgram (isNatProgram t 1) (cupCupP cupLenP) <|
      ifProgram (isNatProgram t 2) (cupJuxtP offP bodyP portLeafP false) <|
      ifProgram (isNatProgram t 11) (cupJuxtP offP bodyP portLeafP true) <|
      ifProgram (isNatProgram t 3) (cupPlaceP offP tracesP placePortP cupLenP) <|
      ifProgram (isNatProgram t 4) (cupRotateP offP rotItemsP) <|
      ifProgram (isNatProgram t 5) (cupCloseNP offP closeP) <|
      ifProgram (isNatProgram t 6) (cupApplyP offP) <|
      ifProgram (isNatProgram t 7) (cupScalarP offP) <|
      ifProgram (isNatProgram t 12) (cupMcompP offP mcompP) <|
      ifProgram (isNatProgram t 15) (cupRotMapP offP rotPathP) none)
    none

variable (tab : List KK) (bm : Bool) (i : ℕ) (x : I)

theorem cupCupP_run {p : ℕ} (hE : (recP.run x).exprs[i]? = some (.cup p))
    (hd : CupData Cat K leg cands recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP cupLenP
      closeP i x (.cup p)) :
    (cupCupP cupLenP).run (tab, ((bm, (i, .cup p)), x)) = cupKK (Record.cupRows Cat K (recP.run x) leg cands i 0) := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hE
  simp only [CupData] at hd
  rw [Record.cupRows, dif_pos hi]
  simp only [he]
  simp [cupCupP, cupOwnKP_run, cupKK, kAcc_run, ENode.fields, hd]

theorem kOffP_run' (p : List Step) (z : KJ I) : (kOffP offP p).run z = offP.run (z.2.2, (z.2.1.2.1, p)) := by
  simp [kOffP, kXP, kIP]

theorem cupJuxtP_run_juxt {a b : ℕ} (hE : (recP.run x).exprs[i]? = some (.juxt a b))
    (hd : CupData Cat K leg cands recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP cupLenP
      closeP i x (.juxt a b))
    (hA : CTabOK Cat K leg cands (recP.run x) tab i a) (hB : CTabOK Cat K leg cands (recP.run x) tab i b) :
    (cupJuxtP offP bodyP portLeafP false).run (tab, ((bm, (i, .juxt a b)), x)) =
      cupKK (Record.cupRows Cat K (recP.run x) leg cands i 0) := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hE
  obtain ⟨hbody, hl, hr⟩ := hd
  unfold KOffOK at hl hr
  rw [Record.cupRows, dif_pos hi]
  simp only [he]
  unfold CTabOK at hA hB
  simp only [child_rows_shift Cat K leg cands (recP.run x) i a, child_rows_shift Cat K leg cands (recP.run x) i b]
  generalize (if a < i then Record.cupRows Cat K (recP.run x) leg cands a 0 else ([], [], [])) = RA at hA
  generalize (if b < i then Record.cupRows Cat K (recP.run x) leg cands b 0 else ([], [], [])) = RB at hB
  simp only [cupJuxtP, Program.fanout_run, appP_run, kPref_run, kShift_run, keyTagP_run, Program.comp_run, getDP_run,
    projectFirst_run, projectSecond_run, constant_run, enodeFieldsP_run, natProgram_run, ENode.fields,
    List.getD_cons_zero, List.getD_cons_succ, shiftWrapKeysP_run, prefKeysP_run, tensRsP_run, hbody, hl, hr, hA, hB,
    kOffP, kXP, kIP, kArgP, kChildP, kFst, kSnd, kTabP, keyTag_cupKK_body, keyTag_cupKK_port]
  simp [cupKK, cupEncR, cupPrefR, cupShiftR, cupShift3, shiftWrapKey, Function.comp_def]

theorem cupJuxtP_run_mtensor {a b : ℕ} (hE : (recP.run x).exprs[i]? = some (.mtensor a b))
    (hd : CupData Cat K leg cands recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP cupLenP
      closeP i x (.mtensor a b))
    (hA : CTabOK Cat K leg cands (recP.run x) tab i a)
    (hB : CTabOK Cat K leg cands (recP.run x) tab i b)
    : (cupJuxtP offP bodyP portLeafP true).run (tab, ((bm, (i, (.mtensor a b))), x)) =
      cupKK (Record.cupRows Cat K (recP.run x) leg cands i 0) := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hE
  simp only [CupData, KOffOK] at hd
  obtain ⟨hbody, hpl, hl, hr⟩ := hd
  rw [Record.cupRows, dif_pos hi]
  simp only [he]
  unfold CTabOK at hA
  simp only [child_rows_shift Cat K leg cands (recP.run x) i a]
  generalize (if a < i then Record.cupRows Cat K (recP.run x) leg cands a 0 else ([], [], [])) = RA at hA
  unfold CTabOK at hB
  simp only [child_rows_shift Cat K leg cands (recP.run x) i b]
  generalize (if b < i then Record.cupRows Cat K (recP.run x) leg cands b 0 else ([], [], [])) = RB at hB
  simp only [cupJuxtP, Program.fanout_run, appP_run, kPref_run, kShift_run, keyTagP_run, keyLoffP_run, keyLamP_run,
    keyTrP_run, keyPrefPortP_run, Program.comp_run, getDP_run, projectFirst_run, projectSecond_run, constant_run, enodeFieldsP_run,
    natProgram_run, ENode.fields, List.getD_cons_zero, List.getD_cons_succ, shiftWrapKeysP_run, prefKeysP_run,
    tensRsP_run, ifProgram_run, kOffP, kXP, kIP, kArgP, kChildP, kFst, kSnd, kTabP, keyTag_cupKK_body,
    keyTag_cupKK_port, hA, hB, hbody, hpl, hl, hr, Record.portLeaves, ↓reduceIte]
  simp [cupKK, cupEncR, cupPrefR, cupShiftR, cupShift3, shiftWrapKey, cupLamR, cupLoffR, keyLam, keyLoff, keyPrefPort,
    Function.comp_def, Nat.add_comm, Nat.left_distrib, Nat.add_assoc, Nat.add_left_comm]

theorem cupScalarP_run {a c : ℕ} (hE : (recP.run x).exprs[i]? = some (.scalar c a))
    (hd : CupData Cat K leg cands recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP cupLenP
      closeP i x (.scalar c a))
    (hA : CTabOK Cat K leg cands (recP.run x) tab i a)
    : (cupScalarP offP).run (tab, ((bm, (i, (.scalar c a))), x)) =
      cupKK (Record.cupRows Cat K (recP.run x) leg cands i 0) := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hE
  have hl : offP.run (x, (i, [])) = Record.childOff Cat K (recP.run x) i [] 0 := hd
  rw [Record.cupRows, dif_pos hi]
  simp only [he]
  unfold CTabOK at hA
  simp only [child_rows_shift Cat K leg cands (recP.run x) i a]
  generalize (if a < i then Record.cupRows Cat K (recP.run x) leg cands a 0 else ([], [], [])) = RA at hA
  simp only [cupScalarP, Program.fanout_run, appP_run, kPref_run, kShift_run, keyTagP_run, keyLoffP_run, keyLamP_run,
    keyTrP_run, keyPrefPortP_run, Program.comp_run, getDP_run, projectFirst_run, projectSecond_run, constant_run, enodeFieldsP_run,
    natProgram_run, ENode.fields, List.getD_cons_zero, List.getD_cons_succ, shiftWrapKeysP_run, prefKeysP_run,
    tensRsP_run, ifProgram_run, kOffP, kXP, kIP, kArgP, kChildP, kFst, kSnd, kTabP, keyTag_cupKK_body,
    keyTag_cupKK_port, hA, hl]
  simp [cupKK, cupEncR, cupPrefR, cupShiftR, cupShift3, shiftWrapKey, cupLamR, cupLoffR, keyLam, keyLoff, keyPrefPort,
    Function.comp_def]

theorem cupApplyP_run {a m : ℕ} (hE : (recP.run x).exprs[i]? = some (.apply m a))
    (hd : CupData Cat K leg cands recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP cupLenP
      closeP i x (.apply m a))
    (hM : CTabOK Cat K leg cands (recP.run x) tab i m)
    (hA : CTabOK Cat K leg cands (recP.run x) tab i a)
    : (cupApplyP offP).run (tab, ((bm, (i, (.apply m a))), x)) =
      cupKK (Record.cupRows Cat K (recP.run x) leg cands i 0) := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hE
  simp only [CupData, KOffOK] at hd
  obtain ⟨hl, hr⟩ := hd
  rw [Record.cupRows, dif_pos hi]
  simp only [he]
  unfold CTabOK at hM
  simp only [child_rows_shift Cat K leg cands (recP.run x) i m]
  generalize (if m < i then Record.cupRows Cat K (recP.run x) leg cands m 0 else ([], [], [])) = RM at hM
  unfold CTabOK at hA
  simp only [child_rows_shift Cat K leg cands (recP.run x) i a]
  generalize (if a < i then Record.cupRows Cat K (recP.run x) leg cands a 0 else ([], [], [])) = RA at hA
  simp only [cupApplyP, Program.fanout_run, appP_run, kPref_run, kShift_run, keyTagP_run, keyLoffP_run, keyLamP_run,
    keyTrP_run, keyPrefPortP_run, Program.comp_run, getDP_run, projectFirst_run, projectSecond_run, constant_run, enodeFieldsP_run,
    natProgram_run, ENode.fields, List.getD_cons_zero, List.getD_cons_succ, shiftWrapKeysP_run, prefKeysP_run,
    tensRsP_run, ifProgram_run, kOffP, kXP, kIP, kArgP, kChildP, kFst, kSnd, kTabP, keyTag_cupKK_body,
    keyTag_cupKK_port, hM, hA, hl, hr]
  simp [cupKK, cupEncR, cupPrefR, cupShiftR, cupShift3, shiftWrapKey, cupLamR, cupLoffR, keyLam, keyLoff, keyPrefPort,
    Function.comp_def]


theorem cupMcompP_run {a b : ℕ} (hE : (recP.run x).exprs[i]? = some (.mcomp a b))
    (hd : CupData Cat K leg cands recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP cupLenP
      closeP i x (.mcomp a b))
    (hA : CTabOK Cat K leg cands (recP.run x) tab i a) (hB : CTabOK Cat K leg cands (recP.run x) tab i b) :
    (cupMcompP offP mcompP).run (tab, ((bm, (i, .mcomp a b)), x)) =
      cupKK (Record.cupRows Cat K (recP.run x) leg cands i 0) := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hE
  simp only [CupData, KOffOK] at hd
  obtain ⟨hm, hl, hr⟩ := hd
  rw [Record.cupRows, dif_pos hi]
  simp only [he]
  unfold CTabOK at hA hB
  simp only [child_rows_shift Cat K leg cands (recP.run x) i a, child_rows_shift Cat K leg cands (recP.run x) i b]
  generalize (if a < i then Record.cupRows Cat K (recP.run x) leg cands a 0 else ([], [], [])) = RA at hA
  generalize (if b < i then Record.cupRows Cat K (recP.run x) leg cands b 0 else ([], [], [])) = RB at hB
  unfold Record.mcompData' at hm
  generalize (Record.envParts' Cat leg cands K (recP.run x) i a).disc = od at hm ⊢
  generalize (Record.envParts' Cat leg cands K (recP.run x) i b).port = op at hm ⊢
  generalize ((recP.run x).exprLegs K b).map Prod.snd = oT at hm ⊢
  rcases od with _ | Δ <;> rcases op with _ | t <;> rcases oT with _ | T <;> dsimp only at hm ⊢
  all_goals try (by_cases hc : t.atoms = 0 ∧ GapsOK Cat (recP.run x).program Δ T <;>
    simp only [hc, decide_true, decide_false, and_self, if_true, if_false, ite_true, ite_false] at hm ⊢)
  all_goals try simp only [cupMcompP, hm, Program.fanout_run, appP_run, kPref_run, kShift_run, keyTagP_run, keyLoffP_run, keyLamP_run,
    keyTrP_run, keyPrefPortP_run, Program.comp_run, getDP_run, projectFirst_run, projectSecond_run, constant_run, enodeFieldsP_run,
    natProgram_run, ENode.fields, List.getD_cons_zero, List.getD_cons_succ, shiftWrapKeysP_run, prefKeysP_run,
    tensRsP_run, ifProgram_run, kOffP, kXP, kIP, kArgP, kChildP, kFst, kSnd, kTabP, keyTag_cupKK_body,
    keyTag_cupKK_port, hA, hB, hl, hr]
  all_goals simp [cupKK, cupEncR, cupPrefR, cupShiftR, cupShift3, shiftWrapKey, cupLamR, cupLoffR, keyLam, keyLoff, keyPrefPort,
    Function.comp_def]

theorem cupCloseNP_run {a n p : ℕ} (hE : (recP.run x).exprs[i]? = some (.close a n p))
    (hd : CupData Cat K leg cands recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP cupLenP
      closeP i x (.close a n p))
    (hA : CTabOK Cat K leg cands (recP.run x) tab i a) :
    (cupCloseNP offP closeP).run (tab, ((bm, (i, .close a n p)), x)) =
      cupKK (Record.cupRows Cat K (recP.run x) leg cands i 0) := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hE
  simp only [CupData, KOffOK] at hd
  obtain ⟨hc, hl⟩ := hd
  rw [Record.cupRows, dif_pos hi]
  simp only [he]
  unfold CTabOK at hA
  simp only [child_rows_shift Cat K leg cands (recP.run x) i a]
  generalize (if a < i then Record.cupRows Cat K (recP.run x) leg cands a 0 else ([], [], [])) = RA at hA
  generalize ((recP.run x).exprLegs K a).bind (fun la => (splitItems (recP.run x).program n la.2).bind fun c =>
    (splitItems (recP.run x).program (2 * ((recP.run x).program.word p).length) c.2).map fun d => (c, d)) = ocd at hc ⊢
  rcases ocd with _ | cd <;> dsimp only at hc ⊢
  · simp [cupCloseNP, ifProgram_run, Program.comp_run, Program.fanout_run, kXP, kIP, projectFirst_run,
      projectSecond_run, hc, constant_run, cupKK]
  simp only [cupCloseNP, hc, Program.fanout_run, appP_run, kPref_run, kShift_run, keyTagP_run, keyLoffP_run, keyLamP_run,
    keyTrP_run, keyPrefPortP_run, Program.comp_run, getDP_run, projectFirst_run, projectSecond_run, constant_run, enodeFieldsP_run,
    natProgram_run, ENode.fields, List.getD_cons_zero, List.getD_cons_succ, shiftWrapKeysP_run, prefKeysP_run,
    tensRsP_run, ifProgram_run, kOffP, kXP, kIP, kArgP, kChildP, kFst, kSnd, kTabP, keyTag_cupKK_body,
    keyTag_cupKK_port, hA, hl]
  simp [cupKK, cupEncR, cupPrefR, cupShiftR, cupShift3, shiftWrapKey, cupLamR, cupLoffR, keyLam, keyLoff, keyPrefPort,
    Function.comp_def]

theorem cupRotateP_run {a k : ℕ} (hE : (recP.run x).exprs[i]? = some (.rotate a k))
    (hd : CupData Cat K leg cands recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP cupLenP
      closeP i x (.rotate a k))
    (hA : CTabOK Cat K leg cands (recP.run x) tab i a) :
    (cupRotateP offP rotItemsP).run (tab, ((bm, (i, .rotate a k)), x)) =
      cupKK (Record.cupRows Cat K (recP.run x) leg cands i 0) := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hE
  simp only [CupData, KOffOK] at hd
  obtain ⟨hit, hl⟩ := hd
  rw [Record.cupRows, dif_pos hi]
  simp only [he]
  unfold CTabOK at hA
  simp only [child_rows_shift Cat K leg cands (recP.run x) i a]
  generalize (if a < i then Record.cupRows Cat K (recP.run x) leg cands a 0 else ([], [], [])) = RA at hA
  unfold Record.rotData at hit
  generalize ((recP.run x).exprLegs K a).bind (fun la => splitItems (recP.run x).program k la.2) = oc at hit ⊢
  rcases oc with _ | c <;> dsimp only at hit ⊢
  · simp [cupRotateP, ifProgram_run, Program.comp_run, Program.fanout_run, kXP, kIP, projectFirst_run,
      projectSecond_run, hit, constant_run, cupKK]
  simp only [cupRotateP, hit, Program.fanout_run, appP_run, kPref_run, kShift_run, keyTagP_run, keyLoffP_run, keyLamP_run,
    keyTrP_run, keyPrefPortP_run, Program.comp_run, getDP_run, projectFirst_run, projectSecond_run, constant_run, enodeFieldsP_run,
    natProgram_run, ENode.fields, List.getD_cons_zero, List.getD_cons_succ, shiftWrapKeysP_run, prefKeysP_run,
    tensRsP_run, ifProgram_run, kOffP, kXP, kIP, kArgP, kChildP, kFst, kSnd, kTabP, keyTag_cupKK_body,
    keyTag_cupKK_port, hA, hl, p36WrapStepsP_run, optionGetD_run, optionIsSome_run, rotatePath]
  simp [cupKK, cupEncR, cupPrefR, cupShiftR, cupShift3, shiftWrapKey, cupLamR, cupLoffR, keyLam, keyLoff, keyPrefPort,
    Function.comp_def]


variable {Cat K leg cands} in
/-- **The rows of a map of a rotated form**, through the path to the disc of the map of the form. -/
theorem Record.cupRows_rotMap {r : Record} {i tR tL j k : ℕ} (hE : r.exprs[i]? = some (.rotMap tR tL j k)) (o : ℕ) :
    Record.cupRows Cat K r leg cands i o =
      match Record.rotPathData' Cat K r leg cands i tR tL j k with
      | some pre => (cupPrefR pre (if h : j < i then Record.cupRows Cat K r leg cands j
            (Record.childOff Cat K r i [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_l] o)
            else ([], [], [])).1,
          cupPrefR [Step.tens_l] (cupPrefR pre (if h : j < i then Record.cupRows Cat K r leg cands j
            (Record.childOff Cat K r i [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_l] o)
            else ([], [], [])).1), [])
      | none => ([], [], []) := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hE
  rw [Record.cupRows, dif_pos hi]
  simp only [he, Record.rotPathData']
  rcases r.exprLegs K tR with _ | lR <;> rcases r.exprLegs K tL with _ | lL <;>
    rcases r.exprLegs K j with _ | lJ <;> dsimp only
  rcases splitItems r.program k lJ.2 with _ | cJ <;>
    rcases splitItems r.program ((itemsWord r.program lR.1).length - k) lR.1 with _ | cR <;>
    rcases splitItems r.program ((itemsWord r.program lL.1).length - k) lL.1 with _ | cL <;>
    rcases splitItems r.program k lL.2 with _ | cLt <;> rcases splitItems r.program k lR.2 with _ | cRt <;>
    dsimp only
  rcases rotSidePieces Cat r.program leg K i 0 3 (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1)))
      (itemsWord r.program cR.1) (itemsWord r.program cRt.2) with _ | oR <;>
    rcases rotSidePieces Cat r.program leg K i 1 2 (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1)))
      (itemsWord r.program cL.1) (itemsWord r.program cLt.2) with _ | oL <;> dsimp only
  rcases seamsOf Cat r.program leg cands i oR oL (rotPorts Cat r.program cJ.1) 1
      ((rotPorts Cat r.program cJ.1).length - 1) with _ | ss <;> rfl

theorem cupRotMapP_run {tR tL j k : ℕ} (hE : (recP.run x).exprs[i]? = some (.rotMap tR tL j k))
    (hd : CupData Cat K leg cands recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP cupLenP
      closeP i x (.rotMap tR tL j k))
    (hJ : CTabOK Cat K leg cands (recP.run x) tab i j) :
    (cupRotMapP offP rotPathP).run (tab, ((bm, (i, .rotMap tR tL j k)), x)) =
      cupKK (Record.cupRows Cat K (recP.run x) leg cands i 0) := by
  simp only [CupData, KOffOK] at hd
  obtain ⟨hrp, hl⟩ := hd
  rw [Record.cupRows_rotMap hE]
  unfold CTabOK at hJ
  simp only [child_rows_shift Cat K leg cands (recP.run x) i j]
  generalize (if j < i then Record.cupRows Cat K (recP.run x) leg cands j 0 else ([], [], [])) = RJ at hJ
  rcases hpd : Record.rotPathData' Cat K (recP.run x) leg cands i tR tL j k with _ | pre <;> rw [hpd] at hrp <;>
    dsimp only
  · simp [cupRotMapP, ifProgram_run, Program.comp_run, Program.fanout_run, kXP, kIP, projectFirst_run,
      projectSecond_run, hrp, constant_run, cupKK]
  simp only [cupRotMapP, hrp, Program.fanout_run, appP_run, kPref_run, kShift_run, keyTagP_run, keyLoffP_run, keyLamP_run,
    keyTrP_run, keyPrefPortP_run, Program.comp_run, getDP_run, projectFirst_run, projectSecond_run, constant_run, enodeFieldsP_run,
    natProgram_run, ENode.fields, List.getD_cons_zero, List.getD_cons_succ, shiftWrapKeysP_run, prefKeysP_run,
    tensRsP_run, ifProgram_run, kOffP, kXP, kIP, kArgP, kChildP, kFst, kSnd, kTabP, keyTag_cupKK_body,
    keyTag_cupKK_port, hJ, hl, optionGetD_run, optionIsSome_run]
  simp [cupKK, cupEncR, cupPrefR, cupShiftR, cupShift3, shiftWrapKey, cupLamR, cupLoffR, keyLam, keyLoff, keyPrefPort,
    Function.comp_def]

/-- **Rows moved by the cups of the blocks as keys**: on paths into local tensors, the keys moved by the traces. -/
theorem insR_keys {W A : Type} (KK' : Kinds W A) (d : Disc W A) (n : ℕ) (Xs : List (List W))
    {cs : List CupRow} (hL : ∀ c ∈ cs, ∃ l s, LamIn d c.1 l s) :
    (cupInsR KK' d n Xs cs).map (cupEncR 0) = keyTr (cupTraces KK' d n Xs) (cs.map (cupEncR 0)) := by
  simp only [cupInsR, keyTr, List.map_map]
  apply List.map_congr_left
  intro c hc
  obtain ⟨l, s, h⟩ := hL c hc
  simp only [Function.comp_apply, cupEncR]
  rw [insTChain_eq_traces KK' d n Xs h]
  rfl

theorem cupPlaceP_run {p a n : ℕ} (hE : (recP.run x).exprs[i]? = some (.placeCup p a n))
    (hd : CupData Cat K leg cands recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP cupLenP
      closeP i x (.placeCup p a n))
    (hA : CTabOK Cat K leg cands (recP.run x) tab i a)
    (hLam : ∀ da, (Record.envParts' Cat leg cands K (recP.run x) i a).disc = some da →
      ∀ c ∈ (if a < i then Record.cupRows Cat K (recP.run x) leg cands a 0 else ([], [], [])).1,
        ∃ l s, LamIn da c.1 l s) :
    (cupPlaceP offP tracesP placePortP cupLenP).run (tab, ((bm, (i, .placeCup p a n)), x)) =
      cupKK (Record.cupRows Cat K (recP.run x) leg cands i 0) := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hE
  simp only [CupData, KOffOK] at hd
  obtain ⟨htr, hpp, hlen, hl1, hl2⟩ := hd
  rw [Record.cupRows, dif_pos hi]
  simp only [he]
  unfold CTabOK at hA
  simp only [child_rows_shift Cat K leg cands (recP.run x) i a]
  unfold Record.placeData' at htr
  unfold Record.placePortData' at hpp
  generalize ((recP.run x).exprLegs K a).bind (fun la => splitItems (recP.run x).program n la.2) = oc at htr hpp ⊢
  generalize (Record.envParts' Cat leg cands K (recP.run x) i a).disc = oda at htr hLam ⊢
  generalize (Record.envParts' Cat leg cands K (recP.run x) i a).port = opa at hpp ⊢
  generalize (if a < i then Record.cupRows Cat K (recP.run x) leg cands a 0 else ([], [], [])) = RA at hA hLam
  have hLs : ∀ da, oda = some da → ∀ c ∈ (cupShift3 (Record.childOff Cat K (recP.run x) i [Step.compL] 0) RA).1,
      ∃ l s, LamIn da c.1 l s := by
    intro da hda c hc
    obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
    exact hLam da hda c0 hc0
  have hport : (match oc, opa with
      | some c, some (.ident w) =>
          [([Step.tens_r, Step.tens_l], 0, Record.childOff Cat K (recP.run x) i [Step.compR, Step.tens_r, Step.tens_l] 0,
            leafCount (flatten Cat (recP.run x).program (.ident (w.take (discLetters Cat (recP.run x).program c.1).length))),
            LetterPart.cup (Cat.flatW ((recP.run x).program.word p)).length 0)]
      | _, _ => []).map (cupEncR 1) =
      (ifProgram ((optionIsSome _).comp (placePortP.comp (kXP.fanout kIP))) (singleProgram (cupOwnKP [Step.tens_r, Step.tens_l]
        (kOffP offP [Step.compR, Step.tens_r, Step.tens_l]) ((optionGetD NB 0).comp (placePortP.comp (kXP.fanout kIP)))
        (cupLenP.comp (kXP.fanout (kArgP 0))))) (constant _ geomKeysBits [])).run (tab, ((bm, (i, .placeCup p a n)), x)) := by
    simp only [ifProgram_run, Program.comp_run, Program.fanout_run, kXP, kIP, projectFirst_run, projectSecond_run,
      hpp, optionIsSome_run, optionGetD_run]
    rcases oc with _ | c
    · simp [constant_run]
    rcases opa with _ | t
    · simp [constant_run]
    cases t with
    | ident w =>
        simp [singleProgram_run, cupOwnKP_run, kOffP_run', hl2, kArgP, getDP_run, enodeFieldsP_run, natProgram_run,
          ENode.fields, hlen, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, hpp,
          optionGetD_run, kXP, kIP]
    | _ => simp [constant_run]
  have hdisc : (match oc, oda with
      | some c, some da => cupInsR (plusKinds Cat (recP.run x).program) da (discLetters Cat (recP.run x).program c.1).length
          (cupBlocks Cat (recP.run x).program p (Record.gapPlan Cat K (recP.run x)))
          (cupShift3 (Record.childOff Cat K (recP.run x) i [Step.compL] 0) RA).1
      | _, _ => []).map (cupEncR 0) =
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
    rw [insR_keys _ _ _ _ (hLs da rfl)]
    simp only [kShift_run, kOffP_run', hl1, kChildP, kFst, getDP_run, kArgP, enodeFieldsP_run, natProgram_run,
      ENode.fields, List.getD_cons_zero, List.getD_cons_succ, kTabP, projectFirst_run, projectSecond_run,
      Program.comp_run, Program.fanout_run, hA, htr, optionGetD_run, Option.getD_some, kXP, kIP]
    simp [constant_run, shiftWrapKeysP_run, hl1, cupKK, cupShift3, cupShiftR, cupEncR, shiftWrapKey,
      Function.comp_def]
  simp only [cupPlaceP, Program.fanout_run, appP_run, kPref_run, cupKK, List.map_append] at hport hdisc ⊢
  rw [← hdisc, ← hport]
  refine Prod.ext rfl ?_
  dsimp only
  rw [prefK_enc]
  rfl

theorem cupNodeP_false (E : ENode) :
    (cupNodeP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP cupLenP closeP).run
      (tab, ((false, (i, E)), x)) = ([], []) := by
  simp [cupNodeP, ifProgram_run, constant_run, kMarkP]

set_option maxHeartbeats 1600000 in
/-- **At a kept node the program writes the rows of the node at the leaf zero.** -/
theorem cupNodeP_run {E : ENode} (hE : (recP.run x).exprs[i]? = some E) (hnb : ∀ a k, E ≠ .bend a k)
    (hd : CupData Cat K leg cands recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP cupLenP
      closeP i x E)
    (htab : ∀ a p, WrapChild E a p → CTabOK Cat K leg cands (recP.run x) tab i a)
    (hLam : ∀ p a n, E = .placeCup p a n → ∀ da, (Record.envParts' Cat leg cands K (recP.run x) i a).disc = some da →
      ∀ c ∈ (if a < i then Record.cupRows Cat K (recP.run x) leg cands a 0 else ([], [], [])).1,
        ∃ l s, LamIn da c.1 l s) :
    (cupNodeP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP cupLenP closeP).run
      (tab, ((true, (i, E)), x)) = cupKK (Record.cupRows Cat K (recP.run x) leg cands i 0) := by
  have hsel : ∀ n : ℕ, (isNatProgram (kTagP (I := I) (eI := eI)) n).run (tab, ((true, (i, E)), x)) =
      decide (E.fields.1 = n) := by
    intro n; simp [kTagP, isNatProgram_run, enodeFieldsP_run]; exact decide_eq_decide.mpr Iff.rfl
  have hnil : Record.cupRows Cat K (recP.run x) leg cands i 0 = ([], [], []) →
      cupKK (Record.cupRows Cat K (recP.run x) leg cands i 0) = ([], []) := fun h => by rw [h]; rfl
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hE
  have hrows : ∀ (h : (match E with
      | .fixed _ _ _ => True | .fixedMap _ _ _ => True | .transport _ _ _ => True | .detached _ _ => True
      | .ident _ => True | _ => False)), Record.cupRows Cat K (recP.run x) leg cands i 0 = ([], [], []) := by
    intro h
    rw [Record.cupRows, dif_pos hi]
    simp only [he]
    cases E <;> simp_all
  simp only [cupNodeP, ifProgram_run, hsel, kMarkP, Program.comp_run, projectFirst_run, projectSecond_run, ite_true]
  rcases E with ⟨⟩ | ⟨p⟩ | ⟨a, b⟩ | ⟨p, a, n⟩ | ⟨a, k⟩ | ⟨a, n, p⟩ | ⟨m, a⟩ | ⟨c, a⟩ | ⟨⟩ | ⟨⟩ | ⟨t, w⟩ | ⟨a, b⟩ |
    ⟨a, b⟩ | ⟨a, k⟩ | ⟨⟩ | ⟨tR, tL, j, k⟩
  all_goals simp only [ENode.fields, decide_eq_true_eq]
  · simp [constant_run]; exact (hnil (hrows trivial)).symm
  · simp only [ite_true]; exact cupCupP_run Cat K leg cands recP offP bodyP tracesP mcompP rotItemsP rotPathP
      portLeafP placePortP cupLenP closeP tab true i x hE hd
  · simp
    exact cupJuxtP_run_juxt Cat K leg cands recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP
      cupLenP closeP tab true i x hE hd (htab a _ .juxtL) (htab b _ .juxtR)
  · simp
    exact cupPlaceP_run Cat K leg cands recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP
      cupLenP closeP tab true i x hE hd (htab a _ .placeCup) (hLam p a n rfl)
  · simp
    exact cupRotateP_run Cat K leg cands recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP
      cupLenP closeP tab true i x hE hd (htab a _ .rotate)
  · simp
    exact cupCloseNP_run Cat K leg cands recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP
      cupLenP closeP tab true i x hE hd (htab a _ .close)
  · simp
    exact cupApplyP_run Cat K leg cands recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP
      cupLenP closeP tab true i x hE hd (htab m _ .applyR) (htab a _ .applyL)
  · simp
    exact cupScalarP_run Cat K leg cands recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP
      cupLenP closeP tab true i x hE hd (htab a _ .scalar)
  · simp [constant_run]; exact (hnil (hrows trivial)).symm
  · simp [constant_run]; exact (hnil (hrows trivial)).symm
  · simp [constant_run]; exact (hnil (hrows trivial)).symm
  · simp
    exact cupJuxtP_run_mtensor Cat K leg cands recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP
      cupLenP closeP tab true i x hE hd (htab a _ .mtensorL) (htab b _ .mtensorR)
  · simp
    exact cupMcompP_run Cat K leg cands recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP
      cupLenP closeP tab true i x hE hd (htab a _ .mcompL) (htab b _ .mcompR)
  · exact absurd rfl (hnb a k)
  · simp [constant_run]; exact (hnil (hrows trivial)).symm
  · simp
    exact cupRotMapP_run Cat K leg cands recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP
      cupLenP closeP tab true i x hE hd (htab j _ .rotMap)

end SymPlGH.Paper.Section14Composite
