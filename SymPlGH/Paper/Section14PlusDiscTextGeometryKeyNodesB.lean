module

public import SymPlGH.Paper.Section14PlusDiscTextGeometryKeyData

/-!
# The keys of a placed cup, a rotation, a detached tree and a map of a rotated form, as programs (Lemma 14.36)

The rules of the nodes that read data other than keys (`Record.placeData`, `Record.rotData`, `Record.detData`,
`Record.rotMapData`), as programs on the table, the node and the input:

* a placed cup: the keys after the cups of the blocks, from the traces, the keys of the blocks and the old keys
  (`placeKKP`, with `insCupsK_congr`);
* a rotation: the keys of the disc of the child under the wraps, then the keys of the wraps (`rotateKKP`);
* a detached tree: the keys of the disc of the tree (`detKKP`, from `detKeysP`);
* a map of a rotated form: the keys of its wraps and of the disc of its map (`rotMapKKP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run natProgram natProgram_run idxsProgram idxsProgram_run wordLens)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run addP addP_run singleProgram
  singleProgram_run)

/-- The keys after the insertions read the keys of the blocks below the number of the traces only. -/
theorem insCupsK_congr {κ : Type} : ∀ (ts : List (List Step × ℕ)) (f g : ℕ → κ) (ks : List (List Step × κ)),
    (∀ j < ts.length, f j = g j) → insCupsK ts f ks = insCupsK ts g ks
  | [], _, _, _, _ => rfl
  | t :: ts, f, g, ks, h => by
      rw [insCupsK, insCupsK, h 0 (by simp)]
      exact insCupsK_congr ts _ _ _ (fun j hj => h (j + 1) (by simp; omega))

theorem insCupsK_eq_range {κ : Type} (d : κ) (ts : List (List Step × ℕ)) (f : ℕ → κ) (ks : List (List Step × κ)) :
    insCupsK ts f ks = insCupsC ts ((List.range ts.length).map f) ks := by
  rw [← insCupsK_eq_insCupsC d ts _ ks (by simp)]
  apply insCupsK_congr
  intro j hj
  simp [List.getD_eq_getElem?_getD, hj]

variable {P : PlusData} (Cat : PlusCatalogue P) (CP : Cat.Programs) (K : RecordKit)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  {I : Type} {eI : BitEncoding I} (recP : Program I Record eI recordData) (lensI : Program I (List ℕ) eI LNB)
  (offP : Program (I × (ℕ × List Step)) ℕ (prodBitEncoding eI (prodBitEncoding NB stepsBits)) NB)
  (gapP : Program I (List ℕ) eI LNB)

/-- The program of the record at the node. -/
abbrev kWsP : Program (KJ I) WordProgram (kjB eI) programBits := programP (recP.comp kXP)

abbrev kLensP : Program (KJ I) (List ℕ) (kjB eI) LNB := lensI.comp kXP

/-- The length of the string of a node of the program, from the table of the cuts. -/
def kFlatLenP (q : Program (KJ I) ℕ (kjB eI) NB) : Program (KJ I) ℕ (kjB eI) NB :=
  getDP q ((projectSecond LNB LNB).comp ((projectSecond _ _).comp ((cutDBP Cat CP).comp
    ((kWsP recP).fanout (kLensP lensI))))) 0

theorem kFlatLenP_run (q : Program (KJ I) ℕ (kjB eI) NB) (z : KJ I)
    (hl : lensI.run z.2.2 = wordLens (Cat.plusProgram (recP.run z.2.2).program)) (b : Bool) :
    (kFlatLenP Cat CP recP lensI q).run z = (oflat Cat (recP.run z.2.2).program (q.run z) b).length := by
  simp only [kFlatLenP, getDP_run, Program.comp_run, Program.fanout_run, projectSecond_run, programP_run,
    kXP, projectFirst_run, hl]
  rw [cutDBP_run, cutDB_width]

/-! ## A placed cup -/

variable (tracesP : Program (I × ℕ) (Option (List (List Step × ℕ))) (prodBitEncoding eI NB)
    (optionBitEncoding (listBitEncoding traceBits)))

/-- The keys of the disc of a placed cup, after the cups of the blocks. -/
def placeInsP : Program (KJ I) KeyList (kjB eI) geomKeysBits :=
  let tr := tracesP.comp (kXP.fanout kIP)
  let ts := (optionGetD _ []).comp tr
  let len := kFlatLenP Cat CP recP lensI (kArgP 0)
  let G := gapP.comp kXP
  let cuts := wrapCutsP len (natProgram 0) (appP G (mapWithProgram G (addP (inProgram len) (entProgram NB))))
  let kl := mapWithProgram ((idxsProgram traceBits).comp ts)
    (wrapBlockKeyP CP (inProgram (kWsP recP)) (inProgram (kLensP lensI))
      (inProgram (kOffP offP [Step.compR, Step.tens_r, Step.tens_l])) (inProgram (kArgP 0)) (constant _ BB false)
      (inProgram cuts) (entProgram NB))
  insCupsCP.comp (ts.fanout (kl.fanout (kShiftP (kOffP offP [Step.compL]) (kFst (kChildP 1)))))

/-- **The keys of a placed cup**, with the traces read by `tracesP`. -/
def placeKKP : Program (KJ I) KK (kjB eI) kkB :=
  ifProgram ((optionIsSome _).comp (tracesP.comp (kXP.fanout kIP)))
    (kDiscP (placeInsP Cat CP recP lensI offP gapP tracesP)) (constant _ kkB ([], []))

variable (tab : List KK) (bm : Bool) (i : ℕ) (x : I)
  (hl : lensI.run x = wordLens (Cat.plusProgram (recP.run x).program))
  (hg : gapP.run x = Record.gapPlan Cat K (recP.run x))

include hl hg in
theorem placeKKP_run {p a n : ℕ} (hE : (recP.run x).exprs[i]? = some (.placeCup p a n))
    (htr : tracesP.run (x, i) = Record.placeData Cat K (recP.run x) leg i p a n)
    (hl1 : KOffOK Cat K offP (recP.run x) x i [Step.compL])
    (hl2 : KOffOK Cat K offP (recP.run x) x i [Step.compR, Step.tens_r, Step.tens_l])
    (ha : KTabOK Cat K leg (recP.run x) tab i a) :
    (placeKKP Cat CP recP lensI offP gapP tracesP).run (tab, ((bm, (i, .placeCup p a n)), x)) =
      Record.keys0 Cat K (recP.run x) leg i := by
  unfold KTabOK Record.childKeys at ha
  unfold KOffOK at hl1 hl2
  rcases hd : Record.placeData Cat K (recP.run x) leg i p a n with _ | ts
  · rw [Record.keys0_nil Cat K _ leg (Record.wrapEs_placeCup_none Cat K _ leg hE hd)]
    simp [placeKKP, ifProgram_run, htr, hd, constant_run]
  obtain ⟨c, da, hc, hda, hts⟩ := Record.placeData_some Cat K _ leg hd
  have hk := Record.keys_placeCup Cat K (recP.run x) leg (o := 0) hE hc hda
  have hlen := kFlatLenP_run Cat CP recP lensI (kArgP 0) (tab, ((bm, (i, .placeCup p a n)), x)) hl false
  have hlen' : (kFlatLenP Cat CP recP lensI (kArgP 0)).run (tab, ((bm, (i, .placeCup p a n)), x)) =
      (Cat.flatW ((recP.run x).program.word p)).length := by
    rw [hlen]; simp [kArgP, getDP_run, natProgram_run, enodeFieldsP_run, ENode.fields, oflat]
  have hins : (placeInsP Cat CP recP lensI offP gapP tracesP).run (tab, ((bm, (i, .placeCup p a n)), x)) =
      geomKeys (Record.wrapEs Cat K (recP.run x) leg i 0).1 := by
    simp only [placeInsP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, htr, hd,
      optionGetD_run, Option.getD_some, insCupsCP_run, mapWithProgram_run, idxsProgram_run, hk.1]
    rw [insCupsK_eq_range (0, [], 0), ← hts]
    rw [List.getD_eq_getElem?_getD] at ha
    congr 1
    all_goals first
      | (apply List.map_congr_left
         intro j _
         rw [wrapBlockKeyP_run CP _ _ _ _ _ _ _ _ (recP.run x) (by simp) (by simp [hl])]
         simp only [inProgram_run, entProgram_run, constant_run, wrapCutsP_run, appP_run, mapWithProgram_run,
           addP_run, Program.comp_run, hg, hlen', natProgram_run, projectFirst_run, projectSecond_run, kXP, kIP,
           kArgP, getDP_run, enodeFieldsP_run, ENode.fields, List.getD_cons_zero, hl2, kOffP, Program.fanout_run]
         done)
      | simp [ha, ENode.fields, shiftWrapKeysP_run, shiftK, hl1, getDP_run, natProgram_run]
  simp only [placeKKP, ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    optionIsSome_run, htr, hd, Option.isSome_some, ite_true, kPref_run, hins, Record.keys0, hk.2]

/-! ## A rotation -/

/-- **The keys of a rotation**, with its first items read by `rotItemsP`. -/
def rotateKKP (rotItemsP : Program (I × ℕ) (Option (List Item)) (prodBitEncoding eI NB) (optionBitEncoding ItemsB)) :
    Program (KJ I) KK (kjB eI) kkB :=
  let it := rotItemsP.comp (kXP.fanout kIP)
  let items := (optionGetD _ []).comp it
  ifProgram ((optionIsSome _).comp it)
    (kDiscP (appP (prefKeysP (appP (constant _ stepsBits [Step.compL]) (p36WrapStepsP items))
        (kShiftP (kOffP offP [Step.compR, Step.compL, Step.tens_r, Step.tens_l]) (kFst (kChildP 0))))
      (rotateKeysP CP (kWsP recP) items (natProgram 0))))
    (constant _ kkB ([], []))

theorem rotateKKP_run
    (rotItemsP : Program (I × ℕ) (Option (List Item)) (prodBitEncoding eI NB) (optionBitEncoding ItemsB))
    {a k : ℕ} (hE : (recP.run x).exprs[i]? = some (.rotate a k))
    (hit : rotItemsP.run (x, i) = Record.rotData K (recP.run x) a k)
    (hl1 : KOffOK Cat K offP (recP.run x) x i [Step.compR, Step.compL, Step.tens_r, Step.tens_l])
    (ha : KTabOK Cat K leg (recP.run x) tab i a) :
    (rotateKKP Cat CP recP offP rotItemsP).run (tab, ((bm, (i, .rotate a k)), x)) =
      Record.keys0 Cat K (recP.run x) leg i := by
  unfold KTabOK Record.childKeys at ha
  unfold KOffOK at hl1
  rcases hd : Record.rotData K (recP.run x) a k with _ | l
  · rw [Record.keys0_nil Cat K _ leg (Record.wrapEs_rotate_none Cat K _ leg hE hd)]
    simp [rotateKKP, ifProgram_run, hit, hd, constant_run]
  obtain ⟨c, hc, hlc⟩ := Record.rotData_some K _ hd
  have hk := Record.keys_rotate Cat K (recP.run x) leg (o := 0) hE hc
  have hmain : (appP (prefKeysP (appP (constant _ stepsBits [Step.compL])
        (p36WrapStepsP ((optionGetD ItemsB []).comp (rotItemsP.comp (kXP.fanout kIP)))))
        (kShiftP (kOffP offP [Step.compR, Step.compL, Step.tens_r, Step.tens_l]) (kFst (kChildP 0))))
      (rotateKeysP CP (kWsP recP) ((optionGetD ItemsB []).comp (rotItemsP.comp (kXP.fanout kIP))) (natProgram 0))).run
        (tab, ((bm, (i, .rotate a k)), x)) = geomKeys (Record.wrapEs Cat K (recP.run x) leg i 0).1 := by
    rw [hk.1, appP_run, rotateKeysP_run, prefKeysP_run, appP_run, p36WrapStepsP_run, kShift_run]
    rw [List.getD_eq_getElem?_getD] at ha
    simp [hit, hd, hlc, ha, ENode.fields, hl1, getDP_run, natProgram_run, prefK, shiftK, optionGetD_run]
  simp only [rotateKKP, ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    optionIsSome_run, hit, hd, Option.isSome_some, ite_true, kPref_run]
  rw [hmain, Record.keys0, hk.2]

/-! ## A map of a rotated form -/

variable (rotMapP : Program (I × ℕ) (Option (List Item × Bool × Bool × ℕ)) (prodBitEncoding eI NB)
  (optionBitEncoding (prodBitEncoding ItemsB (prodBitEncoding BB (prodBitEncoding BB NB)))))

/-- The data of a map of a rotated form at the node. -/
def kRmP : Program (KJ I) (List Item × Bool × Bool × ℕ) (kjB eI)
    (prodBitEncoding ItemsB (prodBitEncoding BB (prodBitEncoding BB NB))) :=
  (optionGetD _ ([], false, false, 0)).comp (rotMapP.comp (kXP.fanout kIP))

/-- **The keys of a map of a rotated form**, with its data read by `rotMapP`. -/
def rotMapKKP : Program (KJ I) KK (kjB eI) kkB :=
  ifProgram ((optionIsSome _).comp (rotMapP.comp (kXP.fanout kIP)))
    (kDiscP (rotMapKeysP CP (kWsP recP) ((projectFirst _ _).comp (kRmP rotMapP))
      ((projectSecond BB NB).comp ((projectSecond BB _).comp ((projectSecond ItemsB _).comp (kRmP rotMapP))))
      ((projectFirst BB _).comp ((projectSecond ItemsB _).comp (kRmP rotMapP)))
      ((projectFirst BB NB).comp ((projectSecond BB _).comp ((projectSecond ItemsB _).comp (kRmP rotMapP))))
      (kShiftP (kOffP offP [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_l]) (kFst (kChildP 2)))))
    (constant _ kkB ([], []))

theorem geomKeys_lift (ks : KeyList) : geomKeys (ks.map fun k => (k.1, ([] : Word), k.2)) = ks := by
  simp only [geomKeys, List.map_map]
  exact List.map_id'' (fun _ => rfl) ks

theorem rotMapKKP_run {tR tL j k : ℕ} (hE : (recP.run x).exprs[i]? = some (.rotMap tR tL j k))
    (hrm : rotMapP.run (x, i) = Record.rotMapData Cat K (recP.run x) leg i tR tL j k)
    (hl1 : KOffOK Cat K offP (recP.run x) x i [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_l])
    (ha : KTabOK Cat K leg (recP.run x) tab i j) :
    (rotMapKKP Cat CP recP offP rotMapP).run (tab, ((bm, (i, .rotMap tR tL j k)), x)) =
      Record.keys0 Cat K (recP.run x) leg i := by
  unfold KTabOK Record.childKeys at ha
  unfold KOffOK at hl1
  rcases hd : Record.rotMapData Cat K (recP.run x) leg i tR tL j k with _ | dd
  · rw [Record.keys0_nil Cat K _ leg (Record.wrapEs_rotMap_none Cat K _ leg hE hd)]
    simp [rotMapKKP, ifProgram_run, hrm, hd, constant_run]
  obtain ⟨lR, lL, lJ, cJ, cR, cL, cLt, cRt, oR, oL, hR, hL, hJ, hcJ, hcR, hcL, hcLt, hcRt, hoR, hoL, hdd⟩ :=
    Record.rotMapData_some Cat K _ leg hd
  have hk := Record.keys_rotMap Cat K (recP.run x) leg (o := 0) hE hR hL hJ hcJ hcR hcL hcLt hcRt hoR hoL
  have hinner : (kShiftP (kOffP offP [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_l])
      (kFst (kChildP 2)) : Program (KJ I) KeyList (kjB eI) geomKeysBits).run (tab, ((bm, (i, .rotMap tR tL j k)), x)) =
      shiftK (Record.childOff Cat K (recP.run x) i [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_l] 0)
        (geomKeys (Record.child0 Cat K (recP.run x) leg i j).1) := by
    rw [List.getD_eq_getElem?_getD] at ha
    simp [kShift_run, ha, ENode.fields, hl1, getDP_run, natProgram_run, shiftK, shiftWrapKeysP_run]
  have hd' : (kRmP rotMapP).run (tab, ((bm, (i, .rotMap tR tL j k)), x)) = dd := by
    simp [kRmP, hrm, hd, optionGetD_run]
  have hmain := rotMapKeysP_run CP (kWsP recP) ((projectFirst _ _).comp (kRmP rotMapP))
    ((projectSecond BB NB).comp ((projectSecond BB _).comp ((projectSecond ItemsB _).comp (kRmP rotMapP))))
    ((projectFirst BB _).comp ((projectSecond ItemsB _).comp (kRmP rotMapP)))
    ((projectFirst BB NB).comp ((projectSecond BB _).comp ((projectSecond ItemsB _).comp (kRmP rotMapP))))
    (kShiftP (kOffP offP [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_l]) (kFst (kChildP 2)))
    (tab, ((bm, (i, .rotMap tR tL j k)), x)) oR oL
    (((kShiftP (kOffP offP [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_l])
      (kFst (kChildP 2)) : Program (KJ I) KeyList (kjB eI) geomKeysBits).run
        (tab, ((bm, (i, .rotMap tR tL j k)), x))).map fun k => (k.1, ([] : Word), k.2))
    (by simp only [Program.comp_run, hd', hdd, projectFirst_run, projectSecond_run])
    (by simp only [Program.comp_run, hd', hdd, projectFirst_run, projectSecond_run])
    (geomKeys_lift _).symm
  rw [geomKeys_rotMapE, geomKeys_lift, hinner, Program.comp_run, Program.comp_run, hd', hdd] at hmain
  simp only [Program.comp_run, hd', hdd, projectFirst_run, projectSecond_run, programP_run] at hmain
  simp only [rotMapKKP, ifProgram_run, Program.comp_run, Program.fanout_run, optionIsSome_run, projectFirst_run,
    projectSecond_run, hrm, hd, Option.isSome_some, ite_true]
  simp only [Program.fanout_run, kPref_run, Record.keys0, hk.2, hk.1, Nat.zero_add]
  rw [hmain]

end SymPlGH.Paper.Section14Composite
