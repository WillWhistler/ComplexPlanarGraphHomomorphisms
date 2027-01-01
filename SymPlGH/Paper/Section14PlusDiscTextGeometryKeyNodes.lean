module

public import SymPlGH.Paper.Section14PlusDiscTextGeometryDetKeysP
public import SymPlGH.Paper.Section14PlusDiscTextGeometryKeysP
public import SymPlGH.Paper.Section14PlusWrapKeysRotation
public import SymPlGH.Paper.Section14PlusWrapOwnProgram

/-!
# The keys of a node at the leaf zero, as programs (Lemma 14.36)

The keys of the entries of a node standing at the leaf zero (`Record.wrapEs`) are those of its children at the leaf
zero, read from a table, moved by the leaves of the children and put under the positions of their discs, with the own
keys of the node (`Record.keys_cup`, `Record.keys_juxt`, …). Each rule is a program on the table, the node and an input
`x` (`cupKKP`, `juxtKKP`, …). The data of a node that are not keys are read by programs on the input and the node:
the leaves of the children (`offP`), the gaps kept open (`gapP`), the items of the construction of a child (`bodyP`),
the traces of the insertions of the cups of the blocks of a placed cup (`tracesP`), the first items of a rotation
(`rotItemsP`), the choice at a composite (`mcompP`), the letter of a detached tree (`detSrcP`), the data of a map of a
rotated form (`rotMapP`), the counters and the leaves of the maps of the subtrees of a detached tree (`cntP`, `lcP`).
Each program is right at a node where its datum program is (`*KKP_run`).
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

/-- The keys of a node: those of its disc and those of its construction (C1). -/
abbrev KK := KeyList × KeyList

abbrev kkB : BitEncoding KK := prodBitEncoding geomKeysBits geomKeysBits

/-- **The keys of a node standing at the leaf zero.** -/
def Record.keys0 {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
    (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (i : ℕ) : KK :=
  (geomKeys (Record.wrapEs Cat K r leg i 0).1, geomKeys (Record.wrapEs Cat K r leg i 0).2)

/-- **The keys of a child** `a` of the node `i` at the leaf zero; none for a later node. -/
def Record.childKeys {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
    (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (i a : ℕ) : KK :=
  (geomKeys (Record.child0 Cat K r leg i a).1, geomKeys (Record.child0 Cat K r leg i a).2)

section Access

variable {I : Type} {eI : BitEncoding I}

/-- An entry of the fold: whether the node is kept, the node with its address, the input. -/
abbrev KElem (I : Type) : Type := (Bool × (ℕ × ENode)) × I

abbrev kelemB (eI : BitEncoding I) : BitEncoding (KElem I) := prodBitEncoding (prodBitEncoding BB (prodBitEncoding NB enodeBits)) eI

/-- The input of the program of a node: the table and the entry. -/
abbrev KJ (I : Type) : Type := List KK × KElem I

abbrev kjB (eI : BitEncoding I) : BitEncoding (KJ I) := prodBitEncoding (listBitEncoding kkB) (kelemB eI)

abbrev kTabP : Program (KJ I) (List KK) (kjB eI) (listBitEncoding kkB) := projectFirst _ _
abbrev kMarkP : Program (KJ I) Bool (kjB eI) BB := (projectFirst _ _).comp ((projectFirst _ _).comp (projectSecond _ _))
abbrev kIP : Program (KJ I) ℕ (kjB eI) NB :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectFirst _ _).comp (projectSecond _ _)))
abbrev kNodeEP : Program (KJ I) ENode (kjB eI) enodeBits :=
  (projectSecond _ _).comp ((projectSecond _ _).comp ((projectFirst _ _).comp (projectSecond _ _)))
abbrev kXP : Program (KJ I) I (kjB eI) eI := (projectSecond _ _).comp (projectSecond (listBitEncoding kkB) (kelemB eI))

/-- The number `k` of the fields of the node. -/
abbrev kArgP (k : ℕ) : Program (KJ I) ℕ (kjB eI) NB :=
  getDP (natProgram k) ((projectFirst LNB _).comp ((projectSecond NB _).comp (enodeFieldsP kNodeEP))) 0

/-- The tag of the node. -/
abbrev kTagP : Program (KJ I) ℕ (kjB eI) NB := (projectFirst NB _).comp (enodeFieldsP kNodeEP)

/-- The tree of the node. -/
abbrev kTreeP : Program (KJ I) RTree (kjB eI) rtreeBits :=
  (optionGetD rtreeBits (.corner 0)).comp ((projectSecond LNB _).comp ((projectSecond LNB _).comp
    ((projectSecond LNB _).comp ((projectSecond NB _).comp (enodeFieldsP kNodeEP)))))

/-- The keys of the child at the field `k`, from the table. -/
abbrev kChildP (k : ℕ) : Program (KJ I) KK (kjB eI) kkB := getDP (kArgP k) kTabP ([], [])

/-- Keys moved. -/
abbrev kShiftP (u : Program (KJ I) ℕ (kjB eI) NB) (ks : Program (KJ I) KeyList (kjB eI) geomKeysBits) :
    Program (KJ I) KeyList (kjB eI) geomKeysBits :=
  shiftWrapKeysP.comp (u.fanout ks)

/-- Keys under a fixed prefix. -/
abbrev kPrefP (p : List Step) (ks : Program (KJ I) KeyList (kjB eI) geomKeysBits) :
    Program (KJ I) KeyList (kjB eI) geomKeysBits :=
  prefKeysP (constant _ stepsBits p) ks

abbrev kFst (c : Program (KJ I) KK (kjB eI) kkB) : Program (KJ I) KeyList (kjB eI) geomKeysBits := (projectFirst _ _).comp c
abbrev kSnd (c : Program (KJ I) KK (kjB eI) kkB) : Program (KJ I) KeyList (kjB eI) geomKeysBits := (projectSecond _ _).comp c

/-- The keys of a node whose construction (C1) is its disc. -/
abbrev kDiscP (ks : Program (KJ I) KeyList (kjB eI) geomKeysBits) : Program (KJ I) KK (kjB eI) kkB :=
  ks.fanout (kPrefP [Step.tens_l] ks)

theorem kAcc_run (tab : List KK) (b : Bool) (i : ℕ) (E : ENode) (x : I) :
    (kTabP (eI := eI)).run (tab, ((b, (i, E)), x)) = tab ∧ (kMarkP (eI := eI)).run (tab, ((b, (i, E)), x)) = b ∧
    (kIP (eI := eI)).run (tab, ((b, (i, E)), x)) = i ∧ (kNodeEP (eI := eI)).run (tab, ((b, (i, E)), x)) = E ∧
    (kXP (eI := eI)).run (tab, ((b, (i, E)), x)) = x ∧
    (∀ k, (kArgP (eI := eI) k).run (tab, ((b, (i, E)), x)) = E.fields.2.1.getD k 0) ∧
    (kTagP (eI := eI)).run (tab, ((b, (i, E)), x)) = E.fields.1 ∧
    (kTreeP (eI := eI)).run (tab, ((b, (i, E)), x)) = E.fields.2.2.2.2.getD (.corner 0) := by
  simp [kTabP, kMarkP, kIP, kNodeEP, kXP, kArgP, kTagP, kTreeP, getDP_run, natProgram_run, optionGetD_run]

theorem kShift_run (u : Program (KJ I) ℕ (kjB eI) NB) (ks : Program (KJ I) KeyList (kjB eI) geomKeysBits) (z : KJ I) :
    (kShiftP u ks).run z = shiftK (u.run z) (ks.run z) := by
  simp only [kShiftP, Program.comp_run, Program.fanout_run, shiftWrapKeysP_run, shiftK]

theorem kPref_run (p : List Step) (ks : Program (KJ I) KeyList (kjB eI) geomKeysBits) (z : KJ I) :
    (kPrefP p ks).run z = prefK p (ks.run z) := by
  simp only [kPrefP, prefKeysP_run, constant_run, prefK]

end Access

variable {P : PlusData} (Cat : PlusCatalogue P) (CP : Cat.Programs) (K : RecordKit)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  {I : Type} {eI : BitEncoding I} (recP : Program I Record eI recordData)
  (offP : Program (I × (ℕ × List Step)) ℕ (prodBitEncoding eI (prodBitEncoding NB stepsBits)) NB)

/-- The leaf of the child at the path `p`, read at the node. -/
abbrev kOffP (p : List Step) : Program (KJ I) ℕ (kjB eI) NB := offP.comp (kXP.fanout (kIP.fanout (constant _ stepsBits p)))

/-! ## The simple rules -/

/-- **The keys of the cup of a node.** -/
def cupKKP : Program (KJ I) KK (kjB eI) kkB :=
  let own := bendOwnP.comp ((natProgram 0).fanout ((flatAddrP CP (programP (recP.comp kXP)) (kArgP 0)).fanout
    (constant _ BB false)))
  (singleProgram ((constant _ stepsBits []).fanout own)).fanout
    (singleProgram ((constant _ stepsBits [Step.tens_l]).fanout own))

/-- **The keys of a juxtaposition or a tensor product of maps**, with the items of the construction of the first
child read by `bodyP`. -/
def juxtKKP (bodyP : Program (I × (ℕ × ℕ)) (List Item) (prodBitEncoding eI (prodBitEncoding NB NB)) ItemsB) :
    Program (KJ I) KK (kjB eI) kkB :=
  (appP (kPrefP [Step.tens_l] (kShiftP (kOffP offP [Step.tens_l]) (kFst (kChildP 0))))
      (kPrefP [Step.tens_r, Step.tens_l] (kShiftP (kOffP offP [Step.tens_r]) (kFst (kChildP 1))))).fanout
    (appP (kShiftP (kOffP offP [Step.tens_l]) (kSnd (kChildP 0)))
      (prefKeysP (tensRsP (bodyP.comp (kXP.fanout (kIP.fanout (kArgP 0)))))
        (kShiftP (kOffP offP [Step.tens_r]) (kSnd (kChildP 1)))))

/-- **The keys of a closing.** -/
def closeKKP : Program (KJ I) KK (kjB eI) kkB :=
  kDiscP (kPrefP [Step.compL] (kShiftP (kOffP offP [Step.compL]) (kFst (kChildP 0))))

/-- **The keys of a map applied.** -/
def applyKKP : Program (KJ I) KK (kjB eI) kkB :=
  kDiscP (kPrefP [Step.compR] (kShiftP (kOffP offP [Step.compR]) (kSnd (kChildP 0))))

/-- **The keys of a bending.** -/
def bendKKP : Program (KJ I) KK (kjB eI) kkB :=
  kDiscP (kPrefP [Step.compR, Step.tens_r, Step.tens_l] (kShiftP (kOffP offP [Step.compR, Step.tens_r])
    (kFst (kChildP 0))))

/-- **The keys of a scalar multiple.** -/
def scalarKKP : Program (KJ I) KK (kjB eI) kkB :=
  (kShiftP (kOffP offP []) (kFst (kChildP 1))).fanout (kShiftP (kOffP offP []) (kSnd (kChildP 1)))

/-- **The keys of a composite**, with the choice of the disc of the first map read by `mcompP`. -/
def mcompKKP (mcompP : Program (I × ℕ) Bool (prodBitEncoding eI NB) BB) : Program (KJ I) KK (kjB eI) kkB :=
  kDiscP (ifProgram (mcompP.comp (kXP.fanout kIP)) (kShiftP (kOffP offP [Step.compL]) (kFst (kChildP 0)))
    (kPrefP [Step.compR] (kShiftP (kOffP offP [Step.compR]) (kSnd (kChildP 1)))))

/-! ## The simple rules are right -/

section Run

variable (tab : List KK) (bm : Bool) (i : ℕ) (x : I)

/-- The table holds the keys of the children. -/
def KTabOK (r : Record) (tab : List KK) (i a : ℕ) : Prop := tab.getD a ([], []) = Record.childKeys Cat K r leg i a

/-- The program of the leaves is right at the path `p`. -/
def KOffOK (r : Record) (x : I) (i : ℕ) (p : List Step) : Prop := offP.run (x, (i, p)) = Record.childOff Cat K r i p 0

theorem cupKKP_run {p : ℕ} (hE : (recP.run x).exprs[i]? = some (.cup p)) :
    (cupKKP Cat CP recP).run (tab, ((bm, (i, .cup p)), x)) = Record.keys0 Cat K (recP.run x) leg i := by
  have hk := Record.keys_cup Cat K (recP.run x) leg (o := 0) hE
  simp only [cupKKP, Record.keys0, hk.1, hk.2, Program.fanout_run, singleProgram_run, constant_run,
    Program.comp_run, bendOwnP_run, flatAddrP_run, programP_run, natProgram_run, ownKey, projectFirst_run,
    projectSecond_run, enodeFieldsP_run, getDP_run]
  simp [ENode.fields]

theorem juxtKKP_run (bodyP : Program (I × (ℕ × ℕ)) (List Item) (prodBitEncoding eI (prodBitEncoding NB NB)) ItemsB)
    {a b : ℕ} (hE : (recP.run x).exprs[i]? = some (.juxt a b))
    (hbody : (bodyP.run (x, (i, a))).length =
      ((Record.envParts Cat K (recP.run x) leg i a).body.map fun bd => bd.items.length).getD 0)
    (hl : KOffOK Cat K offP (recP.run x) x i [Step.tens_l]) (hr : KOffOK Cat K offP (recP.run x) x i [Step.tens_r])
    (ha : KTabOK Cat K leg (recP.run x) tab i a) (hb : KTabOK Cat K leg (recP.run x) tab i b) :
    (juxtKKP offP bodyP).run (tab, ((bm, (i, .juxt a b)), x)) = Record.keys0 Cat K (recP.run x) leg i := by
  have hk := Record.keys_juxt Cat K (recP.run x) leg (o := 0) hE
  unfold KTabOK Record.childKeys at ha hb
  unfold KOffOK at hl hr
  simp only [juxtKKP, Record.keys0, hk.1, hk.2, Program.fanout_run, appP_run, kPref_run, kShift_run,
    Program.comp_run, getDP_run, projectFirst_run, projectSecond_run, constant_run, enodeFieldsP_run, natProgram_run, ENode.fields, List.getD_cons_zero, List.getD_cons_succ, shiftWrapKeysP_run, shiftK, prefK, prefKeysP_run,  prefKeysP_run, tensRsP_run, hbody, hl, hr]
  all_goals simp only [ENode.fields, List.getD_cons_zero, List.getD_cons_succ, ha, hb]
  all_goals simp [prefK]

theorem mtensorKKP_run (bodyP : Program (I × (ℕ × ℕ)) (List Item) (prodBitEncoding eI (prodBitEncoding NB NB)) ItemsB)
    {a b : ℕ} (hE : (recP.run x).exprs[i]? = some (.mtensor a b))
    (hbody : (bodyP.run (x, (i, a))).length =
      ((Record.envParts Cat K (recP.run x) leg i a).body.map fun bd => bd.items.length).getD 0)
    (hl : KOffOK Cat K offP (recP.run x) x i [Step.tens_l]) (hr : KOffOK Cat K offP (recP.run x) x i [Step.tens_r])
    (ha : KTabOK Cat K leg (recP.run x) tab i a) (hb : KTabOK Cat K leg (recP.run x) tab i b) :
    (juxtKKP offP bodyP).run (tab, ((bm, (i, .mtensor a b)), x)) = Record.keys0 Cat K (recP.run x) leg i := by
  have hk := Record.keys_mtensor Cat K (recP.run x) leg (o := 0) hE
  unfold KTabOK Record.childKeys at ha hb
  unfold KOffOK at hl hr
  simp only [juxtKKP, Record.keys0, hk.1, hk.2, Program.fanout_run, appP_run, kPref_run, kShift_run,
    Program.comp_run, getDP_run, projectFirst_run, projectSecond_run, constant_run, enodeFieldsP_run, natProgram_run, ENode.fields, List.getD_cons_zero, List.getD_cons_succ, shiftWrapKeysP_run, shiftK, prefK, prefKeysP_run,  prefKeysP_run, tensRsP_run, hbody, hl, hr]
  all_goals simp only [ENode.fields, List.getD_cons_zero, List.getD_cons_succ, ha, hb]
  all_goals simp [prefK]

theorem closeKKP_run {a n p : ℕ} (hE : (recP.run x).exprs[i]? = some (.close a n p))
    (hl : KOffOK Cat K offP (recP.run x) x i [Step.compL]) (ha : KTabOK Cat K leg (recP.run x) tab i a) :
    (closeKKP offP).run (tab, ((bm, (i, .close a n p)), x)) = Record.keys0 Cat K (recP.run x) leg i := by
  have hk := Record.keys_close Cat K (recP.run x) leg (o := 0) hE
  unfold KTabOK Record.childKeys at ha
  unfold KOffOK at hl
  simp only [closeKKP, Record.keys0, hk.2, Program.fanout_run, kPref_run, kShift_run, Program.comp_run, getDP_run,
    projectFirst_run, projectSecond_run, constant_run, enodeFieldsP_run, natProgram_run, ENode.fields, List.getD_cons_zero, List.getD_cons_succ, shiftWrapKeysP_run, shiftK, prefK, prefKeysP_run,  hl, hk.1]
  all_goals simp only [ENode.fields, List.getD_cons_zero, List.getD_cons_succ, ha]

theorem applyKKP_run {m a : ℕ} (hE : (recP.run x).exprs[i]? = some (.apply m a))
    (hl : KOffOK Cat K offP (recP.run x) x i [Step.compR]) (ha : KTabOK Cat K leg (recP.run x) tab i m) :
    (applyKKP offP).run (tab, ((bm, (i, .apply m a)), x)) = Record.keys0 Cat K (recP.run x) leg i := by
  have hk := Record.keys_apply Cat K (recP.run x) leg (o := 0) hE
  unfold KTabOK Record.childKeys at ha
  unfold KOffOK at hl
  simp only [applyKKP, Record.keys0, hk.2, Program.fanout_run, kPref_run, kShift_run, Program.comp_run, getDP_run,
    projectFirst_run, projectSecond_run, constant_run, enodeFieldsP_run, natProgram_run, ENode.fields, List.getD_cons_zero, List.getD_cons_succ, shiftWrapKeysP_run, shiftK, prefK, prefKeysP_run,  hl, hk.1]
  all_goals simp only [ENode.fields, List.getD_cons_zero, List.getD_cons_succ, ha]

theorem bendKKP_run {a n : ℕ} (hE : (recP.run x).exprs[i]? = some (.bend a n))
    (hl : KOffOK Cat K offP (recP.run x) x i [Step.compR, Step.tens_r]) (ha : KTabOK Cat K leg (recP.run x) tab i a) :
    (bendKKP offP).run (tab, ((bm, (i, .bend a n)), x)) = Record.keys0 Cat K (recP.run x) leg i := by
  have hk := Record.keys_bend Cat K (recP.run x) leg (o := 0) hE
  unfold KTabOK Record.childKeys at ha
  unfold KOffOK at hl
  simp only [bendKKP, Record.keys0, hk.2, Program.fanout_run, kPref_run, kShift_run, Program.comp_run, getDP_run,
    projectFirst_run, projectSecond_run, constant_run, enodeFieldsP_run, natProgram_run, ENode.fields, List.getD_cons_zero, List.getD_cons_succ, shiftWrapKeysP_run, shiftK, prefK, prefKeysP_run,  hl, hk.1]
  all_goals simp only [ENode.fields, List.getD_cons_zero, List.getD_cons_succ, ha]

theorem scalarKKP_run {c a : ℕ} (hE : (recP.run x).exprs[i]? = some (.scalar c a))
    (hl : KOffOK Cat K offP (recP.run x) x i []) (ha : KTabOK Cat K leg (recP.run x) tab i a) :
    (scalarKKP offP).run (tab, ((bm, (i, .scalar c a)), x)) = Record.keys0 Cat K (recP.run x) leg i := by
  have hk := Record.keys_scalar Cat K (recP.run x) leg (o := 0) hE
  unfold KTabOK Record.childKeys at ha
  unfold KOffOK at hl
  simp only [scalarKKP, Record.keys0, hk.2, Program.fanout_run, kShift_run, Program.comp_run, getDP_run,
    projectFirst_run, projectSecond_run, constant_run, enodeFieldsP_run, natProgram_run, ENode.fields, List.getD_cons_zero, List.getD_cons_succ, shiftWrapKeysP_run, shiftK, prefK, prefKeysP_run,  hl, hk.1]
  all_goals simp only [ENode.fields, List.getD_cons_zero, List.getD_cons_succ, ha]

open Classical in
theorem mcompKKP_run (mcompP : Program (I × ℕ) Bool (prodBitEncoding eI NB) BB) {a b : ℕ}
    (hE : (recP.run x).exprs[i]? = some (.mcomp a b))
    (hdec : mcompP.run (x, i) =
      match (Record.envParts Cat K (recP.run x) leg i a).disc, (Record.envParts Cat K (recP.run x) leg i b).port,
          ((recP.run x).exprLegs K b).map Prod.snd with
      | some Δ, some t, some T => decide (t.atoms = 0 ∧ GapsOK Cat (recP.run x).program Δ T)
      | _, _, _ => false)
    (hl : KOffOK Cat K offP (recP.run x) x i [Step.compL]) (hr : KOffOK Cat K offP (recP.run x) x i [Step.compR])
    (ha : KTabOK Cat K leg (recP.run x) tab i a) (hb : KTabOK Cat K leg (recP.run x) tab i b) :
    (mcompKKP offP mcompP).run (tab, ((bm, (i, .mcomp a b)), x)) = Record.keys0 Cat K (recP.run x) leg i := by
  have hk := Record.keys_mcomp Cat K (recP.run x) leg (o := 0) hE
  unfold KTabOK Record.childKeys at ha hb
  unfold KOffOK at hl hr
  simp only [mcompKKP, Record.keys0, hk.2, Program.fanout_run, kPref_run, kShift_run, Program.comp_run, getDP_run,
    projectFirst_run, projectSecond_run, constant_run, enodeFieldsP_run, natProgram_run, ENode.fields, List.getD_cons_zero, List.getD_cons_succ, shiftWrapKeysP_run, shiftK, prefK, prefKeysP_run,  hl, hr, hk.1, ifProgram_run, hdec]
  simp only [ENode.fields, List.getD_cons_zero, List.getD_cons_succ, ha, hb]
  rcases (Record.envParts Cat K (recP.run x) leg i a).disc with _ | Δ <;>
    rcases (Record.envParts Cat K (recP.run x) leg i b).port with _ | t <;>
    rcases ((recP.run x).exprLegs K b).map Prod.snd with _ | T <;> simp

end Run

end SymPlGH.Paper.Section14Composite
