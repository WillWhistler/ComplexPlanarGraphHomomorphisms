module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenEntryInstance

/-!
# The reading of an instance as programs

Lemmas 14.36 and 14.37: the data of the environment of the walk are read off an
instance and a tuple of variables by programs: the kinds of the variables from the tokens of the term (`kindsProgram`), the
leaf lists at the variables (`leafAtP`), the values of the group words by one pass over the straight-line program
(`valsProgram`), the selected letters of the letter nodes (`xsProgram`) and the oracle tables (`otabProgram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CToken ctokenBits DecoNode decoNodeBits DecoProgram GroupWordNode
  groupWordValuesFrom Letter)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## The kinds of the variables -/

section Kinds

variable (R) in
/-- The kinds of the variables read by a token: an occurrence reads one variable without a letter, a reader and a
letter of a reader layer one variable on their letter. -/
def tokKinds (t : CToken) : List (Option (Fin R.letters)) :=
  if t.1 = 0 then [none]
  else if t.1 = 1 ∨ t.1 = 7 then (if h : t.2.1 < R.letters then [some ⟨t.2.1, h⟩] else [])
  else []

/-- The variable kinds of an expression are the kinds of its tokens, flattened. -/
theorem varKinds_eq_flatMap : ∀ c : CExpr R.signature, CExpr.varKinds c = c.tokens.flatMap (tokKinds R)
  | .occ k => by simp [CExpr.varKinds, CExpr.tokens, tokKinds]
  | .read a => by simp [CExpr.varKinds, CExpr.tokens, tokKinds, a.isLt]
  | .table _ _ _ => by simp [CExpr.varKinds, CExpr.tokens, tokKinds]
  | .identity _ => by simp [CExpr.varKinds, CExpr.tokens, tokKinds]
  | .cup _ => by simp [CExpr.varKinds, CExpr.tokens, tokKinds]
  | .cap _ => by simp [CExpr.varKinds, CExpr.tokens, tokKinds]
  | .select ls => by
      simp only [CExpr.varKinds, CExpr.tokens, List.flatMap_cons, List.flatMap_map]
      have h6 : tokKinds R (6, 0, (0, false), (0, false)) = [] := by simp [tokKinds]
      rw [h6, List.nil_append]
      induction ls with
      | nil => rfl
      | cons a ls ih =>
          simp only [List.map_cons, List.flatMap_cons, ih]
          simp [tokKinds, a.isLt]
  | .comp f g => by
      simp only [CExpr.varKinds, CExpr.tokens, List.flatMap_append, varKinds_eq_flatMap f, varKinds_eq_flatMap g]
      simp [tokKinds]
  | .tensor f g => by
      simp only [CExpr.varKinds, CExpr.tokens, List.flatMap_append, varKinds_eq_flatMap f, varKinds_eq_flatMap g]
      simp [tokKinds]

/-- The encoding of the kinds of the variables. -/
abbrev kindOptBits : BitEncoding (Option (Fin R.letters)) := optionBitEncoding (finBitEncoding R.letters)

/-- The kinds of the variables read by a token, as a program. -/
def tokKindsP : Program CToken (List (Option (Fin R.letters))) ctokenBits (listBitEncoding (kindOptBits (R := R))) :=
  ifProgram (isNatProgram (projectFirst _ _) 0) (constant _ _ [none])
    (ifProgram (orBP (isNatProgram (projectFirst _ _) 1) (isNatProgram (projectFirst _ _) 7))
      ((fixedFiniteValueTableProgram NB _ (List.range R.letters)
        (fun k => if h : k < R.letters then [some ⟨k, h⟩] else []) []).comp
          ((projectFirst _ _).comp (projectSecond _ _)))
      (constant _ _ []))

/-- The token kinds program computes the kinds of a token. -/
theorem tokKindsP_run (t : CToken) : (tokKindsP (R := R)).run t = tokKinds R t := by
  obtain ⟨a, n, p, q⟩ := t
  by_cases h0 : a = 0
  · subst h0
    simp [tokKindsP, tokKinds]
  by_cases h17 : a = 1 ∨ a = 7
  · by_cases hk : n < R.letters
    · rcases h17 with rfl | rfl <;>
        simp [tokKindsP, tokKinds, hk]
    · have hm : n ∉ List.range R.letters := by simpa using hk
      rcases h17 with rfl | rfl <;> simp [tokKindsP, tokKinds, hk]
  · simp only [not_or] at h17
    simp [tokKindsP, tokKinds, h0, h17.1, h17.2]

/-- **The kinds of the variables of a term** from its tokens, as a program. -/
def kindsProgram : Program (List CToken) (List (Option (Fin R.letters))) (listBitEncoding ctokenBits)
    (listBitEncoding (kindOptBits (R := R))) :=
  (flattenFramedList _).comp (mapFramedList tokKindsP)

/-- The kinds program computes the variable kinds of an expression. -/
theorem kindsProgram_run (c : CExpr R.signature) : (kindsProgram (R := R)).run c.tokens = CExpr.varKinds c := by
  rw [varKinds_eq_flatMap]
  have e : (tokKindsP (R := R)).run = tokKinds R := funext tokKindsP_run
  simp [kindsProgram, e, List.flatMap]

end Kinds

/-! ## The leaf lists and the values of the group words -/

section Values

variable {d : ℕ} (code : R.Perms ↪ Fin d)

variable (R d) in
/-- The context of the leaf lists: the kinds of the variables and the tuple of variables. -/
abbrev LCtx := List (Option (Fin R.letters)) × List (Fin d)

variable (R d) in
/-- The encoding of the context of the leaf lists. -/
abbrev lctxBits : BitEncoding (LCtx R d) :=
  prodBitEncoding (listBitEncoding (kindOptBits (R := R))) (listBitEncoding (finBitEncoding d))

/-- **The leaf list at a variable** from the kinds of the variables and the tuple: the decoded member at an
occurrence variable, `1` elsewhere. -/
def leafOfTuple (ctx : LCtx R d) (j : ℕ) : R.Perms :=
  if ctx.1[j]? = some none then ((ctx.2[j]?).bind (Expr.decodePerm code)).getD 1 else 1

/-- The leaf list at a variable, as a program. -/
def leafAtP : Program (LCtx R d × ℕ) R.Perms (prodBitEncoding (lctxBits R d) NB) permsBits :=
  ifProgram ((ofFiniteDomain (optionBitEncoding (kindOptBits (R := R))) BB fun o => decide (o = some none)).comp
      ((selectOptionalFramedList _).comp ((projectSecond _ _).fanout ((projectFirst _ _).comp (projectFirst _ _)))))
    (optCaseE ((selectOptionalFramedList (finBitEncoding d)).comp
        ((projectSecond _ _).fanout ((projectSecond _ _).comp (projectFirst _ _))))
      ((ofFiniteDomain (finBitEncoding d) permsBits fun t => (Expr.decodePerm code t).getD 1).comp
        (projectFirst _ _))
      (constant _ permsBits 1))
    (constant _ permsBits 1)

/-- The leaf program computes the leaf of a tuple. -/
theorem leafAtP_run (ctx : LCtx R d) (j : ℕ) : (leafAtP code).run (ctx, j) = leafOfTuple code ctx j := by
  unfold leafAtP leafOfTuple
  simp only [ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    selectOptionalFramedList_run]
  by_cases h : ctx.1[j]? = some none
  · simp only [h, ofFiniteDomain_run, decide_true, ↓reduceIte]
    rw [optCaseE_run]
    simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
      selectOptionalFramedList_run]
    cases ctx.2[j]? <;> simp
  · simp [h]

/-- The code of a node of the straight-line program of group words, read off its encoding. -/
def gwCodeProgram : Program GroupWordNode (ℕ × ℕ × ℕ) gwBits (prodBitEncoding NB (prodBitEncoding NB NB)) :=
  Program.ofEncodedWord _ (encodeAsBits gwBits) gwCode fun _ => rfl

/-- The group word code program computes the code of a node. -/
@[simp] theorem gwCodeProgram_run (n : GroupWordNode) : gwCodeProgram.run n = gwCode n := rfl

variable (R d) in
/-- The state of the pass of the values: the context of the leaf lists and the values so far. -/
abbrev VState := LCtx R d × List R.Perms

variable (R d) in
/-- The encoding of a state of the pass of the values. -/
abbrev vstateBits : BitEncoding (VState R d) := prodBitEncoding (lctxBits R d) (listBitEncoding permsBits)

local notation "VB" => prodBitEncoding (vstateBits R d) gwBits

/-- The value at an address of the values so far. -/
def gwValAt (a : Program (VState R d × GroupWordNode) ℕ VB NB) :
    Program (VState R d × GroupWordNode) R.Perms VB permsBits :=
  getDP a ((projectSecond _ _).comp (projectFirst _ _)) 1

/-- The inverse of a member. -/
def gInvProgram {I : Type} {eI : BitEncoding I} (a : Program I R.Perms eI permsBits) : Program I R.Perms eI permsBits :=
  (ofFiniteDomain permsBits permsBits fun g => g⁻¹).comp a

/-- The inverse program computes the inverse permutation. -/
@[simp] theorem gInvProgram_run {I : Type} {eI : BitEncoding I} (a : Program I R.Perms eI permsBits) (x : I) :
    (gInvProgram a).run x = (a.run x)⁻¹ := by
  simp [gInvProgram]

/-- **The value of a node** from the values so far, as a program. -/
def gwReadProgram : Program (VState R d × GroupWordNode) R.Perms VB permsBits :=
  let cd := gwCodeProgram.comp (projectSecond (vstateBits R d) gwBits)
  let tg : Program (VState R d × GroupWordNode) ℕ VB NB := (projectFirst _ _).comp cd
  let a1 : Program (VState R d × GroupWordNode) ℕ VB NB := (projectFirst _ _).comp ((projectSecond _ _).comp cd)
  let a2 : Program (VState R d × GroupWordNode) ℕ VB NB := (projectSecond _ _).comp ((projectSecond _ _).comp cd)
  ifProgram (isNatProgram tg 0) ((leafAtP code).comp (((projectFirst _ _).comp (projectFirst _ _)).fanout a1))
    (ifProgram (isNatProgram tg 1) (constant _ permsBits 1)
      (ifProgram (isNatProgram tg 2) (gMulProgram (gwValAt a1) (gwValAt a2)) (gInvProgram (gwValAt a1))))

/-- The group word read program reads one node. -/
theorem gwReadProgram_run (ctx : LCtx R d) (acc : List R.Perms) (n : GroupWordNode) :
    (gwReadProgram code).run ((ctx, acc), n) = n.read (leafOfTuple code ctx) acc := by
  unfold gwReadProgram gwValAt
  cases n with
  | leaf f => simp [gwCode, GroupWordNode.read, leafAtP_run]
  | one => simp [gwCode, GroupWordNode.read]
  | mul a b => simp [gwCode, GroupWordNode.read, List.getD_eq_getElem?_getD]
  | inv a => simp [gwCode, GroupWordNode.read, List.getD_eq_getElem?_getD]

/-- One step of the pass of the values. -/
def valsStepProgram : Program (VState R d × GroupWordNode) (VState R d) VB (vstateBits R d) :=
  ((projectFirst _ _).comp (projectFirst _ _)).fanout
    (appP ((projectSecond _ _).comp (projectFirst _ _)) (singleProgram (gwReadProgram code)))

/-- The values step program reads one node and appends its value. -/
theorem valsStepProgram_run (ctx : LCtx R d) (acc : List R.Perms) (n : GroupWordNode) :
    (valsStepProgram code).run ((ctx, acc), n) = (ctx, acc ++ [n.read (leafOfTuple code ctx) acc]) := by
  simp [valsStepProgram, gwReadProgram_run]

/-- Folding the values step program computes the group word values. -/
theorem valsStepProgram_foldl (ctx : LCtx R d) :
    ∀ (ws : List GroupWordNode) (acc : List R.Perms),
      ws.foldl (fun s n => (valsStepProgram code).run (s, n)) (ctx, acc) = (ctx, groupWordValuesFrom (leafOfTuple code ctx) acc ws)
  | [], _ => rfl
  | n :: ws, acc => by
      rw [List.foldl_cons, valsStepProgram_run]
      exact valsStepProgram_foldl ctx ws _

variable (R) in
/-- The constant of the cap of the pass of the values. -/
def valsCapC : ℕ := 4 * (permsSize R + 4)

/-- The pass of the values as a bounded fold. -/
def valsFoldProgram : Program (VState R d × List GroupWordNode) (VState R d)
    (prodBitEncoding (vstateBits R d) (listBitEncoding gwBits)) (vstateBits R d) :=
  boundedFold (vstateBits R d) gwBits (valsStepProgram code) (([], []), []) (valsCapC R) 1

/-- **The bounded fold is the pass of the values** on every input. -/
theorem valsFoldProgram_run (ctx : LCtx R d) (ws : List GroupWordNode) :
    (valsFoldProgram code).run ((ctx, []), ws) = (ctx, groupWordValuesFrom (leafOfTuple code ctx) [] ws) := by
  unfold valsFoldProgram
  rw [boundedFold_run]
  · exact valsStepProgram_foldl code ctx ws []
  intro consumed remaining hsplit
  rw [show stateAfter (valsStepProgram code).run (ctx, []) consumed = _ from valsStepProgram_foldl code ctx consumed []]
  set n := (prodBitEncoding (vstateBits R d) (listBitEncoding gwBits)).size ((ctx, []), ws) with hn
  have hctx : (lctxBits R d).size ctx ≤ n := by
    rw [hn]
    simp only [vstateBits, prodBitEncoding_size]
    omega
  have hcons : consumed.length ≤ n := by
    have h1 := congrArg List.length hsplit
    simp only [List.length_append] at h1
    have h2 := length_le_listBitEncodingSize gwBits ws
    have h3 : (listBitEncoding gwBits).size ws ≤ n := by
      rw [hn]
      simp only [prodBitEncoding_size]
      omega
    omega
  have hl := SymPlGH.Record.Direct.length_groupWordValuesFrom (leafOfTuple code ctx) consumed
  have hacc := listBitEncoding_size_le (permsBits (R := R)) (groupWordValuesFrom (leafOfTuple code ctx) [] consumed)
    (permsSize R) fun g _ => permsBits_size_le g
  rw [hl] at hacc
  have h4 : consumed.length * (permsSize R + 1) ≤ n * (permsSize R + 1) := Nat.mul_le_mul_right _ hcons
  have e1 := prodBitEncoding_size (lctxBits R d) (listBitEncoding (permsBits (R := R)))
    (ctx, groupWordValuesFrom (leafOfTuple code ctx) [] consumed)
  dsimp only at e1
  change (vstateBits R d).size (ctx, groupWordValuesFrom (leafOfTuple code ctx) [] consumed) ≤ _
  rw [e1]
  unfold valsCapC
  have e2 : 4 * (permsSize R + 4) * (n + 1) ^ 1 = 4 * (n * permsSize R) + 16 * n + 4 * permsSize R + 16 := by ring
  have e3 : n * (permsSize R + 1) = n * permsSize R + n := by ring
  rw [e2]
  omega

/-- **The values of the group words** at the context of the leaf lists, as a program. -/
def valsProgram : Program (LCtx R d × List GroupWordNode) (List R.Perms)
    (prodBitEncoding (lctxBits R d) (listBitEncoding gwBits)) (listBitEncoding permsBits) :=
  (projectSecond _ _).comp ((valsFoldProgram code).comp
    (((projectFirst _ _).fanout (constant _ (listBitEncoding permsBits) [])).fanout (projectSecond _ _)))

/-- The values program computes the group word values from an accumulator. -/
theorem valsProgram_run (ctx : LCtx R d) (ws : List GroupWordNode) :
    (valsProgram code).run (ctx, ws) = groupWordValuesFrom (leafOfTuple code ctx) [] ws := by
  simp only [valsProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, constant_run]
  rw [valsFoldProgram_run]

/-- The values program at an instance computes its values. -/
theorem valsProgram_vals (I : EvenEntryInstance R) (y : List (Fin d)) :
    (valsProgram code).run ((CExpr.varKinds I.expr, y), I.words) = I.vals code y := by
  rw [valsProgram_run]
  rfl

end Values

/-! ## Lookups in association lists -/

/-- A lookup in an association list is the entry at the index of the key. -/
theorem lookup_eq_idxOf {α β : Type} [DecidableEq α] : ∀ (l : List (α × β)) (k : α),
    l.lookup k = (l.map Prod.snd)[(l.map Prod.fst).idxOf k]?
  | [], _ => rfl
  | (a, b) :: l, k => by
      by_cases h : k = a
      · subst h
        simp [List.lookup]
      · have h' : (a == k) = false := by simp [Ne.symm h]
        have h'' : (k == a) = false := by simp [h]
        simp only [List.lookup, h'', List.map_cons, List.idxOf_cons, h']
        rw [lookup_eq_idxOf l k]
        rfl

/-! ## The selected letters of the letter nodes -/

section Slots

variable {d : ℕ} (lo : Letter → Fin R.letters) (slot0 : (a : Fin R.letters) → Fin (R.readerCount a))
  (loProgram : Program Letter (Fin R.letters) letterBits (finBitEncoding R.letters))

/-- The slot of a start from the variable read, a fixed slot of the letter where it does not decode. -/
def startSlot (o : Option (Fin d)) (a : Fin R.letters) : Fin (R.readerCount a) :=
  match o with
  | some t => if h : t.val < R.readerCount a then ⟨t.val, h⟩ else slot0 a
  | none => slot0 a

/-- The selected letter of a letter with the slot of its start under the trivial member. -/
def selOne (o : Option (Fin d)) (a : Fin R.letters) : Slot R :=
  ⟨a, R.readerAct ((1 : R.Perms) * (([] : List ℕ).map fun _ => (1 : R.Perms)).prod) a (startSlot slot0 o a)⟩

variable (d) in
/-- The context of the selected letters: the tuple of variables and the variables of the starts of the labels. -/
abbrev SlotCtx := List (Fin d) × (List (ℕ × ℕ) × List ℕ)

variable (d) in
/-- The encoding of the context of the selected letters. -/
abbrev slotCtxBits : BitEncoding (SlotCtx d) :=
  prodBitEncoding (listBitEncoding (finBitEncoding d))
    (prodBitEncoding (listBitEncoding (prodBitEncoding NB NB)) (listBitEncoding NB))

/-- The variable read at the start of a label. -/
def varOfLab (ctx : SlotCtx d) (lab : ℕ × ℕ) : Option (Fin d) :=
  (ctx.2.2[ctx.2.1.idxOf lab]?).bind fun v => ctx.1[v]?

/-- **The selected letters of a node**: at a letter node, the selected letters of its letter and of the dual
letter under the trivial member at the slot of its start; none at the other nodes. -/
def nodeSlots' (ctx : SlotCtx d) : DecoNode → Option (Slot R × Slot R)
  | .letter ((x, b), lab) =>
      some (selOne slot0 (varOfLab ctx lab) (lo (x, b)), selOne slot0 (varOfLab ctx lab) (lo (x, !b)))
  | _ => none

local notation "NB2" => prodBitEncoding decoNodeBits (slotCtxBits d)

/-- The variable read at the start of the label of a node. -/
def varOfLabProgram : Program (DecoNode × SlotCtx d) (Option (Fin d)) NB2 (optionBitEncoding (finBitEncoding d)) :=
  let cd := SymPlGH.Record.Direct.CompileProg.decoCodeProgram.comp (projectFirst decoNodeBits (slotCtxBits d))
  let lab : Program (DecoNode × SlotCtx d) (ℕ × ℕ) NB2 (prodBitEncoding NB NB) :=
    ((projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp cd))).fanout
      ((projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp cd))))
  let ctx := projectSecond decoNodeBits (slotCtxBits d)
  optCaseE ((firstOptionalValueForKey (prodBitEncoding NB NB) NB).comp (lab.fanout
      (((projectFirst _ _).comp ((projectSecond _ _).comp ctx)).fanout
        ((projectSecond _ _).comp ((projectSecond _ _).comp ctx)))))
    ((selectOptionalFramedList (finBitEncoding d)).comp ((projectFirst _ _).fanout
      ((projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _)))))
    (constant _ _ none)

/-- The variable program of a label computes its variable. -/
theorem varOfLabProgram_run (n : DecoNode) (ctx : SlotCtx d) :
    (varOfLabProgram (d := d)).run (n, ctx) =
      varOfLab ctx ((SymPlGH.Record.Direct.decoNodeCode n).2.2.1, (SymPlGH.Record.Direct.decoNodeCode n).2.2.2.1) := by
  unfold varOfLabProgram varOfLab
  rw [optCaseE_run]
  simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    firstOptionalValueForKey_run, SymPlGH.Record.Direct.CompileProg.decoCodeProgram_run]
  cases ctx.2.2[ctx.2.1.idxOf _]? <;> simp [selectOptionalFramedList_run]

/-- The selected letter of a letter at the slot of a variable, as a table. -/
def selOneProgram : Program (Option (Fin d) × Fin R.letters) (Slot R)
    (prodBitEncoding (optionBitEncoding (finBitEncoding d)) (finBitEncoding R.letters)) slotBits :=
  ofFiniteDomain _ _ fun p => selOne slot0 p.1 p.2

/-- **The selected letters of a node**, as a program. -/
def nodeSlotsProgram : Program (DecoNode × SlotCtx d) (DecoNode × Option (Slot R × Slot R)) NB2
    (prodBitEncoding decoNodeBits lsBits) :=
  let cd := SymPlGH.Record.Direct.CompileProg.decoCodeProgram.comp (projectFirst decoNodeBits (slotCtxBits d))
  let x : Program (DecoNode × SlotCtx d) ℕ NB2 NB := (projectFirst _ _).comp ((projectSecond _ _).comp cd)
  let b : Program (DecoNode × SlotCtx d) Bool NB2 BB :=
    (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp cd)))
  let tg : Program (DecoNode × SlotCtx d) ℕ NB2 NB := (projectFirst _ _).comp cd
  (projectFirst _ _).fanout (ifProgram (isNatProgram tg 1)
    ((optionSome _).comp ((((selOneProgram slot0).comp (varOfLabProgram.fanout (loProgram.comp (x.fanout b))))).fanout
      ((selOneProgram slot0).comp (varOfLabProgram.fanout (loProgram.comp (x.fanout (notP b)))))))
    (constant _ lsBits none))

/-- The node slots program computes the slots of a node. -/
theorem nodeSlotsProgram_run (hlo : ∀ a, loProgram.run a = lo a) (n : DecoNode) (ctx : SlotCtx d) :
    (nodeSlotsProgram slot0 loProgram).run (n, ctx) = (n, nodeSlots' lo slot0 ctx n) := by
  unfold nodeSlotsProgram
  rcases n with _ | ⟨⟨x, b⟩, ⟨yl, z⟩⟩ | ⟨l, r⟩ | i | ⟨h, i⟩
  · simp [nodeSlots', SymPlGH.Record.Direct.decoNodeCode]
  · simp [nodeSlots', SymPlGH.Record.Direct.decoNodeCode, varOfLabProgram_run, selOneProgram, hlo]
  · simp [nodeSlots', SymPlGH.Record.Direct.decoNodeCode]
  · simp [nodeSlots', SymPlGH.Record.Direct.decoNodeCode]
  · simp [nodeSlots', SymPlGH.Record.Direct.decoNodeCode]

/-- **The nodes with their selected letters**, as a program. -/
def xsProgram : Program (DecoProgram × SlotCtx d) (List (DecoNode × Option (Slot R × Slot R)))
    (prodBitEncoding SymPlGH.Record.Direct.decoProgramBits (slotCtxBits d))
    (listBitEncoding (prodBitEncoding decoNodeBits lsBits)) :=
  (mapFramedList (nodeSlotsProgram slot0 loProgram)).comp (attachRetainedToFramedList _ _)

/-- The slots program computes the slots of all nodes of a program. -/
theorem xsProgram_run (hlo : ∀ a, loProgram.run a = lo a) (P : DecoProgram) (ctx : SlotCtx d) :
    (xsProgram slot0 loProgram).run (P, ctx) = P.map fun n => (n, nodeSlots' lo slot0 ctx n) := by
  simp [xsProgram, nodeSlotsProgram_run lo slot0 loProgram hlo]

end Slots

/-! ## The oracle tables -/

section Oracle

/-- The tokens of a term with members as addresses, read off its encoding. -/
def selToksProgram : Program (DecoSel R ℕ) (List (DecoTok R ℕ)) (decoSelBits NB) (listBitEncoding (decoTokBits NB)) :=
  Program.ofEncodedWord _ (encodeAsBits (decoSelBits NB)) DecoSel.tokens fun _ => rfl

/-- The selection tokens program computes the tokens of a selection. -/
@[simp] theorem selToksProgram_run (σ : DecoSel R ℕ) : (selToksProgram (R := R)).run σ = σ.tokens := rfl

local notation "TB2" => prodBitEncoding (decoTokBits (R := R) NB) (listBitEncoding (permsBits (R := R)))

/-- **A token with its member read as the value of a group word**, as a program. -/
def mapTokProgram : Program (DecoTok R ℕ × List R.Perms) (Tok R) TB2 (tokBits R) :=
  let t := projectFirst (decoTokBits (R := R) NB) (listBitEncoding (permsBits (R := R)))
  let tg : Program (DecoTok R ℕ × List R.Perms) ℕ TB2 NB := (projectFirst _ _).comp t
  ((projectFirst _ _).comp t).fanout (((projectFirst _ _).comp ((projectSecond _ _).comp t)).fanout
    (((projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp t))).fanout
      ((ifProgram (orBP (isNatProgram tg 1) (isNatProgram tg 3))
          (getDP ((projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
            ((projectSecond _ _).comp t)))) (projectSecond _ _) 1)
          (constant _ permsBits default)).fanout
        ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp t)))))))

/-- **The tokens of a term with its members read as values of group words**, as a program. -/
def mapSelProgram : Program (DecoSel R ℕ × List R.Perms) (List (Tok R))
    (prodBitEncoding (decoSelBits NB) (listBitEncoding (permsBits (R := R)))) (termBits R) :=
  (mapFramedList (mapTokProgram (R := R))).comp ((attachRetainedToFramedList _ _).comp
    ((selToksProgram.comp (projectFirst _ _)).fanout (projectSecond _ _)))

/-- **The oracle table of a list of terms** with members read as values of group words: the offsets and the
tokens of the read terms. -/
def otabProgram : Program (List (ℕ × DecoSel R ℕ) × List R.Perms) (OTab R)
    (prodBitEncoding (listBitEncoding (prodBitEncoding NB (decoSelBits NB))) (listBitEncoding (permsBits (R := R))))
    (otabBits R) :=
  ((mapFramedList (projectFirst _ _)).comp (projectFirst _ _)).fanout
    ((mapFramedList ((mapSelProgram (R := R)).comp (((projectSecond _ _).comp (projectFirst _ _)).fanout
      (projectSecond _ _)))).comp (attachRetainedToFramedList _ _))

end Oracle

/-! ## The data of the environment of an instance -/

section Instance

variable {d : ℕ} (code : R.Perms ↪ Fin d) (lo : Letter → Fin R.letters)
  (slot0 : (a : Fin R.letters) → Fin (R.readerCount a))
  (loProgram : Program Letter (Fin R.letters) letterBits (finBitEncoding R.letters))

local notation "IB" => prodBitEncoding (evenEntryInstanceBits R) (listBitEncoding (finBitEncoding d))

/-- The fields of an instance, read off its encoding. -/
def instTupleProgram : Program (EvenEntryInstance R) (EvenEntryTuple R) (evenEntryInstanceBits R) (evenEntryTupleBits R) :=
  Program.ofEncodedWord _ (encodeAsBits (evenEntryInstanceBits R)) EvenEntryInstance.toTuple fun _ => rfl

/-- The tuple program computes the tuple of an instance. -/
@[simp] theorem instTupleProgram_run (I : EvenEntryInstance R) : (instTupleProgram (R := R)).run I = I.toTuple := rfl

/-- The fields of the instance of an input. -/
def iT : Program (EvenEntryInstance R × List (Fin d)) (EvenEntryTuple R) IB (evenEntryTupleBits R) :=
  instTupleProgram.comp (projectFirst _ _)

/-- The term. -/
def iC : Program (EvenEntryInstance R × List (Fin d)) (CExpr R.signature) IB SymPlGH.Record.Direct.compressBits :=
  (projectFirst _ _).comp (iT (R := R) (d := d))
/-- The program. -/
def iP : Program (EvenEntryInstance R × List (Fin d)) DecoProgram IB
    SymPlGH.Record.Direct.decoProgramBits :=
  (projectFirst _ _).comp ((projectSecond _ _).comp (iT (R := R) (d := d)))
/-- The oracle terms of the turn slots. -/
def iTurns : Program (EvenEntryInstance R × List (Fin d)) (List (ℕ × DecoSel R ℕ)) IB
    (listBitEncoding (prodBitEncoding NB (decoSelBits NB))) :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp (iT (R := R) (d := d))))
/-- The oracle terms of the inputs. -/
def iInputs : Program (EvenEntryInstance R × List (Fin d)) (List (ℕ × DecoSel R ℕ)) IB
    (listBitEncoding (prodBitEncoding NB (decoSelBits NB))) :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
    (iT (R := R) (d := d)))))
/-- The group words. -/
def iWords : Program (EvenEntryInstance R × List (Fin d)) (List GroupWordNode) IB (listBitEncoding gwBits) :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
    ((projectSecond _ _).comp (iT (R := R) (d := d))))))
/-- The variables of the starts of the labels. -/
def iStarts : Program (EvenEntryInstance R × List (Fin d)) (List ((ℕ × ℕ) × ℕ)) IB
    (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB)) :=
  (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
    ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp (iT (R := R) (d := d))))))))
/-- The tuple of variables. -/
def iY : Program (EvenEntryInstance R × List (Fin d)) (List (Fin d)) IB (listBitEncoding (finBitEncoding d)) :=
  projectSecond _ _

/-- The values of the group words of an input. -/
def iVals : Program (EvenEntryInstance R × List (Fin d)) (List R.Perms) IB (listBitEncoding permsBits) :=
  (valsProgram code).comp (((kindsProgram.comp (tokensP.comp (iC (R := R) (d := d)))).fanout iY).fanout iWords)

/-- **The data of the environment of an input**: the term and the program, the tuple, the values of the group
words, the nodes with their selected letters and the two oracle tables. -/
def readEnvProgram : Program (EvenEntryInstance R × List (Fin d)) (EIn R d) IB (einBits R d) :=
  (((iC (R := R) (d := d)).fanout iP).fanout iY).fanout ((iVals code).fanout
    (((xsProgram slot0 loProgram).comp (iP.fanout (iY.fanout (((mapFramedList (projectFirst _ _)).comp iStarts).fanout
      ((mapFramedList (projectSecond _ _)).comp iStarts))))).fanout
      ((otabProgram.comp (iTurns.fanout (iVals code))).fanout (otabProgram.comp (iInputs.fanout (iVals code))))))

/-- The values program of an instance computes its values. -/
theorem iVals_run (I : EvenEntryInstance R) (y : List (Fin d)) :
    (iVals code).run (I, y) = I.vals code y := by
  simp only [iVals, Program.comp_run, Program.fanout_run, iY, projectSecond_run]
  rw [show (iC (R := R) (d := d)).run (I, y) = I.expr from rfl, tokensP_run, kindsProgram_run,
    show (iWords (R := R) (d := d)).run (I, y) = I.words from rfl]
  exact valsProgram_vals code I y

/-- **The run of the reading program.** -/
theorem readEnvProgram_run (hlo : ∀ a, loProgram.run a = lo a) (I : EvenEntryInstance R) (y : List (Fin d)) :
    (readEnvProgram code slot0 loProgram).run (I, y) =
      (((I.expr, I.prog), y), (I.vals code y,
        (I.prog.map fun n => (n, nodeSlots' lo slot0 (y, (I.starts.map Prod.fst, I.starts.map Prod.snd)) n),
          ((otabProgram (R := R)).run (I.turns, I.vals code y), (otabProgram (R := R)).run (I.inputs, I.vals code y))))) := by
  simp only [readEnvProgram, Program.fanout_run, Program.comp_run, iVals_run, xsProgram_run lo slot0 loProgram hlo,
    mapFramedList_run]
  rfl

/-- The values of the decorations of the reading are the values of the group words. -/
theorem reading_decoVal (I : EvenEntryInstance R) (y : List (Fin d)) (k : ℕ) :
    (I.reading code y lo slot0).decoVal k = (I.vals code y).getD k 1 := rfl

/-- **The selected letters of the letter nodes of the reading** are those of the program. -/
theorem letterSlots_reading (I : EvenEntryInstance R) (y : List (Fin d)) (n : DecoNode) :
    letterSlots (I.reading code y lo slot0) n =
      nodeSlots' lo slot0 (y, (I.starts.map Prod.fst, I.starts.map Prod.snd)) n := by
  rcases n with _ | ⟨⟨x, b⟩, lab⟩ | ⟨l, r⟩ | i | ⟨h, i⟩
  · rfl
  · have hv : varOfLab (y, (I.starts.map Prod.fst, I.starts.map Prod.snd)) lab =
        (I.starts.lookup lab).bind fun v => y[v]? := by
      unfold varOfLab
      rw [lookup_eq_idxOf]
    simp only [letterSlots, nodeSlots', DecoReading.selOf, selOne, hv, EvenEntryInstance.reading,
      EvenEntryInstance.startAt, startSlot, SymPlGH.Record.Direct.DecoLetter.dual]
    rfl
  · rfl
  · rfl
  · rfl

end Instance

/-! ## The tests of an input -/

section Tests

variable {d : ℕ} (code : R.Perms ↪ Fin d)

/-- Whether a label decodes at a kind. -/
def decodesAt (p : Option (Fin R.letters) × Fin d) : Bool :=
  match p.1 with
  | none => (Expr.decodePerm code p.2).isSome
  | some a => decide (p.2.val < R.readerCount a)

/-- A code decodes at a kind and a tuple entry iff the entry is the code of a label of that kind. -/
theorem decodesAt_iff (k : Option (Fin R.letters)) (t : Fin d) :
    decodesAt code (k, t) = true ↔ SymPlGH.Record.Direct.LabelDecodes R code k t := by
  cases k with
  | none =>
      simp only [decodesAt, SymPlGH.Record.Direct.LabelDecodes, Option.isSome_iff_exists]
      constructor
      · rintro ⟨g, hg⟩
        exact ⟨g, Expr.eq_of_decodePerm code hg⟩
      · rintro ⟨g, rfl⟩
        exact ⟨g, Expr.decodePerm_code code g⟩
  | some a => simp [decodesAt, SymPlGH.Record.Direct.LabelDecodes]

/-- Whether a carried position holds at an accumulated member, the letter of the start and the labels of the start
and the piece (vacuously where the label of the start is not a slot of the letter). -/
def carriesAt (p : R.Perms × Fin R.letters × Fin d × Fin d) : Bool :=
  if hs : p.2.2.1.val < R.readerCount p.2.1 then
    decide ((R.readerAct p.1 p.2.1 ⟨p.2.2.1.val, hs⟩).val = p.2.2.2.val)
  else true

local notation "IB" => prodBitEncoding (evenEntryInstanceBits R) (listBitEncoding (finBitEncoding d))

/-- The kinds of the variables of the term of an input. -/
def iKinds : Program (EvenEntryInstance R × List (Fin d)) (List (Option (Fin R.letters))) IB
    (listBitEncoding (kindOptBits (R := R))) :=
  kindsProgram.comp (tokensP.comp (iC (R := R) (d := d)))

/-- The kinds program of an instance computes its kinds. -/
theorem iKinds_run (I : EvenEntryInstance R) (y : List (Fin d)) :
    (iKinds (R := R) (d := d)).run (I, y) = CExpr.varKinds I.expr := by
  simp only [iKinds, Program.comp_run]
  rw [show (iC (R := R) (d := d)).run (I, y) = I.expr from rfl, tokensP_run, kindsProgram_run]

/-- **The test of decoding**: one label per variable, each decoding at its kind. -/
def decodesProgram : Program (EvenEntryInstance R × List (Fin d)) Bool IB BB :=
  let lk := (lengthFramedList _).comp (iKinds (R := R) (d := d))
  let ly := (lengthFramedList _).comp (iY (R := R) (d := d))
  andBP (andBP (leP lk ly) (leP ly lk))
    (allBoolFramedListProgram.comp ((mapFramedList ((ofFiniteDomain (prodBitEncoding (kindOptBits (R := R))
      (finBitEncoding d)) BB (decodesAt code)).comp ((projectSecond _ _).fanout (projectFirst _ _)))).comp
        ((zipFramedListsWithDefault (finBitEncoding d) (kindOptBits (R := R)) none).comp
          ((iY (R := R) (d := d)).fanout iKinds))))

/-- **The test of decoding is the decoding of the tuple.** -/
theorem decodesProgram_iff (I : EvenEntryInstance R) (y : List (Fin d)) :
    (decodesProgram code).run (I, y) = true ↔ I.Decodes code y := by
  simp only [decodesProgram, andBP_run, leP_run, Program.comp_run, Program.fanout_run, lengthFramedList_run, iKinds_run,
    Bool.and_eq_true, decide_eq_true_eq, allBoolFramedListProgram_eq_true_iff, mapFramedList_run,
    zipFramedListsWithDefault_run, List.mem_map, ofFiniteDomain_run, projectFirst_run, projectSecond_run]
  rw [show (iY (R := R) (d := d)).run (I, y) = y from rfl]
  unfold EvenEntryInstance.Decodes
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨by omega, fun j k t hk ht => ?_⟩
    obtain ⟨hj, hjt⟩ := List.getElem?_eq_some_iff.mp ht
    have hkj : (CExpr.varKinds I.expr)[j]?.getD none = k := by rw [hk]; rfl
    have := h3 (decodesAt code (k, t)) ⟨(t, k), List.mem_mapIdx.mpr ⟨j, hj, by rw [hjt, hkj]⟩, rfl⟩
    exact (decodesAt_iff code k t).mp this
  · rintro ⟨hlen, h⟩
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rintro b ⟨p, hp, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hp
    have hk : (CExpr.varKinds I.expr)[i]? = some (CExpr.varKinds I.expr)[i] := List.getElem?_eq_getElem (by omega)
    rw [hk, Option.getD_some]
    exact (decodesAt_iff code _ _).mpr (h i _ _ hk (List.getElem?_eq_getElem hi))

/-- The test of a carried triple from the kinds and labels read at its variables and its accumulated member. -/
def carriedTest (p : Option (Option (Fin R.letters)) × Option (Option (Fin R.letters)) × Option (Fin d) ×
    Option (Fin d) × R.Perms) : Bool :=
  match p with
  | (some (some a), some (some _), some s, some t, g) => carriesAt (g, a, s, t)
  | _ => true

/-- The root of the instance of an input. -/
def iRoot : Program (EvenEntryInstance R × List (Fin d)) ℕ IB NB :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
    ((projectSecond _ _).comp ((projectSecond _ _).comp (iT (R := R) (d := d)))))))

/-- The carried triples of the instance of an input. -/
def iCarried : Program (EvenEntryInstance R × List (Fin d)) (List (ℕ × ℕ × ℕ)) IB
    (listBitEncoding (prodBitEncoding NB (prodBitEncoding NB NB))) :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
    ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp (iT (R := R) (d := d))))))))

variable (R d) in
/-- The context of the test of the carried triples. -/
abbrev CCtx := List (Option (Fin R.letters)) × List (Fin d) × List R.Perms

local notation "CB" => prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB NB))
  (prodBitEncoding (listBitEncoding (kindOptBits (R := R))) (prodBitEncoding (listBitEncoding (finBitEncoding d))
    (listBitEncoding (permsBits (R := R)))))

/-- The test of one carried triple, as a program. -/
def carriedP : Program ((ℕ × ℕ × ℕ) × CCtx R d) Bool CB BB :=
  let i : Program ((ℕ × ℕ × ℕ) × CCtx R d) ℕ CB NB := (projectFirst _ _).comp ((projectSecond _ _).comp (projectFirst _ _))
  let j : Program ((ℕ × ℕ × ℕ) × CCtx R d) ℕ CB NB := (projectSecond _ _).comp ((projectSecond _ _).comp (projectFirst _ _))
  let w : Program ((ℕ × ℕ × ℕ) × CCtx R d) ℕ CB NB := (projectFirst _ _).comp (projectFirst _ _)
  let ks := (projectFirst _ _).comp (projectSecond (prodBitEncoding NB (prodBitEncoding NB NB)) _)
  let ys := (projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond (prodBitEncoding NB (prodBitEncoding NB NB)) _))
  let vs := (projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond (prodBitEncoding NB (prodBitEncoding NB NB)) _))
  (ofFiniteDomain _ BB (carriedTest (R := R) (d := d))).comp
    (((selectOptionalFramedList _).comp (i.fanout ks)).fanout (((selectOptionalFramedList _).comp (j.fanout ks)).fanout
      (((selectOptionalFramedList _).comp (i.fanout ys)).fanout (((selectOptionalFramedList _).comp (j.fanout ys)).fanout
        (getDP w vs 1)))))

/-- **The test of the domain `Z_*`**: the root word is `1` and every carried triple holds. -/
def zstarProgram : Program (EvenEntryInstance R × List (Fin d)) Bool IB BB :=
  andBP ((ofFiniteDomain permsBits BB fun g => decide (g = 1)).comp (getDP iRoot (iVals code) 1))
    (allBoolFramedListProgram.comp ((mapFramedList (carriedP (R := R) (d := d))).comp
      ((attachRetainedToFramedList _ _).comp ((iCarried (R := R) (d := d)).fanout
        ((iKinds (R := R) (d := d)).fanout ((iY (R := R) (d := d)).fanout (iVals code)))))))

/-- **The test of the domain is the domain at the tuple.** -/
theorem zstarProgram_iff (I : EvenEntryInstance R) (y : List (Fin d)) :
    (zstarProgram code).run (I, y) = true ↔ I.Zstar code y := by
  simp only [zstarProgram, andBP_run, Program.comp_run, Program.fanout_run, getDP_run, ofFiniteDomain_run, iVals_run,
    iKinds_run, Bool.and_eq_true, decide_eq_true_eq, allBoolFramedListProgram_eq_true_iff, mapFramedList_run,
    attachRetainedToFramedList_run, List.map_map, List.mem_map, Function.comp_apply]
  rw [show (iRoot (R := R) (d := d)).run (I, y) = I.root from rfl,
    show (iCarried (R := R) (d := d)).run (I, y) = I.carried from rfl, show (iY (R := R) (d := d)).run (I, y) = y from rfl]
  unfold EvenEntryInstance.Zstar EvenEntryInstance.PositionsCarried EvenEntryInstance.value
  refine and_congr Iff.rfl ⟨fun h m hm a b s t ha hb hs ht hsl => ?_, fun h b ⟨m, hm, hb⟩ => ?_⟩
  · have := h _ ⟨m, hm, rfl⟩
    simp only [carriedP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
      selectOptionalFramedList_run, getDP_run, ofFiniteDomain_run, ha, hb, hs, ht, carriedTest, carriesAt, hsl,
      ↓reduceDIte, decide_eq_true_eq] at this
    exact this
  · subst hb
    simp only [carriedP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
      selectOptionalFramedList_run, getDP_run, ofFiniteDomain_run]
    rcases ha : (CExpr.varKinds I.expr)[m.2.1]? with _ | _ | a
    · rfl
    · rfl
    rcases hb : (CExpr.varKinds I.expr)[m.2.2]? with _ | _ | b
    · rfl
    · rfl
    rcases hs : y[m.2.1]? with _ | s
    · rfl
    rcases ht : y[m.2.2]? with _ | t
    · rfl
    simp only [carriedTest, carriesAt]
    split_ifs with hsl
    · exact decide_eq_true (h m hm a b s t ha hb hs ht hsl)
    · rfl

end Tests

end SymPlGH.Evaluation.Odd.Record.EvenProg
