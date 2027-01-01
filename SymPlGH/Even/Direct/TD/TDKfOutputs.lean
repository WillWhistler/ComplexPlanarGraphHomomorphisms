module

public import SymPlGH.Even.Direct.TD.TDCoreOutputs
public import SymPlGH.Even.Direct.Typed.TypedImageSel
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkTabs
public import SymPlGH.Even.Direct.Compile.CompileProgramNodeRun
public import SymPlGH.Complexity.Structured.NaturalMultiplication

/-!
# The outputs of the closure, local and leaf entries of the island cores as a finite table

Lemma 14.37 (a local multilinear map uses the direction table; the fixed banks and the ledger), at the lifts
of the letters (Lemmas 14.24 and 14.37: the strip and the local updates cached by decorated address, orientation,
right lift and endpoint data).

A table entry of an island core other than a strip has bounded data: its label, its two port words, the slots of its
oracle value, the right lift and its input. Its output under the output handle at the typed datum (`kfOutT`) is a fixed
finite table on these data (`kfOP`, `kfOP_run`), the typed analogue of the untyped table of the entries of kind F
(`EvenProg.kfTabProgram`):

* the base of the environment holds the windows of the typed program only, so the program reads the typed word of the
  node of each port at the lift `1` from the windows (`wNodeWordProgram`) with the orientation of the port, and the table
  untypes it to the datum word of the port (`portDatum`: the datum letter of every typed letter, untyped; reversed and
  dualised for the dual orientation);
* the entries of the table are determined by the datum words of their words (`portDatum_typed`), so the table reads the
  first listed entry with these datum words (`kfTabVal`);
* the input is short, read by single-letter cuts and untyped (`tdDenLP`); typed again at the left lift of the input
  word it is the input (`selWord_untypeSel`), its references keeping the lifts of their positions
  (`letters_den_of_liftUniform`);
* the output is one literal annotated at the table of the environment, the input where the typed image has no labels
  at the slots.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB RB wIsB oWB WInfo windowsOf portBW portBW_eq portBWProgram
  portBWProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tok WEnvL wenvLBits WFrame wgFrBits LiftSt liftStBits
  NoDupRef SubAt litTok listsUpTo mem_listsUpTo)

/-! ## The letters of a term whose references keep the lifts of their positions -/

section Letters

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {n : ℕ} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT n H) (un : Fin RT.letters → Fin n) (PT : DecoProgram) (DT : DecoReading RT)

end Letters

/-! ## The programs of the keys -/

section Programs

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (d : ℕ) {H : Type} [Group H] [Fintype H] [DecidableEq H]

local notation "EL" => WEnvL Tb Gl R₀ H d
local notation "FRL" => WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H)))
local notation "FBL" => prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H))

/-- **The token at the position of a frame.** -/
def wTokFrProgram : Program (EL × FRL) CToken FBL ctokenBits :=
  (EvenProg.elTokAt Tb LB Gl R₀ H d (EvenProg.elPosProgram Tb LB Gl R₀ H d)).comp ((projectFirst _ _).fanout
    ((projectFirst NB _).comp ((projectSecond NB _).comp (projectSecond _ _))))

omit [Group H] in
/-- Running the program `wTokFrProgram Tb LB Gl R₀ d` on `(e, (t, p, yv, off, st, xs))` returns
`EvenProg.tokAt e.1.1.1 p`. -/
@[simp] theorem wTokFrProgram_run (e : EL) (t p yv off : ℕ) (st : LiftSt H RT.Perms) (xs : List (Tok RT × (H × H))) :
    (wTokFrProgram Tb LB Gl R₀ d).run (e, (t, p, yv, off, st, xs)) = EvenProg.tokAt e.1.1.1 p := by
  simp only [wTokFrProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    EvenProg.elTokAt_run, EvenProg.elPosProgram_run]

/-- The windows of the port words of the program of the environment. -/
def wWinsProgram : Program (EL × FRL) (List WInfo) FBL wIsB :=
  (projectFirst wIsB _).comp ((projectSecond _ _).comp ((EvenProg.elBaseProgram Tb LB Gl R₀ H d).comp (projectFirst _ _)))

omit [Group H] in
/-- Running the program `wWinsProgram Tb LB Gl R₀ d` on `x` returns `x.1.2.2.2.1`. -/
@[simp] theorem wWinsProgram_run (x : EL × FRL) : (wWinsProgram Tb LB Gl R₀ d).run x = x.1.2.2.2.1 := by
  simp only [wWinsProgram, Program.comp_run, projectFirst_run, projectSecond_run, EvenProg.elBaseProgram_run]

variable (H) in
/-- **The address of the typed copy of a node at the lift `1`**, as a program. -/
def tdAddrOneProgram : Program ℕ ℕ NB NB :=
  EvenProg.addP (multiplication.comp ((Program.identity NB).fanout (constant _ NB (Fintype.card H))))
    (constant _ NB (1 + (Fintype.equivFin H 1 : ℕ)))

omit [Group H] [DecidableEq H] in
/-- Running the program `tdAddrOneProgram H` on `i` returns `typedAddr i (1 : H)`. -/
theorem tdAddrOneProgram_run [Group H] (i : ℕ) : (tdAddrOneProgram H).run i = typedAddr i (1 : H) := by
  simp only [tdAddrOneProgram, EvenProg.addP_run, Program.comp_run, Program.fanout_run, Program.identity_run,
    constant_run, multiplication_run, typedAddr]
  omega

/-- **The port of the token at the position of a frame**: the first (`false`) or the second (`true`) port. -/
def wPortProgram (second : Bool) : Program (EL × FRL) (ℕ × Bool) FBL PB :=
  if second then (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp (wTokFrProgram Tb LB Gl R₀ d)))
  else (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp (wTokFrProgram Tb LB Gl R₀ d)))

omit [Group H] in
/-- Running the port program returns the first or second port of the token. -/
theorem wPortProgram_run (second : Bool) (x : EL × FRL) :
    (wPortProgram Tb LB Gl R₀ d second).run x =
      if second then ((wTokFrProgram Tb LB Gl R₀ d).run x).2.2.2 else ((wTokFrProgram Tb LB Gl R₀ d).run x).2.2.1 := by
  cases second <;> simp [wPortProgram]

/-- **The typed word at the lift `1` of the node of a port of the token of a frame**, read off the windows at the
typed copy of the node at the lift `1`, the empty word where the window holds no short word. -/
def wNodeWordProgram (Kw : ℕ) (second : Bool) : Program (EL × FRL) Word FBL RB :=
  let q : Program (EL × FRL) (ℕ × Bool) FBL PB :=
    ((tdAddrOneProgram H).comp ((projectFirst NB BB).comp (wPortProgram Tb LB Gl R₀ d second))).fanout (constant _ BB false)
  EvenProg.optCaseE ((portBWProgram Kw).comp (q.fanout (wWinsProgram Tb LB Gl R₀ d))) (projectFirst _ _)
    (constant _ RB [])

/-- Running the node word program returns the bounded word at the typed address of the port. -/
theorem wNodeWordProgram_run (Kw : ℕ) (second : Bool) (x : EL × FRL) :
    (wNodeWordProgram Tb LB Gl R₀ d Kw second).run x =
      (portBW Kw x.1.2.2.2.1 (typedAddr ((wPortProgram Tb LB Gl R₀ d second).run x).1 (1 : H), false)).getD [] := by
  unfold wNodeWordProgram
  rw [EvenProg.optCaseE_run]
  simp only [Program.comp_run, Program.fanout_run, portBWProgram_run, projectFirst_run, constant_run, wWinsProgram_run,
    tdAddrOneProgram_run]
  cases portBW Kw x.1.2.2.2.1 (typedAddr ((wPortProgram Tb LB Gl R₀ d second).run x).1 (1 : H), false) <;> rfl

/-- **The orientation and the typed word at the lift `1` of the node of a port** of the token of a frame. -/
def wPortKeyProgram (Kw : ℕ) (second : Bool) : Program (EL × FRL) (Bool × Word) FBL (prodBitEncoding BB RB) :=
  ((projectSecond NB BB).comp (wPortProgram Tb LB Gl R₀ d second)).fanout (wNodeWordProgram Tb LB Gl R₀ d Kw second)

/-- **The oracle tokens at the offset of a frame**, as the program of the word nodes reads them at a read cup. -/
def wOrTP : Program (EL × FRL) (List (Tok RT)) FBL (EvenProg.termBits RT) :=
  (EvenProg.orTP Tb LB Gl d).comp (wBridgeProgram Tb LB Gl R₀ d (wTok0 Tb LB Gl R₀ d))

omit [Group H] in
/-- Running the program `wOrTP Tb LB Gl R₀ d` on `(e, (t, p, yv, off, st, xs))` returns
`EvenProg.otAt e.2.2.2.2.1 off`. -/
@[simp] theorem wOrTP_run (e : EL) (t p yv off : ℕ) (st : LiftSt H RT.Perms) (xs : List (Tok RT × (H × H))) :
    (wOrTP Tb LB Gl R₀ d).run (e, (t, p, yv, off, st, xs)) = EvenProg.otAt e.2.2.2.2.1 off := by
  simp only [wOrTP, Program.comp_run, wBridgeProgram_run, EvenProg.orTP_run]

/-- **The selected word of the prefix of `Kd` letters of the oracle value at the offset of a frame**, read by
single-letter cuts at the context of the program of the environment. -/
def wOrDenProgram (Kd : ℕ) : Program (EL × FRL) (SelWord RT) FBL EvenProg.swBits :=
  let base : Program (EL × FRL) (EvenProg.TDBase Tb Gl) FBL (EvenProg.tdBaseBits Tb LB Gl) :=
    (EvenProg.elBaseProgram Tb LB Gl R₀ H d).comp (projectFirst _ _)
  let rctx : Program _ (EvenProg.RCtx Tb) FBL (EvenProg.rctxBits Tb LB) :=
    (projectFirst _ _).comp ((projectFirst _ _).comp base)
  let dctx : Program _ (EvenProg.DCtx RT) FBL (EvenProg.dctxBits RT) := (projectFirst _ _).comp rctx
  let sl : Program _ (List (EvenProg.NodeSlots RT)) FBL (listBitEncoding EvenProg.nodeSlotsBits) :=
    (projectFirst _ _).comp ((projectSecond _ _).comp rctx)
  EvenProg.denPrefixProgram.comp (((dctx.fanout sl).fanout (wOrTP Tb LB Gl R₀ d)).fanout
    (constant _ (listBitEncoding NB) (List.range Kd)))

omit [Group H] in
/-- Running the program `wOrDenProgram Tb LB Gl R₀ d Kd` on `(e, (t, p, yv, off, st, xs))` returns the
value of `EvenProg.denPrefix` given in the statement. -/
theorem wOrDenProgram_run (Kd : ℕ) (e : EL) (t p yv off : ℕ) (st : LiftSt H RT.Perms) (xs : List (Tok RT × (H × H))) :
    (wOrDenProgram Tb LB Gl R₀ d Kd).run (e, (t, p, yv, off, st, xs)) =
      EvenProg.denPrefix e.2.2.1.1.1 e.2.2.1.1.2.1 (EvenProg.otAt e.2.2.2.2.1 off) (List.range Kd) := by
  simp only [wOrDenProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    EvenProg.elBaseProgram_run, constant_run, EvenProg.denPrefixProgram_run, wOrTP_run]

/-- **The right lift of the state of a frame.** -/
def wRhoProgram : Program (EL × FRL) H FBL (liftBits H) :=
  (projectFirst _ _).comp ((projectFirst _ _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp
    ((projectSecond NB _).comp ((projectSecond NB _).comp (projectSecond _ _))))))

omit [Group H] in
/-- Running the program `wRhoProgram Tb LB Gl R₀ d` on `(e, (t, p, yv, off, st, xs))` returns `st.1`. -/
@[simp] theorem wRhoProgram_run (e : EL) (t p yv off : ℕ) (st : LiftSt H RT.Perms) (xs : List (Tok RT × (H × H))) :
    (wRhoProgram Tb LB Gl R₀ d).run (e, (t, p, yv, off, st, xs)) = st.1 := rfl

end Programs


/-! ## The keys of the table -/

/-- **The keys of the table of the island-core entries**: the label, the orientation and the typed word at the lift `1`
of the node of each port, the slots of the oracle value, the right lift and the untyped input. -/
abbrev KfKey {n : ℕ} (d : ℕ) (H : Type) (readers : Fin n → ℕ) :=
  ℕ × (Bool × Word) × (Bool × Word) × List (Fin d) × H × TSel readers

/-- The encoding of the keys of the table of the island-core entries. -/
abbrev kfKeyBits {n : ℕ} (d : ℕ) (H : Type) [Fintype H] (readers : Fin n → ℕ) : BitEncoding (KfKey d H readers) :=
  prodBitEncoding NB (prodBitEncoding (prodBitEncoding BB RB) (prodBitEncoding (prodBitEncoding BB RB)
    (prodBitEncoding (listBitEncoding (finBitEncoding d)) (prodBitEncoding (liftBits H)
      (listBitEncoding (EvenProg.slotLBits n readers))))))

/-! ## The table -/

section Table

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} (laws : RT.Laws) {H : Type} [Group H] [Fintype H]
  [DecidableEq H] (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (un : Fin RT.letters → Fin R₀.letters)
  (DT : DecoReading RT)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (lo₀ : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀)))
  (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT) {d : ℕ}
  (KFE : List (ℕ × Word × Word)) (KT KI : ℕ)

/-- **The datum word of a port** from its orientation and the typed word of its node (at any lift): the untyped datum
letters of the typed letters, reversed and dualised for the dual orientation. -/
def portDatum (x : Bool × Word) : List (Fin R₀.letters) :=
  if x.1 then ((x.2.map fun y => un (DT.lo y)).map R₀.dual).reverse else x.2.map fun y => un (DT.lo y)

/-- The word of the node of a port of a given word in a given orientation. -/
def nodeWordOf (o : Bool) (u : Word) : Word := if o then WordNode.dualWord u else u

/-- **An entry of the table with its words.** -/
def entryOf (y : ℕ × Word × Word) : Option (Σ a b, OExpr R₀.signature a b) :=
  (table₀ y.1 y.2.1 y.2.2).map fun e => ⟨_, _, e⟩

variable {laws} in
open Classical in
/-- **The output of the typed image of an entry with its words** at a right lift, at the slots `τ` and at the input
typed from the untyped input `s` at the left lift of the input word: none where the entry is twisted or the typed image
has no labels at the slots. -/
def hitOut (E : Σ a b, OExpr R₀.signature a b) (τ : List (Fin d)) (ρ : H) (s : TSel readers) :
    Option (SelWord RT) :=
  if hU : Expr.Untwisted T.σ E.2.2 then
    (slotLabels (laws := laws) (LiftedLetters.typedImage I ρ E.2.2 hU) τ).map fun ℓ =>
      outSel couponOut (LiftedLetters.typedImage I ρ E.2.2 hU) ℓ (T.selWord readers hreaders s (leftLift T.σ E.1 ρ))
  else none

/-- **The value of the table of the island-core entries at a key**: the output of the typed image of the first listed
entry of the label whose words have the datum words of the ports of the key. -/
def kfTabVal (x : KfKey d H readers) : Option (SelWord RT) :=
  ((KFE.find? fun y => decide (y.1 = x.1 ∧ y.2.1.map lo₀ = portDatum un DT x.2.1 ∧
      y.2.2.map lo₀ = portDatum un DT x.2.2.1 ∧ (table₀ y.1 y.2.1 y.2.2).isSome = true)).bind
    (entryOf lo₀ table₀)).bind fun E => hitOut (laws := laws) T readers hreaders I couponOut E x.2.2.2.1
      x.2.2.2.2.1 x.2.2.2.2.2

/-- **The keys of the table of the island-core entries**: the listed entries in both orientations of their ports,
slots of at most `KT` turns, every right lift and the inputs of at most `KI` letters. -/
def kfKeysT : List (KfKey d H readers) :=
  KFE.flatMap fun y => [false, true].flatMap fun o₁ => [false, true].flatMap fun o₂ =>
    (listsUpTo (List.finRange d) KT).flatMap fun τ => (Finset.univ : Finset H).toList.flatMap fun ρ =>
      (listsUpTo (Finset.univ : Finset (Σ a : Fin R₀.letters, Fin (readers a))).toList KI).map fun s =>
        (y.1, (o₁, typedWordAt T lo₀ tl (nodeWordOf o₁ y.2.1) 1), (o₂, typedWordAt T lo₀ tl (nodeWordOf o₂ y.2.2) 1),
          τ, ρ, s)

/-- **The table of the island-core entries**: a fixed finite table on the keys of bounded size. -/
def kfTabLP : Program (KfKey d H readers) (Option (SelWord RT)) (kfKeyBits d H readers)
    (optionBitEncoding EvenProg.swBits) :=
  fixedFiniteValueTableProgram _ _ (kfKeysT T readers lo₀ tl KFE KT KI)
    (kfTabVal laws T readers hreaders un DT I lo₀ table₀ couponOut KFE) none

variable {T un DT lo₀ tl}

omit [Fintype H] [DecidableEq H] in
/-- **The datum word of a port from the typed word of its node at a lift**, when the datum letter of a typed letter is
the typed letter of its datum letter, the untyping undoes the typing, and the datum letter of a dual letter is the dual
letter. -/
theorem portDatum_typed (hlo : ∀ x l, DT.lo (tl x l) = T.lo l (lo₀ x)) (hunlo : ∀ l a, un (T.lo l a) = a)
    (hd₀ : ∀ x, lo₀ (dualLetter x) = R₀.dual (lo₀ x)) (o : Bool) (w : Word) (l : H) :
    portDatum un DT (o, typedWordAt T lo₀ tl w l) = (if o then WordNode.dualWord w else w).map lo₀ := by
  have hm : (typedWordAt T lo₀ tl w l).map (fun y => un (DT.lo y)) = w.map lo₀ := by
    rw [show (fun y => un (DT.lo y)) = un ∘ DT.lo from rfl, ← List.map_map, map_typedWordAt T lo₀ tl DT.lo hlo,
      map_un_word T un hunlo]
  unfold portDatum
  cases o
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact hm
  · simp only [↓reduceIte]
    rw [hm]
    simp only [WordNode.dualWord, List.map_map, List.map_reverse]
    congr 1
    refine List.map_congr_left fun x _ => ?_
    obtain ⟨a, f⟩ := x
    exact (hd₀ (a, f)).symm

/-- The node word of a port of the port word of a port is the word of its node. -/
theorem nodeWordOf_portWordAt (ws : WordProgram) (a : ℕ × Bool) : nodeWordOf a.2 (portWordAt ws a) = ws.word a.1 := by
  obtain ⟨i, b⟩ := a
  cases b
  · rfl
  · show WordNode.dualWord (WordNode.dualWord (ws.word i)) = ws.word i
    exact dualWord_dualWord _

/-- A port word read in the orientation of its port from the word of its node. -/
theorem portWordAt_eq_ite (ws : WordProgram) (a : ℕ × Bool) :
    portWordAt ws a = if a.2 then WordNode.dualWord (ws.word a.1) else ws.word a.1 := rfl

variable {laws I table₀ couponOut}

omit [Fintype H] [DecidableEq H] in
/-- **The table of the island-core entries reads the typed image of the entry with the datum words of the ports**: at
a listed entry that expands and is determined by the datum words of its words, at keys whose ports have these datum
words. -/
theorem kfTabVal_eq {l : ℕ} {u v : Word} (hmem : (l, u, v) ∈ KFE) {e : OExpr R₀.signature (u.map lo₀) (v.map lo₀)}
    (he : table₀ l u v = some e)
    (hdw : ∀ u₂ v₂ e₂, table₀ l u₂ v₂ = some e₂ → u.map lo₀ = u₂.map lo₀ → v.map lo₀ = v₂.map lo₀ →
      (⟨_, _, e⟩ : Σ a b, OExpr R₀.signature a b) = ⟨_, _, e₂⟩)
    (pa pb : Bool × Word) (hpa : portDatum un DT pa = u.map lo₀) (hpb : portDatum un DT pb = v.map lo₀)
    (τ : List (Fin d)) (ρ : H) (s : TSel readers) :
    kfTabVal laws T readers hreaders un DT I lo₀ table₀ couponOut KFE (l, pa, pb, τ, ρ, s) =
      hitOut (laws := laws) T readers hreaders I couponOut ⟨_, _, e⟩ τ ρ s := by
  unfold kfTabVal
  dsimp only
  rw [hpa, hpb]
  set P : ℕ × Word × Word → Bool := fun y => decide (y.1 = l ∧ y.2.1.map lo₀ = u.map lo₀ ∧
    y.2.2.map lo₀ = v.map lo₀ ∧ (table₀ y.1 y.2.1 y.2.2).isSome = true) with hP
  have hPmem : P (l, u, v) = true := by
    rw [hP]
    simp [he]
  obtain ⟨y, hy⟩ : ∃ y, KFE.find? P = some y := by
    rcases h : KFE.find? P with _ | y
    · exact absurd hPmem (List.find?_eq_none.mp h (l, u, v) hmem)
    · exact ⟨y, rfl⟩
  have hPy := List.find?_some hy
  rw [hy]
  obtain ⟨l', u', v'⟩ := y
  simp only [hP, decide_eq_true_eq] at hPy
  obtain ⟨rfl, hu', hv', hsome⟩ := hPy
  obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp hsome
  have hE := hdw u' v' e' he' hu'.symm hv'.symm
  simp only [Option.bind_some, entryOf, he', Option.map_some]
  rw [hE]

variable (T un lo₀ I couponOut) in
omit [Fintype H] [DecidableEq H] in
/-- **The output of a table entry through its typed image is the table output** of the entry with its words, on an
input typed from its untyped input at the left lift of the input word. -/
theorem kfOutT_eq_hitOut (PT : DecoProgram) (DT : DecoReading RT) (hun : ∀ x, RT.readerCount x = readers (un x))
    (l : ℕ) (u v : Word) (ρ : H) (τ : List (Fin d)) (σ : DecoSel RT RT.Perms)
    (hden : DecoSel.den PT DT σ = T.selWord readers hreaders (untypeSel readers un hun (DecoSel.den PT DT σ))
      (leftLift T.σ (u.map lo₀) ρ)) :
    kfOutT laws T I lo₀ table₀ PT DT couponOut l u v ρ τ σ =
      match (entryOf lo₀ table₀ (l, u, v)).bind fun E => hitOut (laws := laws) T readers hreaders I couponOut E τ ρ
          (untypeSel readers un hun (DecoSel.den PT DT σ)) with
      | some sw => .lit sw
      | none => σ := by
  unfold kfOutT entryOf
  dsimp only
  cases he : table₀ l u v with
  | none => rfl
  | some e =>
      simp only [Option.map_some, Option.bind_some]
      unfold hitOut
      dsimp only
      by_cases hU : Expr.Untwisted T.σ e
      · simp only [hU, ↓reduceDIte]
        cases hs : slotLabels (laws := laws) (LiftedLetters.typedImage I ρ e hU) τ with
        | none => rfl
        | some ℓ =>
            simp only [Option.map_some]
            rw [← hden]
            rfl
      · simp only [hU, ↓reduceDIte]
        rfl

end Table


/-! ## The program of the island-core entries -/

section KfOP

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (d : ℕ) {H : Type} [Group H] [Fintype H] [DecidableEq H]
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (un : Fin RT.letters → Fin R₀.letters)
  (hun : ∀ x, RT.readerCount x = readers (un x)) (DT : DecoReading RT)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (lo₀ : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀)))
  (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT) (hr : ∀ a, RT.readerCount a ≤ d)
  (KFE : List (ℕ × Word × Word)) (Kw KT KI : ℕ)

local notation "EL" => WEnvL Tb Gl R₀ H d
local notation "FRL" => WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H)))
local notation "FBL" => prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H))

/-- **The key of an island-core entry at a frame**: the label of the token, the orientation and the typed word at the
lift `1` of the node of each port (windows of bound `Kw`), the slots of the first `KT` letters of the oracle value at
the offset, the right lift and the first `KI` letters of the input, untyped. -/
def kfKeyLP : Program (EL × FRL) (KfKey d H readers) FBL (kfKeyBits d H readers) :=
  (wNumFrProgram Tb LB Gl R₀ d).fanout ((wPortKeyProgram Tb LB Gl R₀ d Kw false).fanout ((wPortKeyProgram Tb LB Gl R₀ d Kw true).fanout
    (((EvenProg.selTurnsProgram hr).comp (wOrDenProgram Tb LB Gl R₀ d KT)).fanout ((wRhoProgram Tb LB Gl R₀ d).fanout
      ((tdDenLP Tb LB Gl R₀ d readers un hun (EvenProg.slotLBits R₀.letters readers) KI).comp
        ((projectFirst _ _).fanout (wXsProgram Tb LB Gl R₀ d)))))))

/-- **The output of an island-core entry other than a strip, as a program** (Lemma 14.37): the fixed finite table of
the outputs at the key of the frame; on a hit one literal token, annotated at the
table of the environment; on a miss the annotated input. -/
def kfOP : Program (EL × FRL) (List (Tok RT × (H × H))) FBL (aToksBits RT H) :=
  let w : Program (EL × FRL) (Option (SelWord RT)) FBL (optionBitEncoding EvenProg.swBits) :=
    (kfTabLP laws T readers hreaders un DT I lo₀ tl table₀ couponOut KFE KT KI).comp
      (kfKeyLP Tb LB Gl d readers un hun hr Kw KT KI)
  let hit : Program (SelWord RT × (EL × FRL)) (List (Tok RT × (H × H))) (prodBitEncoding EvenProg.swBits FBL)
      (aToksBits RT H) :=
    EvenProg.singleProgram ((annTokProgram T un).comp ((EvenProg.mkTok (constant _ NB 0) (projectFirst _ _) (constant _ NB 0)
      (constant _ EvenProg.permsBits default) (constant _ BB false)).fanout
        ((wTabProgram Tb LB Gl R₀ d).comp (projectSecond _ _))))
  EvenProg.optCaseE w hit (wXsProgram Tb LB Gl R₀ d)

/-- The program of the island-core entries is the table at the key: one annotated literal or the input. -/
theorem kfOP_run_eq (x : EL × FRL) :
    (kfOP Tb LB Gl d T readers hreaders un hun DT I lo₀ tl table₀ couponOut hr KFE Kw KT KI).run x =
      match (kfTabLP laws T readers hreaders un DT I lo₀ tl table₀ couponOut KFE KT KI).run
          ((kfKeyLP Tb LB Gl d readers un hun hr Kw KT KI).run x) with
      | some sw => [annTok T un x.1.2.1.2 (litTok sw)]
      | none => (wXsProgram Tb LB Gl R₀ d).run x := by
  unfold kfOP
  rw [EvenProg.optCaseE_run]
  simp only [Program.comp_run]
  cases (kfTabLP laws T readers hreaders un DT I lo₀ tl table₀ couponOut KFE KT KI).run
      ((kfKeyLP Tb LB Gl d readers un hun hr Kw KT KI).run x) with
  | none => rfl
  | some sw =>
      simp only [EvenProg.singleProgram_run, Program.comp_run, Program.fanout_run, EvenProg.mkTok_run, constant_run,
        projectFirst_run, projectSecond_run, wTabProgram, EvenProg.elTabProgram_run, annTokProgram_run]
      rfl

omit [DecidableEq H] in
/-- **The windows of the typed program read the typed word at the lift `1` of a node** of the untyped program, when
the windows are those of the typed program, the typed program carries the typed words of the nodes and the word of the
node is short. -/
theorem portBW_typedNode {PT : DecoProgram} {ws : WordProgram}
    (hwords : ∀ j, (eraseDecorated PT).word j = (typedProgram T lo₀ tl ws).word j)
    (hmate : ∀ x, T.σ (lo₀ (dualLetter x)) = (T.σ (lo₀ x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo₀ x) * l) = dualLetter (tl x l)) (i : ℕ) (hi : (ws.word i).length ≤ Kw) :
    (portBW Kw (windowsOf Kw (eraseDecorated PT)) (typedAddr i (1 : H), false)).getD [] =
      typedWordAt T lo₀ tl (ws.word i) 1 := by
  have hp : portWordAt (eraseDecorated PT) (typedAddr i (1 : H), false) = typedWordAt T lo₀ tl (ws.word i) 1 := by
    simp only [portWordAt, Bool.false_eq_true, ↓reduceIte]
    rw [hwords, word_typedProgram hmate hdual]
  rw [portBW_eq, hp, length_typedWordAt, ite_eq_left hi]
  rfl

/-- **The key of an island-core entry at the frame of the output-only walk at a table entry**: the label, the typed
words at the lift `1` of the nodes of the two ports with their orientations, the slots of the oracle value, the right
lift and the untyped input. -/
theorem kfKeyLP_run_table {PT : DecoProgram} {lens : List ℕ} {vals : List RT.Perms} {Ks : ℕ} {ws : WordProgram}
    (Or : ℕ → DecoSel RT RT.Perms) (c : CExpr R₀.signature) (e : EL) (hc : e.1.1.1 = c.tokens)
    (hwins : e.2.2.2.1 = windowsOf Kw (eraseDecorated PT))
    (hwords : ∀ j, (eraseDecorated PT).word j = (typedProgram T lo₀ tl ws).word j)
    (hmate : ∀ x, T.σ (lo₀ (dualLetter x)) = (T.σ (lo₀ x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo₀ x) * l) = dualLetter (tl x l))
    (hctx : e.2.2.1.1.1 = (PT, lens, vals)) (hfits : EvenProg.DCtx.Fits (PT, lens, vals) DT)
    (hsl : ∀ j, e.2.2.1.1.2.1.getD j EvenProg.emptySlots = EvenProg.wordSlots Ks DT (PT.word j)) (hks : 1 ≤ Ks)
    {l : ℕ} {a b : ℕ × Bool} {q v : ℕ} (hs : SubAt c 0 0 (.table l a b) q v)
    (hwa : (portWordAt ws a).length ≤ Kw) (hwb : (portWordAt ws b).length ≤ Kw) (off : ℕ)
    (hturns : EvenProg.otAt e.2.2.2.2.1 off = (Or off).tokens) (hOr : NoDupRef (Or off))
    (hTlen : (DecoSel.den PT DT (Or off)).length ≤ KT) (ρ t : H) (σ : DecoSel RT RT.Perms) (hσ : NoDupRef σ)
    (hIlen : (DecoSel.den PT DT σ).length ≤ KI) :
    (kfKeyLP Tb LB Gl d readers un hun hr Kw KT KI).run
        (e, (5, EvenProg.rootAt q (CExpr.table (S := R₀.signature) l a b), v, off, (ρ, 1, t),
          encTyped T un e.2.1.2 σ)) =
      (l, (a.2, typedWordAt T lo₀ tl (ws.word a.1) 1), (b.2, typedWordAt T lo₀ tl (ws.word b.1) 1),
        selTurns hr (DecoSel.den PT DT (Or off)), ρ, untypeSel readers un hun (DecoSel.den PT DT σ)) := by
  have htok : EvenProg.tokAt e.1.1.1 (EvenProg.rootAt q (CExpr.table (S := R₀.signature) l a b)) = (2, l, a, b) := by
    rw [hc, EvenProg.tokAt_root_eq hs]
    rfl
  have hlen : ∀ p : ℕ × Bool, (portWordAt ws p).length = (ws.word p.1).length := fun p => by
    rw [portWordAt_eq_ite]
    split_ifs
    · exact length_dualWord _
    · rfl
  simp only [kfKeyLP, Program.fanout_run, Program.comp_run, wPortKeyProgram, wNodeWordProgram_run, wPortProgram_run, wTokFrProgram_run, htok,
    Bool.false_eq_true, ↓reduceIte, projectSecond_run, projectFirst_run, wRhoProgram_run, wXsProgram_run, EvenProg.selTurnsProgram_run,
    wOrDenProgram_run]
  rw [wNumFrProgram_table Tb LB Gl d e hc hs, hwins,
    portBW_typedNode T lo₀ tl Kw hwords hmate hdual a.1 ((hlen a).symm ▸ hwa),
    portBW_typedNode T lo₀ tl Kw hwords hmate hdual b.1 ((hlen b).symm ▸ hwb), hturns, hctx,
    EvenProg.denPrefix_tokens PT DT hks lens vals hfits _ hsl (Or off) hOr KT, List.take_of_length_le hTlen,
    tdDenLP_run Tb LB Gl R₀ d T readers un hun hks PT DT lens vals e hctx hfits hsl e.2.1.2 σ hσ KI hIlen]

end KfOP

end SymPlGH.Record.Direct
