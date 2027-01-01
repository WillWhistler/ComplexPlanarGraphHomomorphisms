module

public import SymPlGH.Even.Direct.TD.TDMoveProgs
public import SymPlGH.Even.Direct.TD.TDBlockPrograms
public import SymPlGH.Even.Direct.TD.TDHandles
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkDen
public import SymPlGH.Evaluation.Odd.Record.Even.EvenIslandLiftedT

/-!
# The leaf programs of the walk at the lifts at the typed datum

Lemma 14.37, at the lifts of the letters.
Where the walk at the lifts reads the selected word of its input (at an occurrence, at a layer of readers, at the input
and the output of an island core), the input is short and its selected word is read by single-letter cuts up to a fixed
bound (`tdDenLP`, `tdDenLP_run`): the typed term is cut at the context of the typed program of the environment and the
letters read are untyped.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run)
open SymPlGH.Record.Direct.CompileProg (NB BB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tok WEnvL wenvLBits elBaseProgram elBaseProgram_run TDBase tdBaseBits RCtx
  rctxBits NodeSlots NoDupRef denPrefixProgram denPrefixProgram_run tslotBits)

/-! ## The selected word of a short input -/

section Den

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (d : ℕ) {H : Type} [Group H] [Fintype H] [DecidableEq H]
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ) (un : Fin RT.letters → Fin R₀.letters)
  (hun : ∀ x, RT.readerCount x = readers (un x))

/-- **The untyped selected word of a short input at the lifts, as a program**: the first `Kd` letters of the typed term
of its annotated tokens, read by single-letter cuts at the context of the typed program of the environment
(`denPrefixProgram`), untyped. -/
def tdDenLP (eSl : BitEncoding (Σ a : Fin R₀.letters, Fin (readers a))) (Kd : ℕ) :
    Program (WEnvL Tb Gl R₀ H d × List (Tok RT × (H × H))) (TSel readers)
      (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (aToksBits RT H)) (listBitEncoding eSl) :=
  let I := prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (aToksBits RT H)
  let e : Program _ (WEnvL Tb Gl R₀ H d) I (wenvLBits Tb LB Gl R₀ H d) := projectFirst _ _
  let xs : Program _ (List (Tok RT × (H × H))) I (aToksBits RT H) := projectSecond _ _
  let base : Program _ (TDBase Tb Gl) I (tdBaseBits Tb LB Gl) := (elBaseProgram Tb LB Gl R₀ H d).comp e
  let rctx : Program _ (RCtx Tb) I (rctxBits Tb LB) := (projectFirst _ _).comp ((projectFirst _ _).comp base)
  let dctx : Program _ (EvenProg.DCtx RT) I (EvenProg.dctxBits RT) := (projectFirst _ _).comp rctx
  let sl : Program _ (List (NodeSlots RT)) I (listBitEncoding EvenProg.nodeSlotsBits) :=
    (projectFirst _ _).comp ((projectSecond _ _).comp rctx)
  let toks : Program _ (List (Tok RT)) I (EvenProg.termBits RT) := mapWithProgram xs ((projectFirst _ _).comp (entProgram _))
  let den : Program _ (SelWord RT) I EvenProg.swBits :=
    denPrefixProgram.comp (((dctx.fanout sl).fanout toks).fanout (constant _ (listBitEncoding NB) (List.range Kd)))
  (mapFramedList (ofFiniteDomain (EvenProg.slotBits (R := RT)) eSl
    fun x => (⟨un x.1, finCongr (hun x.1) x.2⟩ : Σ a : Fin R₀.letters, Fin (readers a)))).comp den

/-- **The program of a short input computes its untyped selected word**, where the environment carries a typed program
fitting the reading with its slot data, and the selected word of the term has at most `Kd` letters. -/
theorem tdDenLP_run {K : ℕ} (hK : 1 ≤ K) (PT : DecoProgram) (DT : DecoReading RT) (lens : List ℕ)
    (vals : List RT.Perms) (e : WEnvL Tb Gl R₀ H d) (hctx : e.2.2.1.1.1 = (PT, lens, vals))
    (hC : EvenProg.DCtx.Fits (PT, lens, vals) DT)
    (hsl : ∀ j, e.2.2.1.1.2.1.getD j EvenProg.emptySlots = EvenProg.wordSlots K DT (PT.word j))
    (tab : List (H × H)) (σ : DecoSel RT RT.Perms) (hσ : NoDupRef σ) (Kd : ℕ)
    (hlen : (DecoSel.den PT DT σ).length ≤ Kd) (eSl : BitEncoding (Σ a : Fin R₀.letters, Fin (readers a))) :
    (tdDenLP Tb LB Gl R₀ d readers un hun eSl Kd).run (e, encTyped T un tab σ) =
      untypeSel readers un hun (DecoSel.den PT DT σ) := by
  simp only [tdDenLP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, elBaseProgram_run,
    mapWithProgram_run, entProgram_run, constant_run, denPrefixProgram_run, mapFramedList_run, hctx]
  rw [show (encTyped T un tab σ).map (fun a => a.1) = σ.tokens from map_fst_encTyped T un tab σ,
    EvenProg.denPrefix_tokens PT DT hK lens vals hC _ hsl σ hσ Kd, List.take_of_length_le hlen]
  rfl

end Den

/-! ## The frames of the blocks -/

section Frame

open SymPlGH.Evaluation.Odd.Record.EvenProg (WFrame wgFrBits LiftSt liftStBits isNatProgram isNatProgram_run)
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)

variable {L : ExactFieldPresentation} {RT R₀ : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (un : Fin RT.letters → Fin R₀.letters)
  (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)
  {E : Type} (eE : BitEncoding E) (inPP : Program (E × ℕ) H (prodBitEncoding eE NB) (liftBits H))
  (mvProgram : ATokMoveEP T readers hreaders un hun act eE)

local notation "FR" => WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H)))
local notation "FB" => prodBitEncoding eE (wgFrBits (liftStBits RT H) (aToksBits RT H))

/-- **The frame of a block with its input moved by its label at the left lift of its input** (`AL.move h
(permLift (inProgram s) ρ)` on the annotated tokens), the label and the twist reset to `1`. -/
def movedFrLP : Program (E × FR) (E × FR) FB FB :=
  let e : Program (E × FR) E FB eE := projectFirst _ _
  let fr : Program (E × FR) FR FB (wgFrBits (liftStBits RT H) (aToksBits RT H)) := projectSecond _ _
  let t : Program _ ℕ FB NB := (projectFirst _ _).comp fr
  let p : Program _ ℕ FB NB := (projectFirst NB _).comp ((projectSecond NB _).comp fr)
  let yv : Program _ ℕ FB NB := (projectFirst NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp fr))
  let off : Program _ ℕ FB NB := (projectFirst NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp
    ((projectSecond NB _).comp fr)))
  let sx : Program _ (LiftSt H RT.Perms × List (Tok RT × (H × H))) FB
      (prodBitEncoding (liftStBits RT H) (aToksBits RT H)) :=
    (projectSecond NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp fr)))
  let ρ : Program _ H FB (liftBits H) := (projectFirst _ _).comp ((projectFirst _ _).comp sx)
  let hh : Program _ RT.Perms FB EvenProg.permsBits :=
    (projectFirst _ _).comp ((projectSecond _ _).comp ((projectFirst _ _).comp sx))
  let xs : Program _ (List (Tok RT × (H × H))) FB (aToksBits RT H) := (projectSecond _ _).comp sx
  let l : Program _ H FB (liftBits H) := mulHProgram.comp ((invHProgram.comp (inPP.comp (e.fanout p))).fanout ρ)
  let st₁ : Program _ (LiftSt H RT.Perms) FB (liftStBits RT H) :=
    ρ.fanout ((constant _ EvenProg.permsBits 1).fanout (constant _ (liftBits H) 1))
  e.fanout (t.fanout (p.fanout (yv.fanout (off.fanout (st₁.fanout
    (mvProgram.comp (e.fanout (hh.fanout (l.fanout xs)))))))))

/-- Running the moved frame program resets the state and moves the readings. -/
theorem movedFrLP_run (env : E) (t p yv off : ℕ) (st : LiftSt H RT.Perms) (xs : List (Tok RT × (H × H))) :
    (movedFrLP T readers hreaders un hun act eE inPP mvProgram).run (env, (t, p, yv, off, st, xs)) =
      (env, (t, p, yv, off, (st.1, 1, 1), mvProgram.run (env, (st.2.1, (permLift (inPP.run (env, p)) st.1, xs))))) := by
  simp only [movedFrLP, Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run, constant_run,
    mulHProgram_run, invHProgram_run]
  rfl

variable {Ent : Type} {eEnt : BitEncoding Ent}

/-- **The dispatch of a block on the tag of its root token** (`rootTag`): a reader (tag `1`), a layer of readers (tags
`6`, `7`), an occurrence read at its output (tag `8`), any other block by the program of the word nodes. -/
def tagDispatchProgram (tagP : Program (E × FR) ℕ FB NB) (wordP readP selP occRP : Program (E × FR) Ent FB eEnt) :
    Program (E × FR) Ent FB eEnt :=
  ifProgram (isNatProgram tagP 1) readP (ifProgram (isNatProgram tagP 8) occRP
    (ifProgram (isNatProgram tagP 6) selP (ifProgram (isNatProgram tagP 7) selP wordP)))

omit [Group H] in
/-- Running the dispatch program runs the branch of the tag. -/
theorem tagDispatchProgram_run (tagP : Program (E × FR) ℕ FB NB) (wordP readP selP occRP : Program (E × FR) Ent FB eEnt)
    (x : E × FR) :
    (tagDispatchProgram eE tagP wordP readP selP occRP).run x =
      if tagP.run x = 1 then readP.run x else if tagP.run x = 8 then occRP.run x
        else if tagP.run x = 6 ∨ tagP.run x = 7 then selP.run x else wordP.run x := by
  unfold tagDispatchProgram
  by_cases h1 : tagP.run x = 1
  · simp [h1]
  · by_cases h8 : tagP.run x = 8
    · simp [h8]
    · by_cases h6 : tagP.run x = 6
      · simp [h6]
      · by_cases h7 : tagP.run x = 7
        · simp [h7]
        · simp [h1, h8, h6, h7]

end Frame

/-! ## The occurrences -/

section Occ

open SymPlGH.Evaluation.Odd.Record.EvenProg (WFrame wgFrBits LiftSt liftStBits colBits occKeyLBits slotLBits ysELP
  ysELP_run elTokAt elTokAt_run elPosProgram)
open SymPlGH.Record.Direct (CToken ctokenBits)

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (d : ℕ) {H : Type} [Group H] [Fintype H] [DecidableEq H]
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (un : Fin RT.letters → Fin R₀.letters)
  (hun : ∀ x, RT.readerCount x = readers (un x))
  (occTP : Program (ℕ × Option (Fin d) × H × RT.Perms × H × List (Σ a : Fin R₀.letters, Fin (readers a)))
    ((Fin M.blocks → Tb.Entry) × List (Σ a : Fin R₀.letters, Fin (readers a))) (occKeyLBits RT R₀.letters readers d)
    (prodBitEncoding (colBits Tb LB) (listBitEncoding (slotLBits R₀.letters readers))))
  (mI : ℕ)

local notation "EL" => WEnvL Tb Gl R₀ H d
local notation "FRL" => WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H)))
local notation "FBL" => prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H))

/-- **The key of the table of the occurrences at a frame**: the coupon of the token at the position, the variable read
(the first of the part of the tuple of the frame), the right lift, the label and the twist of the state, and the
untyped selected word of the input. -/
def occInLP : Program (EL × FRL) (ℕ × Option (Fin d) × H × RT.Perms × H × List (Σ a : Fin R₀.letters, Fin (readers a)))
    FBL (occKeyLBits RT R₀.letters readers d) :=
  let e : Program (EL × FRL) EL FBL (wenvLBits Tb LB Gl R₀ H d) := projectFirst _ _
  let fr : Program (EL × FRL) FRL FBL (wgFrBits (liftStBits RT H) (aToksBits RT H)) := projectSecond _ _
  let p : Program _ ℕ FBL NB := (projectFirst NB _).comp ((projectSecond NB _).comp fr)
  let yv : Program _ ℕ FBL NB := (projectFirst NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp fr))
  let sx : Program _ (LiftSt H RT.Perms × List (Tok RT × (H × H))) FBL
      (prodBitEncoding (liftStBits RT H) (aToksBits RT H)) :=
    (projectSecond NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp fr)))
  let st : Program _ (LiftSt H RT.Perms) FBL (liftStBits RT H) := (projectFirst _ _).comp sx
  let xs : Program _ (List (Tok RT × (H × H))) FBL (aToksBits RT H) := (projectSecond _ _).comp sx
  let tok : Program _ CToken FBL ctokenBits := (elTokAt Tb LB Gl R₀ H d (elPosProgram Tb LB Gl R₀ H d)).comp (e.fanout p)
  let k : Program _ ℕ FBL NB := (projectFirst NB _).comp ((projectSecond NB _).comp tok)
  let ys : Program _ (List (Fin d)) FBL (listBitEncoding (finBitEncoding d)) :=
    (ysELP Tb LB Gl R₀ H d).comp (e.fanout (p.fanout yv))
  let t : Program _ (Option (Fin d)) FBL (optionBitEncoding (finBitEncoding d)) :=
    (selectOptionalFramedList (finBitEncoding d)).comp ((constant _ NB 0).fanout ys)
  let tu : Program _ (List (Σ a : Fin R₀.letters, Fin (readers a))) FBL
      (listBitEncoding (slotLBits R₀.letters readers)) :=
    (tdDenLP Tb LB Gl R₀ d readers un hun (slotLBits R₀.letters readers) mI).comp (e.fanout xs)
  k.fanout (t.fanout (((projectFirst _ _).comp st).fanout
    (((projectFirst _ _).comp ((projectSecond _ _).comp st)).fanout
      (((projectSecond _ _).comp ((projectSecond _ _).comp st)).fanout tu))))

omit [Group H] in
/-- Running the occurrence input program returns the occurrence with its readings. -/
theorem occInLP_run (e : EL) (t p yv off : ℕ) (st : LiftSt H RT.Perms) (xs : List (Tok RT × (H × H))) :
    (occInLP Tb LB Gl R₀ d readers un hun mI).run (e, (t, p, yv, off, st, xs)) =
      ((EvenProg.tokAt e.1.1.1 p).2.1, ((ysELP Tb LB Gl R₀ H d).run (e, (p, yv)))[0]?, st.1, st.2.1, st.2.2,
        (tdDenLP Tb LB Gl R₀ d readers un hun (slotLBits R₀.letters readers) mI).run (e, xs)) := by
  simp only [occInLP, Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run, constant_run,
    elTokAt_run, selectOptionalFramedList_run, EvenProg.elPosProgram]

/-- **The column of an occurrence at the lifts, as a program**: the column of the table of the occurrences at the key
of the frame. -/
def occBPL : Program (EL × FRL) (Fin M.blocks → Tb.Entry) FBL (colBits Tb LB) :=
  (projectFirst _ _).comp (occTP.comp (occInLP Tb LB Gl R₀ d readers un hun mI))

omit [Fintype H] [DecidableEq H] in
/-- **The typed selected word of a selected word at a lift**, letter by letter at the running lifts of its letters. -/
theorem selWord_eq_zip : ∀ (tw : TSel readers) (l : H),
    T.selWord readers hreaders tw l = (tw.zip (runLifts l (tw.map fun x => T.σ x.1))).map fun p =>
      (⟨T.lo p.2 p.1.1, finCongr (hreaders p.2 p.1.1).symm p.1.2⟩ : Σ a : Fin RT.letters, Fin (RT.readerCount a))
  | [], _ => rfl
  | ⟨a, i⟩ :: rest, l => by
      simp only [LiftedLetters.selWord, List.map_cons, runLifts, List.zip_cons_cons]
      rw [selWord_eq_zip rest (T.σ a * l)]

/-- **The typed selected word of a selected word at a lift, as a program**: the running lifts of its letters, every
letter typed at its lift (Lemma 14.24). -/
def selWordLP : Program (TSel readers × H) (SelWord RT)
    (prodBitEncoding (listBitEncoding (slotLBits R₀.letters readers)) (liftBits H)) EvenProg.swBits :=
  let I := prodBitEncoding (listBitEncoding (slotLBits R₀.letters readers)) (liftBits H)
  let tw : Program (TSel readers × H) (TSel readers) I (listBitEncoding (slotLBits R₀.letters readers)) :=
    projectFirst _ _
  let l : Program (TSel readers × H) H I (liftBits H) := projectSecond _ _
  let σs : Program (TSel readers × H) (List H) I (listBitEncoding (liftBits H)) :=
    (mapFramedList (ofFiniteDomain (slotLBits R₀.letters readers) (liftBits H) fun x => T.σ x.1)).comp tw
  let ls : Program (TSel readers × H) (List H) I (listBitEncoding (liftBits H)) :=
    (runLiftsProgram (H := H)).comp (l.fanout σs)
  let zs : Program (TSel readers × H) (List ((Σ a : Fin R₀.letters, Fin (readers a)) × H)) I
      (listBitEncoding (prodBitEncoding (slotLBits R₀.letters readers) (liftBits H))) :=
    (zipFramedListsWithDefault (slotLBits R₀.letters readers) (liftBits H) 1).comp (tw.fanout ls)
  (mapFramedList (ofFiniteDomain (prodBitEncoding (slotLBits R₀.letters readers) (liftBits H))
    (EvenProg.slotBits (R := RT)) fun p =>
      (⟨T.lo p.2 p.1.1, finCongr (hreaders p.2 p.1.1).symm p.1.2⟩ : Σ a : Fin RT.letters, Fin (RT.readerCount a)))).comp
    zs

omit [DecidableEq H] in
/-- Running the program `selWordLP R₀ T readers hreaders` on `(tw, l)` returns `T.selWord readers
hreaders tw l`. -/
theorem selWordLP_run (tw : TSel readers) (l : H) :
    (selWordLP R₀ T readers hreaders).run (tw, l) = T.selWord readers hreaders tw l := by
  simp only [selWordLP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    mapFramedList_run, runLiftsProgram_run]
  rw [zipFramedListsWithDefault_eq_zip_of_length_eq _ _ _ _ _ (by rw [length_runLifts, List.length_map]),
    selWord_eq_zip]
  rfl

/-- **The inverse of the permutation of the output word of the coupon of a number**, `1` off the coupons. -/
def outPermInv (k : ℕ) : H :=
  if h : k < R₀.signature.coupons then (wordPerm T.σ (R₀.signature.output ⟨k, h⟩))⁻¹ else 1

/-- **The inverse of the permutation of the output word of a coupon, as a program**: a fixed table over the coupons. -/
def outPermInvProgram : Program ℕ H NB (liftBits H) :=
  fixedFiniteValueTableProgram NB (liftBits H) (List.range R₀.signature.coupons) (outPermInv R₀ T) 1

omit [DecidableEq H] in
/-- Running the program `outPermInvProgram R₀ T` on `k` returns `outPermInv R₀ T k`. -/
theorem outPermInvProgram_run (k : ℕ) : (outPermInvProgram R₀ T).run k = outPermInv R₀ T k := by
  by_cases hk : k < R₀.signature.coupons
  · exact fixedFiniteValueTableProgram_mem _ _ _ _ _ k (List.mem_range.mpr hk)
  · unfold outPermInvProgram
    rw [fixedFiniteValueTableProgram_run, List.idxOf_eq_length (fun h => hk (List.mem_range.mp h))]
    simp [outPermInv, hk]

omit [Fintype H] [DecidableEq H] in
/-- At a coupon the inverse of the permutation of its output word carries a right lift to the left lift of the output
word. -/
theorem outPermInv_coupon (k : Fin R₀.signature.coupons) (ρ : H) :
    outPermInv R₀ T k.val * ρ = leftLift T.σ (R₀.signature.output k) ρ := by
  simp only [outPermInv, k.isLt, ↓reduceDIte, Fin.eta, leftLift]

/-- **The output of an occurrence at the lifts, as a program**: the explicit output selected word of the table of the
occurrences at the key of the frame, typed from the left lift of the output word of its coupon at the right lift of the
key, and annotated. -/
def occOutLP : Program (EL × FRL) (List (Tok RT × (H × H))) FBL (aToksBits RT H) :=
  let key : Program (EL × FRL) (ℕ × Option (Fin d) × H × RT.Perms × H × List (Σ a : Fin R₀.letters, Fin (readers a)))
      FBL (occKeyLBits RT R₀.letters readers d) :=
    occInLP Tb LB Gl R₀ d readers un hun mI
  let tv : Program (EL × FRL) (List (Σ a : Fin R₀.letters, Fin (readers a))) FBL
      (listBitEncoding (slotLBits R₀.letters readers)) :=
    (projectSecond _ _).comp (occTP.comp key)
  let lOut : Program (EL × FRL) H FBL (liftBits H) :=
    (mulHProgram (H := H)).comp (((outPermInvProgram R₀ T).comp ((projectFirst _ _).comp key)).fanout
      ((projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp key))))
  let sw : Program (EL × FRL) (SelWord RT) FBL EvenProg.swBits :=
    (selWordLP R₀ T readers hreaders).comp (tv.fanout lOut)
  let tab : Program (EL × FRL) (List (H × H)) FBL (liftTableBits H) :=
    (EvenProg.elTabProgram Tb LB Gl R₀ H d).comp (projectFirst _ _)
  EvenProg.singleProgram ((annTokProgram T un).comp ((EvenProg.mkTok (constant _ NB 0) sw (constant _ NB 0)
    (constant _ EvenProg.permsBits default) (constant _ BB false)).fanout tab))

omit [Group H] in
/-- Running the occurrence block program runs the occurrence table on the input. -/
theorem occBPL_run (e : EL) (t p yv off : ℕ) (st : LiftSt H RT.Perms) (xs : List (Tok RT × (H × H))) :
    (occBPL Tb LB Gl R₀ d readers un hun occTP mI).run (e, (t, p, yv, off, st, xs)) =
      (occTP.run ((occInLP Tb LB Gl R₀ d readers un hun mI).run (e, (t, p, yv, off, st, xs)))).1 := by
  simp only [occBPL, Program.comp_run, projectFirst_run]

/-- Running the occurrence output program returns the annotated tokens of the occurrence. -/
theorem occOutLP_run (e : EL) (t p yv off : ℕ) (st : LiftSt H RT.Perms) (xs : List (Tok RT × (H × H))) :
    (occOutLP Tb LB Gl R₀ d T readers hreaders un hun occTP mI).run (e, (t, p, yv, off, st, xs)) =
      [annTok T un e.2.1.2 (EvenProg.litTok (T.selWord readers hreaders
        (occTP.run ((occInLP Tb LB Gl R₀ d readers un hun mI).run (e, (t, p, yv, off, st, xs)))).2
        (outPermInv R₀ T (EvenProg.tokAt e.1.1.1 p).2.1 * st.1)))] := by
  simp only [occOutLP, EvenProg.singleProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, constant_run, EvenProg.mkTok_run, annTokProgram_run, EvenProg.elTabProgram_run, selWordLP_run,
    mulHProgram_run, outPermInvProgram_run, occInLP_run]
  rfl

end Occ

/-! ## The island cores -/

section Island

open SymPlGH.Evaluation.Odd.Record.EvenProg (WFrame wgFrBits LiftSt liftStBits colBits compColProgram compColProgram_run
  compCol idColLetterBits permsBits)

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (d : ℕ) {H : Type} [Group H] [Fintype H] [DecidableEq H]
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (un : Fin RT.letters → Fin R₀.letters)
  (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)
  (letProgram : Program ((H × RT.Perms × H) × (Σ a : Fin R₀.letters, Fin (readers a))) (Fin M.blocks → Tb.Entry)
    (prodBitEncoding (prodBitEncoding (liftBits H) (prodBitEncoding permsBits (liftBits H)))
      (idColLetterBits readers)) (colBits Tb LB))
  (emptyP : Program (H × RT.Perms × H) (Fin M.blocks → Tb.Entry)
    (prodBitEncoding (liftBits H) (prodBitEncoding permsBits (liftBits H))) (colBits Tb LB)) (LK : ℕ)
  (inPP : Program (WEnvL Tb Gl R₀ H d × ℕ) H (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB) (liftBits H))
  (islP : Program (WEnvL Tb Gl R₀ H d × (WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))) ×
      List (Tok RT × (H × H)))) (Fin M.blocks → Tb.Entry)
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (prodBitEncoding (wgFrBits (liftStBits RT H) (aToksBits RT H))
      (aToksBits RT H))) (colBits Tb LB))
  (mvProgram : ATokMoveEP T readers hreaders un hun act (wenvLBits Tb LB Gl R₀ H d))

local notation "EL" => WEnvL Tb Gl R₀ H d
local notation "FRL" => WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H)))
local notation "FBL" => prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H))
local notation "XBL" => prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (prodBitEncoding (wgFrBits (liftStBits RT H)
  (aToksBits RT H)) (aToksBits RT H))

/-- **The column of an island core at the lifts, as a program** (Lemma 14.37, the split of `tdHL` at the cores): the
composite step of the column of the identity of its input at the label and the twist of the frame with the hook of the
island (`islP`) on its input moved by the label at its left lift and on its output. -/
def islandColTD : Program (EL × (FRL × List (Tok RT × (H × H)))) (Fin M.blocks → Tb.Entry) XBL (colBits Tb LB) :=
  let ef : Program (EL × (FRL × List (Tok RT × (H × H)))) (EL × FRL) XBL FBL :=
    (projectFirst _ _).fanout ((projectFirst _ _).comp (projectSecond _ _))
  let sv : Program _ (List (Tok RT × (H × H))) XBL (aToksBits RT H) := (projectSecond _ _).comp (projectSecond _ _)
  let mv : Program _ (EL × FRL) XBL FBL :=
    (movedFrLP T readers hreaders un hun act (wenvLBits Tb LB Gl R₀ H d) inPP mvProgram).comp ef
  let idc : Program _ (Fin M.blocks → Tb.Entry) XBL (colBits Tb LB) :=
    (idBPL Tb LB T readers un hun act letProgram emptyP LK Gl R₀ d).comp ef
  let isl : Program _ (Fin M.blocks → Tb.Entry) XBL (colBits Tb LB) :=
    islP.comp (((projectFirst _ _).comp mv).fanout (((projectSecond _ _).comp mv).fanout sv))
  (compColProgram Tb LB).comp (idc.fanout isl)

/-- Running the island column program returns the column of the island. -/
theorem islandColTD_run (e : EL) (t p yv off : ℕ) (st : LiftSt H RT.Perms) (xs sv : List (Tok RT × (H × H))) :
    (islandColTD Tb LB Gl R₀ d T readers hreaders un hun act letProgram emptyP LK inPP islP mvProgram).run
        (e, ((t, p, yv, off, st, xs), sv)) =
      compCol Tb ((idBPL Tb LB T readers un hun act letProgram emptyP LK Gl R₀ d).run (e, (t, p, yv, off, st, xs)))
        (islP.run (e, ((t, p, yv, off, (st.1, 1, 1),
          mvProgram.run (e, (st.2.1, (permLift (inPP.run (e, p)) st.1, xs)))), sv)))
      := by
  simp only [islandColTD, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, compColProgram_run,
    movedFrLP_run]

end Island

end SymPlGH.Record.Direct
