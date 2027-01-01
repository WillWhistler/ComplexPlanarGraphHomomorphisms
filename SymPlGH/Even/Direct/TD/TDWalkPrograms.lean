module

public import SymPlGH.Even.Direct.TD.TDWordPrograms
public import SymPlGH.Even.Direct.TD.TDMoveProgs

/-!
# The block programs of the walk at the lifts at the typed datum

Lemma 14.37, at the lifts of the letters (Lemma 13.25). The
walk at the lifts reads a block other than an occurrence by a program of its handle at the label and the twist `1` on
its moved input (`tdH11Program`): the frame is moved by its label at the left lift of the input of the block (`movedFrLP`),
and the program dispatches on the tag of the root token (`tagDispatchProgram`): a word node by the program of the word nodes
(`tdWordColProgram`), a reader, a layer of readers and an occurrence read at its output by programs of their tables. The
output program (`tdOutBP`) reads an occurrence on its frame and every other leaf on the moved frame. At a word node the
two programs read the word handle at the typed datum and its output on the moved input (`tdH11P_word`,
`tdOutBP_word`). The output program of the leaves of the output-only walk, which runs over the island cores, reads the
table entries by a given program and the identities, read cups and read caps by the output program of the word nodes
on their inputs retyped by a given program on the frame (`tdOutOBPKR`, `tdOutOBPKR_table`, `tdOutOBPKR_word`;
Lemma 13.25); with the identity on the frame it is `tdOutOBPK` (`tdOutOBPK_table`, `tdOutOBPK_word`), and with
the output
program of the word nodes at the table entries it is `tdOutOBP` (`tdOutOBP_word`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tok WEnvL wenvLBits WFrame wgFrBits LiftSt liftStBits colBits
  permsBits swBits NoDupRef occKeyLBits slotLBits)

section Walk

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (d : ℕ) {H : Type} [Group H] [Fintype H] [DecidableEq H]

local notation "EL" => WEnvL Tb Gl R₀ H d
local notation "FRL" => WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H)))
local notation "FBL" => prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H))

/-- **The tag of the root token at a position** of the environment at the lifts. -/
def wTagP : Program (EL × ℕ) ℕ (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB) NB :=
  (projectFirst NB _).comp (EvenProg.elTokAt Tb LB Gl R₀ H d (EvenProg.elPosProgram Tb LB Gl R₀ H d))

/-- The tag of the root token at the position of a frame. -/
def wTagFrProgram : Program (EL × FRL) ℕ FBL NB :=
  (wTagP Tb LB Gl R₀ d).comp ((projectFirst _ _).fanout ((projectFirst NB _).comp ((projectSecond NB _).comp
    (projectSecond _ _))))

omit [Group H] in
/-- Running the program `wTagFrProgram Tb LB Gl R₀ d` on `(e, (t, p, yv, off, st, xs))` returns `(wTagP Tb
LB Gl R₀ d).run (e, p)`. -/
@[simp] theorem wTagFrProgram_run (e : EL) (t p yv off : ℕ) (st : LiftSt H RT.Perms) (xs : List (Tok RT × (H × H))) :
    (wTagFrProgram Tb LB Gl R₀ d).run (e, (t, p, yv, off, st, xs)) = (wTagP Tb LB Gl R₀ d).run (e, p) := rfl

/-- **The frame at the twist `1`**: the twist of the state reset to `1`, the input kept. -/
def twistOneFrLP : Program (EL × FRL) (EL × FRL) FBL FBL :=
  let e : Program (EL × FRL) EL FBL (wenvLBits Tb LB Gl R₀ H d) := projectFirst _ _
  let fr : Program (EL × FRL) FRL FBL (wgFrBits (liftStBits RT H) (aToksBits RT H)) := projectSecond _ _
  let t : Program _ ℕ FBL NB := (projectFirst _ _).comp fr
  let p : Program _ ℕ FBL NB := (projectFirst NB _).comp ((projectSecond NB _).comp fr)
  let yv : Program _ ℕ FBL NB := (projectFirst NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp fr))
  let off : Program _ ℕ FBL NB := (projectFirst NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp
    ((projectSecond NB _).comp fr)))
  let sx : Program _ (LiftSt H RT.Perms × List (Tok RT × (H × H))) FBL
      (prodBitEncoding (liftStBits RT H) (aToksBits RT H)) :=
    (projectSecond NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp fr)))
  let st₁ : Program _ (LiftSt H RT.Perms) FBL (liftStBits RT H) :=
    ((projectFirst _ _).comp ((projectFirst _ _).comp sx)).fanout ((constant _ permsBits 1).fanout
      ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectFirst _ _).comp sx))))
  e.fanout (t.fanout (p.fanout (yv.fanout (off.fanout (st₁.fanout ((projectSecond _ _).comp sx))))))

omit [Group H] in
/-- Running the program `twistOneFrLP Tb LB Gl R₀ d` on `(e, (t, p, yv, off, st, xs))` returns `(e,
(t, p, yv, off, (st.1, 1, st.2.2), xs))`. -/
theorem twistOneFrLP_run (e : EL) (t p yv off : ℕ) (st : LiftSt H RT.Perms) (xs : List (Tok RT × (H × H))) :
    (twistOneFrLP Tb LB Gl R₀ d).run (e, (t, p, yv, off, st, xs)) = (e, (t, p, yv, off, (st.1, 1, st.2.2), xs)) := by
  simp only [twistOneFrLP, Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run, constant_run]

end Walk

/-! ## The dispatch at the word nodes -/

section Dispatch

variable {n : ℕ} {S : CouponSignature n}

/-- The tag of the root token of a word node read by the programs at the lifts. -/
theorem rootTag_of_isTDWordNode {trLabel : ℕ} {c : CExpr S} (hc : IsTDWordNode trLabel c) :
    EvenProg.rootTag c = 2 ∨ EvenProg.rootTag c = 3 ∨ EvenProg.rootTag c = 4 ∨ EvenProg.rootTag c = 5 := by
  cases c with
  | identity _ => exact Or.inr (Or.inl rfl)
  | cup _ => exact Or.inr (Or.inr (Or.inl rfl))
  | cap _ => exact Or.inr (Or.inr (Or.inr rfl))
  | table _ _ _ => exact Or.inl rfl
  | occ _ => exact hc.elim
  | read _ => exact hc.elim
  | select _ => exact hc.elim
  | comp _ _ => exact hc.elim
  | tensor _ _ => exact hc.elim

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {H : Type} [Fintype H] {E : Type} (eE : BitEncoding E)
  {Ent : Type} {eEnt : BitEncoding Ent}

local notation "FR" => WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H)))
local notation "FB" => prodBitEncoding eE (wgFrBits (liftStBits RT H) (aToksBits RT H))

/-- **At a word node the dispatch on the tag of the root token is the program of the word nodes.** -/
theorem tagDispatchProgram_of_word (tagP : Program (E × FR) ℕ FB NB) (wordP readP selP occRP : Program (E × FR) Ent FB eEnt)
    (x : E × FR) (h : tagP.run x = 2 ∨ tagP.run x = 3 ∨ tagP.run x = 4 ∨ tagP.run x = 5) :
    (tagDispatchProgram eE tagP wordP readP selP occRP).run x = wordP.run x := by
  rw [tagDispatchProgram_run]
  rcases h with h | h | h | h <;> simp [h]

end Dispatch

/-! ## The programs of the blocks -/

section Blocks

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (d : ℕ) {H : Type} [Group H] [Fintype H] [DecidableEq H]
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (un : Fin RT.letters → Fin R₀.letters)
  (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)
  (inPP : Program (WEnvL Tb Gl R₀ H d × ℕ) H (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB) (liftBits H))
  (mvProgram : ATokMoveEP T readers hreaders un hun act (wenvLBits Tb LB Gl R₀ H d))
  (leafP : Program (RT.Perms × SelWord RT) (Fin M.blocks → Tb.Entry) (prodBitEncoding permsBits swBits)
    (colBits Tb LB)) (LK : ℕ)
  (cupFbP : Program (Word × RT.Perms × SelWord RT × Fin M.blocks) Tb.Entry
      (prodBitEncoding (listBitEncoding EvenProg.letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (finBitEncoding M.blocks)))) (EvenProg.eBits Tb LB))
  (capFbP : Program (Word × RT.Perms × SelWord RT × SelWord RT × Fin M.blocks) Tb.Entry
      (prodBitEncoding (listBitEncoding EvenProg.letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (prodBitEncoding swBits (finBitEncoding M.blocks))))) (EvenProg.eBits Tb LB))
  (Pt : ProbeTables M hsize Λ val) (Rd : ReadTables Pt Tb)
  (clP : Program ℕ (Fin RT.letters) NB (finBitEncoding RT.letters))
  (trProgram : Program (Letter × ℕ) ℕ (prodBitEncoding EvenProg.letterBits NB) NB)
  (gateEP : Program (Letter × ℕ × RT.Perms) Pt.LEntry
    (prodBitEncoding EvenProg.letterBits (prodBitEncoding NB permsBits)) (EvenProg.plBits Pt LB))
  (idEP : Program ((Σ a : Fin RT.letters, Fin (RT.readerCount a)) × RT.Perms × Fin M.blocks) Pt.Entry
    (prodBitEncoding EvenProg.slotBits (prodBitEncoding permsBits (finBitEncoding M.blocks))) (EvenProg.peBits Pt LB))
  (s₀ : Σ a : Fin RT.letters, Fin (RT.readerCount a)) (WG WI : ℕ) (trLabel : ℕ)

local notation "EL" => WEnvL Tb Gl R₀ H d
local notation "FRL" => WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H)))
local notation "FBL" => prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H))

/-- **The handle of a block at the label and the twist `1` at the lifts, as a program** (`tdH11`): on the frame moved
by its label at the left lift of the input of the block, a word node by the program of the word nodes, a reader, a
layer of readers and an occurrence read at its output by the programs `readP`, `selP` and `occRP`. -/
def tdH11Program (readP selP occRP : Program (EL × FRL) (Fin M.blocks → Tb.Entry) FBL (colBits Tb LB)) :
    Program (EL × FRL) (Fin M.blocks → Tb.Entry) FBL (colBits Tb LB) :=
  (tagDispatchProgram (wenvLBits Tb LB Gl R₀ H d) (wTagFrProgram Tb LB Gl R₀ d)
      (tdWordColProgram Tb LB Gl R₀ d leafP LK cupFbP capFbP Pt Rd clP trProgram gateEP idEP s₀ WG WI trLabel
        (wTagFrProgram Tb LB Gl R₀ d)) readP selP occRP).comp
    (movedFrLP T readers hreaders un hun act (wenvLBits Tb LB Gl R₀ H d) inPP mvProgram)

variable {P : DecoProgram} {D : DecoReading RT}
  {couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT}
  {carries : Fin RT.signature.coupons → Bool}
  {leaf : ∀ {u v : List (Fin RT.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr RT.signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms RT.readerCount e → RT.Perms → SelWord RT → Fin M.blocks →
      Tb.Entry}
  {letterH : Letter → RT.Perms → (decoAlg P D).Sel → Fin M.blocks → Tb.Entry}
  {cl : ℕ → Fin RT.letters} {tr : Letter → ℕ → ℕ} {gateE : Letter → ℕ → RT.Perms → Pt.LEntry}
  {idE : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) → RT.Perms → Fin M.blocks → Pt.Entry}
  {lens : List ℕ} {vals : List RT.Perms} {Ks : ℕ} {leafCol : RT.Perms → SelWord RT → Fin M.blocks → Tb.Entry}

/-- **At a word node the program of the handle at the label and the twist `1` reads the word handle at the typed datum
on the moved input** (Lemmas 14.24 and 14.37): on a base holding the tables of the program with
the transports read relative to the state (`BaseTabsS`), its context and its slot data, where the table of the
permutations of the words reads the references of the typed program (`TabReads`) and the program of the left lifts
reads the left lift of the input of the block. -/
theorem tdH11P_word {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k))
      L.K}
    (I : T.CouponImage mat) (lo₀ : Letter → Fin R₀.letters)
    (table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀))) (ws : WordProgram)
    (lo' : Letter → Fin RT.letters) (hd' : ∀ a, lo' (dualLetter a) = RT.dual (lo' a))
    (hF' : ∀ a, Forced RT laws (letterCapOf lo' hd' a)) (hr : ∀ a, RT.readerCount a ≤ d)
    {lo : ℕ → Letter → Fin RT.letters} {tp : Letter → ℕ → Fin RT.signature.coupons}
    {tin : ∀ x M, RT.signature.input (tp x M) = [lo M x, cl M]}
    {tout : ∀ x M, RT.signature.output (tp x M) = [cl (tr x M), lo M x]} {K : ℕ}
    (Or Ir : ℕ → DecoSel RT RT.Perms)
    (readP selP occRP : Program (EL × FRL) (Fin M.blocks → Tb.Entry) FBL (colBits Tb LB))
    (inProgram : CExpr R₀.signature → H) (s : CExpr R₀.signature) (hc : IsTDWordNode trLabel s) (e : EL) {q : ℕ} (v : ℕ)
    (htag : (wTagP Tb LB Gl R₀ d).run (e, EvenProg.rootAt q s) = EvenProg.rootTag s)
    (hin : inPP.run (e, EvenProg.rootAt q s) = inProgram s) (off : ℕ) (st : LiftSt H RT.Perms)
    (σ τ : DecoSel RT RT.Perms) (hτ : NoDupRef τ)
    (hmvτ : mvProgram.run (e, (st.2.1, (permLift (inProgram s) st.1, encTyped T un e.2.1.2 σ))) = encTyped T un e.2.1.2 τ)
    (hT : EvenProg.BaseTabsS (datumExpansion lo' hd' fun _ _ _ => none) lo cl tr tp tin tout P D (letterCupOf lo' hd')
      (letterCapOf lo' hd') hF' Tb couponOut carries leaf letterH lo cl tr tp tin tout Or Ir Gl K e.2.2)
    (hctx : e.2.2.1.1.1 = (P, lens, vals)) (hfits : EvenProg.DCtx.Fits (P, lens, vals) D)
    (hsl : ∀ j, e.2.2.1.1.2.1.getD j EvenProg.emptySlots = EvenProg.wordSlots Ks D (P.word j)) (hks : 1 ≤ Ks)
    (hOr : NoDupRef (Or off))
    (hG : ∀ x N, N ∈ Gl → tr x N ∈ Gl) (hlast : ∀ x, x < P.length → ∀ b, lastCur (pw (eraseDecorated P) x b) ∈ Gl)
    (hfbC : ∀ j b g h col, EvenProg.Late P j → cupFbP.run (pw (eraseDecorated P) j b, h,
        DecoSel.den P D (cupSel (j, b) g), col) =
      readCupL lo' (letterCupOf lo' hd') (decoAlg P D) Tb couponOut carries leaf letterH (pw (eraseDecorated P) j b) h
        (cupSel (j, b) g) col)
    (hfbA : ∀ j b g h col, EvenProg.Late P j → capFbP.run (pw (eraseDecorated P) j b, h,
        DecoSel.den P D (capSel (j, b) (h⁻¹ * g)), DecoSel.den P D (capSel (j, b) g), col) =
      capFallback lo' (letterCapOf lo' hd') hF' (decoAlg P D) Tb couponOut carries leaf (pw (eraseDecorated P) j b) h
        (capSel (j, b) (h⁻¹ * g)) (capSel (j, b) g) col)
    (hleafP : ∀ h s, leafP.run (h, s) = leafCol h s)
    (hleafW : ∀ h s, EvenProg.cw Tb LB (leafCol h s) ≤ LK * ((swBits (R := RT)).size s + 1))
    (hleafCol : ∀ h s, leafCol h s = fun col =>
      leaf (SymPlGH.Evaluation.Odd.Record.Expr.id (SelWord.letters s)) (1 : RT.Perms) h s col)
    (hcl : ∀ N, N ∈ Gl → clP.run N = cl N) (hcl0 : clP.run 0 = cl 0) (htrP : ∀ a N, trProgram.run (a, N) = tr a N)
    (hgate : ∀ a N h, gateEP.run (a, N, h) = gateE a N h) (hid : ∀ s t c, idEP.run (s, t, c) = idE s t c)
    (hGw : ∀ a N h, Pt.plw LB.wt (gateE a N h) ≤ WG) (hIw : ∀ s t c, Pt.pew LB.wt (idE s t c) ≤ WI) :
    (tdH11Program Tb LB Gl R₀ d T readers hreaders un hun act inPP mvProgram leafP LK cupFbP capFbP Pt Rd clP trProgram gateEP idEP s₀
      WG WI
        trLabel readP selP occRP).run (e, (0, EvenProg.rootAt q s, v, off, st, encTyped T un e.2.1.2 σ)) =
      fun col => memoHOS laws T I lo₀ table₀ ws lo' hd' hF' P D Tb couponOut carries leaf letterH cl tr trLabel hr Pt Rd
        gateE idE Or Ir s st.1 off 1 τ
        col := by
  have hmv := movedFrLP_run T readers hreaders un hun act (wenvLBits Tb LB Gl R₀ H d) inPP mvProgram e 0 (EvenProg.rootAt q
    s) v off st
    (encTyped T un e.2.1.2 σ)
  rw [hin, hmvτ] at hmv
  have hw : (wTagFrProgram Tb LB Gl R₀ d).run (e, (0, EvenProg.rootAt q s, v, off, (st.1, 1, 1), encTyped T un e.2.1.2 τ)) =
      EvenProg.rootTag s := by
    rw [wTagFrProgram_run, htag]
  have hd := tagDispatchProgram_of_word (wenvLBits Tb LB Gl R₀ H d) (wTagFrProgram Tb LB Gl R₀ d)
    (tdWordColProgram Tb LB Gl R₀ d leafP LK cupFbP capFbP Pt Rd clP trProgram gateEP idEP s₀ WG WI trLabel
      (wTagFrProgram Tb LB Gl R₀ d)) readP selP occRP
    (e, (0, EvenProg.rootAt q s, v, off, (st.1, 1, 1), encTyped T un e.2.1.2 τ))
    (by rw [hw]; exact rootTag_of_isTDWordNode hc)
  have hcol := tdWordColP_memoHOS Tb LB Gl R₀ d leafP LK cupFbP capFbP Pt Rd clP trProgram gateEP idEP s₀ WG WI trLabel T I
    lo₀ table₀ ws lo' hd' hF' hr Or Ir (wTagFrProgram Tb LB Gl R₀ d) s hc e 0 (EvenProg.rootAt q s) v off (st.1, 1, 1) st.1
    τ hτ (encTyped T un e.2.1.2 τ)
    (map_fst_encTyped T un _ _) hw hT hctx hfits hsl hks hOr hG hlast hfbC hfbA hleafP hleafW hleafCol hcl hcl0 htrP
    hgate hid hGw hIw
  simp only [tdH11Program, Program.comp_run]
  rw [hmv, hd, hcol]

/-- **The output of a block at the lifts, as a program**: an occurrence by the program of the occurrences on its frame,
any other leaf on the frame moved by its label at the left lift of the input of the block, a word node by the output
program of the word nodes, a reader, a layer of readers and an occurrence read at its output by the programs `readOP`,
`selOP` and `occROP`. -/
def tdOutBP (occTP : Program (ℕ × Option (Fin d) × H × RT.Perms × H × List (Σ a : Fin R₀.letters, Fin (readers a)))
      ((Fin M.blocks → Tb.Entry) × List (Σ a : Fin R₀.letters, Fin (readers a))) (occKeyLBits RT R₀.letters readers d)
      (prodBitEncoding (colBits Tb LB) (listBitEncoding (slotLBits R₀.letters readers)))) (mI : ℕ)
    (readOP selOP occROP : Program (EL × FRL) (List (Tok RT × (H × H))) FBL (aToksBits RT H)) :
    Program (EL × FRL) (List (Tok RT × (H × H))) FBL (aToksBits RT H) :=
  ifProgram (EvenProg.isNatProgram (wTagFrProgram Tb LB Gl R₀ d) 0) (occOutLP Tb LB Gl R₀ d T readers hreaders un hun occTP mI)
    ((tagDispatchProgram (wenvLBits Tb LB Gl R₀ H d) (wTagFrProgram Tb LB Gl R₀ d)
      (tdWordOutProgram Tb LB Gl R₀ d T un clP s₀ trLabel (wTagFrProgram Tb LB Gl R₀ d)) readOP selOP occROP).comp
      (movedFrLP T readers hreaders un hun act (wenvLBits Tb LB Gl R₀ H d) inPP mvProgram))

/-- **At a word node the output program of the blocks gives the output of the word handle at the typed datum on the
moved input** (Lemmas 14.24 and 14.37), annotated at the table of the environment: on a base holding the
tables of the program with the transports read relative to the state, its context and its slot data, where the table
of the permutations of the words reads the references of the typed program and the program of the left lifts reads the
left lift of the input of the block. -/
theorem tdOutBP_word {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k))
      L.K}
    (I : T.CouponImage mat) (lo₀ : Letter → Fin R₀.letters)
    (table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀))) (ws : WordProgram)
    (lo' : Letter → Fin RT.letters) (hd' : ∀ a, lo' (dualLetter a) = RT.dual (lo' a))
    (hF' : ∀ a, Forced RT laws (letterCapOf lo' hd' a)) (hr : ∀ a, RT.readerCount a ≤ d)
    {lo : ℕ → Letter → Fin RT.letters} {tp : Letter → ℕ → Fin RT.signature.coupons}
    {tin : ∀ x M, RT.signature.input (tp x M) = [lo M x, cl M]}
    {tout : ∀ x M, RT.signature.output (tp x M) = [cl (tr x M), lo M x]} {K : ℕ}
    (Or Ir : ℕ → DecoSel RT RT.Perms)
    (occTP : Program (ℕ × Option (Fin d) × H × RT.Perms × H × List (Σ a : Fin R₀.letters, Fin (readers a)))
      ((Fin M.blocks → Tb.Entry) × List (Σ a : Fin R₀.letters, Fin (readers a))) (occKeyLBits RT R₀.letters readers d)
      (prodBitEncoding (colBits Tb LB) (listBitEncoding (slotLBits R₀.letters readers)))) (mI : ℕ)
    (readOP selOP occROP : Program (EL × FRL) (List (Tok RT × (H × H))) FBL (aToksBits RT H))
    (inProgram : CExpr R₀.signature → H) (s : CExpr R₀.signature) (hc : IsTDWordNode trLabel s) (e : EL) {q : ℕ} (v : ℕ)
    (htag : (wTagP Tb LB Gl R₀ d).run (e, EvenProg.rootAt q s) = EvenProg.rootTag s)
    (hin : inPP.run (e, EvenProg.rootAt q s) = inProgram s) (off : ℕ) (st : LiftSt H RT.Perms)
    (σ τ : DecoSel RT RT.Perms) (hτ : NoDupRef τ)
    (hmvτ : mvProgram.run (e, (st.2.1, (permLift (inProgram s) st.1, encTyped T un e.2.1.2 σ))) = encTyped T un e.2.1.2 τ)
    (hT : EvenProg.BaseTabsS (datumExpansion lo' hd' fun _ _ _ => none) lo cl tr tp tin tout P D (letterCupOf lo' hd')
      (letterCapOf lo' hd') hF' Tb couponOut carries leaf letterH lo cl tr tp tin tout Or Ir Gl K e.2.2)
    (hctx : e.2.2.1.1.1 = (P, lens, vals)) (hfits : EvenProg.DCtx.Fits (P, lens, vals) D)
    (hsl : ∀ j, e.2.2.1.1.2.1.getD j EvenProg.emptySlots = EvenProg.wordSlots Ks D (P.word j)) (hks : 1 ≤ Ks)
    (hOr : NoDupRef (Or off))
    (hG : ∀ x N, N ∈ Gl → tr x N ∈ Gl) (hlast : ∀ x, x < P.length → ∀ b, lastCur (pw (eraseDecorated P) x b) ∈ Gl)
    (hcl : ∀ N, N ∈ Gl → clP.run N = cl N) (hcl0 : clP.run 0 = cl 0) :
    (tdOutBP Tb LB Gl R₀ d T readers hreaders un hun act inPP mvProgram clP s₀ trLabel occTP mI readOP selOP occROP).run
        (e, (0, EvenProg.rootAt q s, v, off, st, encTyped T un e.2.1.2 σ)) =
      encTyped T un e.2.1.2 (memoHoutS (R₀ := R₀) laws T I lo₀ table₀ ws P D couponOut cl tr trLabel hr Or Ir s st.1 off
        τ) := by
  have h0 : EvenProg.rootTag s ≠ 0 := by
    rcases rootTag_of_isTDWordNode hc with h | h | h | h <;> rw [h] <;> decide
  have hrl : e.2.2.1.2.length = P.length := by
    rw [hT.rests]
    exact EvenProg.length_restTabsUpToS ..
  have hmv := movedFrLP_run T readers hreaders un hun act (wenvLBits Tb LB Gl R₀ H d) inPP mvProgram e 0 (EvenProg.rootAt q
    s) v off st
    (encTyped T un e.2.1.2 σ)
  rw [hin, hmvτ] at hmv
  have hw : (wTagFrProgram Tb LB Gl R₀ d).run (e, (0, EvenProg.rootAt q s, v, off, (st.1, 1, 1), encTyped T un e.2.1.2 τ)) =
      EvenProg.rootTag s := by
    rw [wTagFrProgram_run, htag]
  have hd := tagDispatchProgram_of_word (wenvLBits Tb LB Gl R₀ H d) (wTagFrProgram Tb LB Gl R₀ d)
    (tdWordOutProgram Tb LB Gl R₀ d T un clP s₀ trLabel (wTagFrProgram Tb LB Gl R₀ d)) readOP selOP occROP
    (e, (0, EvenProg.rootAt q s, v, off, (st.1, 1, 1), encTyped T un e.2.1.2 τ))
    (by rw [hw]; exact rootTag_of_isTDWordNode hc)
  have hout := tdWordOutP_memoHoutS (couponOut := couponOut) Tb LB Gl R₀ d T un clP s₀ trLabel I lo₀ table₀ ws hr Or Ir
    (wTagFrProgram Tb LB Gl R₀ d) s hc e 0 (EvenProg.rootAt q s) v off (st.1, 1, 1) rfl st.1 τ
    hτ hw hctx hfits hsl hks hrl hT.nodes
    (hT.turns off) (hT.inputs off) hOr hG hlast hcl hcl0
  have ht0 : (wTagFrProgram Tb LB Gl R₀ d).run (e, (0, EvenProg.rootAt q s, v, off, st, encTyped T un e.2.1.2 σ)) ≠ 0 := by
    rw [wTagFrProgram_run, htag]
    exact h0
  simp only [tdOutBP, ifProgram_run, EvenProg.isNatProgram_run, ht0, decide_false, Bool.false_eq_true, ↓reduceIte,
    Program.comp_run]
  rw [hmv, hd, hout]

/-- **The output of a word node at the lifts with the table entries read by `tabOP` and the inputs retyped by `rtP`**:
a table entry by the program `tabOP`, an identity, a read cup and a read cap by the output program of the word nodes on
the frame retyped by `rtP` (Lemma 13.25). -/
def tabWordOutPR (rtP : Program (EL × FRL) (EL × FRL) FBL FBL)
    (tabOP : Program (EL × FRL) (List (Tok RT × (H × H))) FBL (aToksBits RT H))
    (tagP : Program (EL × FRL) ℕ FBL NB) : Program (EL × FRL) (List (Tok RT × (H × H))) FBL (aToksBits RT H) :=
  ifProgram (EvenProg.isNatProgram tagP 2) tabOP ((tdWordOutProgram Tb LB Gl R₀ d T un clP s₀ trLabel tagP).comp rtP)

/-- **The output of a leaf of the output-only walk at the lifts with the table entries read by `tabOP` and the inputs of
the other word nodes retyped by `rtP`, as a program**: on the frame at the twist `1`, an occurrence by the program of
the occurrences, a table entry by `tabOP`, any other word node by the output program of the word nodes on the frame
retyped by `rtP`, a reader, a layer of readers and an occurrence read at its output by the programs `readOP`, `selOP`
and `occROP`. -/
def tdOutOBPKR (rtP : Program (EL × FRL) (EL × FRL) FBL FBL)
    (tabOP : Program (EL × FRL) (List (Tok RT × (H × H))) FBL (aToksBits RT H))
    (occTP : Program (ℕ × Option (Fin d) × H × RT.Perms × H × List (Σ a : Fin R₀.letters, Fin (readers a)))
      ((Fin M.blocks → Tb.Entry) × List (Σ a : Fin R₀.letters, Fin (readers a))) (occKeyLBits RT R₀.letters readers d)
      (prodBitEncoding (colBits Tb LB) (listBitEncoding (slotLBits R₀.letters readers)))) (mI : ℕ)
    (readOP selOP occROP : Program (EL × FRL) (List (Tok RT × (H × H))) FBL (aToksBits RT H)) :
    Program (EL × FRL) (List (Tok RT × (H × H))) FBL (aToksBits RT H) :=
  (ifProgram (EvenProg.isNatProgram (wTagFrProgram Tb LB Gl R₀ d) 0) (occOutLP Tb LB Gl R₀ d T readers hreaders un hun occTP mI)
    (tagDispatchProgram (wenvLBits Tb LB Gl R₀ H d) (wTagFrProgram Tb LB Gl R₀ d)
      (tabWordOutPR Tb LB Gl R₀ d T un clP s₀ trLabel rtP tabOP (wTagFrProgram Tb LB Gl R₀ d)) readOP selOP occROP)).comp
    (twistOneFrLP Tb LB Gl R₀ d)

/-- **The output of a leaf of the output-only walk at the lifts with the table entries read by `tabOP`, as a program**,
on the input as it stands: the program with the identity on the frame. -/
def tdOutOBPK (tabOP : Program (EL × FRL) (List (Tok RT × (H × H))) FBL (aToksBits RT H))
    (occTP : Program (ℕ × Option (Fin d) × H × RT.Perms × H × List (Σ a : Fin R₀.letters, Fin (readers a)))
      ((Fin M.blocks → Tb.Entry) × List (Σ a : Fin R₀.letters, Fin (readers a))) (occKeyLBits RT R₀.letters readers d)
      (prodBitEncoding (colBits Tb LB) (listBitEncoding (slotLBits R₀.letters readers)))) (mI : ℕ)
    (readOP selOP occROP : Program (EL × FRL) (List (Tok RT × (H × H))) FBL (aToksBits RT H)) :
    Program (EL × FRL) (List (Tok RT × (H × H))) FBL (aToksBits RT H) :=
  tdOutOBPKR Tb LB Gl R₀ d T readers hreaders un hun clP s₀ trLabel (Program.identity FBL) tabOP occTP mI readOP selOP
    occROP

/-- **The output of a leaf of the output-only walk at the lifts, as a program**: on the frame at the twist `1`, an
occurrence by the program of the occurrences, a word node by the output program of the word nodes, a reader, a layer of
readers and an occurrence read at its output by the programs `readOP`, `selOP` and `occROP`. -/
def tdOutOBP (occTP : Program (ℕ × Option (Fin d) × H × RT.Perms × H × List (Σ a : Fin R₀.letters, Fin (readers a)))
      ((Fin M.blocks → Tb.Entry) × List (Σ a : Fin R₀.letters, Fin (readers a))) (occKeyLBits RT R₀.letters readers d)
      (prodBitEncoding (colBits Tb LB) (listBitEncoding (slotLBits R₀.letters readers)))) (mI : ℕ)
    (readOP selOP occROP : Program (EL × FRL) (List (Tok RT × (H × H))) FBL (aToksBits RT H)) :
    Program (EL × FRL) (List (Tok RT × (H × H))) FBL (aToksBits RT H) :=
  tdOutOBPK Tb LB Gl R₀ d T readers hreaders un hun clP s₀ trLabel
    (tdWordOutProgram Tb LB Gl R₀ d T un clP s₀ trLabel (wTagFrProgram Tb LB Gl R₀ d)) occTP mI readOP selOP occROP

/-- **At a table entry the output program of the output-only walk with the table entries read by `tabOP` is `tabOP`**
on the frame at the twist `1`, whatever the program `rtP` retyping the inputs of the other word nodes. -/
theorem tdOutOBPKR_table (rtP : Program (EL × FRL) (EL × FRL) FBL FBL)
    (tabOP : Program (EL × FRL) (List (Tok RT × (H × H))) FBL (aToksBits RT H))
    (occTP : Program (ℕ × Option (Fin d) × H × RT.Perms × H × List (Σ a : Fin R₀.letters, Fin (readers a)))
      ((Fin M.blocks → Tb.Entry) × List (Σ a : Fin R₀.letters, Fin (readers a))) (occKeyLBits RT R₀.letters readers d)
      (prodBitEncoding (colBits Tb LB) (listBitEncoding (slotLBits R₀.letters readers)))) (mI : ℕ)
    (readOP selOP occROP : Program (EL × FRL) (List (Tok RT × (H × H))) FBL (aToksBits RT H)) (e : EL) (t p yv off : ℕ)
    (st : LiftSt H RT.Perms) (xs : List (Tok RT × (H × H))) (htag : (wTagP Tb LB Gl R₀ d).run (e, p) = 2) :
    (tdOutOBPKR Tb LB Gl R₀ d T readers hreaders un hun clP s₀ trLabel rtP tabOP occTP mI readOP selOP occROP).run
        (e, (t, p, yv, off, st, xs)) = tabOP.run (e, (t, p, yv, off, (st.1, 1, st.2.2), xs)) := by
  have hd := tagDispatchProgram_of_word (wenvLBits Tb LB Gl R₀ H d) (wTagFrProgram Tb LB Gl R₀ d)
    (tabWordOutPR Tb LB Gl R₀ d T un clP s₀ trLabel rtP tabOP (wTagFrProgram Tb LB Gl R₀ d)) readOP selOP occROP
    (e, (t, p, yv, off, (st.1, 1, st.2.2), xs)) (by rw [wTagFrProgram_run, htag]; exact Or.inl rfl)
  simp only [tdOutOBPKR, Program.comp_run, twistOneFrLP_run, ifProgram_run, EvenProg.isNatProgram_run, wTagFrProgram_run, htag,
    show decide ((2 : ℕ) = 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  rw [hd]
  simp only [tabWordOutPR, ifProgram_run, EvenProg.isNatProgram_run, wTagFrProgram_run, htag, decide_true, ↓reduceIte]

/-- **At an identity, a read cup and a read cap the output program of the output-only walk with the table entries read
by `tabOP` and the inputs retyped by `rtP` gives the output of the word handle at the typed datum on the retyped
input** (Lemmas 14.24 and 14.37), annotated at the table of the environment, where `rtP` replaces the annotated
tokens
of the input on the frame by those of the term `τ'`. -/
theorem tdOutOBPKR_word
    {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
    (I : T.CouponImage mat) (lo₀ : Letter → Fin R₀.letters)
    (table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀))) (ws : WordProgram)
    (lo' : Letter → Fin RT.letters) (hd' : ∀ a, lo' (dualLetter a) = RT.dual (lo' a))
    (hF' : ∀ a, Forced RT laws (letterCapOf lo' hd' a)) (hr : ∀ a, RT.readerCount a ≤ d)
    {lo : ℕ → Letter → Fin RT.letters} {tp : Letter → ℕ → Fin RT.signature.coupons}
    {tin : ∀ x M, RT.signature.input (tp x M) = [lo M x, cl M]}
    {tout : ∀ x M, RT.signature.output (tp x M) = [cl (tr x M), lo M x]} {K : ℕ}
    (Or Ir : ℕ → DecoSel RT RT.Perms)
    (rtP : Program (EL × FRL) (EL × FRL) FBL FBL)
    (tabOP : Program (EL × FRL) (List (Tok RT × (H × H))) FBL (aToksBits RT H))
    (occTP : Program (ℕ × Option (Fin d) × H × RT.Perms × H × List (Σ a : Fin R₀.letters, Fin (readers a)))
      ((Fin M.blocks → Tb.Entry) × List (Σ a : Fin R₀.letters, Fin (readers a))) (occKeyLBits RT R₀.letters readers d)
      (prodBitEncoding (colBits Tb LB) (listBitEncoding (slotLBits R₀.letters readers)))) (mI : ℕ)
    (readOP selOP occROP : Program (EL × FRL) (List (Tok RT × (H × H))) FBL (aToksBits RT H))
    (s : CExpr R₀.signature) (hc : IsTDWordNode trLabel s) (hnt : ∀ l a b, s ≠ .table l a b) (e : EL) {q : ℕ} (v : ℕ)
    (htag : (wTagP Tb LB Gl R₀ d).run (e, EvenProg.rootAt q s) = EvenProg.rootTag s) (off : ℕ)
    (st : LiftSt H RT.Perms) (τ τ' : DecoSel RT RT.Perms) (hτ' : NoDupRef τ')
    (hrt : rtP.run (e, (5, EvenProg.rootAt q s, v, off, (st.1, 1, st.2.2), encTyped T un e.2.1.2 τ)) =
      (e, (5, EvenProg.rootAt q s, v, off, (st.1, 1, st.2.2), encTyped T un e.2.1.2 τ')))
    (hT : EvenProg.BaseTabsS (datumExpansion lo' hd' fun _ _ _ => none) lo cl tr tp tin tout P D (letterCupOf lo' hd')
      (letterCapOf lo' hd') hF' Tb couponOut carries leaf letterH lo cl tr tp tin tout Or Ir Gl K e.2.2)
    (hctx : e.2.2.1.1.1 = (P, lens, vals)) (hfits : EvenProg.DCtx.Fits (P, lens, vals) D)
    (hsl : ∀ j, e.2.2.1.1.2.1.getD j EvenProg.emptySlots = EvenProg.wordSlots Ks D (P.word j)) (hks : 1 ≤ Ks)
    (hOr : NoDupRef (Or off))
    (hG : ∀ x N, N ∈ Gl → tr x N ∈ Gl) (hlast : ∀ x, x < P.length → ∀ b, lastCur (pw (eraseDecorated P) x b) ∈ Gl)
    (hcl : ∀ N, N ∈ Gl → clP.run N = cl N) (hcl0 : clP.run 0 = cl 0) :
    (tdOutOBPKR Tb LB Gl R₀ d T readers hreaders un hun clP s₀ trLabel rtP tabOP occTP mI readOP selOP occROP).run
        (e, (5, EvenProg.rootAt q s, v, off, st, encTyped T un e.2.1.2 τ)) =
      encTyped T un e.2.1.2 (memoHoutS (R₀ := R₀) laws T I lo₀ table₀ ws P D couponOut cl tr trLabel hr Or Ir s st.1 off
        τ') := by
  have h0 : EvenProg.rootTag s ≠ 0 := by
    rcases rootTag_of_isTDWordNode hc with h | h | h | h <;> rw [h] <;> decide
  have h2 : EvenProg.rootTag s ≠ 2 := by
    cases s with
    | table l a b => exact absurd rfl (hnt l a b)
    | identity _ => exact fun h => by simp [EvenProg.rootTag] at h
    | cup _ => exact fun h => by simp [EvenProg.rootTag] at h
    | cap _ => exact fun h => by simp [EvenProg.rootTag] at h
    | occ _ => exact hc.elim
    | read _ => exact hc.elim
    | select _ => exact hc.elim
    | comp _ _ => exact hc.elim
    | tensor _ _ => exact hc.elim
  have hrl : e.2.2.1.2.length = P.length := by
    rw [hT.rests]
    exact EvenProg.length_restTabsUpToS ..
  have hw : (wTagFrProgram Tb LB Gl R₀ d).run (e, (5, EvenProg.rootAt q s, v, off, (st.1, 1, st.2.2),
      encTyped T un e.2.1.2 τ)) = EvenProg.rootTag s := by
    rw [wTagFrProgram_run, htag]
  have hd := tagDispatchProgram_of_word (wenvLBits Tb LB Gl R₀ H d) (wTagFrProgram Tb LB Gl R₀ d)
    (tabWordOutPR Tb LB Gl R₀ d T un clP s₀ trLabel rtP tabOP (wTagFrProgram Tb LB Gl R₀ d)) readOP selOP occROP
    (e, (5, EvenProg.rootAt q s, v, off, (st.1, 1, st.2.2), encTyped T un e.2.1.2 τ))
    (by rw [hw]; exact rootTag_of_isTDWordNode hc)
  have hw' : (wTagFrProgram Tb LB Gl R₀ d).run (e, (5, EvenProg.rootAt q s, v, off, (st.1, 1, st.2.2),
      encTyped T un e.2.1.2 τ')) = EvenProg.rootTag s := by
    rw [wTagFrProgram_run, htag]
  have hout := tdWordOutP_memoHoutS (couponOut := couponOut) Tb LB Gl R₀ d T un clP s₀ trLabel I lo₀ table₀ ws hr Or Ir
    (wTagFrProgram Tb LB Gl R₀ d) s hc e 5 (EvenProg.rootAt q s) v off (st.1, 1, st.2.2) rfl st.1 τ' hτ' hw' hctx hfits hsl
    hks hrl hT.nodes (hT.turns off) (hT.inputs off) hOr hG hlast hcl hcl0
  have ht0 : (wTagFrProgram Tb LB Gl R₀ d).run (e, (5, EvenProg.rootAt q s, v, off, (st.1, 1, st.2.2),
      encTyped T un e.2.1.2 τ)) ≠ 0 := by
    rw [hw]
    exact h0
  simp only [tdOutOBPKR, Program.comp_run, twistOneFrLP_run, ifProgram_run, EvenProg.isNatProgram_run, ht0, decide_false,
    Bool.false_eq_true, ↓reduceIte]
  rw [hd]
  simp only [tabWordOutPR, ifProgram_run, EvenProg.isNatProgram_run, hw, h2, decide_false, Bool.false_eq_true, ↓reduceIte,
    Program.comp_run]
  rw [hrt]
  exact hout

end Blocks

end SymPlGH.Record.Direct
