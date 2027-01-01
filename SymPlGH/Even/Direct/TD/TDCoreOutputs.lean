module

public import SymPlGH.Even.Direct.TD.TDStripOutputs

/-!
# The program of the outputs of the island core entries

Lemma 14.37, at the lifts of the letters (Lemmas 14.24 and 14.37). The output-only walk of the
program of an entry reads the table entries of the island cores by a program of
their outputs. It reads the label of the table entry off its token (`wNumFrProgram`) and dispatches (`tabOPK`): a transport
by the output program of the word nodes, a strip by a program `stripOP`, every other table entry (a closure, local or
leaf coupon) by a program `kfOP`. When `stripOP` computes the output of the typed image of a strip entry kept on its
oracle value and `kfOP` the output of the typed image of the other entries, at the frames of the output-only walk at
table entries other than transports, the dispatch computes the outputs of the table entries under the output handle
with the strips on their oracle values (`tabOPK_tabO`): this is the hypothesis `htabO` of `tdEntryP_run_tdK`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tok WEnvL wenvLBits WFrame wgFrBits LiftSt liftStBits NoDupRef
  SubAt yseg)

section Dispatch

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (d : ℕ) {H : Type} [Group H] [Fintype H] [DecidableEq H]
  (T : LiftedLetters RT R₀.letters H) (un : Fin RT.letters → Fin R₀.letters)
  (clP : Program ℕ (Fin RT.letters) NB (finBitEncoding RT.letters))
  (s₀ : Σ a : Fin RT.letters, Fin (RT.readerCount a)) (trLabel : ℕ)

local notation "EL" => WEnvL Tb Gl R₀ H d
local notation "FRL" => WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H)))
local notation "FBL" => prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H))

/-- **The number of the token at a position** of the environment at the lifts: the label at a table entry. -/
def wNumProgram : Program (EL × ℕ) ℕ (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB) NB :=
  (projectFirst NB _).comp ((projectSecond NB _).comp
    (EvenProg.elTokAt Tb LB Gl R₀ H d (EvenProg.elPosProgram Tb LB Gl R₀ H d)))

/-- The number of the token at the position of a frame. -/
def wNumFrProgram : Program (EL × FRL) ℕ FBL NB :=
  (wNumProgram Tb LB Gl R₀ d).comp ((projectFirst _ _).fanout ((projectFirst NB _).comp ((projectSecond NB _).comp
    (projectSecond _ _))))

omit [Group H] in
/-- Running the program `wNumFrProgram Tb LB Gl R₀ d` on `(e, (t, p, yv, off, st, xs))` returns
`(EvenProg.tokAt e.1.1.1 p).2.1`. -/
@[simp] theorem wNumFrProgram_run (e : EL) (t p yv off : ℕ) (st : LiftSt H RT.Perms) (xs : List (Tok RT × (H × H))) :
    (wNumFrProgram Tb LB Gl R₀ d).run (e, (t, p, yv, off, st, xs)) = (EvenProg.tokAt e.1.1.1 p).2.1 := by
  simp only [wNumFrProgram, wNumProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    EvenProg.elTokAt_run, EvenProg.elPosProgram_run]

/-- **The output of a table entry of the output-only walk at the lifts, as a program** (Lemma 14.37): by the
label of its token, a transport by the output program of the word nodes, a strip label (`stripLP`) by `stripOP`, and
every other label by `kfOP`. -/
def tabOPK (stripLP : Program ℕ Bool NB BB)
    (stripOP kfOP : Program (EL × FRL) (List (Tok RT × (H × H))) FBL (aToksBits RT H)) :
    Program (EL × FRL) (List (Tok RT × (H × H))) FBL (aToksBits RT H) :=
  ifProgram (EvenProg.isNatProgram (wNumFrProgram Tb LB Gl R₀ d) trLabel)
    (tdWordOutProgram Tb LB Gl R₀ d T un clP s₀ trLabel (wTagFrProgram Tb LB Gl R₀ d))
    (ifProgram (stripLP.comp (wNumFrProgram Tb LB Gl R₀ d)) stripOP kfOP)

/-- At a label other than the transport the dispatch reads a strip label by `stripOP` and any other by `kfOP`. -/
theorem tabOPK_run_of_ne (stripLP : Program ℕ Bool NB BB)
    (stripOP kfOP : Program (EL × FRL) (List (Tok RT × (H × H))) FBL (aToksBits RT H)) (x : EL × FRL) {l : ℕ}
    (hl : (wNumFrProgram Tb LB Gl R₀ d).run x = l) (hne : l ≠ trLabel) :
    (tabOPK Tb LB Gl R₀ d T un clP s₀ trLabel stripLP stripOP kfOP).run x =
      if stripLP.run l = true then stripOP.run x else kfOP.run x := by
  simp only [tabOPK, ifProgram_run, EvenProg.isNatProgram_run, Program.comp_run, hl, hne, decide_false, Bool.false_eq_true,
    ↓reduceIte]

end Dispatch

/-! ## The outputs of the table entries of the island cores -/

section Outputs

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (d : ℕ) {H : Type} [Group H] [Fintype H] [DecidableEq H]
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
  (un : Fin RT.letters → Fin R₀.letters) (hun : ∀ x, RT.readerCount x = readers (un x))
  (act : H → RT.Perms → RT.Perms) (PT : DecoProgram) (DT : DecoReading RT) (hunlo : ∀ l a, un (T.lo l a) = a)
  (hS : T.ActsOnSorts readers hreaders act)
  (hcons : ∀ (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den PT DT (.ref a m b)) =
    T.word ((SelWord.letters (DecoSel.den PT DT (.ref a m b))).map un) (refLift T un PT DT a b))
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (lo₀ : Letter → Fin R₀.letters)
  (table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀))) (ws : WordProgram)
  (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT) (cl : ℕ → Fin RT.letters)
  (tr : Letter → ℕ → ℕ) (trLabel : ℕ) (hr : ∀ a, RT.readerCount a ≤ d)
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel readers → TSel readers) (code : RT.Perms ↪ Fin d)
  (clP : Program ℕ (Fin RT.letters) NB (finBitEncoding RT.letters))
  (s₀ : Σ a : Fin RT.letters, Fin (RT.readerCount a))

local notation "AL" => liftSelTyped T readers hreaders un hun act PT DT hunlo hS hcons
local notation "EL" => WEnvL Tb Gl R₀ H d
local notation "FRL" => WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H)))
local notation "FBL" => prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H))

omit [Group H] in
/-- The label read at the root of a table entry of the expression of the environment is its label. -/
theorem wNumFrProgram_table {c : CExpr R₀.signature} (e : EL) (hc : e.1.1.1 = c.tokens) {l : ℕ} {a b : ℕ × Bool}
    {q v : ℕ} (hs : SubAt c 0 0 (.table l a b) q v) (t yv off : ℕ) (st : LiftSt H RT.Perms)
    (xs : List (Tok RT × (H × H))) :
    (wNumFrProgram Tb LB Gl R₀ d).run (e, (t, EvenProg.rootAt q (CExpr.table (S := R₀.signature) l a b), yv, off, st,
      xs)) = l := by
  rw [wNumFrProgram_run, hc, EvenProg.tokAt_root_eq hs]
  rfl

/-- **The dispatch computes the outputs of the table entries of the island cores** (Lemma 14.37) under the
output handle with the strips on their oracle values, at the frames of the output-only walk at the table entries of the
expression of the environment where the condition `C'` holds, when `C'` holds at no transport, `stripLP` reads the
strip labels, `stripOP` computes the output of the typed image of a strip entry kept on its oracle value and `kfOP`
the output of the typed image of every other entry, on oracle values without slots of a duplication. -/
theorem tabOPK_tabO (stripL : ℕ → Bool) (Or Ir : ℕ → DecoSel RT RT.Perms) (hO : ∀ off, NoDupRef (Or off))
    (inProgram outP : CExpr R₀.signature → H) (stripLP : Program ℕ Bool NB BB) (hstripLP : ∀ l, stripLP.run l = stripL l)
    (stripOP kfOP : Program (EL × FRL) (List (Tok RT × (H × H))) FBL (aToksBits RT H)) (c : CExpr R₀.signature)
    (e : EL) (hc : e.1.1.1 = c.tokens) (y : List (Fin d))
    (C' : CExpr R₀.signature → List (Fin d) → ℕ → H → (AL).Sel → Prop)
    (hnt : ∀ l a b q v, SubAt c 0 0 (.table l a b) q v → ∀ off (ρ : H) (τ : (AL).Sel),
      C' (.table l a b) (yseg y v (CExpr.table (S := R₀.signature) l a b)) off ρ τ → l ≠ trLabel)
    (hstripO : ∀ l a b q v, SubAt c 0 0 (.table l a b) q v → ∀ off (ρ : H) (t : H) (τ : (AL).Sel),
      C' (.table l a b) (yseg y v (CExpr.table (S := R₀.signature) l a b)) off ρ τ → stripL l = true →
        stripOP.run (e, (5, EvenProg.rootAt q (CExpr.table (S := R₀.signature) l a b), v, off, (ρ, 1, t),
            encTyped T un e.2.1.2 τ.1)) =
          encTyped T un e.2.1.2 (kfOutST laws T PT DT I lo₀ table₀ couponOut l (portWordAt ws a) (portWordAt ws b) ρ
            (selTurns hr (DecoSel.den PT DT (Or off))) (Or off) τ.1))
    (hkfO : ∀ l a b q v, SubAt c 0 0 (.table l a b) q v → ∀ off (ρ : H) (t : H) (τ : (AL).Sel),
      C' (.table l a b) (yseg y v (CExpr.table (S := R₀.signature) l a b)) off ρ τ → stripL l = false →
        kfOP.run (e, (5, EvenProg.rootAt q (CExpr.table (S := R₀.signature) l a b), v, off, (ρ, 1, t),
            encTyped T un e.2.1.2 τ.1)) =
          encTyped T un e.2.1.2 (kfOutT laws T I lo₀ table₀ PT DT couponOut l (portWordAt ws a) (portWordAt ws b) ρ
            (selTurns hr (DecoSel.den PT DT (Or off))) τ.1)) :
    ∀ l a b q v, SubAt c 0 0 (.table l a b) q v → ∀ off (ρ : H) (t : H) (τ : (AL).Sel),
      C' (.table l a b) (yseg y v (CExpr.table (S := R₀.signature) l a b)) off ρ τ →
        (tabOPK Tb LB Gl R₀ d T un clP s₀ trLabel stripLP stripOP kfOP).run
            (e, (5, EvenProg.rootAt q (CExpr.table (S := R₀.signature) l a b), v, off, (ρ, 1, t),
              encTyped T un e.2.1.2 τ.1)) =
          encTyped T un e.2.1.2 (outOL code act inProgram outP ws (AL)
            (tdHoutLS T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr trLabel hr
              (laws := laws) couponOutL code stripL Or Ir) (.table l a b)
            (yseg y v (CExpr.table (S := R₀.signature) l a b)) off ρ τ).1 := by
  intro l a b q v hs off ρ t τ hC
  have hne := hnt l a b q v hs off ρ τ hC
  rw [tabOPK_run_of_ne Tb LB Gl R₀ d T un clP s₀ trLabel stripLP stripOP kfOP _
    (wNumFrProgram_table Tb LB Gl d e hc hs 5 v off (ρ, 1, t) _) hne, hstripLP]
  show _ = encTyped T un e.2.1.2 (tdHoutLS T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut
    cl tr trLabel hr (laws := laws) couponOutL code stripL Or Ir (.table l a b)
    (yseg y v (CExpr.table (S := R₀.signature) l a b)) off ρ τ).1
  cases hst : stripL l with
  | true =>
      rw [ite_eq_left rfl, hstripO l a b q v hs off ρ t τ hC hst,
        tdHoutLS_strip T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr trLabel hr
          (laws := laws) couponOutL code stripL Or Ir hO hne hst a b _ off ρ τ]
  | false =>
      rw [ite_eq_right Bool.false_ne_true, hkfO l a b q v hs off ρ t τ hC hst,
        tdHoutLS_of_not T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr trLabel hr
          (laws := laws) couponOutL code stripL Or Ir (by simp [isStripT, hst]) _ off ρ τ,
        tdHoutL_word T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr trLabel hr
          (laws := laws) couponOutL code Or Ir hO (c := CExpr.table l a b) trivial _ off ρ τ]
      congr 1
      change _ = (if l = trLabel then _ else _ : (decoAlg PT DT).Sel)
      rw [ite_eq_right hne]

end Outputs

end SymPlGH.Record.Direct
