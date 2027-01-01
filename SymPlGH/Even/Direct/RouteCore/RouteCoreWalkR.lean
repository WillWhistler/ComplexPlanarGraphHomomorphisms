module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreHandlesP
public import SymPlGH.Even.Direct.TD.TDEntryRunCores

/-!
# The walk at the lifts with the inputs of the leaves retyped

Lemma 14.37, at the typed datum (Section 14). The program of an entry at the typed datum
reads the identities, read cups and read caps of the output-only walk on their inputs retyped at their right lifts by
a program on the frame (`rtFrProgram`): the annotated tokens of the input of the frame retyped at the right lift of its state
(`rtAToksProgram`). These are the premises of `tdEntryP_run_tdKR` at the handle at the lifts of the nodes (`tdHoutLR`) with
the retyping `rtR`:

* `rtFrProgram_encTyped`: at the typed decorated program, on a table reading the references, the program on the frame turns
  the annotated tokens of an input into those of its retyping (`hrtP`);
* `tdHoutLR_of_word`: at an identity, a read cup and a read cap the handle is `tdHoutL` on the retyped input
  (`hHoutW`);
* `ntok_tdHoutLR_le`: the handle adds at most `Ω + 6 |P| + 3` tokens, the retyping keeping the number of tokens
  (`ntok_retypeRef`) (`hntok`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tok WEnvL wenvLBits WFrame wgFrBits LiftSt liftStBits
  NoDupRef ntok)

section Frame

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (d : ℕ) {H : Type} [Group H] [Fintype H] [DecidableEq H]
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
  (un : Fin RT.letters → Fin R₀.letters) (hun : ∀ x, RT.readerCount x = readers (un x))
  (act : H → RT.Perms → RT.Perms)

local notation "EL" => WEnvL Tb Gl R₀ H d
local notation "FRL" => WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H)))
local notation "FBL" => prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H))

/-- **The frame with its input retyped at the right lift of its state**, as a program: the annotated tokens of the
input of the frame retyped at the right lift (`rtAToksProgram`), with the lengths of the nodes of the context of the base of
the environment, the rest kept. -/
def rtFrProgram : Program (EL × FRL) (EL × FRL) FBL FBL :=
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
  let st : Program _ (LiftSt H RT.Perms) FBL (liftStBits RT H) := (projectFirst _ _).comp sx
  let ρ : Program _ H FBL (liftBits H) := (projectFirst _ _).comp st
  let xs : Program _ (List (Tok RT × (H × H))) FBL (aToksBits RT H) := (projectSecond _ _).comp sx
  let base : Program _ (EvenProg.TDBase Tb Gl) FBL (EvenProg.tdBaseBits Tb LB Gl) :=
    (EvenProg.elBaseProgram Tb LB Gl R₀ H d).comp e
  let ctx : Program _ (EvenProg.DCtx RT) FBL (EvenProg.dctxBits RT) :=
    (projectFirst (EvenProg.dctxBits RT) _).comp ((projectFirst (EvenProg.rctxBits Tb LB) _).comp
      ((projectFirst _ (prodBitEncoding CompileProg.wIsB (prodBitEncoding (EvenProg.otabBits RT)
        (EvenProg.otabBits RT)))).comp base))
  let lens : Program _ (List ℕ) FBL (listBitEncoding NB) := (projectFirst _ _).comp ((projectSecond _ _).comp ctx)
  e.fanout (t.fanout (p.fanout (yv.fanout (off.fanout (st.fanout
    ((rtAToksProgram T readers hreaders un hun act).comp ((ρ.fanout lens).fanout xs)))))))

theorem rtFrProgram_run (e : EL) (t p yv off : ℕ) (st : LiftSt H RT.Perms) (xs : List (Tok RT × (H × H))) :
    (rtFrProgram Tb LB Gl R₀ d T readers hreaders un hun act).run (e, (t, p, yv, off, st, xs)) =
      (e, (t, p, yv, off, st, rtAToks T readers hreaders un hun act e.2.2.1.1.1.2.1 st.1 xs)) := by
  simp only [rtFrProgram, Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run, rtAToksProgram_run,
    EvenProg.elBaseProgram_run]

end Frame

section Typed

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) {d : ℕ} {H : Type} [Group H] [Fintype H] [DecidableEq H]
  {T : LiftedLetters RT R₀.letters H} (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {act : H → RT.Perms → RT.Perms}
  {readers : Fin R₀.letters → ℕ} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a}
  (P : DecoProgram) (D₀ : DecoReading R₀) (untyped : Fin RT.letters → Fin R₀.letters)
  (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a) (vals : ℕ → RT.Perms) (κ : ℕ → H)
  (hun : ∀ x, RT.readerCount x = readers (untyped x)) (hunlo : ∀ l a, untyped (T.lo l a) = a)
  (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
  (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)

local notation "PT" => typedDecoProgram T lo tl P
set_option quotPrecheck false in
local notation "DT" => tdReading D₀ loT untyped hcount vals P act κ

include hunlo hlo hdual hmate in
/-- **The program on the frame retypes the annotated tokens of an input** (`hrtP` of `tdEntryP_run_tdKR`): at the
typed decorated program, on a table of the environment reading the references, the frame with the annotated tokens
of an input is the frame with those of the input retyped at the right lift of its state (`rtAToks_encTyped`). -/
theorem rtFrProgram_encTyped (hS : T.ActsOnSorts readers hreaders act)
    (hcons : ∀ (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den PT DT (.ref a m b)) =
      T.word ((SelWord.letters (DecoSel.den PT DT (.ref a m b))).map untyped) (refLift T untyped PT DT a b))
    (hact1 : ∀ g, act 1 g = g) (e : WEnvL Tb Gl R₀ H d)
    (htab : TabReads T untyped PT DT e.2.1.2) {vals' : List RT.Perms}
    (hctx : e.2.2.1.1.1 = (PT, CompileProg.lensOf PT, vals')) (t p yv off : ℕ) (st : LiftSt H RT.Perms)
    (τ : (liftSelTyped T readers hreaders untyped hun act PT DT hunlo hS hcons).Sel) :
    (rtFrProgram Tb LB Gl R₀ d T readers hreaders untyped hun act).run (e, (t, p, yv, off, st,
        encTyped T untyped e.2.1.2 τ.1)) =
      (e, (t, p, yv, off, st, encTyped T untyped e.2.1.2
        (rtR T readers hreaders untyped hun act PT DT hunlo hS hcons lo P st.1 τ).1)) := by
  rw [rtFrProgram_run, hctx, rtAToks_encTyped lo tl loT P D₀ untyped hcount vals κ hun hunlo hlo hdual hmate hS hcons hact1
    htab (CompileProg.lensOf_getD PT)]

end Typed

section Handle

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {laws : RT.Laws} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
  (un : Fin RT.letters → Fin R₀.letters) (hun : ∀ x, RT.readerCount x = readers (un x))
  (act : H → RT.Perms → RT.Perms) (PT : DecoProgram) (DT : DecoReading RT) (hunlo : ∀ l a, un (T.lo l a) = a)
  (hS : T.ActsOnSorts readers hreaders act)
  (hcons : ∀ (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den PT DT (.ref a m b)) =
    T.word ((SelWord.letters (DecoSel.den PT DT (.ref a m b))).map un) (refLift T un PT DT a b))
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (lo₀ : Letter → Fin R₀.letters)
  (table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀)))
  (ws : WordProgram) (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT)
  (cl : ℕ → Fin RT.letters) (tr : Letter → ℕ → ℕ) (trLabel : ℕ) {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d)
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel readers → TSel readers) (code : RT.Perms ↪ Fin d)
  (lo : Letter → Fin R₀.letters) (P : DecoProgram)

local notation "AL" => liftSelTyped T readers hreaders un hun act PT DT hunlo hS hcons

/-- A retyped term has the tokens of the term. -/
theorem ntok_retypeRef : ∀ (l : H) (σ : DecoSel RT RT.Perms),
    ntok (retypeRef T readers hreaders un hun act PT DT lo P l σ) = ntok σ
  | _, .lit _ => rfl
  | _, .ref a _ _ => by
      unfold retypeRef
      split_ifs <;> rfl
  | l, .cat x y => by
      have hx := ntok_retypeRef l x
      have hy := ntok_retypeRef (selPerm T un (DecoSel.den PT DT x) * l) y
      unfold retypeRef
      simp only [ntok, DecoSel.tokens, List.length_append] at hx hy ⊢
      rw [hx, hy]
  | _, .dupRef _ _ _ _ => rfl

/-- **At an identity, a read cup and a read cap the handle at the lifts of the nodes is `tdHoutL` on the retyped
input** (`hHoutW` of `tdEntryP_run_tdKR`): they are no strip coupons. -/
theorem tdHoutLR_of_word (stripL : ℕ → Bool) (Or Ir : ℕ → DecoSel RT RT.Perms) {s : CExpr R₀.signature}
    (hnt : ∀ l a b, s ≠ .table l a b) (ys : List (Fin d)) (off : ℕ) (ρ : H) (τ : (AL).Sel) :
    tdHoutLR laws T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr trLabel hr
        couponOutL code lo P stripL Or Ir s ys off ρ τ =
      tdHoutL (laws := laws) T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr
        trLabel hr couponOutL code Or Ir s ys off ρ
        (rtR T readers hreaders un hun act PT DT hunlo hS hcons lo P ρ τ) := by
  have hst : isStripT stripL trLabel s = false := by
    cases s with
    | table l a b => exact absurd rfl (hnt l a b)
    | _ => rfl
  unfold tdHoutLR
  exact tdHoutLS_of_not T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr trLabel hr
    (laws := laws) couponOutL code stripL Or Ir hst ys off ρ _

/-- **The handle at the lifts of the nodes adds at most `Ω + 6 |PT| + 3` tokens** (`hntok` of `tdEntryP_run_tdKR`)
for oracle values of at most `Ω` tokens: the retyping keeps the number of tokens (`ntok_retypeRef`). -/
theorem ntok_tdHoutLR_le (hact1 : ∀ g, act 1 g = g) (stripL : ℕ → Bool) (Or Ir : ℕ → DecoSel RT RT.Perms) (Ω : ℕ)
    (hΩ : ∀ off, ntok (Or off) ≤ Ω) (c : CExpr R₀.signature) (ys : List (Fin d)) (off : ℕ) (ρ : H) (σ : (AL).Sel) :
    ntok (tdHoutLR laws T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr trLabel hr
      couponOutL code lo P stripL Or Ir c ys off ρ σ).1 ≤ ntok σ.1 + (Ω + 6 * PT.length + 3) := by
  have h := ntok_tdHoutLS_le T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr trLabel
    hr (laws := laws) couponOutL code stripL Or Ir Ω hΩ c ys off ρ
    (rtR T readers hreaders un hun act PT DT hunlo hS hcons lo P ρ σ)
  rw [rtR_val T readers hreaders un hun act PT DT hunlo hS hcons lo P hact1,
    ntok_retypeRef T readers hreaders un hun act PT DT lo P] at h
  exact h

end Handle

end SymPlGH.Record.Direct
