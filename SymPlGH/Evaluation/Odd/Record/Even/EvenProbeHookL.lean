module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeIslandL
public import SymPlGH.Evaluation.Odd.Record.Even.EvenIslandLiftedP
public import SymPlGH.Evaluation.Odd.Record.Even.EvenIslandHook

/-!
# The island hook at the lifts as a program

Lemma 14.37, read in the labelled frame of Lemmas 13.25 and 14.24.
At the end of an island core the walk at the lifts holds the frame of the core and its output selected word. The hook
at the lifts reads the selected letter of the input of the core typed at the left lift of the input word
(`islandSelPL`), runs the probe walk at the lifts on the untyped core from the visit of its root at the right lift
of the frame, the label and the twist `1`, with the output selected word (`probeRunPL`), and reads the column of the
probe evaluator at the lifts off the result at every outer column (`islandHookPL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CToken ctokenBits DecoProgram WordProgram liftBits)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

section HookL

variable (Tab : EvenTables M hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (H : Type)
  [Group H] [Fintype H] [DecidableEq H] (d : ℕ) (PT : ProbeTables M hsize Λ val) (Rd : ReadTables PT Tab)
  (TL : LiftedLetters R R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, R.readerCount (TL.lo l a) = readers a) {St : Type} (eSt : BitEncoding St)

local notation "EL" => WEnvL Tab Gl R₀ H d
local notation "ELB" => wenvLBits Tab LB Gl R₀ H d
local notation "XT" => EL × (WFrame (LiftSt H R.Perms) St × St)
local notation "XL" => prodBitEncoding ELB (prodBitEncoding (wgFrBits (liftStBits R H) eSt) eSt)

/-- **The initial state of the probe walk at the lifts**: the visit of the root of the core at the right lift of the
frame, the label and the twist `1`, with the output selected word, no results. -/
def probeStartPL :
    Program XT (WgStC (LiftSt H R.Perms) St (PC PT)) XL (wgStBitsC (liftStBits R H) eSt (pcBits PT LB)) :=
  (singleProgram ((constant _ NB 0).fanout ((islPosProgram (R := R) (H := H) ELB eSt).fanout
    ((islYvProgram (R := R) (H := H) ELB eSt).fanout ((islOffProgram (R := R) (H := H) ELB eSt).fanout
      (((islRhoProgram (R := R) (H := H) ELB eSt).fanout ((constant _ (permsBits (R := R)) 1).fanout
        (constant _ (liftBits H) 1))).fanout (islSvProgram (R := R) (H := H) ELB eSt))))))).fanout (constant _ _ [])

/-- The start program of the probe walk at the lifts returns its initial frame. -/
theorem probeStartPL_run (e : EL) (t p yv off : ℕ) (st : LiftSt H R.Perms) (σ sv : St) :
    (probeStartPL Tab LB Gl R₀ H d PT eSt).run (e, ((t, p, yv, off, st, σ), sv)) =
      ([(0, p, yv, off, (st.1, 1, 1), sv)], []) := by
  simp [probeStartPL]

/-- The tokens of the core at the frame of an island input. -/
def iSliceL : Program XT (List CToken) XL (listBitEncoding ctokenBits) :=
  (sliceELP Tab LB Gl R₀ H d).comp ((islEnvProgram (R := R) (H := H) ELB eSt).fanout (islPosProgram (R := R) (H := H) ELB eSt))

omit [Group H] in
/-- The slice program at the lifts returns the slice of the tokens at the position. -/
theorem iSliceL_run (e : EL) (t p yv off : ℕ) (st : LiftSt H R.Perms) (σ sv : St) :
    (iSliceL Tab LB Gl R₀ H d eSt).run (e, ((t, p, yv, off, st, σ), sv)) = sliceAt e.1.1.1 e.1.1.2 p := by
  simp only [iSliceL, Program.comp_run, Program.fanout_run, islEnvProgram_run, islPosProgram_run, sliceELP_run]

/-- **The fuel of the probe walk at the lifts**: four units per token of the core. -/
def probeFuelPL : Program XT (List Unit) XL (listBitEncoding unitBitEncoding) :=
  (mapFramedList (constant ctokenBits unitBitEncoding ())).comp
    (appP (appP (iSliceL Tab LB Gl R₀ H d eSt) (iSliceL Tab LB Gl R₀ H d eSt))
      (appP (iSliceL Tab LB Gl R₀ H d eSt) (iSliceL Tab LB Gl R₀ H d eSt)))

omit [Group H] in
/-- The fuel of the probe walk at the lifts. -/
theorem probeFuelPL_eq (e : EL) (t p yv off : ℕ) (st : LiftSt H R.Perms) (σ sv : St) :
    (probeFuelPL Tab LB Gl R₀ H d eSt).run (e, ((t, p, yv, off, st, σ), sv)) =
      List.replicate (4 * (sliceAt e.1.1.1 e.1.1.2 p).length) () := by
  apply List.eq_replicate_iff.mpr
  refine ⟨?_, fun _ _ => rfl⟩
  simp [probeFuelPL, iSliceL_run]
  omega

variable (act : H → R.Perms → R.Perms) {d₀ : ℕ} (code₀ : R₀.Perms ↪ Fin d₀) (locLP stripLP : Program ℕ Bool NB BB)
  (mvSP : Program (WEnvL Tab Gl R₀ H d × (R.Perms × (H × St))) St
    (prodBitEncoding (wenvLBits Tab LB Gl R₀ H d) (prodBitEncoding permsBits (prodBitEncoding (liftBits H) eSt))) eSt)
  (Cw ew : ℕ)

local notation "ILF" => EL × WFrame (LiftSt H R.Perms) St
local notation "IXF" => prodBitEncoding ELB (wgFrBits (liftStBits R H) eSt)
local notation "CutP" => Program (EL × (St × ℕ)) St (prodBitEncoding ELB (prodBitEncoding eSt NB)) eSt

/-- **The probe walk at the lifts on the core** as a bounded fold, at the cap `Cw (n + 1)^ew`. -/
def probeRunPL [Inhabited St] (tkP drP : CutP) (locHPL : Program ILF PT.LEntry IXF (plBits PT LB))
    (leafHPL : Program ILF (Fin M.blocks → PT.Entry) IXF (pcolBits PT LB))
    (stripVPL : Program ILF (Fin M.blocks → StripVal PT) IXF (svColBits PT LB)) :
    Program XT (EL × WgStC (LiftSt H R.Perms) St (PC PT)) XL
      (prodBitEncoding ELB (wgStBitsC (liftStBits R H) eSt (pcBits PT LB))) :=
  (pFoldPL eSt PT LB ELB act (tagELP Tab LB Gl R₀ H d) (startELP Tab LB Gl R₀ H d) (nVELP Tab LB Gl R₀ H d)
      (oLELP Tab LB Gl R₀ H d) (constant _ BB false) (islELP Tab LB Gl R₀ H d (blkTokProgram code₀ locLP stripLP))
      (liftInPP (elLRecs Tab LB Gl R₀ H d)) (liftOutPP (elLRecs Tab LB Gl R₀ H d))
      (liftTopProgram (elLRecs Tab LB Gl R₀ H d)) mvSP
      (probeBlockPL Tab LB Gl R₀ H d PT eSt locLP stripLP locHPL leafHPL stripVPL)
      (probeBlockOPL Tab LB Gl R₀ H d PT eSt) (probeIslColPL Tab LB Gl R₀ H d PT eSt) tkP drP (projectFirst eSt eSt)
      ((default : EL), ([], [])) Cw ew).comp
    (((islEnvProgram (R := R) (H := H) ELB eSt).fanout (probeStartPL Tab LB Gl R₀ H d PT eSt)).fanout
      (probeFuelPL Tab LB Gl R₀ H d eSt))

/-- **The column of the probe walk at the lifts**: the column of entries of the first result. -/
def probeColPL [Inhabited St] (tkP drP : CutP) (locHPL : Program ILF PT.LEntry IXF (plBits PT LB))
    (leafHPL : Program ILF (Fin M.blocks → PT.Entry) IXF (pcolBits PT LB))
    (stripVPL : Program ILF (Fin M.blocks → StripVal PT) IXF (svColBits PT LB)) :
    Program XT (Fin M.blocks → PT.Entry) XL (pcolBits PT LB) :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((pcFieldsProgram PT LB).comp ((projectFirst _ _).comp
    (getDP (constant _ NB 0) ((projectSecond _ _).comp ((projectSecond _ _).comp
      (probeRunPL Tab LB Gl R₀ H d PT eSt act code₀ locLP stripLP mvSP Cw ew tkP drP locHPL leafHPL stripVPL)))
      (PCol.col fun _ => none, (default : St), 0)))))

/-- The column program of the probe walk at the lifts computes the probe column. -/
theorem probeColPL_run [Inhabited St] (tkP drP : CutP) (locHPL : Program ILF PT.LEntry IXF (plBits PT LB))
    (leafHPL : Program ILF (Fin M.blocks → PT.Entry) IXF (pcolBits PT LB))
    (stripVPL : Program ILF (Fin M.blocks → StripVal PT) IXF (svColBits PT LB)) (x : XT) :
    (probeColPL Tab LB Gl R₀ H d PT eSt act code₀ locLP stripLP mvSP Cw ew tkP drP locHPL leafHPL stripVPL).run x =
      (pcFields PT ((((probeRunPL Tab LB Gl R₀ H d PT eSt act code₀ locLP stripLP mvSP Cw ew tkP drP locHPL leafHPL
        stripVPL).run x).2.2.getD 0 (PCol.col fun _ => none, (default : St), 0)).1)).2.1 := by
  simp [probeColPL]

/-- **The selected letter of the input of the core at the lifts**: when the input selected word read off its encoding
has one letter `x`, its typed letter at the left lift of `[x.1]`. -/
def islandSelPL
    (denLP : Program (EL × St) (TSel readers) (prodBitEncoding ELB eSt) (listBitEncoding (tslotBits readers))) :
    Program XT (Option (Σ a : Fin R.letters, Fin (R.readerCount a))) XL (optionBitEncoding (slotBits (R := R))) :=
  let den := denLP.comp ((islEnvProgram (R := R) (H := H) ELB eSt).fanout (islSigProgram (R := R) (H := H) ELB eSt))
  let lift := (ofFiniteDomain (prodBitEncoding (optionBitEncoding (tslotBits readers)) (liftBits H)) (liftBits H)
      fun z : Option (Σ a : Fin R₀.letters, Fin (readers a)) × H => leftLift TL.σ (z.1.toList.map Sigma.fst) z.2).comp
    (((selectOptionalFramedList (tslotBits readers)).comp ((constant _ NB 0).fanout den)).fanout
      (islRhoProgram (R := R) (H := H) ELB eSt))
  ifProgram (isNatProgram ((lengthFramedList _).comp den) 1)
    ((selectOptionalFramedList (slotBits (R := R))).comp ((constant _ NB 0).fanout
      ((typedSelProgram TL readers hreaders).comp (lift.fanout den))))
    (constant _ _ none)

/-- The selection program of the island hook at the lifts computes the selected word. -/
theorem islandSelPL_run (denLP : Program (EL × St) (TSel readers) (prodBitEncoding ELB eSt)
    (listBitEncoding (tslotBits readers))) (e : EL) (t p yv off : ℕ) (st : LiftSt H R.Perms) (σ sv : St) :
    (islandSelPL Tab LB Gl R₀ H d TL readers hreaders eSt denLP).run (e, ((t, p, yv, off, st, σ), sv)) =
      if (denLP.run (e, σ)).length = 1 then
        (TL.selWord readers hreaders (denLP.run (e, σ))
          (leftLift TL.σ (((denLP.run (e, σ))[0]?).toList.map Sigma.fst) st.1))[0]?
      else none := by
  simp only [islandSelPL]
  simp [typedSelProgram_run]
  split_ifs <;> simp_all

/-- **The island hook at the lifts as a program**: at every outer column, the read-off at the selected letter of the
input of the core of the column of the probe walk at the lifts. -/
def islandHookPL [Inhabited St] (denLP : Program (EL × St) (TSel readers) (prodBitEncoding ELB eSt)
    (listBitEncoding (tslotBits readers))) (tkP drP : CutP) (locHPL : Program ILF PT.LEntry IXF (plBits PT LB))
    (leafHPL : Program ILF (Fin M.blocks → PT.Entry) IXF (pcolBits PT LB))
    (stripVPL : Program ILF (Fin M.blocks → StripVal PT) IXF (svColBits PT LB)) :
    Program XT (Fin M.blocks → Tab.Entry) XL (colBits Tab LB) :=
  colTableProgram Tab LB fun c =>
    optCaseE (islandSelPL Tab LB Gl R₀ H d TL readers hreaders eSt denLP)
      ((readEP PT LB Rd).comp ((projectFirst _ _).fanout ((constant _ (finBitEncoding M.blocks) c).fanout
        ((pColGetProgram PT LB).comp ((constant _ (finBitEncoding M.blocks) c).fanout
          ((probeColPL Tab LB Gl R₀ H d PT eSt act code₀ locLP stripLP mvSP Cw ew tkP drP locHPL leafHPL stripVPL).comp
            (projectSecond _ _)))))))
      (constant _ (eBits Tab LB) none)

/-- The island hook program at the lifts computes the hook. -/
theorem islandHookPL_run [Inhabited St] (denLP : Program (EL × St) (TSel readers) (prodBitEncoding ELB eSt)
    (listBitEncoding (tslotBits readers))) (tkP drP : CutP) (locHPL : Program ILF PT.LEntry IXF (plBits PT LB))
    (leafHPL : Program ILF (Fin M.blocks → PT.Entry) IXF (pcolBits PT LB))
    (stripVPL : Program ILF (Fin M.blocks → StripVal PT) IXF (svColBits PT LB)) (x : XT) :
    (islandHookPL Tab LB Gl R₀ H d PT Rd TL readers hreaders eSt act code₀ locLP stripLP mvSP Cw ew denLP tkP drP
        locHPL leafHPL stripVPL).run x = fun c =>
      match (islandSelPL Tab LB Gl R₀ H d TL readers hreaders eSt denLP).run x with
      | some s => Rd.readE s c ((probeColPL Tab LB Gl R₀ H d PT eSt act code₀ locLP stripLP mvSP Cw ew tkP drP locHPL
          leafHPL stripVPL).run x c)
      | none => none := by
  funext c
  simp only [islandHookPL, colTableProgram_run]
  rw [optCaseE_run]
  cases (islandSelPL Tab LB Gl R₀ H d TL readers hreaders eSt denLP).run x with
  | none => rfl
  | some s => simp

/-- **The probe walk at the lifts at the programs of an environment.** -/
abbrev probeStepFL (tkP drP : CutP) (locHPL : Program ILF PT.LEntry IXF (plBits PT LB))
    (leafHPL : Program ILF (Fin M.blocks → PT.Entry) IXF (pcolBits PT LB))
    (stripVPL : Program ILF (Fin M.blocks → StripVal PT) IXF (svColBits PT LB)) (e : EL) :
    WgStC (LiftSt H R.Perms) St (PC PT) → WgStC (LiftSt H R.Perms) St (PC PT) :=
  pStepL act PT (StripVal PT) (applyVal PT) (fun p => (tagELP Tab LB Gl R₀ H d).run (e, p))
    (fun p => (startELP Tab LB Gl R₀ H d).run (e, p)) (fun p => (nVELP Tab LB Gl R₀ H d).run (e, p))
    (fun p => (oLELP Tab LB Gl R₀ H d).run (e, p)) (fun p => (liftInPP (elLRecs Tab LB Gl R₀ H d)).run (e, p))
    (fun p => (liftOutPP (elLRecs Tab LB Gl R₀ H d)).run (e, p))
    (fun p ρ => (liftTopProgram (elLRecs Tab LB Gl R₀ H d)).run (e, (p, ρ)))
    (fun p => (islELP Tab LB Gl R₀ H d (blkTokProgram code₀ locLP stripLP)).run (e, p))
    (fun p yv off h σ => (probeBlockPL Tab LB Gl R₀ H d PT eSt locLP stripLP locHPL leafHPL stripVPL).run
      (e, (0, p, yv, off, h, σ)))
    (fun σ n => tkP.run (e, (σ, n))) (fun σ n => drP.run (e, (σ, n))) (fun g l τ => mvSP.run (e, (g, (l, τ))))
    (fun a b => (projectFirst eSt eSt).run (a, b))

/-- **The island hook at the lifts as a program computes the island hook at the lifts**
(Lemmas 10.3, 13.25, 14.24 and 14.37) at the visit of the root of an island core `J` of `c` in probe
form, where the environment lays out the walk at
the lifts on `c` and its blocks give the handles at the lifts, the cuts of the encodings are the encodings of the cuts,
the denotation program reads the input selected word where it has one letter, and every state of the probe walk fits
the cap of the fold. -/
theorem islandHookPL_eq [Inhabited St] (tkP drP : CutP)
    (denLP : Program (EL × St) (TSel readers) (prodBitEncoding ELB eSt) (listBitEncoding (tslotBits readers)))
    (locHPL : Program ILF PT.LEntry IXF (plBits PT LB))
    (leafHPL : Program ILF (Fin M.blocks → PT.Entry) IXF (pcolBits PT LB))
    (stripVPL : Program ILF (Fin M.blocks → StripVal PT) IXF (svColBits PT LB)) {code : R.Perms ↪ Fin d}
    {inProgram outP : CExpr R₀.signature → H} {ws : WordProgram}
    {mv : R.Perms → H → TSel readers → TSel readers} {AL : LiftSelAlg R₀.letters readers R.Perms H mv}
    {closeL localL stripL : ℕ → Bool} {isLeafP : CExpr R₀.signature → Bool}
    {LH : CExpr R₀.signature → List (Fin d) → ℕ → H → R.Perms → H → PT.LEntry}
    {SH : CExpr R₀.signature → CExpr R₀.signature → CExpr R₀.signature → CExpr R₀.signature → List (Fin d) → ℕ →
      H → R.Perms → H → AL.Sel → Fin M.blocks → (Fin M.blocks → PT.Entry) → PT.Entry}
    {PH : CExpr R₀.signature → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Fin M.blocks → PT.Entry}
    {enc : AL.Sel → St} {Inv : AL.Sel → Prop} {c : CExpr R₀.signature} {y : List (Fin d)} (e : EL)
    (lay : ProbeLayoutL code act inProgram outP ws (isLocalC closeL localL) (isStripC stripL) c y
      (fun p => (tagELP Tab LB Gl R₀ H d).run (e, p)) (fun p => (startELP Tab LB Gl R₀ H d).run (e, p))
      (fun p => (nVELP Tab LB Gl R₀ H d).run (e, p)) (fun p => (oLELP Tab LB Gl R₀ H d).run (e, p))
      (fun p => (liftInPP (elLRecs Tab LB Gl R₀ H d)).run (e, p))
      (fun p => (liftOutPP (elLRecs Tab LB Gl R₀ H d)).run (e, p))
      (fun p ρ => (liftTopProgram (elLRecs Tab LB Gl R₀ H d)).run (e, (p, ρ)))
      (fun p => (islELP Tab LB Gl R₀ H d (blkTokProgram code₀ locLP stripLP)).run (e, p)))
    (lv : ProbeLeavesL AL PT (isLocalC closeL localL) (isStripC stripL) isLeafP LH SH PH (StripVal PT) (applyVal PT)
      enc Inv c y (fun p yv off st σ => (probeBlockPL Tab LB Gl R₀ H d PT eSt locLP stripLP locHPL leafHPL
        stripVPL).run (e, (0, p, yv, off, st, σ))))
    (hidP : ∀ w, inProgram (.identity w) = outP (.identity w)) (hact : ∀ g, act 1 g = g)
    (tk_enc : ∀ σ n, Inv σ → tkP.run (e, (enc σ, n)) = enc (AL.take n σ))
    (dr_enc : ∀ σ n, Inv σ → drP.run (e, (enc σ, n)) = enc (AL.drop n σ))
    (inv_take : ∀ n σ, Inv σ → Inv (AL.take n σ)) (inv_drop : ∀ n σ, Inv σ → Inv (AL.drop n σ))
    {J : CExpr R₀.signature} {q v : ℕ} (hJ : SubAt c 0 0 J q v)
    (hpf : ProbeForm (isLocalC closeL localL) (isStripC stripL) isLeafP J)
    (hsl : sliceAt e.1.1.1 e.1.1.2 (rootAt q J) = J.tokens) (off : ℕ) (st : LiftSt H R.Perms) (σ sv : AL.Sel)
    (hsv : Inv sv) (hden : ∀ x, denLP.run (e, enc σ) = [x] ↔ AL.den σ = [x])
    (hbound : ∀ k, k ≤ 4 * J.tokens.length →
      (prodBitEncoding ELB (wgStBitsC (liftStBits R H) eSt (pcBits PT LB))).size
          (e, (probeStepFL Tab LB Gl R₀ H d PT eSt act code₀ locLP stripLP mvSP tkP drP locHPL leafHPL stripVPL e)^[k]
            ([(0, rootAt q J, v, off, (st.1, 1, 1), enc sv)], [])) ≤
        Cw * ((prodBitEncoding (prodBitEncoding ELB (wgStBitsC (liftStBits R H) eSt (pcBits PT LB)))
          (listBitEncoding unitBitEncoding)).size
            ((e, ([(0, rootAt q J, v, off, (st.1, 1, 1), enc sv)], [])), List.replicate (4 * J.tokens.length) ()) +
              1) ^ ew) :
    (islandHookPL Tab LB Gl R₀ H d PT Rd TL readers hreaders eSt act code₀ locLP stripLP mvSP Cw ew denLP tkP drP
        locHPL leafHPL stripVPL).run (e, ((10, rootAt q J, v, off, st, enc σ), enc sv)) =
      fun col => islandHPL code act inProgram outP ws TL.σ AL PT Rd (TL.selWord readers hreaders) closeL localL stripL LH
        SH PH J (yseg y v J) off st.1 σ sv col := by
  have hcol : (probeColPL Tab LB Gl R₀ H d PT eSt act code₀ locLP stripLP mvSP Cw ew tkP drP locHPL leafHPL
      stripVPL).run (e, ((10, rootAt q J, v, off, st, enc σ), enc sv)) = fun col =>
        evalPL code act inProgram outP ws AL PT (isLocalC closeL localL) (isStripC stripL) LH SH PH J (yseg y v J) off
          st.1 1 1 sv col := by
    rw [probeColPL_run]
    unfold probeRunPL
    rw [Program.comp_run, Program.fanout_run, Program.fanout_run, islEnvProgram_run, probeStartPL_run, probeFuelPL_eq]
    rw [hsl, pFoldPL_run (env := e) (hisl := fun _ => rfl) (hlo := fun _ => rfl) (hic := fun _ => rfl)
      (st := ([(0, rootAt q J, v, off, (st.1, 1, 1), enc sv)], [])) (us := List.replicate (4 * J.tokens.length) ())
      (hbound := fun k hk => hbound k (by rw [List.length_replicate] at hk; exact hk))]
    rw [List.length_replicate]
    have hst := stepsP_le (isLocalC closeL localL) (isStripC stripL) J
    rw [show 4 * J.tokens.length = (4 * J.tokens.length - stepsP (isLocalC closeL localL) (isStripC stripL) J) +
      stepsP (isLocalC closeL localL) (isStripC stripL) J by omega, Function.iterate_add_apply,
      pwalk_fullL lay lv hidP hact tk_enc dr_enc inv_take inv_drop J.tokens.length J le_rfl q v hJ hpf off
        (st.1, 1, 1) sv [] [] hsv, Function.iterate_fixed rfl]
    rfl
  funext col
  rw [islandHookPL_run, islandSelPL_run, hcol]
  unfold islandHPL
  by_cases h1 : ∃ x, AL.den σ = [x]
  · obtain ⟨x, hx⟩ := h1
    rw [(hden x).2 hx, hx]
    rfl
  · have hn : (denLP.run (e, enc σ)).length ≠ 1 := fun hl => by
      obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hl
      exact h1 ⟨x, (hden x).1 hx⟩
    simp only [hn, ↓reduceIte]
    rcases hx : AL.den σ with _ | ⟨x, _ | ⟨x', rest⟩⟩
    · rfl
    · exact absurd ⟨x, hx⟩ h1
    · rfl

end HookL

end SymPlGH.Evaluation.Odd.Record.EvenProg
