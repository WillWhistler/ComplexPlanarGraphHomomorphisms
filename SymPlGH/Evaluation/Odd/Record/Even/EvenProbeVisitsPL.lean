module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeSitesL
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeCapL

/-!
# The frame, the state, the selected word, the column and the directions at the visits of an island core, at the lifts

Lemma 14.37 (the column `u_c` at an outer column `c` is computed with one ledger), Lemma 14.36 (the readings of
the local maps and of the leaves, and the labels of the directions computed at a complete assignment by the fixed
banks), read in the labelled frame of Lemmas 13.25 and 14.24.

At an island input and a token, the programs read the visit frame at the token off a program of the visit frames
(`probeFramePG`), its state, its variable offset, its offset and its output selected word (`probeStPG`, `probeYvPG`,
`probeOffPG`, `probeSvPG`); at every visit listed by the walk of the core with the arms of the frames they are the data
of the visit (`probeFramePG_visit` and its corollaries). At the lifts the probe walk at the lifts from the frame at the
token gives the column of the probe evaluator at the lifts at the node, at its state `(ρ, h, s)` (`probeColAtPL`,
`probeColAtL_eq`), and with the top label of the node at the lift `ρ` and the label `h` the data of the label of its
directions (`probeDirPL`, `probeDirPL_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CToken ctokenBits liftBits)
open SymPlGH.Record.Direct.CompileProg (NB BB)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

/-! ## The data of the frame at a token -/

section FramesG

variable {E G St : Type} (eE : BitEncoding E) (eG : BitEncoding G) (eSt : BitEncoding St)
  (sitesP : Program (E × (WFrame G St × St)) (List (Option (WFrame G St)))
    (prodBitEncoding eE (prodBitEncoding (wgFrBits eG eSt) eSt))
    (listBitEncoding (optionBitEncoding (wgFrBits eG eSt))))

local notation "VI" => (E × (WFrame G St × St)) × ℕ
local notation "VX" => prodBitEncoding (prodBitEncoding eE (prodBitEncoding (wgFrBits eG eSt) eSt)) NB

/-- **The visit frame at a token**: the entry of the visit frames of the island input at the token, nothing off the
visits. -/
def probeFramePG : Program VI (Option (WFrame G St)) VX (optionBitEncoding (wgFrBits eG eSt)) :=
  getDP (projectSecond _ _) (sitesP.comp (projectFirst _ _)) none

/-- The frame program at a visit returns the frame of the pass at the given token, or `none` outside the frames. -/
theorem probeFramePG_run (x : VI) : (probeFramePG eE eG eSt sitesP).run x = (sitesP.run x.1).getD x.2 none := by
  simp [probeFramePG]

/-- **The state of the frame at a token**, `g₀` off the visits. -/
def probeStPG (g₀ : G) : Program VI G VX eG :=
  optCaseE (probeFramePG eE eG eSt sitesP) (frHPG (projectFirst _ _)) (constant _ eG g₀)

/-- **The output selected word of the frame at a token**, `σd` off the visits. -/
def probeSvPG (σd : St) : Program VI St VX eSt :=
  optCaseE (probeFramePG eE eG eSt sitesP) (frSigPG (projectFirst _ _)) (constant _ eSt σd)

/-- **The variable offset of the frame at a token**, `0` off the visits. -/
def probeYvPG : Program VI ℕ VX NB :=
  optCaseE (probeFramePG eE eG eSt sitesP) (frYvPG (projectFirst _ _)) (constant _ NB 0)

/-- **The offset in the oracle of the frame at a token**, `0` off the visits: the offset at which the turn slots of
the node are read. -/
def probeOffPG : Program VI ℕ VX NB :=
  optCaseE (probeFramePG eE eG eSt sitesP) (frOffPG (projectFirst _ _)) (constant _ NB 0)

/-- The state program at a visit returns the state of the frame at the token, or `g₀` when there is none. -/
theorem probeStPG_run (g₀ : G) (x : VI) :
    (probeStPG eE eG eSt sitesP g₀).run x = ((probeFramePG eE eG eSt sitesP).run x).elim g₀ fun fr => fr.2.2.2.2.1 := by
  rw [probeStPG, optCaseE_run]
  rcases (probeFramePG eE eG eSt sitesP).run x with _ | fr <;> simp

/-- The selected word program at a visit returns the selected word of the frame at the token, or `σd` when there is
none. -/
theorem probeSvPG_run (σd : St) (x : VI) :
    (probeSvPG eE eG eSt sitesP σd).run x = ((probeFramePG eE eG eSt sitesP).run x).elim σd fun fr => fr.2.2.2.2.2 := by
  rw [probeSvPG, optCaseE_run]
  rcases (probeFramePG eE eG eSt sitesP).run x with _ | fr <;> simp

/-- The variable offset program at a visit returns the variable offset of the frame at the token, or `0`. -/
theorem probeYvPG_run (x : VI) :
    (probeYvPG eE eG eSt sitesP).run x = ((probeFramePG eE eG eSt sitesP).run x).elim 0 fun fr => fr.2.2.1 := by
  rw [probeYvPG, optCaseE_run]
  rcases (probeFramePG eE eG eSt sitesP).run x with _ | fr <;> simp

/-- The oracle offset program at a visit returns the oracle offset of the frame at the token, or `0`. -/
theorem probeOffPG_run (x : VI) :
    (probeOffPG eE eG eSt sitesP).run x = ((probeFramePG eE eG eSt sitesP).run x).elim 0 fun fr => fr.2.2.2.1 := by
  rw [probeOffPG, optCaseE_run]
  rcases (probeFramePG eE eG eSt sitesP).run x with _ | fr <;> simp

variable {n : ℕ} {S : CouponSignature n} {Sel : Type} {tenSt : CExpr S → CExpr S → ℕ → G → G} {crSt : G → G}
  {take drop : ℕ → Sel → Sel} {ws : SymPlGH.Record.Direct.WordProgram} {isLocal isStripP : CExpr S → Bool}
  {carries : Fin S.coupons → Bool} {island : CExpr S → Bool} (c : CExpr S) {enc : Sel → St}
  {xI : E × (WFrame G St × St)} {J : CExpr S} {qJ vJ oJ : ℕ} {st : G} {sv : Sel}

/-- **The visit frame at a visit of the walk of a core** (Lemma 14.37): when the program of the visit frames gives,
at an island input, nothing at the tokens before the core and then the visit frames of the core in the enlarged
recursion form, the frame at the root token of every visit listed by the walk of the core with the arms of the frames
is that visit, its selected word encoded. -/
theorem probeFramePG_visit
    (hsites : sitesP.run xI = List.replicate qJ none ++
      (probeSitesOfG tenSt crSt take drop ws isLocal isStripP J qJ vJ oJ st sv).map (Option.map (frEnc enc)))
    (hloc : ∀ f, isLocal f = true → (∀ f' g', f ≠ .comp f' g') ∧ ∀ f' g', f ≠ .tensor f' g')
    (hstrip : ∀ f g, isStripP (.comp f g) = true → ((∀ f' g', f ≠ .comp f' g') ∧ ∀ f' g', f ≠ .tensor f' g') ∧
      ∃ w₁ C w₂, g = .tensor (.identity w₁) (.tensor C (.identity w₂)))
    (hJ : SubAt c 0 0 J qJ vJ) (hpf : ProbeForm isLocal isStripP island J) {u : CExpr S} {fr : WFrame G Sel}
    (hmem : (u, fr) ∈ walkVisitList carries island pArmCLG (pArmCRG crSt) (pArmTLG tenSt take ws) (pArmTRG drop ws)
      J (0, rootAt qJ J, vJ, oJ, st, sv)) :
    (probeFramePG eE eG eSt sitesP).run (xI, fr.2.1) = some (frEnc enc fr) := by
  obtain ⟨k, p, v', off', h', σ'⟩ := fr
  obtain ⟨-, ⟨q', -, hq', hp, -⟩, -, -, hentry⟩ := walkVisitList_probeG (Inv := fun _ => True) c hloc hstrip
    (fun _ _ _ => trivial) (fun _ _ _ => trivial) J qJ vJ hJ oJ st sv (Or.inl hpf) trivial u k p v' off' h' σ' hmem
  have hge : qJ ≤ p := by
    rw [hp]
    have := tokens_length_pos u
    simp only [rootAt]
    omega
  rw [probeFramePG_run]
  dsimp only
  rw [hsites, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [List.length_replicate]; exact hge),
    List.length_replicate]
  simp [hentry]

end FramesG

/-! ## The column and the directions at a token, at the lifts -/

section ColumnL

variable {H : Type} [Group H] [Fintype H] {St : Type} [Inhabited St] (eSt : BitEncoding St)
  (P : ProbeTables M hsize Λ val) (LB : LedgerOps Λ) {E : Type} (eE : BitEncoding E) (act : H → R.Perms → R.Perms)
  (tagP startP nVP iLP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
  (occP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB)
  (inPP outPP : Program (E × ℕ) H (prodBitEncoding eE NB) (liftBits H))
  (topP : Program (E × (ℕ × H)) R.Perms (prodBitEncoding eE (prodBitEncoding NB (liftBits H))) permsBits)
  (mvSP : Program (E × (R.Perms × (H × St))) St
    (prodBitEncoding eE (prodBitEncoding permsBits (prodBitEncoding (liftBits H) eSt))) eSt)
  (leafRP : Program (E × WFrame (LiftSt H R.Perms) St) (WRes (PC P) St)
    (prodBitEncoding eE (wgFrBits (liftStBits R H) eSt)) (wgRsBitsC eSt (pcBits P LB)))
  (tkP drP : Program (E × (St × ℕ)) St (prodBitEncoding eE (prodBitEncoding eSt NB)) eSt)
  (ctProgram : Program (St × St) St (prodBitEncoding eSt eSt) eSt)
  (sliceP : Program (E × ℕ) (List CToken) (prodBitEncoding eE NB) (listBitEncoding ctokenBits))
  (sitesP : Program (E × (WFrame (LiftSt H R.Perms) St × St)) (List (Option (WFrame (LiftSt H R.Perms) St)))
    (prodBitEncoding eE (prodBitEncoding (wgFrBits (liftStBits R H) eSt) eSt))
    (listBitEncoding (optionBitEncoding (wgFrBits (liftStBits R H) eSt))))
  (reset : E × WgStC (LiftSt H R.Perms) St (PC P)) (C ex : ℕ)

local notation "VIL" => (E × (WFrame (LiftSt H R.Perms) St × St)) × ℕ
local notation "VXL" => prodBitEncoding (prodBitEncoding eE (prodBitEncoding (wgFrBits (liftStBits R H) eSt) eSt)) NB

/-- The visit frame at a token at the lifts. -/
abbrev probeFramePL := probeFramePG eE (liftStBits R H) eSt sitesP

/-- **The state `(ρ, h, s)` of the frame at a token at the lifts**, `(1, 1, 1)` off the visits. -/
abbrev probeStPL := probeStPG eE (liftStBits R H) eSt sitesP (1, 1, 1)

/-- **The label `h` of the frame at a token at the lifts** (the twist read by the local maps and the leaves), `1` off
the visits. -/
def probeTwistPL : Program VIL R.Perms VXL permsBits :=
  (projectFirst _ _).comp ((projectSecond _ _).comp (probeStPL eSt eE sitesP))

/-- **The output selected word of the frame at a token at the lifts**, the empty term off the visits. -/
abbrev probeSvPL := probeSvPG eE (liftStBits R H) eSt sitesP default

/-- The environment of an input at a token. -/
def vEnvPL : Program VIL E VXL eE := (projectFirst _ _).comp (projectFirst _ _)

/-- An output-only block of the probe walk at the lifts: no column, the input returned, no word nodes. -/
def noLeafOPL : Program (E × WFrame (LiftSt H R.Perms) St) (WRes (PC P) St)
    (prodBitEncoding eE (wgFrBits (liftStBits R H) eSt)) (wgRsBitsC eSt (pcBits P LB)) :=
  (constant _ (pcBits P LB) (PCol.col fun _ => none)).fanout
    ((frSigPG (projectSecond _ _)).fanout (constant _ NB 0))

/-- No island column. -/
def noIslandPL : Program (E × (WFrame (LiftSt H R.Perms) St × St)) (PC P)
    (prodBitEncoding eE (prodBitEncoding (wgFrBits (liftStBits R H) eSt) eSt)) (pcBits P LB) :=
  constant _ (pcBits P LB) (PCol.col fun _ => none)

/-- **The start of the probe walk at the lifts at a token**: its visit frame alone, no frame off the visits; no
results. -/
def probeStartAtPL : Program VIL (WgStC (LiftSt H R.Perms) St (PC P)) VXL
    (wgStBitsC (liftStBits R H) eSt (pcBits P LB)) :=
  (optCaseE (probeFramePL eSt eE sitesP) (singleProgram (projectFirst _ _)) (constant _ _ [])).fanout (constant _ _ [])

/-- **The fuel of the probe walk at a token**: four units per token of the subterm rooted there. -/
def probeFuelAtPL : Program VIL (List Unit) VXL (listBitEncoding unitBitEncoding) :=
  let sl := sliceP.comp ((vEnvPL eSt eE).fanout (projectSecond _ _))
  (mapFramedList (constant ctokenBits unitBitEncoding ())).comp (appP (appP sl sl) (appP sl sl))

/-- **The probe walk at the lifts from the visit frame at a token** as a bounded fold. -/
def probeFoldAtPL : Program VIL (E × WgStC (LiftSt H R.Perms) St (PC P)) VXL
    (prodBitEncoding eE (wgStBitsC (liftStBits R H) eSt (pcBits P LB))) :=
  (pFoldPL eSt P LB eE act tagP startP nVP iLP (constant _ BB false) occP inPP outPP topP mvSP leafRP
      (noLeafOPL eSt P LB eE) (noIslandPL eSt P LB eE) tkP drP ctProgram reset C ex).comp
    (((vEnvPL eSt eE).fanout (probeStartAtPL eSt P LB eE sitesP)).fanout (probeFuelAtPL eSt eE sliceP))

/-- **The column of the probe evaluator at the lifts at a token** (Lemma 14.37): the column of entries of the first
result of the probe walk at the lifts from the visit frame at the token. -/
def probeColAtPL : Program VIL (Fin M.blocks → P.Entry) VXL (pcolBits P LB) :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((pcFieldsProgram P LB).comp ((projectFirst _ _).comp
    (getDP (constant _ NB 0) ((projectSecond _ _).comp ((projectSecond _ _).comp
      (probeFoldAtPL eSt P LB eE act tagP startP nVP iLP occP inPP outPP topP mvSP leafRP tkP drP ctProgram sliceP sitesP
        reset C ex))) (PCol.col fun _ => none, default, 0)))))

/-- **The data of the label of the directions at a token at the lifts** (Lemma 14.36): the column of the probe evaluator
at the lifts at the token, the top label of the subterm rooted there at the lift `ρ` of the frame, and its label `h`. -/
def probeDirPL : Program VIL ((Fin M.blocks → P.Entry) × R.Perms × R.Perms) VXL
    (prodBitEncoding (pcolBits P LB) (prodBitEncoding permsBits permsBits)) :=
  (probeColAtPL eSt P LB eE act tagP startP nVP iLP occP inPP outPP topP mvSP leafRP tkP drP ctProgram sliceP sitesP reset C
      ex).fanout
    ((topP.comp ((vEnvPL eSt eE).fanout ((projectSecond _ _).fanout
      ((projectFirst _ _).comp (probeStPL eSt eE sitesP))))).fanout (probeTwistPL eSt eE sitesP))

omit [Inhabited St] in
/-- The twist program at a visit at the lifts returns the twist component of the lifted state. -/
theorem probeTwistPL_run (x : VIL) : (probeTwistPL eSt eE sitesP).run x = ((probeStPL eSt eE sitesP).run x).2.1 := by
  simp [probeTwistPL]

/-- The direction program at a visit at the lifts returns the column at the visit, the top label at
    the token and the twist component of the lifted state. -/
theorem probeDirPL_run (x : VIL) :
    (probeDirPL eSt P LB eE act tagP startP nVP iLP occP inPP outPP topP mvSP leafRP tkP drP ctProgram sliceP sitesP reset C
        ex).run x =
      ((probeColAtPL eSt P LB eE act tagP startP nVP iLP occP inPP outPP topP mvSP leafRP tkP drP ctProgram sliceP sitesP
          reset C ex).run x,
        topP.run (x.1.1, (x.2, ((probeStPL eSt eE sitesP).run x).1)), ((probeStPL eSt eE sitesP).run x).2.1) := by
  simp [probeDirPL, vEnvPL, probeTwistPL]

omit [Group H] [Inhabited St] in
/-- The program of the island leaves at the lifts returns the empty column, the selected word of the frame and the
length `0`. -/
theorem noLeafOPL_run (env : E) (fr : WFrame (LiftSt H R.Perms) St) :
    (noLeafOPL eSt P LB eE).run (env, fr) = (PCol.col fun _ => none, fr.2.2.2.2.2, 0) := by
  simp [noLeafOPL]

end ColumnL

/-! ## The programs at the visits of a core, at the lifts -/

section Visits

variable {H : Type} [Group H] [Fintype H] {St : Type} [Inhabited St] {eSt : BitEncoding St}
  {P : ProbeTables M hsize Λ val} {LB : LedgerOps Λ} {E : Type} {eE : BitEncoding E} {act : H → R.Perms → R.Perms}
  {tagP startP nVP iLP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB}
  {occP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB}
  {inPP outPP : Program (E × ℕ) H (prodBitEncoding eE NB) (liftBits H)}
  {topP : Program (E × (ℕ × H)) R.Perms (prodBitEncoding eE (prodBitEncoding NB (liftBits H))) permsBits}
  {mvSP : Program (E × (R.Perms × (H × St))) St
    (prodBitEncoding eE (prodBitEncoding permsBits (prodBitEncoding (liftBits H) eSt))) eSt}
  {leafRP : Program (E × WFrame (LiftSt H R.Perms) St) (WRes (PC P) St)
    (prodBitEncoding eE (wgFrBits (liftStBits R H) eSt)) (wgRsBitsC eSt (pcBits P LB))}
  {tkP drP : Program (E × (St × ℕ)) St (prodBitEncoding eE (prodBitEncoding eSt NB)) eSt}
  {ctProgram : Program (St × St) St (prodBitEncoding eSt eSt) eSt}
  {sliceP : Program (E × ℕ) (List CToken) (prodBitEncoding eE NB) (listBitEncoding ctokenBits)}
  {sitesP : Program (E × (WFrame (LiftSt H R.Perms) St × St)) (List (Option (WFrame (LiftSt H R.Perms) St)))
    (prodBitEncoding eE (prodBitEncoding (wgFrBits (liftStBits R H) eSt) eSt))
    (listBitEncoding (optionBitEncoding (wgFrBits (liftStBits R H) eSt)))}
  {reset : E × WgStC (LiftSt H R.Perms) St (PC P)} {C ex : ℕ}
  {n : ℕ} {S : CouponSignature n} {readers : Fin n → ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {d : ℕ}
  {code : R.Perms ↪ Fin d} {inProgram outP : CExpr S → H} {ws : SymPlGH.Record.Direct.WordProgram}
  {AL : LiftSelAlg n readers R.Perms H mv} {isLocal isStripP isLeafP : CExpr S → Bool}
  {LH : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → P.LEntry}
  {SH : CExpr S → CExpr S → CExpr S → CExpr S → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Fin M.blocks →
    (Fin M.blocks → P.Entry) → P.Entry}
  {PH : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Fin M.blocks → P.Entry}
  {carries : Fin S.coupons → Bool} {c : CExpr S} {y : List (Fin d)} {enc : AL.Sel → St} {Inv : AL.Sel → Prop}
  {xI : E × (WFrame (LiftSt H R.Perms) St × St)} {J : CExpr S} {qJ vJ oJ : ℕ} {ρ₀ : H} {sv : AL.Sel}
  {TQ : ℕ → St → Prop} {SP SY SO SC Wb : ℕ} {TB : ℕ → ℕ}

/-- The visit frames of a core at the lifts from the state `(ρ₀, 1, 1)`. -/
local notation "SITES" => probeSitesOfG (liftTenSt code act inProgram outP y) (liftCompR 0) AL.take AL.drop ws isLocal
  isStripP J qJ vJ oJ ((ρ₀, 1, 1) : LiftSt H R.Perms) sv

/-- The walk of a core with the arms of the frames at the lifts. -/
local notation "WALK" => walkVisitList carries isLeafP pArmCLG (pArmCRG (liftCompR 0 : LiftSt H R.Perms → _))
  (pArmTLG (liftTenSt code act inProgram outP y) AL.take ws) (pArmTRG AL.drop ws) J
  (0, rootAt qJ J, vJ, oJ, ((ρ₀, 1, 1) : LiftSt H R.Perms), sv)

/-- **The column of the probe evaluator at the lifts at a visit of the walk of a core**
(Lemmas 13.25, 14.24, 14.36 and 14.37): when the program of the visit frames gives the visit frames
of the core at the lifts, the data of the probe
walk at the lifts at the environment and its blocks are those of the handles (`ProbeLayoutL`, `ProbeLeavesL`), the
tokens of the subterms are read at their roots, the invariant of the cap holds at the frame of the visit and at the
programs at the environment, and the bound of the states fits the cap of the fold, the program of the column at the
root token of a visit at a node in the enlarged recursion form is the column of the probe evaluator at the lifts on
that node at its codes, offset, state `(ρ, h, s)` and output selected word. -/
theorem probeColAtL_eq
    (hsites : sitesP.run xI = List.replicate qJ none ++ (SITES).map (Option.map (frEnc enc)))
    (lay : ProbeLayoutL code act inProgram outP ws isLocal isStripP c y (fun p => tagP.run (xI.1, p))
      (fun p => startP.run (xI.1, p)) (fun p => nVP.run (xI.1, p)) (fun p => iLP.run (xI.1, p))
      (fun p => inPP.run (xI.1, p)) (fun p => outPP.run (xI.1, p)) (fun p ρ => topP.run (xI.1, (p, ρ)))
      (fun p => occP.run (xI.1, p)))
    (lv : ProbeLeavesL AL P isLocal isStripP isLeafP LH SH PH (StripVal P) (applyVal P) enc Inv c y
      (fun p yv off h σ => leafRP.run (xI.1, (0, p, yv, off, h, σ))))
    (hidP : ∀ w, inProgram (.identity w) = outP (.identity w)) (hact : ∀ g, act 1 g = g)
    (tk_enc : ∀ σ k, Inv σ → tkP.run (xI.1, (enc σ, k)) = enc (AL.take k σ))
    (dr_enc : ∀ σ k, Inv σ → drP.run (xI.1, (enc σ, k)) = enc (AL.drop k σ))
    (inv_take : ∀ k σ, Inv σ → Inv (AL.take k σ)) (inv_drop : ∀ k σ, Inv σ → Inv (AL.drop k σ))
    (hslice : ∀ s q v, SubAt c 0 0 s q v → sliceP.run (xI.1, rootAt q s) = s.tokens)
    (hloc : ∀ f, isLocal f = true → (∀ f' g', f ≠ .comp f' g') ∧ ∀ f' g', f ≠ .tensor f' g')
    (hstrip : ∀ f g, isStripP (.comp f g) = true → ((∀ f' g', f ≠ .comp f' g') ∧ ∀ f' g', f ≠ .tensor f' g') ∧
      ∃ w₁ C w₂, g = .tensor (.identity w₁) (.tensor C (.identity w₂)))
    (hJ : SubAt c 0 0 J qJ vJ) (hpf : ProbeForm isLocal isStripP isLeafP J) (hsv : Inv sv)
    {u : CExpr S} {fr : WFrame (LiftSt H R.Perms) AL.Sel} (hmem : (u, fr) ∈ WALK)
    (hS : ProbeForm isLocal isStripP isLeafP u)
    (hTB : ∀ k σ, TQ k σ → eSt.size σ ≤ TB k)
    (ops : CapOpsL (PT := P) (LB := LB) (TQ := TQ) (SP := SP) (SY := SY) (SO := SO) (SC := SC) (Wb := Wb)
      (start := fun p => startP.run (xI.1, p)) (nV := fun p => nVP.run (xI.1, p))
      (leafR := fun p yv off h σ => leafRP.run (xI.1, (0, p, yv, off, h, σ)))
      (tk := fun σ n => tkP.run (xI.1, (σ, n))) (dr := fun σ n => drP.run (xI.1, (σ, n)))
      (ct := fun a b => ctProgram.run (a, b)) (0 + 4 * u.tokens.length))
    (h0 : FrOKL TQ SP SY SO 0 (frEnc enc fr))
    (hcap : ∀ k, 0 ≤ k → k ≤ 0 + 4 * u.tokens.length → stBL R P LB H TB SP SY SO SC Wb (eE.size xI.1) k ≤
      C * ((prodBitEncoding (prodBitEncoding eE (wgStBitsC (liftStBits R H) eSt (pcBits P LB)))
        (listBitEncoding unitBitEncoding)).size ((xI.1, ([frEnc enc fr], [])), List.replicate (4 * u.tokens.length) ())
          + 1) ^ ex) :
    (probeColAtPL eSt P LB eE act tagP startP nVP iLP occP inPP outPP topP mvSP leafRP tkP drP ctProgram sliceP sitesP reset C
        ex).run (xI, fr.2.1) =
      fun col => evalPL code act inProgram outP ws AL P isLocal isStripP LH SH PH u (yseg y fr.2.2.1 u) fr.2.2.2.1
        fr.2.2.2.2.1.1 fr.2.2.2.2.1.2.1 fr.2.2.2.2.1.2.2 fr.2.2.2.2.2 col := by
  have hfr := probeFramePG_visit eE (liftStBits R H) eSt sitesP c hsites hloc hstrip hJ hpf hmem
  obtain ⟨k, p, v', off', st', σ'⟩ := fr
  obtain ⟨hk, ⟨q', hS', -, hp, -⟩, -, hσ', -⟩ := walkVisitList_probeG (Inv := Inv) c hloc hstrip inv_take inv_drop J
    qJ vJ hJ oJ _ sv (Or.inl hpf) hsv u k p v' off' st' σ' hmem
  subst hk hp
  dsimp only at hfr h0 hcap ⊢
  have hstart : (probeStartAtPL eSt P LB eE sitesP).run (xI, rootAt q' u) = ([(0, rootAt q' u, v', off', st', enc σ')],
      []) := by
    rw [probeStartAtPL, Program.fanout_run, optCaseE_run, hfr]
    rfl
  have hfuel : (probeFuelAtPL eSt eE sliceP).run (xI, rootAt q' u) = List.replicate (4 * u.tokens.length) () := by
    refine List.eq_replicate_iff.mpr ⟨?_, fun _ _ => rfl⟩
    simp [probeFuelAtPL, vEnvPL, hslice u q' v' hS']
    omega
  have hst0 : StOKL P LB TQ SP SY SO SC Wb 0 ([(0, rootAt q' u, v', off', st', enc σ')], []) :=
    ⟨fun fr hf => by rw [List.mem_singleton] at hf; rw [hf]; exact h0, fun _ hr => absurd hr List.not_mem_nil,
      by simp, by simp⟩
  have hrun := pFoldPL_run_eq eSt P LB eE act tagP startP nVP iLP (constant _ BB false) occP inPP outPP topP mvSP
    leafRP (noLeafOPL eSt P LB eE) (noIslandPL eSt P LB eE) tkP drP ctProgram hTB reset C ex xI.1 (fun _ => rfl)
    (fun fr => noLeafOPL_run eSt P LB eE xI.1 fr) (fun _ => rfl) ops _ hst0
    (List.replicate (4 * u.tokens.length) ()) (by rw [List.length_replicate]) hcap
  have hsteps := stepsP_le isLocal isStripP u
  rw [probeColAtPL, Program.comp_run, Program.comp_run, Program.comp_run, Program.comp_run, getDP_run,
    Program.comp_run, Program.comp_run, probeFoldAtPL, Program.comp_run, Program.fanout_run, Program.fanout_run, hstart,
    hfuel, show (vEnvPL eSt eE).run (xI, rootAt q' u) = xI.1 from rfl, hrun,
    show 4 * u.tokens.length = (4 * u.tokens.length -
      stepsP isLocal isStripP u) + stepsP isLocal isStripP u by omega, Function.iterate_add_apply,
    pwalk_fullL lay lv hidP hact tk_enc dr_enc inv_take inv_drop u.tokens.length u le_rfl q' v' hS' hS off' st' σ'
      [] [] hσ']
  simp only [pStepL, wStepL, iterate_wStepG_nil]
  rfl

omit [Inhabited St] in
/-- **The state of the frame at a visit of the walk of a core at the lifts** is the state `(ρ, h, s)` of the visit. -/
theorem probeStPL_visit
    (hsites : sitesP.run xI = List.replicate qJ none ++ (SITES).map (Option.map (frEnc enc)))
    (hloc : ∀ f, isLocal f = true → (∀ f' g', f ≠ .comp f' g') ∧ ∀ f' g', f ≠ .tensor f' g')
    (hstrip : ∀ f g, isStripP (.comp f g) = true → ((∀ f' g', f ≠ .comp f' g') ∧ ∀ f' g', f ≠ .tensor f' g') ∧
      ∃ w₁ C w₂, g = .tensor (.identity w₁) (.tensor C (.identity w₂)))
    (hJ : SubAt c 0 0 J qJ vJ) (hpf : ProbeForm isLocal isStripP isLeafP J) {u : CExpr S}
    {fr : WFrame (LiftSt H R.Perms) AL.Sel} (hmem : (u, fr) ∈ WALK) :
    (probeStPL eSt eE sitesP).run (xI, fr.2.1) = fr.2.2.2.2.1 := by
  rw [probeStPG_run, probeFramePG_visit eE (liftStBits R H) eSt sitesP c hsites hloc hstrip hJ hpf hmem]
  rfl

/-- **The data of the label of the directions at a visit of the walk of a core at the lifts** (Lemma 14.36): the
column of the probe evaluator at the lifts at the node, the top label of the node at its codes and the lift `ρ` of the
visit, and the label `h` of the visit, when the top labels read at the roots of the subterms are theirs. -/
theorem probeDirPL_eq
    (hsites : sitesP.run xI = List.replicate qJ none ++ (SITES).map (Option.map (frEnc enc)))
    (lay : ProbeLayoutL code act inProgram outP ws isLocal isStripP c y (fun p => tagP.run (xI.1, p))
      (fun p => startP.run (xI.1, p)) (fun p => nVP.run (xI.1, p)) (fun p => iLP.run (xI.1, p))
      (fun p => inPP.run (xI.1, p)) (fun p => outPP.run (xI.1, p)) (fun p ρ => topP.run (xI.1, (p, ρ)))
      (fun p => occP.run (xI.1, p)))
    (lv : ProbeLeavesL AL P isLocal isStripP isLeafP LH SH PH (StripVal P) (applyVal P) enc Inv c y
      (fun p yv off h σ => leafRP.run (xI.1, (0, p, yv, off, h, σ))))
    (hidP : ∀ w, inProgram (.identity w) = outP (.identity w)) (hact : ∀ g, act 1 g = g)
    (tk_enc : ∀ σ k, Inv σ → tkP.run (xI.1, (enc σ, k)) = enc (AL.take k σ))
    (dr_enc : ∀ σ k, Inv σ → drP.run (xI.1, (enc σ, k)) = enc (AL.drop k σ))
    (inv_take : ∀ k σ, Inv σ → Inv (AL.take k σ)) (inv_drop : ∀ k σ, Inv σ → Inv (AL.drop k σ))
    (hslice : ∀ s q v, SubAt c 0 0 s q v → sliceP.run (xI.1, rootAt q s) = s.tokens)
    (htop : ∀ s q v, SubAt c 0 0 s q v → ∀ ρ,
      topP.run (xI.1, (rootAt q s, ρ)) = topCL code act inProgram outP s (yseg y v s) ρ)
    (hloc : ∀ f, isLocal f = true → (∀ f' g', f ≠ .comp f' g') ∧ ∀ f' g', f ≠ .tensor f' g')
    (hstrip : ∀ f g, isStripP (.comp f g) = true → ((∀ f' g', f ≠ .comp f' g') ∧ ∀ f' g', f ≠ .tensor f' g') ∧
      ∃ w₁ C w₂, g = .tensor (.identity w₁) (.tensor C (.identity w₂)))
    (hJ : SubAt c 0 0 J qJ vJ) (hpf : ProbeForm isLocal isStripP isLeafP J) (hsv : Inv sv)
    {u : CExpr S} {fr : WFrame (LiftSt H R.Perms) AL.Sel} (hmem : (u, fr) ∈ WALK)
    (hS : ProbeForm isLocal isStripP isLeafP u)
    (hTB : ∀ k σ, TQ k σ → eSt.size σ ≤ TB k)
    (ops : CapOpsL (PT := P) (LB := LB) (TQ := TQ) (SP := SP) (SY := SY) (SO := SO) (SC := SC) (Wb := Wb)
      (start := fun p => startP.run (xI.1, p)) (nV := fun p => nVP.run (xI.1, p))
      (leafR := fun p yv off h σ => leafRP.run (xI.1, (0, p, yv, off, h, σ)))
      (tk := fun σ n => tkP.run (xI.1, (σ, n))) (dr := fun σ n => drP.run (xI.1, (σ, n)))
      (ct := fun a b => ctProgram.run (a, b)) (0 + 4 * u.tokens.length))
    (h0 : FrOKL TQ SP SY SO 0 (frEnc enc fr))
    (hcap : ∀ k, 0 ≤ k → k ≤ 0 + 4 * u.tokens.length → stBL R P LB H TB SP SY SO SC Wb (eE.size xI.1) k ≤
      C * ((prodBitEncoding (prodBitEncoding eE (wgStBitsC (liftStBits R H) eSt (pcBits P LB)))
        (listBitEncoding unitBitEncoding)).size ((xI.1, ([frEnc enc fr], [])), List.replicate (4 * u.tokens.length) ())
          + 1) ^ ex) :
    (probeDirPL eSt P LB eE act tagP startP nVP iLP occP inPP outPP topP mvSP leafRP tkP drP ctProgram sliceP sitesP reset C
        ex).run (xI, fr.2.1) =
      (fun col => evalPL code act inProgram outP ws AL P isLocal isStripP LH SH PH u (yseg y fr.2.2.1 u) fr.2.2.2.1
        fr.2.2.2.2.1.1 fr.2.2.2.2.1.2.1 fr.2.2.2.2.1.2.2 fr.2.2.2.2.2 col,
        topCL code act inProgram outP u (yseg y fr.2.2.1 u) fr.2.2.2.2.1.1, fr.2.2.2.2.1.2.1) := by
  rw [probeDirPL_run, probeColAtL_eq hsites lay lv hidP hact tk_enc dr_enc inv_take inv_drop hslice hloc hstrip hJ hpf
    hsv hmem hS hTB ops h0 hcap, probeStPL_visit hsites hloc hstrip hJ hpf hmem]
  obtain ⟨k, p, v', off', st', σ'⟩ := fr
  obtain ⟨-, ⟨q', hS', -, hp, -⟩, -, -, -⟩ := walkVisitList_probeG (Inv := fun _ => True) c hloc hstrip
    (fun _ _ _ => trivial) (fun _ _ _ => trivial) J qJ vJ hJ oJ _ sv (Or.inl hpf) trivial u k p v' off' st' σ' hmem
  subst hp
  dsimp only
  rw [htop u q' v' hS' st'.1]

end Visits

end SymPlGH.Evaluation.Odd.Record.EvenProg
