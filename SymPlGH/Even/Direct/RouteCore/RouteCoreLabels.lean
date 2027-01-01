module

public import SymPlGH.Even.Direct.Route.RouteReadPlaces
public import SymPlGH.Even.Direct.Route.RouteLabelReads
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeVisitsCore

/-!
# The labels of the readings of the island cores at the visits, at the route

Lemma 14.36 (at an island core, the readings at the local legs and the labels of the direction fibres, computed at a
complete assignment by Lemma 14.37), Lemma 14.37, at the lifts of the letters, with Lemma 12.4.

The labels of the readings of a core are read off the input of its hook at the lifts at a tuple: the environment of the
walk at the lifts at the tuple, the frame of the core and its output selected word. The island input carries the root
token of the core, and its tokens are those of the expression up to that token (`routeIslInProgram`, `upToRootProgram`), so the
token of a reading among them is its token in the expression (`relTok_upToRoot`). The data of the readings are read at
the visit frames of the core (`routeYsProgram`, `routeTnProgram` and, at a local composite, `routeTnLocProgram` at its local coupon,
`probeTwistPL`, `routeLettersProgram` at the output selected word, `probeDirPL`).

At every visit of the nested walk of the core the frame at the root token of its node is the frame of the visit
(`routeVisit_frame`), so the programs read the codes, the turn tuple, the label and the output selected word of the
visit (`routeVisit_data`), and the labels of the readings of the leaves, of the local composites and of the directions
are the codes of their values (`routeKqLeaf`, `routeKqLocal`, `routeDirQ_visit`), at every tuple of the domain in the
form of the places of the readings (`routeLabLeaf`, `routeLabLocal`, `routeLabDir`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CToken ctokenBits DecoProgram eraseDecorated finTypeBits)
open SymPlGH.Record.Direct.CompileProg (NB BB PB ifProgram ifProgram_run)

/-! ## The island input with the root token of the core -/

section Input

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (H : Type) [Fintype H] [DecidableEq H] (d : ℕ) {St : Type}
  (eSt : BitEncoding St) {Context : Type} (bits : BitEncoding Context)
  (islLP : Program ((Context × List (Fin d)) × ℕ) (WEnvL Tb Gl R₀ H d × (WFrame (LiftSt H RT.Perms) St × St))
    (prodBitEncoding (prodBitEncoding bits (listBitEncoding (finBitEncoding d))) NB)
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (prodBitEncoding (wgFrBits (liftStBits RT H) eSt) eSt)))

/-- **The island input of the core at a token with the token**: the environment of the island input at the lifts
paired with the root token of the core, and its frame and output selected word. -/
def routeIslInProgram : Program ((Context × List (Fin d)) × ℕ)
    ((WEnvL Tb Gl R₀ H d × ℕ) × (WFrame (LiftSt H RT.Perms) St × St))
    (prodBitEncoding (prodBitEncoding bits (listBitEncoding (finBitEncoding d))) NB)
    (prodBitEncoding (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB)
      (prodBitEncoding (wgFrBits (liftStBits RT H) eSt) eSt)) :=
  (((projectFirst _ _).comp islLP).fanout (projectSecond _ _)).fanout ((projectSecond _ _).comp islLP)

theorem routeIslInProgram_run (i : (Context × List (Fin d)) × ℕ) :
    (routeIslInProgram Tb LB Gl R₀ H d eSt bits islLP).run i = (((islLP.run i).1, i.2), (islLP.run i).2) := by
  simp [routeIslInProgram]

/-- **The tokens of the expression up to the root token of the core.** -/
def upToRootProgram : Program (WEnvL Tb Gl R₀ H d × ℕ) (List CToken) (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB)
    (listBitEncoding ctokenBits) :=
  (takeFramedList _).comp ((addP (projectSecond _ _) (constant _ NB 1)).fanout
    ((elToks Tb LB Gl R₀ H d).comp (projectFirst _ _)))

theorem upToRootProgram_run (x : WEnvL Tb Gl R₀ H d × ℕ) :
    (upToRootProgram Tb LB Gl R₀ H d).run x = x.1.1.1.1.take (x.2 + 1) := by
  simp [upToRootProgram]

/-- **A point of a reading without the root token of the core.** -/
def dropTcProgram : Program (VisitIn RT (WEnvL Tb Gl R₀ H d × ℕ) St H) (RPt Tb Gl R₀ H d (St := St))
    (vilBits (R := RT) (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB) eSt H) (rptBits Tb LB Gl R₀ H d eSt) :=
  (((projectFirst _ _).comp ((projectFirst _ _).comp (projectFirst _ _))).fanout
    ((projectSecond _ _).comp (projectFirst _ _))).fanout (projectSecond _ _)

@[simp] theorem dropTcProgram_run (e : WEnvL Tb Gl R₀ H d) (tc : ℕ) (fr : WFrame (LiftSt H RT.Perms) St) (sv : St)
    (t : ℕ) : (dropTcProgram Tb LB Gl R₀ H d eSt).run ((((e, tc), (fr, sv))), t) = ((e, (fr, sv)), t) := by
  simp [dropTcProgram]

end Input

/-- **The token of a reading among the tokens up to the root of its core is its token**, when the root token is a
token of the expression. -/
theorem relTok_upToRoot {toks : List CToken} {tc : ℕ} (h : tc < toks.length) (t : ℕ) :
    relTok (toks.take (tc + 1)) tc t = t := by
  simp only [relTok, List.length_take]
  omega

/-! ## The turn tuple of a local composite -/

section Local

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (H : Type) [Fintype H] [DecidableEq H] (d : ℕ) {St : Type}
  (eSt : BitEncoding St)
  (sitesP : Program (WEnvL Tb Gl R₀ H d × (WFrame (LiftSt H RT.Perms) St × St))
    (List (Option (WFrame (LiftSt H RT.Perms) St)))
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (prodBitEncoding (wgFrBits (liftStBits RT H) eSt) eSt))
    (listBitEncoding (optionBitEncoding (wgFrBits (liftStBits RT H) eSt))))

/-- The first token of the subterm rooted at the token of a point. -/
def rStartProgram : Program (RPt Tb Gl R₀ H d (St := St)) ℕ (rptBits Tb LB Gl R₀ H d eSt) NB :=
  (startELP Tb LB Gl R₀ H d).comp ((rEnvProgram Tb LB Gl R₀ H d eSt).fanout (rTokProgram Tb LB Gl R₀ H d eSt))

/-- The number of the word nodes of the subterm rooted at the first token of the subterm at a point. -/
def routeNWordLocProgram : Program (RPt Tb Gl R₀ H d (St := St)) ℕ (rptBits Tb LB Gl R₀ H d eSt) NB :=
  naturalListSum.comp ((mapFramedList wordIndProgram).comp ((sliceELP Tb LB Gl R₀ H d).comp
    ((rEnvProgram Tb LB Gl R₀ H d eSt).fanout (rStartProgram Tb LB Gl R₀ H d eSt))))

variable (hr : ∀ a, RT.readerCount a ≤ d) (KT : ℕ)

/-- **The turn tuple of the local coupon of a local composite at a point**: the turn tuple of the subterm rooted at the
first token of the composite (its local coupon), at the offset of the visit frame of the composite. -/
def routeTnLocProgram : Program (RPt Tb Gl R₀ H d (St := St)) (List (Fin d)) (rptBits Tb LB Gl R₀ H d eSt)
    (listBitEncoding (finBitEncoding d)) :=
  (flattenFramedList (finBitEncoding d)).comp ((mapFramedList (turnAtProgram Tb LB Gl hr KT)).comp
    ((attachRetainedToFramedList NB (linBits Tb LB Gl d)).comp
      (((framedPrefixRange ctokenBits).comp ((routeNWordLocProgram Tb LB Gl R₀ H d eSt).fanout
        ((sliceELP Tb LB Gl R₀ H d).comp ((rEnvProgram Tb LB Gl R₀ H d eSt).fanout (rStartProgram Tb LB Gl R₀ H d eSt))))).fanout
        (routeLinProgram Tb LB Gl R₀ H d eSt sitesP))))

/-- **The turn tuple of a local composite at the root token of the composite** is the turn tuple of the oracle at its
local coupon, at the offset of the frame, where the base reads the first `KT + 1` letters of the oracle value at every
offset. -/
theorem routeTnLocProgram_run [Group H] {T : LiftedLetters RT R₀.letters H} {act : H → RT.Perms → RT.Perms}
    {X : SymPlGH.Record.Direct.CompressedExpansion R₀.signature} {letterP : Program (ℕ × Bool) ℕ PB NB}
    {letter_run : ∀ x, letterP.run x = (X.letterOf x).val} {code : RT.Perms ↪ Fin d} {d₀ : ℕ}
    {code₀ : R₀.Perms ↪ Fin d₀} {c : CExpr R₀.signature} {P₀ : DecoProgram} {y : List (Fin d)}
    {b : TDBase Tb Gl} (x : RPt Tb Gl R₀ H d (St := St))
    (he : (envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = x.1.1)
    {l : ℕ} {a b' : ℕ × Bool} {g : CExpr R₀.signature} {q v : ℕ}
    (hu : SubAt c 0 0 (.comp (.table l a b') g) q v) (ht : x.2 = rootAt q (.comp (.table l a b') g))
    (A : SelAlg RT) (O : ℕ → A.Sel)
    (hden : ∀ o, denPrefix b.1.1.1 b.1.1.2.1 (otAt b.2.2.1 o) (List.range (KT + 1)) = (A.den (O o)).take (KT + 1)) :
    (routeTnLocProgram Tb LB Gl R₀ H d eSt sitesP hr KT).run x =
      oracleTurnsK hr A O KT (CExpr.table l a b' : CExpr R₀.signature)
        ((probeOffPG (wenvLBits Tb LB Gl R₀ H d) (liftStBits RT H) eSt sitesP).run x) := by
  have hst : (rStartProgram Tb LB Gl R₀ H d eSt).run x = rootAt q (CExpr.table l a b' : CExpr R₀.signature) := by
    simp only [rStartProgram, Program.comp_run, Program.fanout_run, rEnvProgram, rTokProgram, projectFirst_run, projectSecond_run,
      startELP_run]
    rw [← he, envLP_run, ht]
    dsimp only
    rw [recAt_root code₀ (eraseDecorated P₀) [] c hu]
    simp [recOf, rootAt, CExpr.tokens]
  have hsl : (sliceELP Tb LB Gl R₀ H d).run (x.1.1, (rStartProgram Tb LB Gl R₀ H d eSt).run x) =
      (CExpr.table l a b' : CExpr R₀.signature).tokens := by
    rw [hst, sliceELP_run, ← he, envLP_run]
    exact sliceAt_root code₀ (eraseDecorated P₀) [] c (SubAt.compL hu)
  have hw : wordIndProgram.run = wordInd := funext wordIndProgram_run
  have hnw : min (((CExpr.table l a b' : CExpr R₀.signature).tokens.map wordInd).sum)
      (CExpr.table l a b' : CExpr R₀.signature).tokens.length = nWord (CExpr.table l a b' : CExpr R₀.signature) := by
    rw [Nat.min_eq_left (sum_wordInd_le _), nWord_tokens]
  have hb : x.1.1.2.2 = b := by rw [← he, envLP_run]
  rw [oracleTurnsK_eq_flatMap]
  simp only [routeTnLocProgram, routeNWordLocProgram, Program.comp_run, Program.fanout_run, flattenFramedList_run,
    mapFramedList_run, attachRetainedToFramedList_run, framedPrefixRange_run, naturalListSum_run, rEnvProgram,
    projectFirst_run, hsl, hw, hnw, routeLinProgram_run, List.flatMap_def, List.map_map,
    Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro i _
  rw [turnAtProgram_run]
  dsimp only
  rw [hb, hden]
  simp only [selTurns, List.map_take]

end Local

/-! ## The programs of the data of the readings at the route -/

section RoutePrograms

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (H : Type) [Group H] [Fintype H] [DecidableEq H] (d : ℕ)
  {St : Type} [Inhabited St] (eSt : BitEncoding St)
  (sitesP : Program (WEnvL Tb Gl R₀ H d × (WFrame (LiftSt H RT.Perms) St × St))
    (List (Option (WFrame (LiftSt H RT.Perms) St)))
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (prodBitEncoding (wgFrBits (liftStBits RT H) eSt) eSt))
    (listBitEncoding (optionBitEncoding (wgFrBits (liftStBits RT H) eSt))))
  {d₀ : ℕ} (code₀ : R₀.Perms ↪ Fin d₀) (locLP stripLP leafLP : Program ℕ Bool NB BB)
  (hr : ∀ a, RT.readerCount a ≤ d) (KT : ℕ) (readers : Fin R₀.letters → ℕ)
  (unL : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) → Σ a : Fin R₀.letters, Fin (readers a)) (Omax : ℕ)
  (tokP : Program St (List (Tok RT)) eSt (termBits RT))

local notation "VT" => VisitIn RT (WEnvL Tb Gl R₀ H d × ℕ) St H
local notation "VTB" => vilBits (R := RT) (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB) eSt H

/-- **The codes of the node at a reading.** -/
def routeYsAt : Program VT (List (Fin d)) VTB (listBitEncoding (finBitEncoding d)) :=
  (routeYsProgram Tb LB Gl R₀ H d eSt sitesP).comp (dropTcProgram Tb LB Gl R₀ H d eSt)

/-- **The turn tuple at a reading**: at a local composite that of its local coupon, otherwise that of the node. -/
def routeTnAt : Program VT (List (Fin d)) VTB (listBitEncoding (finBitEncoding d)) :=
  (ifProgram (isNatProgram ((routeKindP Tb LB Gl R₀ H d code₀ locLP stripLP leafLP).comp
      ((rEnvProgram Tb LB Gl R₀ H d eSt).fanout (rTokProgram Tb LB Gl R₀ H d eSt))) (coreNodeKindCode .local))
    (routeTnLocProgram Tb LB Gl R₀ H d eSt sitesP hr KT) (routeTnProgram Tb LB Gl R₀ H d eSt sitesP hr KT)).comp
    (dropTcProgram Tb LB Gl R₀ H d eSt)

/-- **The label of the frame at a reading.** -/
def routeTwAt : Program VT RT.Perms VTB permsBits :=
  (probeTwistPL eSt (wenvLBits Tb LB Gl R₀ H d) sitesP).comp (dropTcProgram Tb LB Gl R₀ H d eSt)

/-- **The letters of the output selected word at a reading**: the first `Omax + 1` letters of the denotation of the
output selected word of the frame, untyped. -/
def routeSvAt : Program VT (List (Σ a : Fin R₀.letters, Fin (readers a))) VTB (lettersBits readers) :=
  (routeLettersProgram Tb LB Gl R₀ H d eSt sitesP readers unL (Omax + 1)
    (tokP.comp (probeSvPL eSt (wenvLBits Tb LB Gl R₀ H d) sitesP))).comp (dropTcProgram Tb LB Gl R₀ H d eSt)

variable {Context : Type} (bits : BitEncoding Context)
  (islLP : Program ((Context × List (Fin d)) × ℕ) (WEnvL Tb Gl R₀ H d × (WFrame (LiftSt H RT.Perms) St × St))
    (prodBitEncoding (prodBitEncoding bits (listBitEncoding (finBitEncoding d))) NB)
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (prodBitEncoding (wgFrBits (liftStBits RT H) eSt) eSt)))
  (inLP : Program (VisitIn RT (WEnvL Tb Gl R₀ H d × ℕ) St H) (List (Σ a : Fin R₀.letters, Fin (readers a)))
    (vilBits (R := RT) (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB) eSt H) (lettersBits readers))
  (code : RT.Perms ↪ Fin d) (r : ℕ) (hr0 : 0 < r) {Kmax : ℕ}

/-- **The program of the label of a reading of a core at the route**, by the kind of its shape (`coreKq`): on the island
input of the core with its root token, the tokens up to the root, and the data of the readings at the route. -/
abbrev routeKq (k : Fin 4) : Program (KQuery Context (CoreShape Kmax Omax) d) (Fin r)
    (kQueryBits bits d (finTypeBits (CoreShape Kmax Omax))) (finBitEncoding r) :=
  coreKq (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB) eSt bits d (routeIslInProgram Tb LB Gl R₀ H d eSt bits islLP)
    (upToRootProgram Tb LB Gl R₀ H d) readers d Omax (routeYsAt Tb LB Gl R₀ H d eSt sitesP)
    (routeTnAt Tb LB Gl R₀ H d eSt sitesP code₀ locLP stripLP leafLP hr KT) (routeTwAt Tb LB Gl R₀ H d eSt sitesP) inLP
    (routeSvAt Tb LB Gl R₀ H d eSt sitesP readers unL Omax tokP) code r hr0 k

end RoutePrograms

/-- **A program at a reading reads the island input at the token of the reading**, when the root token of the core is
a token of the expression. -/
theorem comp_dropTcP_upToRoot {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws}
    {M : MoritaLines RT laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
    {Tb : EvenTables M hsize Λ val} {LB : LedgerOps Λ} {Gl : List ℕ} {R₀ : RecordDatum L} {H : Type} [Fintype H]
    [DecidableEq H] {d : ℕ} {St : Type} {eSt : BitEncoding St} {Q : Type} {eQ : BitEncoding Q}
    (P' : Program (RPt Tb Gl R₀ H d (St := St)) Q (rptBits Tb LB Gl R₀ H d eSt) eQ) (eI : WEnvL Tb Gl R₀ H d)
    (fr : WFrame (LiftSt H RT.Perms) St) (sv : St) {pc : ℕ} (hpc : pc < eI.1.1.1.length) (t : ℕ) :
    (P'.comp (dropTcProgram Tb LB Gl R₀ H d eSt)).run
        (((eI, pc), (fr, sv)), relTok ((upToRootProgram Tb LB Gl R₀ H d).run (eI, pc)) pc t) =
      P'.run ((eI, (fr, sv)), t) := by
  rw [Program.comp_run, upToRootProgram_run]
  dsimp only
  rw [relTok_upToRoot hpc, dropTcProgram_run]

/-! ## The visit frames at the visits of the nested walk -/

section Visits

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {Tb : EvenTables M hsize Λ val}
  {LB : LedgerOps Λ} {Gl : List ℕ} {R₀ : RecordDatum L} {H : Type} [Group H] [Fintype H] [DecidableEq H] {d : ℕ}
  {St : Type} {eSt : BitEncoding St}
  {sitesP : Program (WEnvL Tb Gl R₀ H d × (WFrame (LiftSt H RT.Perms) St × St))
    (List (Option (WFrame (LiftSt H RT.Perms) St)))
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (prodBitEncoding (wgFrBits (liftStBits RT H) eSt) eSt))
    (listBitEncoding (optionBitEncoding (wgFrBits (liftStBits RT H) eSt)))}
  {readers : Fin R₀.letters → ℕ}
  {mv : RT.Perms → H → List (Σ a : Fin R₀.letters, Fin (readers a)) → List (Σ a : Fin R₀.letters, Fin (readers a))}
  {N : ℕ} {Wk : CoreWalk RT R₀.signature H d mv (Fin N → Fin d)} {Ev : CoreEval Wk M hsize Λ val} {nC : ℕ}
  {carries : Fin R₀.signature.coupons → Bool} {leafL : ℕ → Bool} {isLocal isStripP : CExpr R₀.signature → Bool}
  {c cl U : CExpr R₀.signature} {qJ vJ oJ tq wU β : ℕ} {ρ₀ : H} {v : CoreVisit.Of Wk}

/-- The token of a visit of the nested walk with its first token and the index of its first definition. -/
abbrev visTok (p : CoreVisit.Of Wk × ℕ × ℕ) : ℕ := p.2.1

/-- **The frame of a reached visit of a core** (Lemma 14.36): at a tuple, when the program of the visit frames gives
the visit frames of the core `cl; U` at the lifts from the state `(ρ₀, 1, 1)` and the root visit of the nested walk
corresponds to the frame of the second arm of the core, every visit reached from the root has a frame of the walk of
the core corresponding to it, read at the root token of its node. -/
theorem routeVisit_frame (z : Fin N → Fin d) (Y : List (Fin d)) (enc : (Wk.AL z).Sel → St)
    (xI : WEnvL Tb Gl R₀ H d × (WFrame (LiftSt H RT.Perms) St × St)) {sv : (Wk.AL z).Sel}
    (hsites : sitesP.run xI = List.replicate qJ none ++
      (probeSitesOfG (liftTenSt Wk.code Wk.act Wk.inProgram Wk.outP Y) (liftCompR 0) (Wk.AL z).take (Wk.AL z).drop Wk.ws
        isLocal isStripP (.comp cl U) qJ vJ oJ ((ρ₀, 1, 1) : LiftSt H RT.Perms) sv).map (Option.map (frEnc enc)))
    (hloc : ∀ f, isLocal f = true → (∀ f' g', f ≠ .comp f' g') ∧ ∀ f' g', f ≠ .tensor f' g')
    (hstrip : ∀ f g, isStripP (.comp f g) = true → ((∀ f' g', f ≠ .comp f' g') ∧ ∀ f' g', f ≠ .tensor f' g') ∧
      ∃ w₁ C w₂, g = .tensor (.identity w₁) (.tensor C (.identity w₂)))
    (hJ : SubAt c 0 0 (.comp cl U) qJ vJ) (hpf : ProbeForm isLocal isStripP (isLeafC leafL) (.comp cl U))
    (hwalk : (isLeafC leafL (.comp cl U) || occReadNode carries cl U) = false)
    (h₀ : CoreFrameRel Wk Prod.fst visTok z Y (CoreVisit.armCR Wk v cl U, tq, β)
      (pArmCRG (liftCompR 0 : LiftSt H RT.Perms → _)
        (0, rootAt qJ (.comp cl U), vJ, oJ, ((ρ₀, 1, 1) : LiftSt H RT.Perms), sv) cl U) U)
    {w : CoreVisit.Of Wk} {tv st : ℕ}
    (hR : CoreReachedAt Wk Ev leafL nC carries (CoreVisit.armCR Wk v cl U, tq, β) (w, tv, st)) :
    ∃ fr, CoreFrameRel Wk Prod.fst visTok z Y (w, tv, st) fr w.row.node ∧
      (w.row.node, fr) ∈ walkVisitList carries (isLeafC leafL) pArmCLG
        (pArmCRG (liftCompR 0 : LiftSt H RT.Perms → _))
        (pArmTLG (liftTenSt Wk.code Wk.act Wk.inProgram Wk.outP Y) (Wk.AL z).take Wk.ws) (pArmTRG (Wk.AL z).drop Wk.ws)
        (.comp cl U) (0, rootAt qJ (.comp cl U), vJ, oJ, ((ρ₀, 1, 1) : LiftSt H RT.Perms), sv) ∧
      (probeFramePL eSt (wenvLBits Tb LB Gl R₀ H d) sitesP).run (xI, rootAt tv w.row.node) =
        some (frEnc enc fr) := by
  have hmem := mem_walkVisitList_of_walkVisits carries (isLeafC leafL) (node := fun p : CoreVisit.Of Wk × ℕ × ℕ =>
    p.1.row.node) (armCL := CoreVisit.atCL Wk) (armCR := CoreVisit.atCR Wk Ev leafL nC carries)
    (armTL := CoreVisit.atTL Wk) (armTR := CoreVisit.atTR Wk Ev leafL nC carries) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) hR
  have hU : (CoreVisit.armCR Wk v cl U).row.node = U := h₀.1
  simp only [hU] at hmem
  have ha : CoreFrameArms Wk Prod.fst visTok (CoreVisit.atCL Wk) (CoreVisit.atCR Wk Ev leafL nC carries)
      (CoreVisit.atTL Wk) (CoreVisit.atTR Wk Ev leafL nC carries) :=
    ⟨fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩⟩
  exact probeFramePL_core ha hsites hloc hstrip hJ hpf hwalk h₀ hmem

/-- **The data of a reached visit read at the root token of its node** (Lemma 14.36): on the
environment of the walk at the lifts of the expression at the tuple, the codes, the offset, the label and the output
selected word of the frame there are those of the visit, and its node is a subterm at that token. -/
theorem routeVisit_data [Inhabited St] (z : Fin N → Fin d) (enc : (Wk.AL z).Sel → St) (eI : WEnvL Tb Gl R₀ H d)
    (fr₀ : WFrame (LiftSt H RT.Perms) St) (sv₀ : St) {sv : (Wk.AL z).Sel} {T : LiftedLetters RT R₀.letters H}
    {act : H → RT.Perms → RT.Perms} {X : SymPlGH.Record.Direct.CompressedExpansion R₀.signature}
    {letterP : Program (ℕ × Bool) ℕ PB NB} {letter_run : ∀ x, letterP.run x = (X.letterOf x).val}
    {code : RT.Perms ↪ Fin d} {d₀ : ℕ} {code₀ : R₀.Perms ↪ Fin d₀} {P₀ : DecoProgram} {b : TDBase Tb Gl}
    (he : (envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), List.ofFn z), b) = eI)
    (hsites : sitesP.run (eI, (fr₀, sv₀)) = List.replicate qJ none ++
      (probeSitesOfG (liftTenSt Wk.code Wk.act Wk.inProgram Wk.outP (List.ofFn z)) (liftCompR 0) (Wk.AL z).take
        (Wk.AL z).drop Wk.ws isLocal isStripP (.comp cl U) qJ vJ oJ ((ρ₀, 1, 1) : LiftSt H RT.Perms) sv).map
          (Option.map (frEnc enc)))
    (hloc : ∀ f, isLocal f = true → (∀ f' g', f ≠ .comp f' g') ∧ ∀ f' g', f ≠ .tensor f' g')
    (hstrip : ∀ f g, isStripP (.comp f g) = true → ((∀ f' g', f ≠ .comp f' g') ∧ ∀ f' g', f ≠ .tensor f' g') ∧
      ∃ w₁ C w₂, g = .tensor (.identity w₁) (.tensor C (.identity w₂)))
    (hJ : SubAt c 0 0 (.comp cl U) qJ vJ) (hpf : ProbeForm isLocal isStripP (isLeafC leafL) (.comp cl U))
    (hwalk : (isLeafC leafL (.comp cl U) || occReadNode carries cl U) = false)
    (h₀ : CoreFrameRel Wk Prod.fst visTok z (List.ofFn z) (CoreVisit.armCR Wk v cl U, tq, β)
      (pArmCRG (liftCompR 0 : LiftSt H RT.Perms → _)
        (0, rootAt qJ (.comp cl U), vJ, oJ, ((ρ₀, 1, 1) : LiftSt H RT.Perms), sv) cl U) U)
    (hU : SubAt c 0 0 U tq wU) {w : CoreVisit.Of Wk} {tv st : ℕ}
    (hR : CoreReachedAt Wk Ev leafL nC carries (CoreVisit.armCR Wk v cl U, tq, β) (w, tv, st)) :
    (routeYsProgram Tb LB Gl R₀ H d eSt sitesP).run ((eI, (fr₀, sv₀)), rootAt tv w.row.node) = w.row.y z ∧
      (probeOffPG (wenvLBits Tb LB Gl R₀ H d) (liftStBits RT H) eSt sitesP).run
        ((eI, (fr₀, sv₀)), rootAt tv w.row.node) = w.row.off ∧
      (probeTwistPL eSt (wenvLBits Tb LB Gl R₀ H d) sitesP).run ((eI, (fr₀, sv₀)), rootAt tv w.row.node) =
        w.tw z ∧
      (probeSvPL eSt (wenvLBits Tb LB Gl R₀ H d) sitesP).run ((eI, (fr₀, sv₀)), rootAt tv w.row.node) =
        enc (w.sv z) ∧
      ∃ vv, SubAt c 0 0 w.row.node tv vv := by
  obtain ⟨fr, hrel, -, hfr⟩ := routeVisit_frame z (List.ofFn z) enc (eI, (fr₀, sv₀)) hsites hloc hstrip hJ hpf hwalk
    h₀ hR
  obtain ⟨-, -, -, ho, hst, hσ, hy⟩ := hrel
  have hsub : ∃ vv, SubAt c 0 0 w.row.node tv vv := by
    have hU' : (CoreVisit.armCR Wk v cl U).row.node = U := h₀.1
    have h := walkVisits_subAt carries (isLeafC leafL) (fun p : CoreVisit.Of Wk × ℕ × ℕ => p.1.row.node)
      (fun p => p.2.1) (CoreVisit.atCL Wk) (CoreVisit.atCR Wk Ev leafL nC carries) (CoreVisit.atTL Wk)
      (CoreVisit.atTR Wk Ev leafL nC carries) (fun _ _ _ => ⟨rfl, rfl⟩) (fun _ _ _ => ⟨rfl, rfl⟩)
      (fun _ _ _ => ⟨rfl, rfl⟩) (fun _ _ _ => ⟨rfl, rfl⟩) ⟨wU, by simpa [hU'] using hU⟩ hR
    exact h
  obtain ⟨vv, hs⟩ := hsub
  refine ⟨?_, ?_, ?_, ?_, ⟨vv, hs⟩⟩
  · rw [routeYsProgram_root Tb LB Gl R₀ H d eSt sitesP _ he hs rfl, probeYvPG_run]
    erw [hfr]
    exact hy.symm
  · rw [probeOffPG_run]
    erw [hfr]
    exact ho
  · rw [probeTwistPL_run, probeStPG_run]
    erw [hfr]
    show fr.2.2.2.2.1.2.1 = _
    rw [hst]
  · rw [probeSvPG_run]
    erw [hfr]
    show enc fr.2.2.2.2.2 = _
    rw [hσ]

/-! ## The labels of the readings at the visits -/

variable [Inhabited St] {Context : Type} {bits : BitEncoding Context}
  {islLP : Program ((Context × List (Fin d)) × ℕ) (WEnvL Tb Gl R₀ H d × (WFrame (LiftSt H RT.Perms) St × St))
    (prodBitEncoding (prodBitEncoding bits (listBitEncoding (finBitEncoding d))) NB)
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (prodBitEncoding (wgFrBits (liftStBits RT H) eSt) eSt))}
  {d₀ : ℕ} {code₀ : R₀.Perms ↪ Fin d₀} {locLP stripLP leafLP : Program ℕ Bool NB BB} {localL stripL : ℕ → Bool}
  {hr : ∀ a, RT.readerCount a ≤ d} {KT : ℕ}
  {unL : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) → Σ a : Fin R₀.letters, Fin (readers a)} {Kmax Omax : ℕ}
  {tokP : Program St (List (Tok RT)) eSt (termBits RT)}
  {inLP : Program (VisitIn RT (WEnvL Tb Gl R₀ H d × ℕ) St H) (List (Σ a : Fin R₀.letters, Fin (readers a)))
    (vilBits (R := RT) (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB) eSt H) (lettersBits readers)}
  {r : ℕ} {hr0 : 0 < r} {x : Context} {pc : ℕ} {z : Fin N → Fin d} {enc : (Wk.AL z).Sel → St}
  {eI : WEnvL Tb Gl R₀ H d} {fr₀ : WFrame (LiftSt H RT.Perms) St} {sv₀ : St} {sv : (Wk.AL z).Sel}
  {T : LiftedLetters RT R₀.letters H} {act : H → RT.Perms → RT.Perms}
  {X : SymPlGH.Record.Direct.CompressedExpansion R₀.signature} {letterP : Program (ℕ × Bool) ℕ PB NB}
  {letter_run : ∀ x, letterP.run x = (X.letterOf x).val} {code : RT.Perms ↪ Fin d} {P₀ : DecoProgram}
  {b : TDBase Tb Gl}

/-- **The label of a reached leaf of a core at the route is the code of its value** (Lemmas 14.36 and 14.37): its
codes, the turn tuple of the oracle at its offset, the code of its label and its output selected word, when the
island input of the core at the tuple is that of the core, the program of the visit frames gives its visit frames,
the base reads the oracle and the output selected words up to `Omax + 1` letters, and the shape is that of the leaf. -/
theorem routeKqLeaf (hpc : pc < c.tokens.length) (hisl : islLP.run ((x, List.ofFn z), pc) = (eI, (fr₀, sv₀)))
    (he : (envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), List.ofFn z), b) = eI)
    (hsites : sitesP.run (eI, (fr₀, sv₀)) = List.replicate qJ none ++
      (probeSitesOfG (liftTenSt Wk.code Wk.act Wk.inProgram Wk.outP (List.ofFn z)) (liftCompR 0) (Wk.AL z).take
        (Wk.AL z).drop Wk.ws isLocal isStripP (.comp cl U) qJ vJ oJ ((ρ₀, 1, 1) : LiftSt H RT.Perms) sv).map
          (Option.map (frEnc enc)))
    (hloc : ∀ f, isLocal f = true → (∀ f' g', f ≠ .comp f' g') ∧ ∀ f' g', f ≠ .tensor f' g')
    (hstrip : ∀ f g, isStripP (.comp f g) = true → ((∀ f' g', f ≠ .comp f' g') ∧ ∀ f' g', f ≠ .tensor f' g') ∧
      ∃ w₁ C w₂, g = .tensor (.identity w₁) (.tensor C (.identity w₂)))
    (hJ : SubAt c 0 0 (.comp cl U) qJ vJ) (hpf : ProbeForm isLocal isStripP (isLeafC leafL) (.comp cl U))
    (hwalk : (isLeafC leafL (.comp cl U) || occReadNode carries cl U) = false)
    (h₀ : CoreFrameRel Wk Prod.fst visTok z (List.ofFn z) (CoreVisit.armCR Wk v cl U, tq, β)
      (pArmCRG (liftCompR 0 : LiftSt H RT.Perms → _)
        (0, rootAt qJ (.comp cl U), vJ, oJ, ((ρ₀, 1, 1) : LiftSt H RT.Perms), sv) cl U) U)
    (hU : SubAt c 0 0 U tq wU) (hlocL : ∀ l, locLP.run l = localL l) (hstripL : ∀ l, stripLP.run l = stripL l)
    (hleafL : ∀ l, leafLP.run l = leafL l) (A : SelAlg RT) (O : ℕ → A.Sel)
    (hden : ∀ o, denPrefix b.1.1.1 b.1.1.2.1 (otAt b.2.2.1 o) (List.range (KT + 1)) = (A.den (O o)).take (KT + 1))
    {w : CoreVisit.Of Wk} {tv st : ℕ}
    (hR : CoreReachedAt Wk Ev leafL nC carries (CoreVisit.armCR Wk v cl U, tq, β) (w, tv, st))
    (hk : coreKind localL stripL leafL w.row.node = .leaf)
    (hsvd : ∃ s : SelWord RT, denPrefix b.1.1.1 b.1.1.2.1 (tokP.run (enc (w.sv z))) (List.range (Omax + 1)) =
      s.take (Omax + 1) ∧
      s.map unL = (Wk.AL z).den (w.sv z))
    (kk : Fin (Kmax + 1)) (m : Fin (Omax + 1))
    (hkk : (w.row.y z ++ oracleTurnsK hr A O KT w.row.node w.row.off).length = kk)
    (hm : ((Wk.AL z).den (w.sv z)).length = m)
    (hcount : shapeCount readers d (CoreShape.leaf kk m : CoreShape Kmax Omax) ≤ r) :
    ((routeKq Tb LB Gl R₀ H d eSt sitesP code₀ locLP stripLP leafLP hr KT readers unL Omax tokP bits islLP inLP Wk.code
        r hr0 3).run ((x, (pc, rootAt tv w.row.node, .leaf kk m)), List.ofFn z) : ℕ) =
      valueCode readers d (CoreShape.leaf kk m : CoreShape Kmax Omax)
        (coreLeafValue Wk.code w (oracleTurnsK hr A O KT w.row.node w.row.off) z) := by
  obtain ⟨hy, hoff, htw, hsvE, vv, hs⟩ := routeVisit_data z enc eI fr₀ sv₀ he hsites hloc hstrip hJ hpf hwalk h₀ hU hR
  have htoks : eI.1.1.1 = c.tokens := by rw [← he, envLP_run]
  have hpc' : pc < eI.1.1.1.length := by rw [htoks]; exact hpc
  have hb : eI.2.2 = b := by rw [← he, envLP_run]
  have hisl' : (routeIslInProgram Tb LB Gl R₀ H d eSt bits islLP).run ((x, List.ofFn z), pc) = ((eI, pc), (fr₀, sv₀)) := by
    rw [routeIslInProgram_run, hisl]
  have hkind : (routeKindP Tb LB Gl R₀ H d code₀ locLP stripLP leafLP).run (eI, rootAt tv w.row.node) =
      coreNodeKindCode .leaf := by
    rw [routeKindP_kind he hlocL hstripL hleafL SubAt.refl _ tv vv hs, hk]
  obtain ⟨s, hs1, hs2⟩ := hsvd
  have hy' : (routeYsAt Tb LB Gl R₀ H d eSt sitesP).run (((eI, pc), (fr₀, sv₀)),
      relTok ((upToRootProgram Tb LB Gl R₀ H d).run (eI, pc)) pc (rootAt tv w.row.node)) = w.row.y z := by
    rw [routeYsAt, comp_dropTcP_upToRoot _ eI fr₀ sv₀ hpc']
    exact hy
  have hτ' : (routeTnAt Tb LB Gl R₀ H d eSt sitesP code₀ locLP stripLP leafLP hr KT).run (((eI, pc), (fr₀, sv₀)),
      relTok ((upToRootProgram Tb LB Gl R₀ H d).run (eI, pc)) pc (rootAt tv w.row.node)) =
        oracleTurnsK hr A O KT w.row.node w.row.off := by
    rw [routeTnAt, comp_dropTcP_upToRoot _ eI fr₀ sv₀ hpc', ifProgram_run]
    simp only [isNatProgram_run, Program.comp_run, Program.fanout_run, rEnvProgram, rTokProgram, projectFirst_run, projectSecond_run,
      hkind]
    rw [routeTnProgram_run Tb LB Gl R₀ H d eSt sitesP hr KT _ he hs rfl A O hden, hoff]
    simp [coreNodeKindCode]
  have hh' : (routeTwAt Tb LB Gl R₀ H d eSt sitesP).run (((eI, pc), (fr₀, sv₀)),
      relTok ((upToRootProgram Tb LB Gl R₀ H d).run (eI, pc)) pc (rootAt tv w.row.node)) = w.tw z := by
    rw [routeTwAt, comp_dropTcP_upToRoot _ eI fr₀ sv₀ hpc']
    exact htw
  have hsv' : (routeSvAt Tb LB Gl R₀ H d eSt sitesP readers unL Omax tokP).run (((eI, pc), (fr₀, sv₀)),
      relTok ((upToRootProgram Tb LB Gl R₀ H d).run (eI, pc)) pc (rootAt tv w.row.node)) = (Wk.AL z).den (w.sv z) := by
    rw [routeSvAt, comp_dropTcP_upToRoot _ eI fr₀ sv₀ hpc',
      routeLettersProgram_run Tb LB Gl R₀ H d eSt sitesP readers unL (Omax + 1) _ _ hb s (by
        rw [Program.comp_run, hsvE]; exact hs1)]
    rw [List.map_take, hs2]
    exact List.take_of_length_le (by have := m.isLt; omega)
  exact coreKq_leaf_value (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB) eSt bits d
    (routeIslInProgram Tb LB Gl R₀ H d eSt bits islLP) (upToRootProgram Tb LB Gl R₀ H d) readers d Omax
    (routeYsAt Tb LB Gl R₀ H d eSt sitesP) (routeTnAt Tb LB Gl R₀ H d eSt sitesP code₀ locLP stripLP leafLP hr KT)
    (routeTwAt Tb LB Gl R₀ H d eSt sitesP) inLP (routeSvAt Tb LB Gl R₀ H d eSt sitesP readers unL Omax tokP) r hr0 x
    pc (rootAt tv w.row.node) (List.ofFn z) hisl' w _ z kk m hy' hτ' hh' hsv' hkk hm hcount

/-- **The label of a reached local composite of a core at the route is the code of its value**
(Lemmas 14.36 and 14.37): the turn tuple of the oracle at its local coupon at its offset and the code of its label,
under the hypotheses of `routeKqLeaf` at the local composite. -/
theorem routeKqLocal (hpc : pc < c.tokens.length) (hisl : islLP.run ((x, List.ofFn z), pc) = (eI, (fr₀, sv₀)))
    (he : (envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), List.ofFn z), b) = eI)
    (hsites : sitesP.run (eI, (fr₀, sv₀)) = List.replicate qJ none ++
      (probeSitesOfG (liftTenSt Wk.code Wk.act Wk.inProgram Wk.outP (List.ofFn z)) (liftCompR 0) (Wk.AL z).take
        (Wk.AL z).drop Wk.ws isLocal isStripP (.comp cl U) qJ vJ oJ ((ρ₀, 1, 1) : LiftSt H RT.Perms) sv).map
          (Option.map (frEnc enc)))
    (hloc : ∀ f, isLocal f = true → (∀ f' g', f ≠ .comp f' g') ∧ ∀ f' g', f ≠ .tensor f' g')
    (hstrip : ∀ f g, isStripP (.comp f g) = true → ((∀ f' g', f ≠ .comp f' g') ∧ ∀ f' g', f ≠ .tensor f' g') ∧
      ∃ w₁ C w₂, g = .tensor (.identity w₁) (.tensor C (.identity w₂)))
    (hJ : SubAt c 0 0 (.comp cl U) qJ vJ) (hpf : ProbeForm isLocal isStripP (isLeafC leafL) (.comp cl U))
    (hwalk : (isLeafC leafL (.comp cl U) || occReadNode carries cl U) = false)
    (h₀ : CoreFrameRel Wk Prod.fst visTok z (List.ofFn z) (CoreVisit.armCR Wk v cl U, tq, β)
      (pArmCRG (liftCompR 0 : LiftSt H RT.Perms → _)
        (0, rootAt qJ (.comp cl U), vJ, oJ, ((ρ₀, 1, 1) : LiftSt H RT.Perms), sv) cl U) U)
    (hU : SubAt c 0 0 U tq wU) (hlocL : ∀ l, locLP.run l = localL l) (hstripL : ∀ l, stripLP.run l = stripL l)
    (hleafL : ∀ l, leafLP.run l = leafL l) (A : SelAlg RT) (O : ℕ → A.Sel)
    (hden : ∀ o, denPrefix b.1.1.1 b.1.1.2.1 (otAt b.2.2.1 o) (List.range (KT + 1)) = (A.den (O o)).take (KT + 1))
    {w : CoreVisit.Of Wk} {tv st : ℕ} {f g : CExpr R₀.signature}
    (hR : CoreReachedAt Wk Ev leafL nC carries (CoreVisit.armCR Wk v cl U, tq, β) (w, tv, st))
    (hn : w.row.node = .comp f g) (hk : coreKind localL stripL leafL (.comp f g) = .local) (kk : Fin (Kmax + 1))
    (hkk : ((w.row.y z).take (nVars f) ++ oracleTurnsK hr A O KT f w.row.off).length = kk)
    (hcount : shapeCount readers d (CoreShape.local kk : CoreShape Kmax Omax) ≤ r) :
    ((routeKq Tb LB Gl R₀ H d eSt sitesP code₀ locLP stripLP leafLP hr KT readers unL Omax tokP bits islLP inLP Wk.code
        r hr0 2).run ((x, (pc, rootAt tv (.comp f g), .local kk)), List.ofFn z) : ℕ) =
      valueCode readers d (CoreShape.local kk : CoreShape Kmax Omax)
        (coreLocalValue Wk.code w f (oracleTurnsK hr A O KT f w.row.off) z) := by
  obtain ⟨hy, hoff, htw, -, vv, hs⟩ := routeVisit_data z enc eI fr₀ sv₀ he hsites hloc hstrip hJ hpf hwalk h₀ hU hR
  rw [hn] at hoff htw hs
  obtain ⟨l, a, b', rfl⟩ := coreKind_local hk
  have htoks : eI.1.1.1 = c.tokens := by rw [← he, envLP_run]
  have hpc' : pc < eI.1.1.1.length := by rw [htoks]; exact hpc
  have hisl' : (routeIslInProgram Tb LB Gl R₀ H d eSt bits islLP).run ((x, List.ofFn z), pc) = ((eI, pc), (fr₀, sv₀)) := by
    rw [routeIslInProgram_run, hisl]
  have hkind : (routeKindP Tb LB Gl R₀ H d code₀ locLP stripLP leafLP).run (eI, rootAt tv (.comp (.table l a b') g)) =
      coreNodeKindCode .local := by
    rw [routeKindP_kind he hlocL hstripL hleafL SubAt.refl _ tv vv hs, hk]
  have hτ' : (routeTnAt Tb LB Gl R₀ H d eSt sitesP code₀ locLP stripLP leafLP hr KT).run (((eI, pc), (fr₀, sv₀)),
      relTok ((upToRootProgram Tb LB Gl R₀ H d).run (eI, pc)) pc (rootAt tv (.comp (.table l a b') g))) =
        oracleTurnsK hr A O KT (CExpr.table l a b' : CExpr R₀.signature) w.row.off := by
    rw [routeTnAt, comp_dropTcP_upToRoot _ eI fr₀ sv₀ hpc', ifProgram_run]
    simp only [isNatProgram_run, Program.comp_run, Program.fanout_run, rEnvProgram, rTokProgram, projectFirst_run, projectSecond_run,
      hkind, decide_true, ↓reduceIte]
    rw [routeTnLocProgram_run Tb LB Gl R₀ H d eSt sitesP hr KT _ he hs rfl A O hden, hoff]
  have hh' : (routeTwAt Tb LB Gl R₀ H d eSt sitesP).run (((eI, pc), (fr₀, sv₀)),
      relTok ((upToRootProgram Tb LB Gl R₀ H d).run (eI, pc)) pc (rootAt tv (.comp (.table l a b') g))) = w.tw z := by
    rw [routeTwAt, comp_dropTcP_upToRoot _ eI fr₀ sv₀ hpc']
    exact htw
  exact coreKq_loc_value (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB) eSt bits d
    (routeIslInProgram Tb LB Gl R₀ H d eSt bits islLP) (upToRootProgram Tb LB Gl R₀ H d) readers d Omax
    (routeYsAt Tb LB Gl R₀ H d eSt sitesP) (routeTnAt Tb LB Gl R₀ H d eSt sitesP code₀ locLP stripLP leafLP hr KT)
    (routeTwAt Tb LB Gl R₀ H d eSt sitesP) inLP (routeSvAt Tb LB Gl R₀ H d eSt sitesP readers unL Omax tokP) r hr0 x
    pc (rootAt tv (.comp (.table l a b') g)) (List.ofFn z) hisl' w _ _ z kk rfl hτ' hh' hkk hcount

omit [Inhabited St] in
/-- **The label of the directions of a reached word subdivision of a core at a column, at the route** (Lemma 14.36):
the code of the label of the directions of the visit, when the program of the data of the directions reads the column
of the probe evaluator at the lifts, the top label and the label of every word subdivision listed by the walk of the
core at its frame (`probeDirPL_eq`), under the hypotheses of `routeKqLeaf` on the frames. -/
theorem routeDirQ_visit (hpc : pc < c.tokens.length) (hisl : islLP.run ((x, List.ofFn z), pc) = (eI, (fr₀, sv₀)))
    (he : (envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), List.ofFn z), b) = eI)
    (hsites : sitesP.run (eI, (fr₀, sv₀)) = List.replicate qJ none ++
      (probeSitesOfG (liftTenSt Wk.code Wk.act Wk.inProgram Wk.outP (List.ofFn z)) (liftCompR 0) (Wk.AL z).take
        (Wk.AL z).drop Wk.ws isLocal isStripP (.comp cl U) qJ vJ oJ ((ρ₀, 1, 1) : LiftSt H RT.Perms) sv).map
          (Option.map (frEnc enc)))
    (hloc : ∀ f, isLocal f = true → (∀ f' g', f ≠ .comp f' g') ∧ ∀ f' g', f ≠ .tensor f' g')
    (hstrip : ∀ f g, isStripP (.comp f g) = true → ((∀ f' g', f ≠ .comp f' g') ∧ ∀ f' g', f ≠ .tensor f' g') ∧
      ∃ w₁ C w₂, g = .tensor (.identity w₁) (.tensor C (.identity w₂)))
    (hJ : SubAt c 0 0 (.comp cl U) qJ vJ) (hpf : ProbeForm isLocal isStripP (isLeafC leafL) (.comp cl U))
    (hwalk : (isLeafC leafL (.comp cl U) || occReadNode carries cl U) = false)
    (h₀ : CoreFrameRel Wk Prod.fst visTok z (List.ofFn z) (CoreVisit.armCR Wk v cl U, tq, β)
      (pArmCRG (liftCompR 0 : LiftSt H RT.Perms → _)
        (0, rootAt qJ (.comp cl U), vJ, oJ, ((ρ₀, 1, 1) : LiftSt H RT.Perms), sv) cl U) U)
    (dirLP : Program (RPt Tb Gl R₀ H d (St := St)) ((Fin M.blocks → Ev.P.Entry) × RT.Perms × RT.Perms)
      (rptBits Tb LB Gl R₀ H d eSt) (prodBitEncoding (pcolBits Ev.P LB) (prodBitEncoding permsBits permsBits)))
    (hdirAt : ∀ u fr, (u, fr) ∈ walkVisitList carries (isLeafC leafL) pArmCLG
        (pArmCRG (liftCompR 0 : LiftSt H RT.Perms → _))
        (pArmTLG (liftTenSt Wk.code Wk.act Wk.inProgram Wk.outP (List.ofFn z)) (Wk.AL z).take Wk.ws)
        (pArmTRG (Wk.AL z).drop Wk.ws)
        (.comp cl U) (0, rootAt qJ (.comp cl U), vJ, oJ, ((ρ₀, 1, 1) : LiftSt H RT.Perms), sv) →
      coreKind localL stripL leafL u = .strip →
      dirLP.run ((eI, (fr₀, sv₀)), fr.2.1) =
        (fun col => evalPL Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws (Wk.AL z) Ev.P Ev.isLocal Ev.isStripP (Ev.LH z)
          (Ev.SH z) (Ev.PH z) u (yseg (List.ofFn z) fr.2.2.1 u) fr.2.2.2.1 fr.2.2.2.2.1.1 fr.2.2.2.2.1.2.1
          fr.2.2.2.2.1.2.2 fr.2.2.2.2.2 col,
          topCL Wk.code Wk.act Wk.inProgram Wk.outP u (yseg (List.ofFn z) fr.2.2.1 u) fr.2.2.2.2.1.1, fr.2.2.2.2.1.2.1))
    {w : CoreVisit.Of Wk} {tv st : ℕ}
    (hR : CoreReachedAt Wk Ev leafL nC carries (CoreVisit.armCR Wk v cl U, tq, β) (w, tv, st))
    (hk : coreKind localL stripL leafL w.row.node = .strip) (col : Fin M.blocks)
    (codeDir : Fin (coreDirN Ev.P + 1) → Fin r) :
    (coreDirQ (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB) eSt bits d (routeIslInProgram Tb LB Gl R₀ H d eSt bits islLP)
        (upToRootProgram Tb LB Gl R₀ H d) Ev.P LB (dirLP.comp (dropTcProgram Tb LB Gl R₀ H d eSt)) r codeDir).run
        ((x, (pc, rootAt tv w.row.node, col)), List.ofFn z) =
      codeDir (dirLabel Wk Ev w col z) := by
  obtain ⟨fr, hrel, hmem, -⟩ := routeVisit_frame z (List.ofFn z) enc (eI, (fr₀, sv₀)) hsites hloc hstrip hJ hpf hwalk
    h₀ hR
  have hd := hdirAt _ fr hmem hk
  have hfr : fr.2.1 = rootAt tv w.row.node := hrel.2.2.1
  rw [hfr] at hd
  have htoks : eI.1.1.1 = c.tokens := by rw [← he, envLP_run]
  have hpc' : pc < eI.1.1.1.length := by rw [htoks]; exact hpc
  have hisl' : (routeIslInProgram Tb LB Gl R₀ H d eSt bits islLP).run ((x, List.ofFn z), pc) = ((eI, pc), (fr₀, sv₀)) := by
    rw [routeIslInProgram_run, hisl]
  have hdir' : (dirLP.comp (dropTcProgram Tb LB Gl R₀ H d eSt)).run (((eI, pc), (fr₀, sv₀)),
      relTok ((upToRootProgram Tb LB Gl R₀ H d).run (eI, pc)) pc (rootAt tv w.row.node)) =
        (fun c => CoreVisit.entryOf Wk Ev w z c, CoreVisit.topOf Wk w z, w.tw z) := by
    rw [comp_dropTcP_upToRoot _ eI fr₀ sv₀ hpc', hd]
    exact Prod.ext (funext fun col => evalPL_frame_eq Ev hrel col)
      (Prod.ext (topCL_frame_eq hrel).1 (topCL_frame_eq hrel).2)
  exact coreDirQ_value (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB) eSt bits d
    (routeIslInProgram Tb LB Gl R₀ H d eSt bits islLP) (upToRootProgram Tb LB Gl R₀ H d) LB Ev
    (dirLP.comp (dropTcProgram Tb LB Gl R₀ H d eSt)) r codeDir x pc (rootAt tv w.row.node) col (List.ofFn z) hisl' w z hdir'

/-! ## The labels of the readings of a core at the route -/

/-- **The labels of the reached leaves of a core at the route** (Lemma 14.36; the hypothesis `hlabLeaf` of
`coreReadPlaces_route`): at every tuple of the domain the label of the reading of a reached leaf, read by the program
of the kind of its shape, is the code of its value at the turn tuple of the oracle, when at every tuple of the domain
the island input of the core is that of the core with its visit frames (`tdIslandInLP_run_visit`,
`probeSitesPL_run`), the
base reads the oracle and the output selected words, and the shapes are those of the leaves (`coreReadShapes_route`). -/
theorem routeLabLeaf {D : (Fin N → Fin d) → Prop} (eIZ : (Fin N → Fin d) → WEnvL Tb Gl R₀ H d)
    (frZ : (Fin N → Fin d) → WFrame (LiftSt H RT.Perms) St) (svZ : (Fin N → Fin d) → St)
    (bZ : (Fin N → Fin d) → TDBase Tb Gl) (oJZ : (Fin N → Fin d) → ℕ) (ρZ : (Fin N → Fin d) → H)
    (svJZ : (z : Fin N → Fin d) → (Wk.AL z).Sel) (encZ : (z : Fin N → Fin d) → (Wk.AL z).Sel → St)
    (hpc : pc < c.tokens.length)
    (hisl : ∀ z, D z → islLP.run ((x, List.ofFn z), pc) = (eIZ z, (frZ z, svZ z)))
    (he : ∀ z, D z → (envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), List.ofFn z), bZ z) =
      eIZ z)
    (hsites : ∀ z, D z → sitesP.run (eIZ z, (frZ z, svZ z)) = List.replicate qJ none ++
      (probeSitesOfG (liftTenSt Wk.code Wk.act Wk.inProgram Wk.outP (List.ofFn z)) (liftCompR 0) (Wk.AL z).take
        (Wk.AL z).drop Wk.ws isLocal isStripP (.comp cl U) qJ vJ (oJZ z) ((ρZ z, 1, 1) : LiftSt H RT.Perms)
          (svJZ z)).map (Option.map (frEnc (encZ z))))
    (hloc : ∀ f, isLocal f = true → (∀ f' g', f ≠ .comp f' g') ∧ ∀ f' g', f ≠ .tensor f' g')
    (hstrip : ∀ f g, isStripP (.comp f g) = true → ((∀ f' g', f ≠ .comp f' g') ∧ ∀ f' g', f ≠ .tensor f' g') ∧
      ∃ w₁ C w₂, g = .tensor (.identity w₁) (.tensor C (.identity w₂)))
    (hJ : SubAt c 0 0 (.comp cl U) qJ vJ) (hpf : ProbeForm isLocal isStripP (isLeafC leafL) (.comp cl U))
    (hwalk : (isLeafC leafL (.comp cl U) || occReadNode carries cl U) = false)
    (h₀ : ∀ z, D z → CoreFrameRel Wk Prod.fst visTok z (List.ofFn z) (CoreVisit.armCR Wk v cl U, tq, β)
      (pArmCRG (liftCompR 0 : LiftSt H RT.Perms → _)
        (0, rootAt qJ (.comp cl U), vJ, oJZ z, ((ρZ z, 1, 1) : LiftSt H RT.Perms), svJZ z) cl U) U)
    (hU : SubAt c 0 0 U tq wU)
    (hlocL : ∀ l, locLP.run l = localL l) (hstripL : ∀ l, stripLP.run l = stripL l)
    (hleafL : ∀ l, leafLP.run l = leafL l) (AZ : (Fin N → Fin d) → SelAlg RT)
    (OZ : (z : Fin N → Fin d) → ℕ → (AZ z).Sel)
    (hden : ∀ z, D z → ∀ o, denPrefix (bZ z).1.1.1 (bZ z).1.1.2.1 (otAt (bZ z).2.2.1 o) (List.range (KT + 1)) =
      ((AZ z).den (OZ z o)).take (KT + 1))
    (hcount : ∀ ξ' : CoreShape Kmax Omax, shapeCount readers d ξ' ≤ r)
    (hsvd : ∀ z, D z → ∀ σ : (Wk.AL z).Sel, ∃ s : SelWord RT, denPrefix (bZ z).1.1.1 (bZ z).1.1.2.1
      (tokP.run (encZ z σ)) (List.range (Omax + 1)) = s.take (Omax + 1) ∧ s.map unL = (Wk.AL z).den σ)
    {ξ : ℕ → CoreShape Kmax Omax}
    (hshapeLeaf : ∀ w tv st, CoreReachedAt Wk Ev leafL nC carries (CoreVisit.armCR Wk v cl U, tq, β) (w, tv, st) →
      coreKind localL stripL leafL w.row.node = .leaf →
      ∃ (k : Fin (Kmax + 1)) (m : Fin (Omax + 1)), ξ (rootAt tv w.row.node) = .leaf k m ∧
        ∀ z, D z → (w.row.y z ++ oracleTurnsK hr (AZ z) (OZ z) KT w.row.node w.row.off).length = k ∧
          ((Wk.AL z).den (w.sv z)).length = m) :
    ∀ w tv st, CoreReachedAt Wk Ev leafL nC carries (CoreVisit.armCR Wk v cl U, tq, β) (w, tv, st) →
      coreKind localL stripL leafL w.row.node = .leaf → ∀ z, D z →
        ((routeKq Tb LB Gl R₀ H d eSt sitesP code₀ locLP stripLP leafLP hr KT readers unL Omax tokP bits islLP inLP
            Wk.code r hr0 (coreKindOf (ξ (rootAt tv w.row.node)))).run
            ((x, (pc, rootAt tv w.row.node, ξ (rootAt tv w.row.node))), List.ofFn z) : ℕ) =
          valueCode readers d (ξ (rootAt tv w.row.node))
            (coreLeafValue Wk.code w (oracleTurnsK hr (AZ z) (OZ z) KT w.row.node w.row.off) z) := by
  intro w tv st hR hk z hz
  obtain ⟨kk, m, hξ, hlen⟩ := hshapeLeaf w tv st hR hk
  obtain ⟨h1, h2⟩ := hlen z hz
  rw [hξ]
  exact routeKqLeaf (enc := encZ z) (sv := svJZ z) (oJ := oJZ z) (ρ₀ := ρZ z) hpc (hisl z hz) (he z hz)
    (hsites z hz) hloc hstrip hJ hpf hwalk (h₀ z hz) hU hlocL hstripL hleafL (AZ z) (OZ z) (hden z hz) hR hk
    (hsvd z hz (w.sv z)) kk m h1 h2 (hcount _)

/-- **The labels of the reached local composites of a core at the route** (Lemma 14.36; the hypothesis `hlabLocal`
of `coreReadPlaces_route`), at the turn tuples of the oracle at their local coupons, when their readings lie at the
roots of the composites and the shapes are those of the local composites (`coreReadShapes_route`). -/
theorem routeLabLocal {D : (Fin N → Fin d) → Prop} (eIZ : (Fin N → Fin d) → WEnvL Tb Gl R₀ H d)
    (frZ : (Fin N → Fin d) → WFrame (LiftSt H RT.Perms) St) (svZ : (Fin N → Fin d) → St)
    (bZ : (Fin N → Fin d) → TDBase Tb Gl) (oJZ : (Fin N → Fin d) → ℕ) (ρZ : (Fin N → Fin d) → H)
    (svJZ : (z : Fin N → Fin d) → (Wk.AL z).Sel) (encZ : (z : Fin N → Fin d) → (Wk.AL z).Sel → St)
    (hpc : pc < c.tokens.length)
    (hisl : ∀ z, D z → islLP.run ((x, List.ofFn z), pc) = (eIZ z, (frZ z, svZ z)))
    (he : ∀ z, D z → (envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), List.ofFn z), bZ z) =
      eIZ z)
    (hsites : ∀ z, D z → sitesP.run (eIZ z, (frZ z, svZ z)) = List.replicate qJ none ++
      (probeSitesOfG (liftTenSt Wk.code Wk.act Wk.inProgram Wk.outP (List.ofFn z)) (liftCompR 0) (Wk.AL z).take
        (Wk.AL z).drop Wk.ws isLocal isStripP (.comp cl U) qJ vJ (oJZ z) ((ρZ z, 1, 1) : LiftSt H RT.Perms)
          (svJZ z)).map (Option.map (frEnc (encZ z))))
    (hloc : ∀ f, isLocal f = true → (∀ f' g', f ≠ .comp f' g') ∧ ∀ f' g', f ≠ .tensor f' g')
    (hstrip : ∀ f g, isStripP (.comp f g) = true → ((∀ f' g', f ≠ .comp f' g') ∧ ∀ f' g', f ≠ .tensor f' g') ∧
      ∃ w₁ C w₂, g = .tensor (.identity w₁) (.tensor C (.identity w₂)))
    (hJ : SubAt c 0 0 (.comp cl U) qJ vJ) (hpf : ProbeForm isLocal isStripP (isLeafC leafL) (.comp cl U))
    (hwalk : (isLeafC leafL (.comp cl U) || occReadNode carries cl U) = false)
    (h₀ : ∀ z, D z → CoreFrameRel Wk Prod.fst visTok z (List.ofFn z) (CoreVisit.armCR Wk v cl U, tq, β)
      (pArmCRG (liftCompR 0 : LiftSt H RT.Perms → _)
        (0, rootAt qJ (.comp cl U), vJ, oJZ z, ((ρZ z, 1, 1) : LiftSt H RT.Perms), svJZ z) cl U) U)
    (hU : SubAt c 0 0 U tq wU)
    (hlocL : ∀ l, locLP.run l = localL l) (hstripL : ∀ l, stripLP.run l = stripL l)
    (hleafL : ∀ l, leafLP.run l = leafL l) (AZ : (Fin N → Fin d) → SelAlg RT)
    (OZ : (z : Fin N → Fin d) → ℕ → (AZ z).Sel)
    (hden : ∀ z, D z → ∀ o, denPrefix (bZ z).1.1.1 (bZ z).1.1.2.1 (otAt (bZ z).2.2.1 o) (List.range (KT + 1)) =
      ((AZ z).den (OZ z o)).take (KT + 1))
    (hcount : ∀ ξ' : CoreShape Kmax Omax, shapeCount readers d ξ' ≤ r)
    {ξ : ℕ → CoreShape Kmax Omax} (tokOfBlock : ℕ → ℕ)
    (htok : ∀ w tv st f g, CoreReachedAt Wk Ev leafL nC carries (CoreVisit.armCR Wk v cl U, tq, β) (w, tv, st) →
      w.row.node = .comp f g → coreKind localL stripL leafL (.comp f g) = .local →
        tokOfBlock (coreArmBlock Wk Ev leafL nC carries st f) = rootAt tv (.comp f g))
    (hshapeLocal : ∀ w tv st f g,
      CoreReachedAt Wk Ev leafL nC carries (CoreVisit.armCR Wk v cl U, tq, β) (w, tv, st) →
      w.row.node = .comp f g → coreKind localL stripL leafL (.comp f g) = .local →
      ∃ k : Fin (Kmax + 1), ξ (tokOfBlock (coreArmBlock Wk Ev leafL nC carries st f)) = .local k ∧
        ∀ z, D z → ((w.row.y z).take (nVars f) ++ oracleTurnsK hr (AZ z) (OZ z) KT f w.row.off).length = k) :
    ∀ w tv st f g, CoreReachedAt Wk Ev leafL nC carries (CoreVisit.armCR Wk v cl U, tq, β) (w, tv, st) →
      w.row.node = .comp f g → coreKind localL stripL leafL (.comp f g) = .local → ∀ z, D z →
        ((routeKq Tb LB Gl R₀ H d eSt sitesP code₀ locLP stripLP leafLP hr KT readers unL Omax tokP bits islLP inLP
            Wk.code r hr0 (coreKindOf (ξ (rootAt tv (.comp f g))))).run
            ((x, (pc, rootAt tv (.comp f g), ξ (rootAt tv (.comp f g)))), List.ofFn z) : ℕ) =
          valueCode readers d (ξ (rootAt tv (.comp f g)))
            (coreLocalValue Wk.code w f (oracleTurnsK hr (AZ z) (OZ z) KT f w.row.off) z) := by
  intro w tv st f g hR hn hk z hz
  obtain ⟨kk, hξ, hlen⟩ := hshapeLocal w tv st f g hR hn hk
  rw [htok w tv st f g hR hn hk] at hξ
  rw [hξ]
  exact routeKqLocal (enc := encZ z) (sv := svJZ z) (oJ := oJZ z) (ρ₀ := ρZ z) hpc (hisl z hz) (he z hz)
    (hsites z hz) hloc hstrip hJ hpf hwalk (h₀ z hz) hU hlocL hstripL hleafL (AZ z) (OZ z) (hden z hz) hR hn hk kk
    (hlen z hz) (hcount _)

omit [Inhabited St] in
/-- **The labels of the directions of the reached word subdivisions of a core at the route** (Lemma 14.36; the
hypothesis `hlabDir` of `coreReadPlaces_route`): the code of the label of the directions of the visit at every
column and tuple of the domain, when the program of the data of the directions reads them at the frames of the walk
of the core (`probeDirPL_eq`). -/
theorem routeLabDir {D : (Fin N → Fin d) → Prop} (eIZ : (Fin N → Fin d) → WEnvL Tb Gl R₀ H d)
    (frZ : (Fin N → Fin d) → WFrame (LiftSt H RT.Perms) St) (svZ : (Fin N → Fin d) → St)
    (bZ : (Fin N → Fin d) → TDBase Tb Gl) (oJZ : (Fin N → Fin d) → ℕ) (ρZ : (Fin N → Fin d) → H)
    (svJZ : (z : Fin N → Fin d) → (Wk.AL z).Sel) (encZ : (z : Fin N → Fin d) → (Wk.AL z).Sel → St)
    (hpc : pc < c.tokens.length)
    (hisl : ∀ z, D z → islLP.run ((x, List.ofFn z), pc) = (eIZ z, (frZ z, svZ z)))
    (he : ∀ z, D z → (envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), List.ofFn z), bZ z) =
      eIZ z)
    (hsites : ∀ z, D z → sitesP.run (eIZ z, (frZ z, svZ z)) = List.replicate qJ none ++
      (probeSitesOfG (liftTenSt Wk.code Wk.act Wk.inProgram Wk.outP (List.ofFn z)) (liftCompR 0) (Wk.AL z).take
        (Wk.AL z).drop Wk.ws isLocal isStripP (.comp cl U) qJ vJ (oJZ z) ((ρZ z, 1, 1) : LiftSt H RT.Perms)
          (svJZ z)).map (Option.map (frEnc (encZ z))))
    (hloc : ∀ f, isLocal f = true → (∀ f' g', f ≠ .comp f' g') ∧ ∀ f' g', f ≠ .tensor f' g')
    (hstrip : ∀ f g, isStripP (.comp f g) = true → ((∀ f' g', f ≠ .comp f' g') ∧ ∀ f' g', f ≠ .tensor f' g') ∧
      ∃ w₁ C w₂, g = .tensor (.identity w₁) (.tensor C (.identity w₂)))
    (hJ : SubAt c 0 0 (.comp cl U) qJ vJ) (hpf : ProbeForm isLocal isStripP (isLeafC leafL) (.comp cl U))
    (hwalk : (isLeafC leafL (.comp cl U) || occReadNode carries cl U) = false)
    (h₀ : ∀ z, D z → CoreFrameRel Wk Prod.fst visTok z (List.ofFn z) (CoreVisit.armCR Wk v cl U, tq, β)
      (pArmCRG (liftCompR 0 : LiftSt H RT.Perms → _)
        (0, rootAt qJ (.comp cl U), vJ, oJZ z, ((ρZ z, 1, 1) : LiftSt H RT.Perms), svJZ z) cl U) U)
    (dirLP : Program (RPt Tb Gl R₀ H d (St := St)) ((Fin M.blocks → Ev.P.Entry) × RT.Perms × RT.Perms)
      (rptBits Tb LB Gl R₀ H d eSt) (prodBitEncoding (pcolBits Ev.P LB) (prodBitEncoding permsBits permsBits)))
    (hdirAt : ∀ z, D z → ∀ u fr, (u, fr) ∈ walkVisitList carries (isLeafC leafL) pArmCLG
        (pArmCRG (liftCompR 0 : LiftSt H RT.Perms → _))
        (pArmTLG (liftTenSt Wk.code Wk.act Wk.inProgram Wk.outP (List.ofFn z)) (Wk.AL z).take Wk.ws)
        (pArmTRG (Wk.AL z).drop Wk.ws)
        (.comp cl U) (0, rootAt qJ (.comp cl U), vJ, oJZ z, ((ρZ z, 1, 1) : LiftSt H RT.Perms), svJZ z) →
      coreKind localL stripL leafL u = .strip →
      dirLP.run ((eIZ z, (frZ z, svZ z)), fr.2.1) =
        (fun col => evalPL Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws (Wk.AL z) Ev.P Ev.isLocal Ev.isStripP (Ev.LH z)
          (Ev.SH z) (Ev.PH z) u (yseg (List.ofFn z) fr.2.2.1 u) fr.2.2.2.1 fr.2.2.2.2.1.1 fr.2.2.2.2.1.2.1
          fr.2.2.2.2.1.2.2 fr.2.2.2.2.2 col,
          topCL Wk.code Wk.act Wk.inProgram Wk.outP u (yseg (List.ofFn z) fr.2.2.1 u) fr.2.2.2.2.1.1, fr.2.2.2.2.1.2.1))
    (ok : H → Fin M.blocks → Prop) (hdir : coreDirN Ev.P + 1 ≤ r) :
    ∀ w tv st f g, CoreReachedAt Wk Ev leafL nC carries (CoreVisit.armCR Wk v cl U, tq, β) (w, tv, st) →
      w.row.node = .comp f g → coreKind localL stripL leafL (.comp f g) = .strip → ∀ col z,
        CoreVisit.entryNZ Wk Ev ok D w col z →
          (coreDirQ (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB) eSt bits d
              (routeIslInProgram Tb LB Gl R₀ H d eSt bits islLP) (upToRootProgram Tb LB Gl R₀ H d) Ev.P LB
              (dirLP.comp (dropTcProgram Tb LB Gl R₀ H d eSt)) r (Fin.castLE hdir)).run
              ((x, (pc, rootAt tv (.comp f g), col)), List.ofFn z) =
            Fin.castLE hdir (dirLabel Wk Ev w col z) := by
  intro w tv st f g hR hn hk col z hz
  have hD : D z := hz.2.1
  rw [← hn]
  exact routeDirQ_visit (enc := encZ z) (sv := svJZ z) (oJ := oJZ z) (ρ₀ := ρZ z) hpc (hisl z hD) (he z hD)
    (hsites z hD) hloc hstrip hJ hpf hwalk (h₀ z hD) dirLP (hdirAt z hD) hR (hn ▸ hk) col (Fin.castLE hdir)

end Visits

end SymPlGH.Evaluation.Odd.Record.EvenProg
