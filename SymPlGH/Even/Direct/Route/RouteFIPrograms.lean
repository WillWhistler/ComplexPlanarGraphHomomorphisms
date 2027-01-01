module

public import SymPlGH.Even.Direct.Route.RouteTokenFields
public import SymPlGH.Even.Direct.RouteCore.RouteCoreShapes
public import SymPlGH.Evaluation.Odd.Record.Core.CoreStripReads
public import SymPlGH.Evaluation.Odd.Record.Core.CoreStripSites
public import SymPlGH.Evaluation.Odd.Record.EnvWordOffsets
public import SymPlGH.Even.Direct.Route.RouteOkSegP
public import SymPlGH.Even.Direct.Route.RouteOkvLast
public import SymPlGH.Even.Direct.RouteCore.RouteCorePlaces

/-!
# The programs of the tokens read by the further definitions of the fold

Lemmas 14.36 and 14.37 (Theorem 14.1: the data of
the nodes are read at their root tokens), at the lifts of the letters (Lemma 14.24).

The further definitions of the fold are programs of the environment of the walk at the lifts paired with the context
(`pairEnvProgram`). The data they read at a token are read on the environment alone: a program of the environment, or of the
environment and a key, is read on the paired environment through its second component (`pairOnProgram`, `pairAtProgram`). On the
environment of the walk at the lifts the further definitions read

* the tokens and the tags of the tokens (`EvenProg.elToks`, `EvenProg.tagELP`), the first tokens of the subterms, the
  offsets of the word nodes and the permutations of the input and output words at the root tokens;
* the test of the transport tokens: the tag `2` of a table and the label of the transports (`fiTrP`, `fiTrProgram_run`);
* the positions of the tokens and the test of the word nodes at a token (`fiRangeProgram`, `fiWordP`);
* the island cores visited by the walk (`fiCoresProgram`, by `coreDataProgram`), the word subdivisions of a core (`fiSitesP`, by
  `coreStripSitesProgram`, the length of a subdivision the number of its letters) and the readings of the word subdivisions
  of the visited cores (`fiDescsProgram`, by `stripDescsProgram`), with the block tests of the island cores and of the leaves of
  their walks and the kinds of the nodes of the probe walk;
* the frame of a token (`fiFrameP`): the token, the offset of its word nodes and the site of the token, the right lift
  and the twist at which the evaluator reads the node rooted there (`fiTokSitesProgram`); the sites of the environment of an
  expression are the sites of the expression (`fiTokSitesProgram_run`), so at the root token of every node reached by the
  walk the frame carries the right lift of the node (`fiFrameP_visit`);
* the letter of the last current of the source port of the node at a token (`fiEndProgram`), read off the context, at which
  the test of the read table at a transport token is the test at the slots of that letter (`fiOkvP_table`);
* the place of the label of the direction of a column at a token (`fiDirLabP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps WEnvL wenvLBits)

/-! ## Programs of the environment on the paired environment -/

section Pair

variable {I E : Type} (eI : BitEncoding I) (eE : BitEncoding E)

/-- **A program of the environment, read on the environment paired with the context.** -/
def pairOnProgram {α : Type} {eα : BitEncoding α} (p : Program E α eE eα) : Program (I × E) α (prodBitEncoding eI eE) eα :=
  p.comp (projectSecond _ _)

/-- Running the program `pairOnProgram eI eE p` on `e` returns `p.run e.2`. -/
@[simp] theorem pairOnProgram_run {α : Type} {eα : BitEncoding α} (p : Program E α eE eα) (e : I × E) :
    (pairOnProgram eI eE p).run e = p.run e.2 := by
  simp [pairOnProgram]

/-- **A program of the environment and a key, read on the environment paired with the context.** -/
def pairAtProgram {β α : Type} {eβ : BitEncoding β} {eα : BitEncoding α} (p : Program (E × β) α (prodBitEncoding eE eβ) eα) :
    Program ((I × E) × β) α (prodBitEncoding (prodBitEncoding eI eE) eβ) eα :=
  p.comp (((projectSecond _ _).comp (projectFirst _ _)).fanout (projectSecond _ _))

/-- Running the program `pairAtProgram eI eE p` on `(e, b)` returns `p.run (e.2, b)`. -/
@[simp] theorem pairAtProgram_run {β α : Type} {eβ : BitEncoding β} {eα : BitEncoding α}
    (p : Program (E × β) α (prodBitEncoding eE eβ) eα) (e : I × E) (b : β) :
    (pairAtProgram eI eE p).run (e, b) = p.run (e.2, b) := by
  simp [pairAtProgram]

/-- **A program of a datum and the environment, read on the datum and the environment paired with the context.** -/
def pairSndProgram {β α : Type} {eβ : BitEncoding β} {eα : BitEncoding α} (p : Program (β × E) α (prodBitEncoding eβ eE) eα) :
    Program (β × (I × E)) α (prodBitEncoding eβ (prodBitEncoding eI eE)) eα :=
  p.comp ((projectFirst _ _).fanout ((projectSecond _ _).comp (projectSecond _ _)))

/-- Running the program `pairSndProgram eI eE p` on `(b, e)` returns `p.run (b, e.2)`. -/
@[simp] theorem pairSndProgram_run {β α : Type} {eβ : BitEncoding β} {eα : BitEncoding α}
    (p : Program (β × E) α (prodBitEncoding eβ eE) eα) (b : β) (e : I × E) :
    (pairSndProgram eI eE p).run (b, e) = p.run (b, e.2) := by
  simp [pairSndProgram]

end Pair

/-! ## The tokens on the environment of the walk at the lifts -/

section Tokens

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (H : Type) [Fintype H] [DecidableEq H] (d : ℕ)

local notation "EL" => WEnvL Tb Gl R₀ H d
local notation "PEL" => prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB

/-- **The label of the table at a token**, the number of its token. -/
def fiLabelProgram : Program (EL × ℕ) ℕ PEL NB :=
  (projectFirst _ _).comp ((projectSecond _ _).comp
    (EvenProg.elTokAt Tb LB Gl R₀ H d (EvenProg.elPosProgram Tb LB Gl R₀ H d)))

/-- Running the program `fiLabelProgram Tb LB Gl R₀ H d` on `x` returns `(EvenProg.tokAt x.1.1.1.1
x.2).2.1`. -/
@[simp] theorem fiLabelProgram_run (x : EL × ℕ) :
    (fiLabelProgram Tb LB Gl R₀ H d).run x = (EvenProg.tokAt x.1.1.1.1 x.2).2.1 := by
  simp [fiLabelProgram]

/-- **The test of the transport tokens** (Lemma 14.36): the token of a table with the label `trLabel` of the
transports. -/
def fiTrP (trLabel : ℕ) : Program (EL × ℕ) Bool PEL BB :=
  EvenProg.andBP (EvenProg.isNatProgram (EvenProg.tagELP Tb LB Gl R₀ H d) 2)
    (EvenProg.isNatProgram (fiLabelProgram Tb LB Gl R₀ H d) trLabel)

/-- Running the transport test program tests whether the token is a transport table. -/
theorem fiTrProgram_run (trLabel : ℕ) (x : EL × ℕ) :
    (fiTrP Tb LB Gl R₀ H d trLabel).run x =
      (decide ((EvenProg.tokAt x.1.1.1.1 x.2).1 = 2) && decide ((EvenProg.tokAt x.1.1.1.1 x.2).2.1 = trLabel)) := by
  simp [fiTrP]

/-- **The test passes at the root token of a table exactly at the label of the transports**: the token of a table
`(l, p, p')` is `(2, l, p, p')`. -/
theorem fiTrProgram_table (trLabel : ℕ) (x : EL × ℕ) {l : ℕ} {p p' : ℕ × Bool}
    (ht : EvenProg.tokAt x.1.1.1.1 x.2 = (2, l, p, p')) :
    (fiTrP Tb LB Gl R₀ H d trLabel).run x = decide (l = trLabel) := by
  rw [fiTrProgram_run, ht]
  simp

/-- **The positions of the tokens**, as a program. -/
def fiRangeProgram : Program EL (List ℕ) (wenvLBits Tb LB Gl R₀ H d) (listBitEncoding NB) :=
  (EvenProg.rangeOfProgram ctokenBits).comp (EvenProg.elToks Tb LB Gl R₀ H d)

/-- Running the program `fiRangeProgram Tb LB Gl R₀ H d` on `e` returns `List.range e.1.1.1.length`. -/
@[simp] theorem fiRangeProgram_run (e : EL) : (fiRangeProgram Tb LB Gl R₀ H d).run e = List.range e.1.1.1.length := by
  simp [fiRangeProgram, EvenProg.rangeOfProgram_run]

/-- **The offset of the word nodes before the subterm rooted at a token**, as a program. -/
def fiOffAtProgram : Program (EL × ℕ) ℕ PEL NB :=
  (EvenProg.envOffProgram Tb LB Gl R₀ H d).comp ((projectFirst _ _).fanout (EvenProg.startELP Tb LB Gl R₀ H d))

/-- Running the offset program returns the environment offset at the start of the token. -/
@[simp] theorem fiOffAtProgram_run (e : EL) (t : ℕ) :
    (fiOffAtProgram Tb LB Gl R₀ H d).run (e, t) =
      (EvenProg.envOffProgram Tb LB Gl R₀ H d).run (e, (EvenProg.startELP Tb LB Gl R₀ H d).run (e, t)) := by
  simp [fiOffAtProgram]

end Tokens

/-! ## The island cores and their word subdivisions -/

section Cores

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (H : Type) [Group H] [Fintype H] [DecidableEq H] (d : ℕ)
  (islandTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB)
  (carriesC : Fin R₀.signature.coupons → Bool) {d₀ : ℕ} (code₀ : R₀.Perms ↪ Fin d₀)
  (locLP stripLP leafLP : Program ℕ Bool NB BB) (ρ₀ σ₀ : H)

local notation "EL" => WEnvL Tb Gl R₀ H d
local notation "ELB" => wenvLBits Tb LB Gl R₀ H d
local notation "PEL" => prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB

variable (islCP : Program (WEnvL Tb Gl R₀ H d × ℕ) Bool (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB) BB)

/-- **The island cores visited by the walk** on the environment of the walk at the lifts (`coreDataProgram`): at the block
test of the island cores and the occurrences read at their outputs, and the island test of the composites. -/
def fiCoresProgram : Program EL (List (ℕ × ℕ × ℕ × H)) ELB (listBitEncoding (coreDataBits H)) :=
  coreDataProgram ELB ctokenBits (EvenProg.elToks Tb LB Gl R₀ H d) (EvenProg.tagELP Tb LB Gl R₀ H d)
    (EvenProg.startELP Tb LB Gl R₀ H d) (routeIslOccP Tb LB Gl R₀ H d islandTokProgram carriesC)
    (EvenProg.liftInPP (EvenProg.elLRecs Tb LB Gl R₀ H d)) (EvenProg.liftOutPP (EvenProg.elLRecs Tb LB Gl R₀ H d))
    (EvenProg.islELP Tb LB Gl R₀ H d islandTokProgram) ρ₀ σ₀

variable {G : Type} (eG : BitEncoding G)
  (jbP : Program (WEnvL Tb Gl R₀ H d × ℕ) G (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB) eG)
  (ksP : Program (WEnvL Tb Gl R₀ H d × ℕ) (List ℕ) (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB)
    (listBitEncoding NB))

variable {Ξ : Type} (eΞ : BitEncoding Ξ) (ξS : Ξ)
  (yoffP : Program (WEnvL Tb Gl R₀ H d × ℕ) ℕ (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB) NB)
  (farP dualP : Program (WEnvL Tb Gl R₀ H d × (ℕ × ℕ)) ℕ
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (prodBitEncoding NB NB)) NB)

/-- **The readings of the word subdivisions of the visited cores** on the environment of the walk at the lifts
(`stripDescsProgram`), at the same tests and kinds. -/
def fiDescsProgram : Program EL (List (ℕ × ℕ × (Ξ × Option ℕ))) ELB (listBitEncoding (stripDescBits eΞ)) :=
  stripDescsProgram (H := H) ELB ctokenBits (EvenProg.elToks Tb LB Gl R₀ H d) (EvenProg.tagELP Tb LB Gl R₀ H d)
    (EvenProg.startELP Tb LB Gl R₀ H d) (routeIslOccP Tb LB Gl R₀ H d islandTokProgram carriesC)
    (EvenProg.liftInPP (EvenProg.elLRecs Tb LB Gl R₀ H d)) (EvenProg.liftOutPP (EvenProg.elLRecs Tb LB Gl R₀ H d))
    (EvenProg.islELP Tb LB Gl R₀ H d islandTokProgram) ρ₀ σ₀
    islCP
    (EvenProg.routeKindP Tb LB Gl R₀ H d code₀ locLP stripLP leafLP) eΞ ξS ksP yoffP farP dualP

end Cores

/-! ## The frames of the tokens -/

section Frames

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (H : Type) [Group H] [Fintype H] [DecidableEq H] (d : ℕ)
  (islandTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB)
  (carriesC : Fin R₀.signature.coupons → Bool) (ρ₀ σ₀ : H)

local notation "EL" => WEnvL Tb Gl R₀ H d
local notation "ELB" => wenvLBits Tb LB Gl R₀ H d
local notation "PEL" => prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB

/-- **The sites of the tokens** on the environment of the walk at the lifts (`EvenProg.sitesP`): the right lift and
the twist at which the evaluator reads the node rooted at every token, from the site `(ρ₀, σ₀)` of the root, at the
block test of the island cores and of the occurrences read at their outputs. -/
def fiTokSitesProgram : Program EL (List (Option (H × H))) ELB (listBitEncoding (optionBitEncoding (liftPairBits H))) :=
  EvenProg.sitesP (H := H) ELB ctokenBits (EvenProg.elToks Tb LB Gl R₀ H d) (EvenProg.tagELP Tb LB Gl R₀ H d)
    (EvenProg.startELP Tb LB Gl R₀ H d) (routeIslOccP Tb LB Gl R₀ H d islandTokProgram carriesC)
    (EvenProg.liftInPP (EvenProg.elLRecs Tb LB Gl R₀ H d)) (EvenProg.liftOutPP (EvenProg.elLRecs Tb LB Gl R₀ H d))
    ρ₀ σ₀

/-- **The frame of a token** (Lemma 14.36): the token, the offset of the word nodes before the subterm rooted at it,
and the right lift and the twist of its site (`(1, 1)` at a token without site). -/
def fiFrameP : Program (EL × ℕ) (ℕ × ℕ × H × H) PEL (tokFrameBits (liftBits H)) :=
  (projectSecond _ _).fanout ((fiOffAtProgram Tb LB Gl R₀ H d).fanout ((optionGetD (liftPairBits H) (1, 1)).comp
    (EvenProg.getDP (projectSecond _ _) ((fiTokSitesProgram Tb LB Gl R₀ H d islandTokProgram carriesC ρ₀ σ₀).comp
      (projectFirst _ _)) none)))

/-- Running the frame program returns the token, its offset and its sites. -/
theorem fiFrameProgram_run (e : EL) (t : ℕ) :
    (fiFrameP Tb LB Gl R₀ H d islandTokProgram carriesC ρ₀ σ₀).run (e, t) =
      (t, (fiOffAtProgram Tb LB Gl R₀ H d).run (e, t),
        (((fiTokSitesProgram Tb LB Gl R₀ H d islandTokProgram carriesC ρ₀ σ₀).run e).getD t none).getD (1, 1)) := by
  simp [fiFrameP]

/-- **At a token with a site the frame carries the site.** -/
theorem fiFrameProgram_site (e : EL) (t : ℕ) {ρ σ : H}
    (hs : ((fiTokSitesProgram Tb LB Gl R₀ H d islandTokProgram carriesC ρ₀ σ₀).run e).getD t none = some (ρ, σ)) :
    (fiFrameP Tb LB Gl R₀ H d islandTokProgram carriesC ρ₀ σ₀).run (e, t) =
      (t, (fiOffAtProgram Tb LB Gl R₀ H d).run (e, t), ρ, σ) := by
  rw [fiFrameProgram_run, hs]
  rfl

end Frames

/-! ## The letter of the last current at a token and the labels of the directions -/

section Ends

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {d : ℕ} {B : Type} (eB : BitEncoding B)
  (lo : (ℕ × Bool) → Fin R₀.letters) (letterP : Program (ℕ × Bool) ℕ PB NB)
  (letter_run : ∀ x, letterP.run x = (lo x).val) {I E : Type} (eI : BitEncoding I) (eE : BitEncoding E)
  (envInP : Program (I × List (Fin d)) (EnvE R₀ d B) (prodBitEncoding eI (listBitEncoding (finBitEncoding d)))
    (envEBits eB))

/-- **The letter of the last current of the source port of the node at a token** (`routeEndProgram`), on the environment
paired with the context: read off the expression and the program of the context at the empty tuple. -/
def fiEndProgram : Program ((I × E) × ℕ) (Option (Fin R₀.letters)) (prodBitEncoding (prodBitEncoding eI eE) NB)
    (optionBitEncoding (finBitEncoding R₀.letters)) :=
  (routeEndProgram eB lo letterP letter_run).comp
    (((envInP.comp ((Program.identity eI).fanout (constant eI (listBitEncoding (finBitEncoding d)) []))).comp
      ((projectFirst _ _).comp (projectFirst _ _))).fanout (projectSecond _ _))

/-- Running the program `fiEndProgram eB lo letterP letter_run eI eE envInP` on `(e, t)` returns
`(routeEndProgram eB lo letterP letter_run).run (envInP.run (e.1, []), t)`. -/
theorem fiEndProgram_run (e : I × E) (t : ℕ) :
    (fiEndProgram eB lo letterP letter_run eI eE envInP).run (e, t) =
      (routeEndProgram eB lo letterP letter_run).run (envInP.run (e.1, []), t) := by
  simp [fiEndProgram]

/-- **The place of the label of the direction of a column at a token** (Lemma 14.36): after the labels `L0P` read
off the context, the labels of the directions token by token, `nb` columns each. -/
def fiDirLabP (L0P : Program I ℕ eI NB) (nb : ℕ) :
    Program ((I × E) × (ℕ × (ℕ × ℕ))) ℕ (keyInBits (prodBitEncoding eI eE)) NB :=
  EvenProg.addP (L0P.comp ((projectFirst _ _).comp (projectFirst _ _)))
    (EvenProg.addP (CoreProg.natMulProgram ((projectFirst _ _).comp (projectSecond _ _)) (CoreProg.natProgram nb))
      ((projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _))))

/-- Running the program `fiDirLabP eI eE L0P nb` on `(e, (t, (col, a)))` returns `L0P.run e.1 + (t *
nb + col)`. -/
theorem fiDirLabProgram_run (L0P : Program I ℕ eI NB) (nb : ℕ) (e : I × E) (t col a : ℕ) :
    (fiDirLabP eI eE L0P nb).run (e, (t, (col, a))) = L0P.run e.1 + (t * nb + col) := by
  simp [fiDirLabP]

end Ends

/-! ## The frames at the nodes reached by the walk -/

section FrameVisits

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {Tb : EvenTables M hsize Λ val}
  {LB : LedgerOps Λ} {Gl : List ℕ} {R₀ : RecordDatum L} {H : Type} [Group H] [Fintype H] [DecidableEq H] {d : ℕ}
  {T : LiftedLetters RT R₀.letters H} {act : H → RT.Perms → RT.Perms} {X : CompressedExpansion R₀.signature}
  {letterP : Program (ℕ × Bool) ℕ PB NB} {letter_run : ∀ x, letterP.run x = (X.letterOf x).val}
  {code : RT.Perms ↪ Fin d} {d₀ : ℕ} {code₀ : R₀.Perms ↪ Fin d₀}
  {c : CExpr R₀.signature} {P₀ : DecoProgram} {y : List (Fin d)} {b : EvenProg.TDBase Tb Gl}
  {e : WEnvL Tb Gl R₀ H d}

/-- **The sites of the tokens of the environment of an expression are the sites of the expression** (`tokenSitesOf`
at the site `(ρ₀, σ₀)` of the root), at the island test computed by the island program on tokens. -/
theorem fiTokSitesProgram_run
    (he : (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e)
    (islandTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB) (isIslandC : CExpr R₀.signature → Bool)
    (hisl : ∀ s : CExpr R₀.signature, islandTokProgram.run s.tokens = isIslandC s)
    (carriesC : Fin R₀.signature.coupons → Bool) (ρ₀ σ₀ : H) :
    (fiTokSitesProgram Tb LB Gl R₀ H d islandTokProgram carriesC ρ₀ σ₀).run e =
      tokenSitesOf (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀)) carriesC
        isIslandC c ρ₀ σ₀ := by
  rw [fiTokSitesProgram, EvenProg.sitesP_run, routeTok_len he]
  exact tokenSites_eq (inProgram := EvenProg.inPC T X (eraseDecorated P₀)) (outP := EvenProg.outPC T X (eraseDecorated P₀))
    (carries := carriesC) (island := isIslandC) _ _ _ _ _ c (fun f g q v hs => routeTok_tagC he hs)
    (fun f g q v hs => routeTok_tagT he hs) (fun s q v hs hl => routeTok_tagL he hs hl)
    (fun f g q v hs => routeTok_isl he islandTokProgram isIslandC hisl carriesC hs)
    (fun s q v hs => routeTok_start he hs) (fun s q v hs => routeTok_inPt he hs)
    (fun s q v hs => routeTok_outPt he hs) ρ₀ σ₀

variable {R : RecordDatum L} {readers : Fin R₀.letters → ℕ} {d' : ℕ} {code' : R.Perms ↪ Fin d'}
  {act' : H → R.Perms → R.Perms} {ws : WordProgram}
  {mv : R.Perms → H → List (Σ a : Fin R₀.letters, Fin (readers a)) → List (Σ a : Fin R₀.letters, Fin (readers a))}
  {Z : Type} {AL : Z → LiftSelAlg R₀.letters readers R.Perms H mv}
  {HoutL : (z : Z) → CExpr R₀.signature → List (Fin d') → ℕ → H → (AL z).Sel → (AL z).Sel}

/-- **At the root token of a node reached by the walk the frame carries the right lift of the node** (Lemma 14.36;
the hypothesis `hfr` of the ok fibres): the walk from a root at the expression of the environment and at the right
lift `ρ₀` of the sites, at the permutations of the input and output words of the program of the environment. -/
theorem fiFrameP_visit
    (he : (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e)
    (islandTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB) (isIslandC : CExpr R₀.signature → Bool)
    (hisl : ∀ s : CExpr R₀.signature, islandTokProgram.run s.tokens = isIslandC s)
    (carriesC : Fin R₀.signature.coupons → Bool) (ρ₀ σ₀ : H)
    {v₀ v : RowVisit R₀.signature H Z (fun z => (AL z).Sel) d'} {q : ℕ}
    (hv : RowVisitsAt code' act' (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀)) ws
      AL HoutL carriesC isIslandC v₀ v q)
    (hroot : v₀.node = c) (hρ : v₀.ρ = ρ₀) :
    ∃ σ, (fiFrameP Tb LB Gl R₀ H d islandTokProgram carriesC ρ₀ σ₀).run (e, EvenProg.rootAt q v.node) =
      (EvenProg.rootAt q v.node, (fiOffAtProgram Tb LB Gl R₀ H d).run (e, EvenProg.rootAt q v.node), v.ρ, σ) := by
  obtain ⟨s, pre, post, h, hl⟩ := EvenProg.tokenSites_rowVisit hv σ₀
  obtain ⟨l, hlast⟩ := tokenSitesOf_eq_append (EvenProg.inPC T X (eraseDecorated P₀))
    (EvenProg.outPC T X (eraseDecorated P₀)) carriesC isIslandC v.node v.ρ s
  have hlen := length_tokenSitesOf (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀))
    carriesC isIslandC v.node v.ρ s
  have hpos := EvenProg.tokens_length_pos v.node
  refine ⟨s, fiFrameProgram_site Tb LB Gl R₀ H d islandTokProgram carriesC ρ₀ σ₀ e _ ?_⟩
  rw [fiTokSitesProgram_run he islandTokProgram isIslandC hisl carriesC ρ₀ σ₀, ← hroot, ← hρ, h, hlast]
  have hidx : EvenProg.rootAt q v.node = (pre ++ l).length := by
    rw [hlast, List.length_append, List.length_singleton] at hlen
    simp only [EvenProg.rootAt, List.length_append]
    omega
  have hl' : pre ++ (l ++ [some (v.ρ, s)]) ++ post = (pre ++ l) ++ (some (v.ρ, s) :: post) := by simp
  rw [hl', hidx, List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _), Nat.sub_self]
  rfl

end FrameVisits

/-! ## The test of the read table at the transport tokens -/

section Okv

variable {L : ExactFieldPresentation} {RT R₀ : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) {d : ℕ} {B : Type} (eB : BitEncoding B)
  (lo : (ℕ × Bool) → Fin R₀.letters) (letterP : Program (ℕ × Bool) ℕ PB NB)
  (letter_run : ∀ x, letterP.run x = (lo x).val) {I E : Type} (eI : BitEncoding I) (eE : BitEncoding E)
  (envInP : Program (I × List (Fin d)) (EnvE R₀ d B) (prodBitEncoding eI (listBitEncoding (finBitEncoding d)))
    (envEBits eB)) (eH : BitEncoding H) (nb nP : ℕ) (reachedT : H → Fin nb → Prop)
  (okT : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) → Fin nb → Fin nP → Prop)

/-- **The root token of a table node is its token** `(2, l, p, p')`. -/
theorem fi_table_tok {c : CExpr R₀.signature} {l : ℕ} {p p' : ℕ × Bool} {q v : ℕ}
    (hs : EvenProg.SubAt c 0 0 (.table l p p') q v) (t₀ : CToken) :
    c.tokens.getD (EvenProg.rootAt q (CExpr.table (S := R₀.signature) l p p')) t₀ = (2, l, p, p') := by
  rw [List.getD_eq_getElem?_getD, EvenProg.tokAt_root c hs]
  rfl

end Okv

end SymPlGH.Record.Direct
