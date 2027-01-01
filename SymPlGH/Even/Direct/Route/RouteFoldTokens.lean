module

public import SymPlGH.Even.Direct.Route.RouteTokenFields
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkAt
public import SymPlGH.Even.Direct.Route.RouteEnvIn
public import SymPlGH.Even.Direct.Route.RouteLiftedInputs
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeOut

/-!
# The data of the nodes at their root tokens along the walks of the texts of the route

For Lemmas 14.36 and 14.37: the supports of all nodes are computed in polynomial time, from the leaves upwards, over
the compressed positions, read in the labelled frame of Lemma 14.24.

The fold of the support at a context runs over the postfix tokens of the text of its walk (`RouteWalkAt`), on the
environment of the walk at the lifts of the context. When the environment program reads off every context, at the
empty tuple, the expression of its walk and a decorated program whose word program is that of the walk
(`RouteEnvWalks`), the programs of the tokens return, at the root token of every subterm of the expression of the walk,
its tag (`routeFoldTok_tagC`, `routeFoldTok_tagT`, `routeFoldTok_tagL`), its first token (`routeFoldTok_start`),
whether it is read as one block (`routeFoldTok_isl`), the permutations of its input and output words as the walk has
them (`routeFoldTok_inPt`, `routeFoldTok_outPt`), and the offsets of the word nodes grow by the word nodes of the first
arm (`routeFoldTok_offC`, `routeFoldTok_offT`); the tokens of the environment are those of the expression of the walk
(`routeFoldTok_len`), and the offset at the first token is the offset of the root of the walk (`routeFoldTok_off0`).

The environment program of an entry of the route (`routeEnvInP`) gives the environment of the fold
(`routeFoldEnvP`, `routeFoldEnvP_run`); it reads off the walks when the expression of the walk at every context is the
renamed expression of the entry and its word program is that of the compact program of the entry
(`routeEnvWalks_routeEnvIn`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB tableB)
open SymPlGH.Record.Direct.CutGraph (kPSB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps WEnvL wenvLBits SubAt envBaseProgram letterBits permsBits swBits
  colBits eBits)

/-! ## The environment of the fold at an entry of the route -/

section Env

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) {d : ℕ} (code : RT.Perms ↪ Fin d)
  (trProgram : Program (Letter × ℕ) ℕ (prodBitEncoding letterBits NB) NB)
  (leafP : Program (RT.Perms × SelWord RT) (Fin M.blocks → Tb.Entry) (prodBitEncoding permsBits swBits)
    (colBits Tb LB)) (LK : ℕ)
  (cupFbP : Program (Word × RT.Perms × SelWord RT × Fin M.blocks) Tb.Entry
      (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (finBitEncoding M.blocks)))) (eBits Tb LB))
  (capFbP : Program (Word × RT.Perms × SelWord RT × SelWord RT × Fin M.blocks) Tb.Entry
      (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (prodBitEncoding swBits (finBitEncoding M.blocks))))) (eBits Tb LB))
  (clP : Program ℕ (Fin RT.letters) NB (finBitEncoding RT.letters))
  (trFbP : Program (Word × ℕ × RT.Perms × SelWord RT × Fin M.blocks) Tb.Entry
    (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding NB (prodBitEncoding permsBits (prodBitEncoding swBits
      (finBitEncoding M.blocks))))) (eBits Tb LB)) (FbW Ks K : ℕ)
  {H : Type} [Group H] [Fintype H] [DecidableEq H] (T : LiftedLetters RT R₀.letters H)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (X : CompressedExpansion R₀.signature)
  (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = (X.letterOf x).val)
  (tl : Letter → H → Letter) (tlP : Program (Letter × H) Letter (prodBitEncoding PB (liftBits H)) PB)
  (htl : ∀ x l, tlP.run (x, l) = tl x l) (act : H → RT.Perms → RT.Perms)
  (slot0 : (a : Fin R₀.letters) → Fin (R₀.readerCount a))
  (loProgram : Program Letter (Fin R₀.letters) letterBits (finBitEncoding R₀.letters))
  (railP : Program (ℕ × Bool) Bool (prodBitEncoding NB BB) BB) (hrail : ∀ a, railP.run (dualLetter a) = railP.run a)
  (leafFlagP : Program ℕ Bool NB BB) {I : Type} (eI : BitEncoding I)
  (exprP : Program (I × List (Fin d)) (CExpr R₀.signature) (entryInBits eI d) compressBits)
  (PcP : Program (I × List (Fin d)) DecoProgram (entryInBits eI d) decoProgramBits)
  (phiP : Program (I × List (Fin d)) (List (ℕ × ℕ)) (entryInBits eI d) tableB)
  (sharedP : Program (I × List (Fin d)) (SharedPositions R₀) (entryInBits eI d) (sharedPositionsBits R₀))
  (origTP origIP : Program (I × List (Fin d)) (List (ℕ × List (KeyPiece R₀))) (entryInBits eI d) (kPSB R₀))
  (marksProgram : Program (I × List (Fin d)) (List ((ℕ × ℕ) × ℕ)) (entryInBits eI d)
    (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB)))
  (trLabel : ℕ) (stripLP : Program ℕ Bool NB BB) (c₀ : CExpr RT.signature) {d₀ : ℕ} (code₀ : R₀.Perms ↪ Fin d₀)

end Env

/-! ## The data at the root tokens along the walks of the texts -/

section Walk

attribute [local instance] Classical.propDecidable

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ}
  {C : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)} {L : ExactFieldPresentation} {f : ℂ → L.K}
  {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (C.datum f conj).Laws} {q : ℕ}
  {C₀ : EvenDatumCore K' e names dimOf}
  {A : Equiv.Perm V → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K}
  {act : Equiv.Perm V → (C.datum f conj).Perms → (C.datum f conj).Perms}
  {readers : Fin (C₀.datum f conj).letters → ℕ}
  {hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLiftedU C f conj s C₀).lo l a) = readers a}
  {hq : (C.datum f conj).slotWidth ≤ q} {d : ℕ} {code : (C.datum f conj).Perms ↪ Fin d}
  {hrd : ∀ a, (C.datum f conj).readerCount a ≤ d} {hrL : ∀ a, readers a ≤ d}
  {M : MoritaLines (C.datum f conj) laws}
  {τ : Equiv.Perm V → Equiv.Perm (Σ t, Fin ((C.datum f conj).slots t))}
  {X : CompressedExpansion (C₀.datum f conj).signature} {Asel : SymPlGH.Evaluation.Odd.Record.SelAlg (C.datum f conj)}
  {Φ : Finset (C.datum f conj).sorts} {words : List GroupWordNode} {op : Fin q → Fin q → Fin q → Fin q}
  {hop : TwistOperation ((C.datum f conj).sortFrame hq Φ) op}
  {couponOutL : Equiv.Perm V → Fin (C₀.datum f conj).signature.coupons → (C.datum f conj).Perms → TSel readers →
    TSel readers}
  {carries : Fin (C₀.datum f conj).signature.coupons → Bool} {island : CExpr (C₀.datum f conj).signature → Bool}
  {Context : Type}
  (RW : Context → RouteWalkAt C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
    couponOutL carries island)
  {lawsE : (C.datum f conj).Laws} {ME : MoritaLines (C.datum f conj) lawsE} {hsizeE : ∀ b, 0 < ME.size b}
  {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {Tb : EvenTables ME hsizeE Λ val} {LB : LedgerOps Λ} {Gl : List ℕ}
  {dE : ℕ} {act_e : Equiv.Perm V → (C.datum f conj).Perms → (C.datum f conj).Perms} {eI : BitEncoding Context}
  {envInP : Program (Context × List (Fin dE))
    (((CExpr (C₀.datum f conj).signature × DecoProgram) × List (Fin dE)) × EvenProg.TDBase Tb Gl)
    (prodBitEncoding eI (listBitEncoding (finBitEncoding dE))) (EvenProg.envLInBits Tb LB Gl (R₀ := C₀.datum f conj)
      (d := dE))}
  {letterP : Program (ℕ × Bool) ℕ PB NB} {letter_run : ∀ x, letterP.run x = (X.letterOf x).val}
  {codeE : (C.datum f conj).Perms ↪ Fin dE} {d₀ : ℕ} {code₀ : (C₀.datum f conj).Perms ↪ Fin d₀}

/-- **An environment program reads off the walks of the texts**: at every context, at the empty tuple, it returns the
expression of the walk of the context and a decorated program whose word program is the word program of the walk. -/
def RouteEnvWalks (envInP : Program (Context × List (Fin dE))
    (((CExpr (C₀.datum f conj).signature × DecoProgram) × List (Fin dE)) × EvenProg.TDBase Tb Gl)
    (prodBitEncoding eI (listBitEncoding (finBitEncoding dE))) (EvenProg.envLInBits Tb LB Gl (R₀ := C₀.datum f conj)
      (d := dE))) : Prop :=
  ∀ x, ∃ (P₀ : DecoProgram) (b : EvenProg.TDBase Tb Gl),
    envInP.run (x, []) = ((((RW x).c, P₀), []), b) ∧ eraseDecorated P₀ = (RW x).ws

set_option hygiene false in
/-- The environment of the fold at a context, as a program. -/
local notation "𝔼" => routeWalkEnvP Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) dE (routeLiftedU C f conj s C₀) act_e eI
  envInP X letterP letter_run codeE code₀

variable {RW}

/-- **The environment of the fold at a context is the environment of the walk at the lifts** of the expression of the
walk and of a decorated program whose word program is that of the walk. -/
theorem RouteEnvWalks.env (henv : RouteEnvWalks RW envInP) (x : Context) :
    ∃ (P₀ : DecoProgram) (b : EvenProg.TDBase Tb Gl), eraseDecorated P₀ = (RW x).ws ∧
      (EvenProg.envLP Tb LB Gl (routeLiftedU C f conj s C₀) X letterP letter_run codeE act_e code₀).run
        ((((RW x).c, P₀), []), b) = (𝔼).run x := by
  obtain ⟨P₀, b, h, hws⟩ := henv x
  exact ⟨P₀, b, hws, (routeWalkEnvProgram_run Tb LB Gl _ _ dE _ act_e eI envInP X letterP letter_run codeE code₀ x _ P₀ b
    h).symm⟩

/-- **The tag of the root token of a composite of the walk is `8`.** -/
theorem routeFoldTok_tagC (henv : RouteEnvWalks RW envInP) :
    ∀ x f₁ g₁ q' v, SubAt (RW x).c 0 0 (.comp f₁ g₁) q' v →
      (EvenProg.tagELP Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) dE).run ((𝔼).run x, EvenProg.rootAt q' (.comp f₁ g₁)) =
        8 := by
  intro x f' g q' v hs
  obtain ⟨P₀, b, -, he⟩ := henv.env x
  exact routeTok_tagC he hs

/-- **The tag of the root token of a tensor product of the walk is `9`.** -/
theorem routeFoldTok_tagT (henv : RouteEnvWalks RW envInP) :
    ∀ x f₁ g₁ q' v, SubAt (RW x).c 0 0 (.tensor f₁ g₁) q' v →
      (EvenProg.tagELP Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) dE).run ((𝔼).run x, EvenProg.rootAt q' (.tensor f₁ g₁))
        = 9 := by
  intro x f' g q' v hs
  obtain ⟨P₀, b, -, he⟩ := henv.env x
  exact routeTok_tagT he hs

/-- **The tag of the root token of a node of the walk read at its output is neither `8` nor `9`.** -/
theorem routeFoldTok_tagL (henv : RouteEnvWalks RW envInP) :
    ∀ x t q' v, SubAt (RW x).c 0 0 t q' v → IsLeafC t →
      (EvenProg.tagELP Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) dE).run ((𝔼).run x, EvenProg.rootAt q' t) ≠ 8 ∧
        (EvenProg.tagELP Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) dE).run ((𝔼).run x, EvenProg.rootAt q' t) ≠ 9 := by
  intro x s' q' v hs hl
  obtain ⟨P₀, b, -, he⟩ := henv.env x
  exact routeTok_tagL he hs hl

/-- **At the root token of a composite of the walk the block test is the island test or the test of an occurrence
read at its output** (Lemma 14.36, at a node with a fixed local map), where the island program computes the island
test of the walk on tokens. -/
theorem routeFoldTok_isl (henv : RouteEnvWalks RW envInP)
    (islandTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB)
    (hisl : ∀ t : CExpr (C₀.datum f conj).signature, islandTokProgram.run t.tokens = island t) :
    ∀ x f₁ g₁ q' v, SubAt (RW x).c 0 0 (.comp f₁ g₁) q' v →
      (routeIslOccP Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) dE islandTokProgram carries).run
        ((𝔼).run x, EvenProg.rootAt q' (.comp f₁ g₁)) = (island (.comp f₁ g₁) || occReadNode carries f₁ g₁) := by
  intro x f' g q' v hs
  obtain ⟨P₀, b, -, he⟩ := henv.env x
  exact routeTok_isl he islandTokProgram island hisl carries hs

/-- **The first token of a subterm of the walk is read at its root token.** -/
theorem routeFoldTok_start (henv : RouteEnvWalks RW envInP) :
    ∀ x t q' v, SubAt (RW x).c 0 0 t q' v →
      (EvenProg.startELP Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) dE).run ((𝔼).run x, EvenProg.rootAt q' t) = q' := by
  intro x s' q' v hs
  obtain ⟨P₀, b, -, he⟩ := henv.env x
  exact routeTok_start he hs

/-- **The permutation of the input word of a subterm is the one of the walk** (Lemma 14.37): read at its root
token off the records at the lifts, it is the permutation of the input word of its expansion. -/
theorem routeFoldTok_inPt (henv : RouteEnvWalks RW envInP) :
    ∀ x t q' v, SubAt (RW x).c 0 0 t q' v →
      (EvenProg.liftInPP (EvenProg.elLRecs Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) dE)).run
        ((𝔼).run x, EvenProg.rootAt q' t) = (RW x).inProgram t := by
  intro x s' q' v hs
  obtain ⟨P₀, b, hws, he⟩ := henv.env x
  obtain ⟨E, ps, hE⟩ := SubAt.expands hs ⟨_, _, (RW x).hE⟩
  rw [routeTok_inPt he hs, hws, inPC_eq_wordPerm _ X _ s' hE, (RW x).hinP s' hE]

/-- **The permutation of the output word of a subterm is the one of the walk** (Lemma 14.37): read at its root
token off the records at the lifts, it is the permutation of the output word of its expansion. -/
theorem routeFoldTok_outPt (henv : RouteEnvWalks RW envInP) :
    ∀ x t q' v, SubAt (RW x).c 0 0 t q' v →
      (EvenProg.liftOutPP (EvenProg.elLRecs Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) dE)).run
        ((𝔼).run x, EvenProg.rootAt q' t) = (RW x).outP t := by
  intro x s' q' v hs
  obtain ⟨P₀, b, hws, he⟩ := henv.env x
  obtain ⟨E, ps, hE⟩ := SubAt.expands hs ⟨_, _, (RW x).hE⟩
  rw [routeTok_outPt he hs, hws, outPC_eq_wordPerm _ X _ s' hE, (RW x).houtP s' hE]

/-- **The second arm of a composite of the walk reads the oracle after the word nodes of the first** (Lemma 14.37). -/
theorem routeFoldTok_offC (henv : RouteEnvWalks RW envInP) :
    ∀ x f₁ g₁ q' v, SubAt (RW x).c 0 0 (.comp f₁ g₁) q' v →
      (EvenProg.envOffProgram Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) dE).run ((𝔼).run x, q' + f₁.tokens.length) =
        (EvenProg.envOffProgram Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) dE).run ((𝔼).run x, q') + nWord f₁ := by
  intro x f' g q' v hs
  obtain ⟨P₀, b, -, he⟩ := henv.env x
  exact routeTok_offC he hs

/-- **The second arm of a tensor product of the walk reads the oracle after the word nodes of the first**
(Lemma 14.37). -/
theorem routeFoldTok_offT (henv : RouteEnvWalks RW envInP) :
    ∀ x f₁ g₁ q' v, SubAt (RW x).c 0 0 (.tensor f₁ g₁) q' v →
      (EvenProg.envOffProgram Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) dE).run ((𝔼).run x, q' + f₁.tokens.length) =
        (EvenProg.envOffProgram Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) dE).run ((𝔼).run x, q') + nWord f₁ := by
  intro x f' g q' v hs
  obtain ⟨P₀, b, -, he⟩ := henv.env x
  exact routeTok_offT he hs

/-- **The offset of the word nodes at the first token is the offset of the root of the walk** when the walk starts its
oracle at `0`. -/
theorem routeFoldTok_off0 (h₀ : ∀ x, (RW x).off₀ = 0) (x : Context) :
    (EvenProg.envOffProgram Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) dE).run ((𝔼).run x, 0) = (RW x).off₀ := by
  rw [routeTok_off0, h₀ x]

/-- **The tokens of the environment at a context are those of the expression of its walk.** -/
theorem routeFoldTok_len (henv : RouteEnvWalks RW envInP) (x : Context) :
    ((EvenProg.elToks Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) dE).run ((𝔼).run x)).length =
      (RW x).c.tokens.length := by
  obtain ⟨P₀, b, -, he⟩ := henv.env x
  exact routeTok_len he

end Walk

end SymPlGH.Record.Direct
