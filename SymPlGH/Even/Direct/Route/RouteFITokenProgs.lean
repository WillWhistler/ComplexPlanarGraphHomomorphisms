module

public import SymPlGH.Even.Direct.Route.RouteFoldTokens
public import SymPlGH.Even.Direct.Route.RouteFoldInputsOf
public import SymPlGH.Even.Direct.Route.RouteFIDirs
public import SymPlGH.Even.Direct.Route.RouteFIPrograms

/-!
# The token programs of the third segment of the fold along the walks of the texts of the route

Lemmas 14.36 and 14.37, at the lifts of the letters (Lemma 14.24).

The legs, the last letters and the directions of the bent strips of the third segment of the labels of the fold are
placed per token of the text of the walk. Their token programs are read on the environment of the walk at the lifts
(`routeWalkEnvP`) and on the environment paired with the context (`pairEnvProgram`): the tokens of the environment
(`routeFIEnvToksP`, on the context; `routeFIToksProgram`, on the paired environment), the tags (`routeFITagProgram`), the test of
the transport tokens (`routeFITrP`), the count of the tokens (`routeFITokProgram`) and the transport test at a token of a
context (`routeFIIsTrProgram`). When the environment program reads off the walks (`RouteEnvWalks`), the tokens are those of
the expression of the walk (`routeFIEnvToksProgram_run`, `routeFIToksProgram_run`, `routeFITokP_run`), and the transport test at a
token is the test of its tag `2` and of the label of the transports (`routeFIIsTrProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps WEnvL wenvLBits)

section Walk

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
  {RW : Context → RouteWalkAt C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
    couponOutL carries island}
  {lawsE : (C.datum f conj).Laws} {ME : MoritaLines (C.datum f conj) lawsE} {hsizeE : ∀ b, 0 < ME.size b}
  {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables ME hsizeE Λ val) (LB : LedgerOps Λ) (Gl : List ℕ)
  (dE : ℕ) (act_e : Equiv.Perm V → (C.datum f conj).Perms → (C.datum f conj).Perms) (eI : BitEncoding Context)
  (envInP : Program (Context × List (Fin dE))
    (((CExpr (C₀.datum f conj).signature × DecoProgram) × List (Fin dE)) × EvenProg.TDBase Tb Gl)
    (prodBitEncoding eI (listBitEncoding (finBitEncoding dE))) (EvenProg.envLInBits Tb LB Gl (R₀ := C₀.datum f conj)
      (d := dE)))
  (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = (X.letterOf x).val)
  (codeE : (C.datum f conj).Perms ↪ Fin dE) {d₀ : ℕ} (code₀ : (C₀.datum f conj).Perms ↪ Fin d₀)

set_option hygiene false in
/-- The environment of the fold at a context, as a program. -/
local notation "𝔼" => routeWalkEnvP Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) dE (routeLiftedU C f conj s C₀) act_e eI
  envInP X letterP letter_run codeE code₀

set_option hygiene false in
/-- The encoding of the environments of the fold. -/
local notation "𝔈𝔅" => wenvLBits Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) dE

set_option hygiene false in
/-- The environments of the fold. -/
local notation "𝔈" => WEnvL Tb Gl (C₀.datum f conj) (Equiv.Perm V) dE

/-- **The tokens of the environment of a context** (Section 12): the tokens of the environment of the walk at the
lifts of the context. -/
abbrev routeFIEnvToksP : Program Context (List CToken) eI (listBitEncoding ctokenBits) :=
  (EvenProg.elToks Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) dE).comp (𝔼)

/-- **The tokens of the paired environment**: the tokens of its environment. -/
abbrev routeFIToksProgram : Program (Context × 𝔈) (List CToken) (prodBitEncoding eI 𝔈𝔅) (listBitEncoding ctokenBits) :=
  (EvenProg.elToks Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) dE).comp (projectSecond eI 𝔈𝔅)

/-- **The tag of a token of the paired environment**: the tag of the token of its environment. -/
abbrev routeFITagProgram : Program ((Context × 𝔈) × ℕ) ℕ (prodBitEncoding (prodBitEncoding eI 𝔈𝔅) NB) NB :=
  pairProgProgram eI 𝔈𝔅 (EvenProg.tagELP Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) dE)

/-- **The transport test at a token of the paired environment** (Lemma 14.36): the tag `2` of a table and the label
`trLabel` of the transports, at the token of its environment. -/
abbrev routeFITrP (trLabel : ℕ) : Program ((Context × 𝔈) × ℕ) Bool (prodBitEncoding (prodBitEncoding eI 𝔈𝔅) NB) BB :=
  pairProgProgram eI 𝔈𝔅 (fiTrP Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) dE trLabel)

/-- **The number of the tokens of a context**: the length of the tokens of its paired environment. -/
abbrev routeFITokProgram : Program Context ℕ eI NB :=
  tokCountProgram (pairEnvProgram eI 𝔈𝔅 (𝔼)) (routeFIToksProgram Tb LB Gl dE eI)

/-- **The transport test at a token of a context**: the transport test of its paired environment at the token. -/
abbrev routeFIIsTrProgram (trLabel : ℕ) : Program (Context × ℕ) Bool (prodBitEncoding eI NB) BB :=
  envTrProgram (pairEnvProgram eI 𝔈𝔅 (𝔼)) (routeFITrP Tb LB Gl dE eI trLabel)

/-- The token program on the paired environment is the environment token program. -/
theorem routeFIToksProgram_pair (x : Context) :
    (routeFIToksProgram Tb LB Gl dE eI).run ((pairEnvProgram eI 𝔈𝔅 (𝔼)).run x) =
      (routeFIEnvToksP (s := s) Tb LB Gl dE act_e eI envInP letterP letter_run codeE code₀).run x := by
  unfold routeFIToksProgram routeFIEnvToksP
  simp only [Program.comp_run, pairEnvProgram_run, projectSecond_run]

/-- **The tokens of the environment of a context are the tokens of the expression of its walk** when the environment
program reads off the walks. -/
theorem routeFIEnvToksProgram_run (henv : RouteEnvWalks RW envInP) (x : Context) :
    (routeFIEnvToksP (s := s) Tb LB Gl dE act_e eI envInP letterP letter_run codeE code₀).run x = (RW x).c.tokens := by
  obtain ⟨P₀, b, -, he⟩ := henv.env x
  unfold routeFIEnvToksP
  rw [Program.comp_run, ← he]
  exact routeTok_toks rfl

/-- **The tokens of the environment of a context are as many as the tokens of the expression of its walk** (the
hypothesis `htoks` of the legs, `routeLegs_le_length`). -/
theorem routeFIEnvToksProgram_length (henv : RouteEnvWalks RW envInP) (x : Context) :
    ((routeFIEnvToksP (s := s) Tb LB Gl dE act_e eI envInP letterP letter_run codeE code₀).run x).length =
      (RW x).c.tokens.length := by
  rw [routeFIEnvToksProgram_run Tb LB Gl dE act_e eI envInP letterP letter_run codeE code₀ henv]

/-- **The tokens of the paired environment of a context are the tokens of the expression of its walk.** -/
theorem routeFIToksProgram_run (henv : RouteEnvWalks RW envInP) (x : Context) :
    (routeFIToksProgram Tb LB Gl dE eI).run ((pairEnvProgram eI 𝔈𝔅 (𝔼)).run x) = (RW x).c.tokens := by
  rw [routeFIToksProgram_pair, routeFIEnvToksProgram_run Tb LB Gl dE act_e eI envInP letterP letter_run codeE code₀ henv]

/-- **The tag of a token of the paired environment of a context** is the tag of the token of its environment. -/
theorem routeFITagProgram_run (x : Context) (t : ℕ) :
    (routeFITagProgram Tb LB Gl dE eI).run ((pairEnvProgram eI 𝔈𝔅 (𝔼)).run x, t) =
      (EvenProg.tagELP Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) dE).run ((𝔼).run x, t) := by
  unfold routeFITagProgram
  rw [pairEnvProgram_run, pairProgProgram_run]

/-- **The transport test at a token of a context** is the test of the tag `2` of a table and of the label of the
transports at the token of its environment. -/
theorem routeFIIsTrProgram_run (trLabel : ℕ) (x : Context) (t : ℕ) :
    (routeFIIsTrProgram (s := s) Tb LB Gl dE act_e eI envInP letterP letter_run codeE code₀ trLabel).run (x, t) =
      (decide ((EvenProg.tokAt ((𝔼).run x).1.1.1 t).1 = 2) &&
        decide ((EvenProg.tokAt ((𝔼).run x).1.1.1 t).2.1 = trLabel)) := by
  unfold routeFIIsTrProgram routeFITrP
  rw [envTrProgram_run, pairEnvProgram_run, pairProgProgram_run, fiTrProgram_run]

end Walk

end SymPlGH.Record.Direct
