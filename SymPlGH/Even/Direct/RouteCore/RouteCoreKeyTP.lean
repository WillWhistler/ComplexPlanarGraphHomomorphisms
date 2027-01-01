module

public import SymPlGH.Even.Direct.RouteCore.RouteCorePlaces
public import SymPlGH.Even.Direct.RouteCore.RouteCoreBlockAt

/-!
# The keys of the leaves and of the local composites at the tokens of the walk environment

Lemmas 14.36 and 14.37.

On a context paired with the environment of the walk at the lifts, the key of a leaf at a token is its shape key and
its number of variables (`routeKeyTP`), and the key of a local composite at a site is the key of the table coupon of
its first arm (`routeLocKeyTP`, the key `clLocKeyProgram` of the closure at the frame of the first arm). At the root of a
subterm of the expression of the environment, with the records of its tokens:

* the shape key of the subterm is read off the windows of the short port words agreeing with those of the environment
  (`routeKeyProgram_root`), its number of variables off its record (`nVELP_root`), so the key program reads both
  (`routeKeyTP_run`);
* at a local composite `.table l s t ; g` the key program reads the listed key of the table coupon
  (`routeLocKeyTP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB WInfo wIsB windowsOf)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps WEnvL wenvLBits SubAt)

section Keys

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (H : Type) [Fintype H] [DecidableEq H] (d : ℕ)
  (KW : ℕ) (uW : Program (WEnvL Tb Gl R₀ H d) (List WInfo) (wenvLBits Tb LB Gl R₀ H d) wIsB)
  (KLE : List (ℕ × Word × Word)) {Ctx : Type} (eC : BitEncoding Ctx)

set_option hygiene false in
/-- The environments of the walk at the lifts. -/
local notation "EL" => WEnvL Tb Gl R₀ H d

set_option hygiene false in
/-- The encoding of the environments of the walk at the lifts. -/
local notation "ELB" => wenvLBits Tb LB Gl R₀ H d

/-- The environment of the walk and the token of a context paired with an environment at a token. -/
def ctxEnvTokProgram : Program ((Ctx × EL) × ℕ) (EL × ℕ) (prodBitEncoding (prodBitEncoding eC ELB) NB)
    (prodBitEncoding ELB NB) :=
  ((projectSecond _ _).comp (projectFirst _ _)).fanout (projectSecond _ _)

@[simp] theorem ctxEnvTokProgram_run (x : Ctx) (e : EL) (t : ℕ) :
    (ctxEnvTokProgram Tb LB Gl R₀ H d eC).run ((x, e), t) = (e, t) := rfl

/-- **The key of a leaf at a token, as a program**: the shape key of the subterm rooted at the token (`routeKeyProgram`) and
its number of variables (`EvenProg.nVELP`), on the environment of a context paired with it. -/
def routeKeyTP : Program ((Ctx × EL) × ℕ) ((List CToken × List (Word × Word)) × ℕ)
    (prodBitEncoding (prodBitEncoding eC ELB) NB)
    (prodBitEncoding (prodBitEncoding (listBitEncoding ctokenBits)
      (listBitEncoding (prodBitEncoding CompileProg.RB CompileProg.RB))) NB) :=
  ((routeKeyProgram Tb LB Gl R₀ H d KW uW).comp (ctxEnvTokProgram Tb LB Gl R₀ H d eC)).fanout
    ((EvenProg.nVELP Tb LB Gl R₀ H d).comp (ctxEnvTokProgram Tb LB Gl R₀ H d eC))

variable {d₀ : ℕ} (code₀ : R₀.Perms ↪ Fin d₀) {c : CExpr R₀.signature} {P₀ : DecoProgram} {e : EL}

/-- **The shape key at the root of a subterm** (`routeKeyProgram`): the tokens and the port words of the subterm, when the
windows of the environment agree at its tokens with those of the short port words and its port words are short. -/
theorem routeKeyProgram_root (htoks : e.1.1.1 = c.tokens)
    (hrecs : e.1.1.2 = EvenProg.recsOf code₀ (eraseDecorated P₀) [] c 0 0)
    {s : CExpr R₀.signature} {q v : ℕ} (hs : SubAt c 0 0 s q v)
    (hag : ∀ t ∈ s.tokens, EvenProg.PortsAgree KW (uW.run e) (windowsOf KW (eraseDecorated P₀)) t)
    (hKW : ∀ p ∈ CExpr.portWords (eraseDecorated P₀) s, p.1.length ≤ KW ∧ p.2.length ≤ KW) :
    (routeKeyProgram Tb LB Gl R₀ H d KW uW).run (e, EvenProg.rootAt q s) = shapeKey (eraseDecorated P₀) s := by
  have hsl : EvenProg.sliceAt e.1.1.1 e.1.1.2 (EvenProg.rootAt q s) = s.tokens := by
    rw [htoks, hrecs]
    exact EvenProg.sliceAt_root code₀ _ [] c hs
  rw [routeKeyProgram_run]
  dsimp only
  rw [hsl, shapeKey, ← flatMap_tokWords KW _ s hKW, List.flatMap_def, List.flatMap_def,
    List.map_congr_left fun t ht => EvenProg.tokWords_congr (hag t ht)]

/-- **The number of variables at the root of a subterm** is read off its record. -/
theorem nVELP_root (hrecs : e.1.1.2 = EvenProg.recsOf code₀ (eraseDecorated P₀) [] c 0 0)
    {s : CExpr R₀.signature} {q v : ℕ} (hs : SubAt c 0 0 s q v) :
    (EvenProg.nVELP Tb LB Gl R₀ H d).run (e, EvenProg.rootAt q s) = nVars s := by
  rw [EvenProg.nVELP_run]
  dsimp only
  rw [hrecs, EvenProg.recAt_root code₀ _ [] c hs]
  rfl

/-- **The key program reads the shape key and the number of variables of a subterm at its root** (the hypothesis `hk`
of the tables of the leaves of a core). -/
theorem routeKeyTP_run (x : Ctx) (htoks : e.1.1.1 = c.tokens)
    (hrecs : e.1.1.2 = EvenProg.recsOf code₀ (eraseDecorated P₀) [] c 0 0)
    {s : CExpr R₀.signature} {q v : ℕ} (hs : SubAt c 0 0 s q v)
    (hag : ∀ t ∈ s.tokens, EvenProg.PortsAgree KW (uW.run e) (windowsOf KW (eraseDecorated P₀)) t)
    (hKW : ∀ p ∈ CExpr.portWords (eraseDecorated P₀) s, p.1.length ≤ KW ∧ p.2.length ≤ KW) :
    (routeKeyTP Tb LB Gl R₀ H d KW uW eC).run ((x, e), EvenProg.rootAt q s) =
      (shapeKey (eraseDecorated P₀) s, nVars s) := by
  simp only [routeKeyTP, Program.fanout_run, Program.comp_run, ctxEnvTokProgram_run]
  rw [routeKeyProgram_root Tb LB Gl R₀ H d KW uW code₀ htoks hrecs hs hag hKW, nVELP_root Tb LB Gl R₀ H d code₀ hrecs hs]

variable [Group H]

/-- **The key of a local composite at a site, as a program**: the key of the table coupon of its first arm
(`clLocKeyProgram`), at the environment of the context paired with it and the first tokens of the records. -/
def routeLocKeyTP : Program ((Ctx × EL) × (ℕ × ℕ × H × H)) (Option (ℕ × Word × Word))
    (prodBitEncoding (prodBitEncoding eC ELB) (EvenProg.siteDBits H)) EvenProg.locOptKeyBits :=
  EvenProg.clLocKeyProgram Tb LB Gl R₀ H d KLE KW uW (prodBitEncoding eC ELB) ((projectSecond _ _).comp (projectFirst _ _))
    ((EvenProg.startELP Tb LB Gl R₀ H d).comp (ctxEnvTokProgram Tb LB Gl R₀ H d eC))

/-- **The key program reads the listed key of the table coupon of a local composite at its root** (the hypothesis
`hk` of the tables of the local composites of a core), when the windows of the environment agree at the table coupon
with those of the short port words and the listed keys have short port words. -/
theorem routeLocKeyTP_run (x : Ctx) (htoks : e.1.1.1 = c.tokens)
    (hrecs : e.1.1.2 = EvenProg.recsOf code₀ (eraseDecorated P₀) [] c 0 0) {l : ℕ} {s t : ℕ × Bool}
    {g : CExpr R₀.signature} {q v : ℕ} (hs : SubAt c 0 0 (.comp (.table l s t) g) q v) (off : ℕ) (ρ σ : H)
    (hag : EvenProg.PortsAgree KW (uW.run e) (windowsOf KW (eraseDecorated P₀)) (2, l, s, t))
    (hKLEK : ∀ k ∈ KLE, k.2.1.length ≤ KW ∧ k.2.2.length ≤ KW) :
    (routeLocKeyTP Tb LB Gl R₀ H d KW uW KLE eC).run ((x, e), (EvenProg.rootAt q (.comp (.table l s t) g), off, ρ, σ)) =
      coreLocKeyOf KLE l (portWordAt (eraseDecorated P₀) s) (portWordAt (eraseDecorated P₀) t) := by
  have hst : (EvenProg.startELP Tb LB Gl R₀ H d).run (e, EvenProg.rootAt q (.comp (.table l s t) g) - 1) =
      q + (CExpr.table (S := R₀.signature) l s t).tokens.length := by
    rw [EvenProg.startELP_run, ← EvenProg.rootAt_comp_g]
    dsimp only
    rw [hrecs, EvenProg.recAt_root code₀ _ [] c (SubAt.compR hs)]
    rfl
  have hroot : (clTokProgram (prodBitEncoding eC ELB) ((EvenProg.startELP Tb LB Gl R₀ H d).comp
      (ctxEnvTokProgram Tb LB Gl R₀ H d eC))).run ((x, e), (EvenProg.rootAt q (.comp (.table l s t) g), off, ρ, σ)) =
      EvenProg.rootAt q (CExpr.table (S := R₀.signature) l s t) := by
    simp only [clTokProgram, EvenProg.subP_run, Program.comp_run, Program.fanout_run, projectFirst_run, siteRootProgram_run,
      constant_run, ctxEnvTokProgram_run]
    rw [hst, EvenProg.rootAt_f]
  rw [routeLocKeyTP, EvenProg.clLocKeyProgram, Program.comp_run]
  exact EvenProg.coreLocKeyPL_run Tb LB Gl R₀ H d KLE KW uW htoks (SubAt.compL hs) hroot hag hKLEK

end Keys

end SymPlGH.Record.Direct
