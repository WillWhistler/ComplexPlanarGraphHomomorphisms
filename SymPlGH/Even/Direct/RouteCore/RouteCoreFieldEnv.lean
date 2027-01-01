module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreFieldEnv
public import SymPlGH.Evaluation.Odd.Record.Core.CoreFieldTop
public import SymPlGH.Even.Direct.RouteCore.RouteCoreKeyTP

/-!
# The programs of the data of the blocks of the island cores on the environment of the walk at the lifts

Lemmas 14.36 and 14.37, at the lifts of the letters
(Section 14).

On a context paired with the environment of the walk at the lifts, the programs of the data at a site and a core read
the keys of the leaves (`routeKeyTP`) and of the local composites (`routeLocKeyTP`) off the environment, and the top
labels at the shape keys (`topOfKey`): `routeCoreEnvProgs`. On the environment of an expression with its tokens and
records, whose data at the tokens are read by the programs (`SegTokens`), at every subterm of the kind of a leaf or of a
local coupon followed by a node, with short port words whose windows agree with those of the untyped word program, the
programs read the data `coreLSup`, `coreLDir`, `coreLOut`, `coreLocSup`, `coreLocDir` of the core at the tables
`corePTL`, `coreOutT`, `coreLTL` (`routeLSup_sub`, `routeLDir_sub`, `routeLOut_sub`, `routeLocSup_sub`,
`routeLocDir_sub`), given the listed keys and the key functions at the shape key.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct (CExpr CToken CompressedExpansion OExpr WordProgram Word DecoProgram eraseDecorated
  portWordAt liftBits finTypeBits routeKeyTP routeKeyTP_run routeLocKeyTP routeLocKeyTP_run)
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB WInfo wIsB windowsOf)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps WEnvL wenvLBits SubAt rootAt)

section Defs

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {R₀ : RecordDatum L} {H : Type} [Group H]
  [Fintype H] [DecidableEq H] (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) {d : ℕ} (VC : WordClasses T M)
  (P : ProbeTables M hsize Λ val) (cw : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
  (code : RT.Perms ↪ Fin d) (hrL : ∀ a, readers a ≤ d) (X : CompressedExpansion R₀.signature) (wt : Λ → ℕ)
  (Cons : H → ∀ {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v), Expr.Labels RT.Perms readers e → Prop)
  (prowL : H → ∀ {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v), Expr.Labels RT.Perms readers e →
    RT.Perms → H → ∀ tv : List (Σ a : Fin R₀.letters, Fin (readers a)), tv.map Sigma.fst = v → Fin M.blocks →
      M.PRow)
  (lift : Fin R₀.letters → H) (ty : List (Fin R₀.letters) → H → List (Fin RT.letters))
  (lmatL : H → ∀ {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v), Expr.Labels RT.Perms readers e →
    RT.Perms → H → M.LMat)
  (expK : List CToken × List (Word × Word) → Option ((Σ u v, OExpr R₀.signature u v) × List ℕ))
  (coordsK : List CToken × List (Word × Word) → List ℕ) (twistOf : ℕ → RT.Perms)
  (X' : CompressedExpansion R₀.signature) (ok : H → Fin M.blocks → Prop)
  (keys : List ((List CToken × List (Word × Word)) × ℕ)) (KLE : List (ℕ × Word × Word))
  (Tb : EvenTables M hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ) (KW : ℕ)
  (uW : Program (WEnvL Tb Gl R₀ H d) (List WInfo) (wenvLBits Tb LB Gl R₀ H d) wIsB)
  {Ctx : Type} {eC : BitEncoding Ctx} {Kmax Omax : ℕ}
  (shP : Program (WEnvL Tb Gl R₀ H d × (ℕ × H)) (CoreShape Kmax Omax)
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (prodBitEncoding NB (liftBits H))) (finTypeBits (CoreShape Kmax Omax)))
  {r : ℕ} {Ξ : Type} {eΞ : BitEncoding Ξ}
  (BaseP : Program Ctx ℕ eC NB) (rdsProgram : Program Ctx (List (ℕ × List (Fin r))) eC (readingsBits r))
  (readP : Program Ctx (List (ℕ × ℕ × Ξ)) eC (listBitEncoding (prodBitEncoding NB (prodBitEncoding NB eΞ))))
  (lenP : Program Ctx ℕ eC NB)
  (dirP : Program Ctx (List (ℕ × ℕ × Fin M.blocks)) eC (listBitEncoding (dirDescBits M.blocks)))
  (startP : Program ((Ctx × WEnvL Tb Gl R₀ H d) × ℕ) ℕ (prodBitEncoding (kEB eC (wenvLBits Tb LB Gl R₀ H d)) NB) NB)
  (inPtP outPtP : Program ((Ctx × WEnvL Tb Gl R₀ H d) × ℕ) H (prodBitEncoding (kEB eC (wenvLBits Tb LB Gl R₀ H d)) NB)
    (liftBits H))
  (idIdxK wtIdxK : Program ((Ctx × WEnvL Tb Gl R₀ H d) × (((ℕ × ℕ × H × H) × (ℕ × H)) ×
      (Fin M.blocks × Fin VC.classes))) ℕ
    (prodBitEncoding (kEB eC (wenvLBits Tb LB Gl R₀ H d)) (prodBitEncoding (siteCorBits H)
      (prodBitEncoding (finBitEncoding M.blocks) (finBitEncoding VC.classes)))) NB)



/-- **The programs of the data of the blocks of the island cores on the environment of the walk at the lifts**
(Lemmas 14.36 and 14.37): `coreEnvProgs` at the keys `routeKeyTP`, `routeLocKeyTP` read off the environment and
the top labels at the shape keys over `X'`. -/
def routeCoreEnvProgs : CoreKeyedProgs (kEB eC (wenvLBits Tb LB Gl R₀ H d)) H M.blocks (coreDirN P) VC.classes :=
  coreEnvProgs T readers hreaders VC P cw act code hrL X wt Cons prowL lift ty lmatL expK coordsK twistOf
    (topOfKey X' T cw act) ok keys KLE shP BaseP rdsProgram readP lenP dirP (routeKeyTP Tb LB Gl R₀ H d KW uW eC)
    (routeLocKeyTP Tb LB Gl R₀ H d KW uW KLE eC) startP inPtP outPtP idIdxK wtIdxK

end Defs

section Runs

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {R₀ : RecordDatum L} {H : Type} [Group H]
  [Fintype H] [DecidableEq H] (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) {d : ℕ} (VC : WordClasses T M)
  {N q : ℕ} (Wk : CoreWalk RT R₀.signature H d (T.moveSel readers hreaders) (Fin N → Fin q))
  (Ev : CoreEval Wk M hsize Λ val)
  (code : RT.Perms ↪ Fin d) (hrL : ∀ a, readers a ≤ d) (X : CompressedExpansion R₀.signature) (wt : Λ → ℕ)
  (Cons : H → ∀ {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v), Expr.Labels RT.Perms readers e → Prop)
  (prowL : H → ∀ {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v), Expr.Labels RT.Perms readers e →
    RT.Perms → H → ∀ tv : List (Σ a : Fin R₀.letters, Fin (readers a)), tv.map Sigma.fst = v → Fin M.blocks →
      M.PRow)
  (lift : Fin R₀.letters → H) (ty : List (Fin R₀.letters) → H → List (Fin RT.letters))
  (lmatL : H → ∀ {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v), Expr.Labels RT.Perms readers e →
    RT.Perms → H → M.LMat)
  (expK : List CToken × List (Word × Word) → Option ((Σ u v, OExpr R₀.signature u v) × List ℕ))
  (coordsK : List CToken × List (Word × Word) → List ℕ) (twistOf : ℕ → RT.Perms)
  (X' : CompressedExpansion R₀.signature) (ok : H → Fin M.blocks → Prop)
  (keys : List ((List CToken × List (Word × Word)) × ℕ)) (KLE : List (ℕ × Word × Word))
  (Tb : EvenTables M hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ) (KW : ℕ)
  (uW : Program (WEnvL Tb Gl R₀ H d) (List WInfo) (wenvLBits Tb LB Gl R₀ H d) wIsB)
  {Ctx : Type} {eC : BitEncoding Ctx} {Kmax Omax : ℕ}
  (shP : Program (WEnvL Tb Gl R₀ H d × (ℕ × H)) (CoreShape Kmax Omax)
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (prodBitEncoding NB (liftBits H))) (finTypeBits (CoreShape Kmax Omax)))
  {r : ℕ} {Ξ : Type} {eΞ : BitEncoding Ξ}
  (BaseP : Program Ctx ℕ eC NB) (rdsProgram : Program Ctx (List (ℕ × List (Fin r))) eC (readingsBits r))
  (readP : Program Ctx (List (ℕ × ℕ × Ξ)) eC (listBitEncoding (prodBitEncoding NB (prodBitEncoding NB eΞ))))
  (lenP : Program Ctx ℕ eC NB)
  (dirP : Program Ctx (List (ℕ × ℕ × Fin M.blocks)) eC (listBitEncoding (dirDescBits M.blocks)))
  (startP : Program ((Ctx × WEnvL Tb Gl R₀ H d) × ℕ) ℕ (prodBitEncoding (kEB eC (wenvLBits Tb LB Gl R₀ H d)) NB) NB)
  (inPtP outPtP : Program ((Ctx × WEnvL Tb Gl R₀ H d) × ℕ) H (prodBitEncoding (kEB eC (wenvLBits Tb LB Gl R₀ H d)) NB)
    (liftBits H))
  (idIdxK wtIdxK : Program ((Ctx × WEnvL Tb Gl R₀ H d) × (((ℕ × ℕ × H × H) × (ℕ × H)) ×
      (Fin M.blocks × Fin VC.classes))) ℕ
    (prodBitEncoding (kEB eC (wenvLBits Tb LB Gl R₀ H d)) (prodBitEncoding (siteCorBits H)
      (prodBitEncoding (finBitEncoding M.blocks) (finBitEncoding VC.classes)))) NB)



local notation "𝐑𝐊" => routeCoreEnvProgs T readers hreaders VC Ev.P Wk.code Wk.act code hrL X wt Cons prowL lift ty
  lmatL expK coordsK twistOf X' ok keys KLE Tb LB Gl KW uW shP BaseP rdsProgram readP lenP dirP startP inPtP outPtP idIdxK
  wtIdxK

variable (x : Ctx) (e : WEnvL Tb Gl R₀ H d) (off : ℕ) (ρ σ : H) (pc : ℕ) (ρc : H) {d₀ : ℕ} (code₀ : R₀.Perms ↪ Fin d₀)
  {c : CExpr R₀.signature} {P₀ : DecoProgram} (htoks : e.1.1.1 = c.tokens)
  (hrecs : e.1.1.2 = EvenProg.recsOf code₀ (eraseDecorated P₀) [] c 0 0) (wp : CExpr R₀.signature → List ℕ)
include htoks hrecs

/-- **The program of the supports of the leaves reads `coreLSup` at a subterm** (Lemma 14.36): at its root token,
when its port words are short with agreeing windows, its key is listed and the key functions give its expansion and
coordinates. -/
theorem routeLSup_sub {s : CExpr R₀.signature} {q v : ℕ} (hs : SubAt c 0 0 s q v)
    (hag : ∀ t ∈ s.tokens, EvenProg.PortsAgree KW (uW.run e) (windowsOf KW (eraseDecorated P₀)) t)
    (hKW : ∀ p ∈ CExpr.portWords (eraseDecorated P₀) s, p.1.length ≤ KW ∧ p.2.length ≤ KW)
    (hmem : (shapeKey (eraseDecorated P₀) s, nVars s) ∈ keys)
    (hexp : expK (shapeKey (eraseDecorated P₀) s) = CExpr.expandVars X (eraseDecorated P₀) s)
    (hco : coordsK (shapeKey (eraseDecorated P₀) s) = wordCoords (eraseDecorated P₀) X wp s) (col : Fin M.blocks) :
    𝐑𝐊.lSupK.run ((x, e), (((rootAt q s, off, ρ, σ), (pc, ρc)), col)) =
      coreLSup readers d Wk Ev (BaseP.run x) (rdsProgram.run x) (descPos (readP.run x) pc) (coreReadShapes shP e pc ρc) ok
        (corePTL code hrL (eraseDecorated P₀) wp Ev.P X wt Cons prowL twistOf) s (rootAt q s) off ρ σ col :=
  lSupE_run T readers hreaders VC Wk Ev code hrL X wt Cons prowL lift ty lmatL expK coordsK twistOf
    (topOfKey X' T Wk.code Wk.act) ok keys KLE shP BaseP rdsProgram readP lenP dirP (routeKeyTP Tb LB Gl R₀ H d KW uW eC)
    (routeLocKeyTP Tb LB Gl R₀ H d KW uW KLE eC) startP inPtP outPtP idIdxK wtIdxK x e off ρ σ pc ρc
    (eraseDecorated P₀) wp s (rootAt q s) col (routeKeyTP_run Tb LB Gl R₀ H d KW uW eC code₀ x htoks hrecs hs hag hKW)
    hmem hexp hco

/-- **The program of the directions of the leaves reads `coreLDir` at a subterm** (Lemma 14.36), the permutations
of the words of the walk being those of the untyped word program over `X'`. -/
theorem routeLDir_sub {s : CExpr R₀.signature} {q v : ℕ} (hs : SubAt c 0 0 s q v)
    (hag : ∀ t ∈ s.tokens, EvenProg.PortsAgree KW (uW.run e) (windowsOf KW (eraseDecorated P₀)) t)
    (hKW : ∀ p ∈ CExpr.portWords (eraseDecorated P₀) s, p.1.length ≤ KW ∧ p.2.length ≤ KW)
    (hmem : (shapeKey (eraseDecorated P₀) s, nVars s) ∈ keys)
    (hexp : expK (shapeKey (eraseDecorated P₀) s) = CExpr.expandVars X (eraseDecorated P₀) s)
    (hco : coordsK (shapeKey (eraseDecorated P₀) s) = wordCoords (eraseDecorated P₀) X wp s)
    (hin : Wk.inProgram = EvenProg.inPC T X' (eraseDecorated P₀)) (hout : Wk.outP = EvenProg.outPC T X' (eraseDecorated P₀))
    (col : Fin M.blocks) (k : Fin (coreDirN Ev.P)) :
    𝐑𝐊.lDirK.run ((x, e), (((rootAt q s, off, ρ, σ), (pc, ρc)), (col, k))) =
      coreLDir readers d Wk Ev (BaseP.run x) (rdsProgram.run x) (descPos (readP.run x) pc) (coreReadShapes shP e pc ρc) ok
        (corePTL code hrL (eraseDecorated P₀) wp Ev.P X wt Cons prowL twistOf) s (rootAt q s) off ρ σ col k :=
  lDirE_run T readers hreaders VC Wk Ev code hrL X wt Cons prowL lift ty lmatL expK coordsK twistOf
    (topOfKey X' T Wk.code Wk.act) ok keys KLE shP BaseP rdsProgram readP lenP dirP (routeKeyTP Tb LB Gl R₀ H d KW uW eC)
    (routeLocKeyTP Tb LB Gl R₀ H d KW uW KLE eC) startP inPtP outPtP idIdxK wtIdxK x e off ρ σ pc ρc
    (eraseDecorated P₀) wp s (rootAt q s) col k
    (routeKeyTP_run Tb LB Gl R₀ H d KW uW eC code₀ x htoks hrecs hs hag hKW) hmem hexp hco
    (fun y ρ' => by rw [hin, hout]; exact topCL_eq_topOfKey X' T Wk.code Wk.act _ s y ρ')

variable (tagP offP : Program ((Ctx × WEnvL Tb Gl R₀ H d) × ℕ) ℕ
    (prodBitEncoding (kEB eC (wenvLBits Tb LB Gl R₀ H d)) NB) NB)
  (islP : Program ((Ctx × WEnvL Tb Gl R₀ H d) × ℕ) Bool (prodBitEncoding (kEB eC (wenvLBits Tb LB Gl R₀ H d)) NB) BB)
  (carries : Fin R₀.signature.coupons → Bool) (island : CExpr R₀.signature → Bool)
  (Ht : SegTokens tagP startP offP islP inPtP outPtP Wk.inProgram Wk.outP carries island (x, e) c 0 0)
include Ht

omit htoks hrecs in
/-- **The program of the output classes of the leaves reads `coreLOut` at a subterm** (Lemma 14.36). -/
theorem routeLOut_sub {s : CExpr R₀.signature} {q v : ℕ} (hs : SubAt c 0 0 s q v) (col : Fin M.blocks)
    (K : Fin VC.classes) :
    𝐑𝐊.lOutK.run ((x, e), (((rootAt q s, off, ρ, σ), (pc, ρc)), (col, K))) =
      coreLOut readers d (BaseP.run x) (rdsProgram.run x) (descPos (readP.run x) pc) (coreReadShapes shP e pc ρc) ok
        (coreOutT T readers hreaders VC Wk) s (rootAt q s) off ρ σ col K :=
  lOutE_run T readers hreaders VC Wk Ev code hrL X wt Cons prowL lift ty lmatL expK coordsK twistOf
    (topOfKey X' T Wk.code Wk.act) ok keys KLE shP BaseP rdsProgram readP lenP dirP (routeKeyTP Tb LB Gl R₀ H d KW uW eC)
    (routeLocKeyTP Tb LB Gl R₀ H d KW uW KLE eC) startP inPtP outPtP idIdxK wtIdxK x e off ρ σ pc ρc s (rootAt q s)
    col K (Ht.outPt s q v hs)

/-- **The program of the supports of the local composites reads `coreLocSup` at a subterm** (Lemma 14.36): at a
table coupon followed by a node at its root token, the token of the composite `τ`, when the windows agree at the
table coupon, the listed keys have short port words, the word coordinates of the table entries are their reader slots
and the listed entries of its label are listed keys. -/
theorem routeLocSup_sub {l : ℕ} {u w : ℕ × Bool} {g : CExpr R₀.signature} {q v : ℕ}
    (hs : SubAt c 0 0 (.comp (.table l u w) g) q v)
    (hag : EvenProg.PortsAgree KW (uW.run e) (windowsOf KW (eraseDecorated P₀)) (2, l, u, w))
    (hKLEK : ∀ k ∈ KLE, k.2.1.length ≤ KW ∧ k.2.2.length ≤ KW)
    (hwp : ∀ l s t e, X.table l (portWordAt (eraseDecorated P₀) s) (portWordAt (eraseDecorated P₀) t) = some e →
      wp (.table l s t) = readSlots e)
    (hKLE : ∀ e', X.table l (portWordAt (eraseDecorated P₀) u) (portWordAt (eraseDecorated P₀) w) = some e' →
      (l, portWordAt (eraseDecorated P₀) u, portWordAt (eraseDecorated P₀) w) ∈ KLE)
    (τ bf : ℕ) (col : Fin M.blocks) :
    𝐑𝐊.locSupK.run ((x, e), ((((rootAt q (.comp (.table l u w) g), off, ρ, σ), (pc, ρc)), τ), col)) =
      coreLocSup readers d Wk Ev (BaseP.run x) (rdsProgram.run x) (descPos (readP.run x) pc) (coreReadShapes shP e pc ρc)
        (fun _ => τ) (coreLTL code hrL (eraseDecorated P₀) wp Ev.P X wt Cons lift ty lmatL twistOf)
        (.comp (.table l u w) g) off ρ σ bf col :=
  locSupE_run T readers hreaders VC Wk Ev code hrL X wt Cons prowL lift ty lmatL expK coordsK twistOf
    (topOfKey X' T Wk.code Wk.act) ok keys KLE shP BaseP rdsProgram readP lenP dirP (routeKeyTP Tb LB Gl R₀ H d KW uW eC)
    (routeLocKeyTP Tb LB Gl R₀ H d KW uW KLE eC) startP inPtP outPtP idIdxK wtIdxK x e off ρ σ pc ρc
    (eraseDecorated P₀) wp hwp l u w g hKLE (rootAt q (.comp (.table l u w) g)) τ bf col
    (routeLocKeyTP_run Tb LB Gl R₀ H d KW uW KLE eC code₀ x htoks hrecs hs off ρ σ hag hKLEK)
    (compArm_outPt _ tagP startP offP islP inPtP outPtP Wk.inProgram Wk.outP carries island (x, e) c Ht hs off ρ σ).1
    (compArm_outPt _ tagP startP offP islP inPtP outPtP Wk.inProgram Wk.outP carries island (x, e) c Ht hs off ρ σ).2

/-- **The program of the directions of the local composites reads `coreLocDir` at a subterm** (Lemma 14.36). -/
theorem routeLocDir_sub {l : ℕ} {u w : ℕ × Bool} {g : CExpr R₀.signature} {q v : ℕ}
    (hs : SubAt c 0 0 (.comp (.table l u w) g) q v)
    (hag : EvenProg.PortsAgree KW (uW.run e) (windowsOf KW (eraseDecorated P₀)) (2, l, u, w))
    (hKLEK : ∀ k ∈ KLE, k.2.1.length ≤ KW ∧ k.2.2.length ≤ KW)
    (hwp : ∀ l s t e, X.table l (portWordAt (eraseDecorated P₀) s) (portWordAt (eraseDecorated P₀) t) = some e →
      wp (.table l s t) = readSlots e)
    (hKLE : ∀ e', X.table l (portWordAt (eraseDecorated P₀) u) (portWordAt (eraseDecorated P₀) w) = some e' →
      (l, portWordAt (eraseDecorated P₀) u, portWordAt (eraseDecorated P₀) w) ∈ KLE)
    (τ bf : ℕ) (col : Fin M.blocks) (k : Fin (coreDirN Ev.P)) :
    𝐑𝐊.locDirK.run ((x, e), ((((rootAt q (.comp (.table l u w) g), off, ρ, σ), (pc, ρc)), τ), (col, k))) =
      coreLocDir readers d Wk Ev (BaseP.run x) (rdsProgram.run x) (descPos (readP.run x) pc) (coreReadShapes shP e pc ρc)
        (fun _ => τ) (coreLTL code hrL (eraseDecorated P₀) wp Ev.P X wt Cons lift ty lmatL twistOf)
        (.comp (.table l u w) g) off ρ σ bf col k :=
  locDirE_run T readers hreaders VC Wk Ev code hrL X wt Cons prowL lift ty lmatL expK coordsK twistOf
    (topOfKey X' T Wk.code Wk.act) ok keys KLE shP BaseP rdsProgram readP lenP dirP (routeKeyTP Tb LB Gl R₀ H d KW uW eC)
    (routeLocKeyTP Tb LB Gl R₀ H d KW uW KLE eC) startP inPtP outPtP idIdxK wtIdxK x e off ρ σ pc ρc
    (eraseDecorated P₀) wp hwp l u w g hKLE (rootAt q (.comp (.table l u w) g)) τ bf col k
    (routeLocKeyTP_run Tb LB Gl R₀ H d KW uW KLE eC code₀ x htoks hrecs hs off ρ σ hag hKLEK)
    (compArm_outPt _ tagP startP offP islP inPtP outPtP Wk.inProgram Wk.outP carries island (x, e) c Ht hs off ρ σ).1
    (compArm_outPt _ tagP startP offP islP inPtP outPtP Wk.inProgram Wk.outP carries island (x, e) c Ht hs off ρ σ).2

end Runs

end SymPlGH.Evaluation.Odd.Record
