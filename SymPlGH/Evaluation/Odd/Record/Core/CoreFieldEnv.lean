module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreFieldKeyed
public import SymPlGH.Evaluation.Odd.Record.Core.CoreFieldTabs

/-!
# The programs of the data of the blocks read off the environment at the tokens

Lemmas 14.36 and 14.37.

On a pair of a context and an environment, the tables of the pieces of the leaves and of the local composites read
their keys off programs at the tokens: the shape key and the number of variables of a leaf (`keyTP`), the permutation
of the output word of a node (`outPtP`), the key of the first arm of a local composite (`locKeyProgram`, at the site) with
the first tokens of the subterms (`startP`). With these the programs of the data at a site and a core are fixed
(`coreEnvProgs`), and they read the data `coreLSup`, `coreLDir`, `coreLOut`, `coreLocSup`, `coreLocDir` of the core at
the tables `corePTL`, `coreOutT`, `coreLTL` (`lSupE_run`, `lDirE_run`, `lOutE_run`, `locSupE_run`, `locDirE_run`),
when the token programs read the keys; at the subterms of an expression whose data at the tokens are read by the
programs (`SegTokens`) the permutations are those of the walk (`lOutE_sub`, `locSupE_sub`, `locDirE_sub`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CToken CompressedExpansion OExpr WordProgram Word portWordAt liftBits finTypeBits)
open SymPlGH.Record.Direct.CompileProg (NB BB)
open EvenProg (SubAt rootAt subP subP_run)

section Progs

variable {Ctx Env : Type} {eC : BitEncoding Ctx} {eV : BitEncoding Env} {H : Type} [Fintype H]

/-- The pair of a context and an environment, at an input of a program at a site. -/
def kEP {Y : Type} {eY : BitEncoding Y} :
    Program ((Ctx × Env) × Y) (Ctx × Env) (prodBitEncoding (kEB eC eV) eY) (kEB eC eV) :=
  projectFirst _ _

/-- The site, at an input of a program at a site, a core and a key. -/
def kSiteProgram {X : Type} {eX : BitEncoding X} :
    Program ((Ctx × Env) × (((ℕ × ℕ × H × H) × (ℕ × H)) × X)) (ℕ × ℕ × H × H)
      (prodBitEncoding (kEB eC eV) (prodBitEncoding (siteCorBits H) eX)) (EvenProg.siteDBits H) :=
  (projectFirst _ _).comp kScProgram

/-- The site, at an input of a program at a site, a core, a token and a key. -/
def kSiteBP {X : Type} {eX : BitEncoding X} :
    Program ((Ctx × Env) × ((((ℕ × ℕ × H × H) × (ℕ × H)) × ℕ) × X)) (ℕ × ℕ × H × H)
      (prodBitEncoding (kEB eC eV) (prodBitEncoding (prodBitEncoding (siteCorBits H) NB) eX))
      (EvenProg.siteDBits H) :=
  (projectFirst _ _).comp kScBP

variable {I : Type} {eI : BitEncoding I}

/-- The right lift of a site. -/
def stRhoProgram (st : Program I (ℕ × ℕ × H × H) eI (EvenProg.siteDBits H)) : Program I H eI (liftBits H) :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp st))

/-- The twist of a site. -/
def stSigProgram (st : Program I (ℕ × ℕ × H × H) eI (EvenProg.siteDBits H)) : Program I H eI (liftBits H) :=
  (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp st))

end Progs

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
  (topK : List CToken × List (Word × Word) → List (Fin d) → H → RT.Perms) (ok : H → Fin M.blocks → Prop)
  (keys : List ((List CToken × List (Word × Word)) × ℕ)) (KLE : List (ℕ × Word × Word))
  {Ctx Env : Type} {eC : BitEncoding Ctx} {eV : BitEncoding Env} {Kmax Omax : ℕ}
  (shP : Program (Env × (ℕ × H)) (CoreShape Kmax Omax) (prodBitEncoding eV (prodBitEncoding NB (liftBits H)))
    (finTypeBits (CoreShape Kmax Omax)))
  {r : ℕ} {Ξ : Type} {eΞ : BitEncoding Ξ}
  (BaseP : Program Ctx ℕ eC NB) (rdsProgram : Program Ctx (List (ℕ × List (Fin r))) eC (readingsBits r))
  (readP : Program Ctx (List (ℕ × ℕ × Ξ)) eC (listBitEncoding (prodBitEncoding NB (prodBitEncoding NB eΞ))))
  (lenP : Program Ctx ℕ eC NB)
  (dirP : Program Ctx (List (ℕ × ℕ × Fin M.blocks)) eC (listBitEncoding (dirDescBits M.blocks)))
  {eK : BitEncoding ((List CToken × List (Word × Word)) × ℕ)}
  (keyTP : Program ((Ctx × Env) × ℕ) ((List CToken × List (Word × Word)) × ℕ) (prodBitEncoding (kEB eC eV) NB) eK)
  {eL : BitEncoding (Option (ℕ × Word × Word))}
  (locKeyProgram : Program ((Ctx × Env) × (ℕ × ℕ × H × H)) (Option (ℕ × Word × Word))
    (prodBitEncoding (kEB eC eV) (EvenProg.siteDBits H)) eL)
  (startP : Program ((Ctx × Env) × ℕ) ℕ (prodBitEncoding (kEB eC eV) NB) NB)
  (inPtP outPtP : Program ((Ctx × Env) × ℕ) H (prodBitEncoding (kEB eC eV) NB) (liftBits H))
  (idIdxK wtIdxK : Program ((Ctx × Env) × (((ℕ × ℕ × H × H) × (ℕ × H)) × (Fin M.blocks × Fin VC.classes))) ℕ
    (prodBitEncoding (kEB eC eV) (prodBitEncoding (siteCorBits H)
      (prodBitEncoding (finBitEncoding M.blocks) (finBitEncoding VC.classes)))) NB)

/-- **The programs of the data of the blocks at a site and a core, read off the environment**
(Lemmas 14.36 and 14.37): `coreKeyedProgsOf` at the tables of the leaves keyed by `keyTP` and
`outPtP` at the root token of the
site, the tables of the local composites keyed by `locKeyProgram` at the site and `outPtP` at the root tokens of the arms,
and the pairs of directions of the tensor products at the twists read by `startP`, `inPtP`, `outPtP`. -/
def coreEnvProgs : CoreKeyedProgs (kEB eC eV) H M.blocks (coreDirN P) VC.classes :=
  coreKeyedProgsOf shP M.blocks (coreDirN P) VC.classes readers d BaseP rdsProgram readP lenP dirP
    (leafSupTabP P code hrL wt Cons prowL expK coordsK twistOf ok keys (keyTP.comp (kEP.fanout (scTokProgram kScProgram)))
      (kShapeProgram shP kEnvProgram kScProgram (scTokProgram kScProgram)) (stRhoProgram kSiteProgram) (stSigProgram kSiteProgram) ((projectSecond _ _).comp
        (projectSecond _ _)))
    (leafDirTabP P cw code hrL wt Cons prowL expK coordsK twistOf topK ok keys (keyTP.comp (kEP.fanout (scTokProgram kScProgram)))
      (kShapeProgram shP kEnvProgram kScProgram (scTokProgram kScProgram)) (stRhoProgram kSiteProgram) (stSigProgram kSiteProgram)
      ((projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _)))
      ((projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond _ _))))
    (outTabProgram (d := d) T readers hreaders VC ok (kShapeProgram shP kEnvProgram kScProgram (scTokProgram kScProgram))
      (outPtP.comp (kEP.fanout (scTokProgram kScProgram))) (stRhoProgram kSiteProgram)
      ((projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _)))
      ((projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond _ _))))
    idIdxK wtIdxK
    (locSupTabP P cw act code hrL X wt Cons lift ty lmatL twistOf KLE (locKeyProgram.comp (kEP.fanout kSiteBP))
      (kShapeProgram shP kEnvProgram kScBP kTauProgram)
      (outPtP.comp (kEP.fanout ((tensFTokProgram (kEB eC eV) startP).comp (kEP.fanout kSiteBP))))
      (outPtP.comp (kEP.fanout ((tensGTokProgram (kEB eC eV)).comp (kEP.fanout kSiteBP))))
      (stRhoProgram kSiteBP) (stSigProgram kSiteBP))
    (locDirTabP P cw act code hrL X wt Cons lift ty lmatL twistOf KLE (locKeyProgram.comp (kEP.fanout kSiteBP))
      (kShapeProgram shP kEnvProgram kScBP kTauProgram)
      (outPtP.comp (kEP.fanout ((tensFTokProgram (kEB eC eV) startP).comp (kEP.fanout kSiteBP))))
      (outPtP.comp (kEP.fanout ((tensGTokProgram (kEB eC eV)).comp (kEP.fanout kSiteBP))))
      (stRhoProgram kSiteBP) (stSigProgram kSiteBP) ((projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond _ _))))
    (tensPairsFP (kEB eC eV) startP inPtP outPtP P act) (tensDirFP (kEB eC eV) startP inPtP outPtP P act)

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
  (topK : List CToken × List (Word × Word) → List (Fin d) → H → RT.Perms) (ok : H → Fin M.blocks → Prop)
  (keys : List ((List CToken × List (Word × Word)) × ℕ)) (KLE : List (ℕ × Word × Word))
  {Ctx Env : Type} {eC : BitEncoding Ctx} {eV : BitEncoding Env} {Kmax Omax : ℕ}
  (shP : Program (Env × (ℕ × H)) (CoreShape Kmax Omax) (prodBitEncoding eV (prodBitEncoding NB (liftBits H)))
    (finTypeBits (CoreShape Kmax Omax)))
  {r : ℕ} {Ξ : Type} {eΞ : BitEncoding Ξ}
  (BaseP : Program Ctx ℕ eC NB) (rdsProgram : Program Ctx (List (ℕ × List (Fin r))) eC (readingsBits r))
  (readP : Program Ctx (List (ℕ × ℕ × Ξ)) eC (listBitEncoding (prodBitEncoding NB (prodBitEncoding NB eΞ))))
  (lenP : Program Ctx ℕ eC NB)
  (dirP : Program Ctx (List (ℕ × ℕ × Fin M.blocks)) eC (listBitEncoding (dirDescBits M.blocks)))
  {eK : BitEncoding ((List CToken × List (Word × Word)) × ℕ)}
  (keyTP : Program ((Ctx × Env) × ℕ) ((List CToken × List (Word × Word)) × ℕ) (prodBitEncoding (kEB eC eV) NB) eK)
  {eL : BitEncoding (Option (ℕ × Word × Word))}
  (locKeyProgram : Program ((Ctx × Env) × (ℕ × ℕ × H × H)) (Option (ℕ × Word × Word))
    (prodBitEncoding (kEB eC eV) (EvenProg.siteDBits H)) eL)
  (startP : Program ((Ctx × Env) × ℕ) ℕ (prodBitEncoding (kEB eC eV) NB) NB)
  (inPtP outPtP : Program ((Ctx × Env) × ℕ) H (prodBitEncoding (kEB eC eV) NB) (liftBits H))
  (idIdxK wtIdxK : Program ((Ctx × Env) × (((ℕ × ℕ × H × H) × (ℕ × H)) × (Fin M.blocks × Fin VC.classes))) ℕ
    (prodBitEncoding (kEB eC eV) (prodBitEncoding (siteCorBits H)
      (prodBitEncoding (finBitEncoding M.blocks) (finBitEncoding VC.classes)))) NB)


local notation "𝐊𝐄" => coreEnvProgs T readers hreaders VC Ev.P Wk.code Wk.act code hrL X wt Cons prowL lift ty lmatL
  expK coordsK twistOf topK ok keys KLE shP BaseP rdsProgram readP lenP dirP keyTP locKeyProgram startP inPtP outPtP idIdxK wtIdxK

variable (x : Ctx) (y : Env) (off : ℕ) (ρ σ : H) (pc : ℕ) (ρc : H)

/-- **The program of the supports of the leaves at a core reads `coreLSup` at the table `corePTL`** (Lemma 14.36),
when the key program reads the listed shape key and number of variables of the node at the token and the key
functions give its expansion and coordinates. -/
theorem lSupE_run (ws : WordProgram) (wp : CExpr R₀.signature → List ℕ) (c : CExpr R₀.signature) (tk : ℕ)
    (col : Fin M.blocks) (hk : keyTP.run ((x, y), tk) = (shapeKey ws c, nVars c))
    (hmem : (shapeKey ws c, nVars c) ∈ keys) (hexp : expK (shapeKey ws c) = CExpr.expandVars X ws c)
    (hco : coordsK (shapeKey ws c) = wordCoords ws X wp c) :
    𝐊𝐄.lSupK.run ((x, y), (((tk, off, ρ, σ), (pc, ρc)), col)) =
      coreLSup readers d Wk Ev (BaseP.run x) (rdsProgram.run x) (descPos (readP.run x) pc) (coreReadShapes shP y pc ρc) ok
        (corePTL code hrL ws wp Ev.P X wt Cons prowL twistOf) c tk off ρ σ col := by
  have h := leafSupTabP_run (eI := prodBitEncoding (kEB eC eV)
      (prodBitEncoding (siteCorBits H) (finBitEncoding M.blocks)))
    Wk Ev code hrL wt Cons prowL expK coordsK twistOf ok keys
    (keyTP.comp (kEP.fanout (scTokProgram kScProgram))) (kShapeProgram shP kEnvProgram kScProgram (scTokProgram kScProgram)) (stRhoProgram kSiteProgram) (stSigProgram kSiteProgram)
    ((projectSecond _ _).comp (projectSecond _ _)) ws wp X c off ((x, y), (((tk, off, ρ, σ), (pc, ρc)), col)) hk hmem
    hexp hco
  rw [kShapeProgram_run] at h
  exact lSupK_run readers d Wk Ev shP VC.classes BaseP rdsProgram readP lenP dirP _ _ _ _ _ _ _ _ _ x y off ρ σ pc ρc c ok
    _ tk col h

/-- **The program of the directions of the leaves at a core reads `coreLDir`** (Lemma 14.36), when moreover
`topK` gives the top labels of the node at its shape key. -/
theorem lDirE_run (ws : WordProgram) (wp : CExpr R₀.signature → List ℕ) (c : CExpr R₀.signature) (tk : ℕ)
    (col : Fin M.blocks) (k : Fin (coreDirN Ev.P)) (hk : keyTP.run ((x, y), tk) = (shapeKey ws c, nVars c))
    (hmem : (shapeKey ws c, nVars c) ∈ keys) (hexp : expK (shapeKey ws c) = CExpr.expandVars X ws c)
    (hco : coordsK (shapeKey ws c) = wordCoords ws X wp c)
    (htop : ∀ y ρ, topCL Wk.code Wk.act Wk.inProgram Wk.outP c y ρ = topK (shapeKey ws c) y ρ) :
    𝐊𝐄.lDirK.run ((x, y), (((tk, off, ρ, σ), (pc, ρc)), (col, k))) =
      coreLDir readers d Wk Ev (BaseP.run x) (rdsProgram.run x) (descPos (readP.run x) pc) (coreReadShapes shP y pc ρc) ok
        (corePTL code hrL ws wp Ev.P X wt Cons prowL twistOf) c tk off ρ σ col k := by
  have h := leafDirTabP_run (eI := prodBitEncoding (kEB eC eV)
      (prodBitEncoding (siteCorBits H) (prodBitEncoding (finBitEncoding M.blocks) (finBitEncoding (coreDirN Ev.P)))))
    Wk Ev code hrL wt Cons prowL expK coordsK twistOf topK ok keys
    (keyTP.comp (kEP.fanout (scTokProgram kScProgram))) (kShapeProgram shP kEnvProgram kScProgram (scTokProgram kScProgram)) (stRhoProgram kSiteProgram) (stSigProgram kSiteProgram)
    ((projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _)))
    ((projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond _ _))) ws wp X c off
    ((x, y), (((tk, off, ρ, σ), (pc, ρc)), (col, k))) hk hmem hexp hco htop
  rw [kShapeProgram_run] at h
  exact lDirK_run readers d Wk Ev shP VC.classes BaseP rdsProgram readP lenP dirP _ _ _ _ _ _ _ _ _ x y off ρ σ pc ρc c ok
    _ tk col k h

/-- **The program of the output classes of the leaves at a core reads `coreLOut` at the table `coreOutT`**
(Lemma 14.36), when the permutation program reads the permutation of the output word of the node at the token. -/
theorem lOutE_run (c : CExpr R₀.signature) (tk : ℕ) (col : Fin M.blocks) (K : Fin VC.classes)
    (hout : outPtP.run ((x, y), tk) = Wk.outP c) :
    𝐊𝐄.lOutK.run ((x, y), (((tk, off, ρ, σ), (pc, ρc)), (col, K))) =
      coreLOut readers d (BaseP.run x) (rdsProgram.run x) (descPos (readP.run x) pc) (coreReadShapes shP y pc ρc) ok
        (coreOutT T readers hreaders VC Wk) c tk off ρ σ col K := by
  have h := outTabProgram_run (eI := prodBitEncoding (kEB eC eV)
      (prodBitEncoding (siteCorBits H) (prodBitEncoding (finBitEncoding M.blocks) (finBitEncoding VC.classes))))
    T readers hreaders VC ok Wk (kShapeProgram shP kEnvProgram kScProgram (scTokProgram kScProgram))
    (outPtP.comp (kEP.fanout (scTokProgram kScProgram))) (stRhoProgram kSiteProgram)
    ((projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _)))
    ((projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond _ _)))
    ((x, y), (((tk, off, ρ, σ), (pc, ρc)), (col, K))) c off hout
  rw [kShapeProgram_run] at h
  exact lOutK_run readers d Wk Ev shP VC.classes BaseP rdsProgram readP lenP dirP _ _ _ _ _ _ _ _ _ x y off ρ σ pc ρc c ok
    _ tk col K h

/-- **The program of the supports of the local composites at a core reads `coreLocSup` at the table `coreLTL`**
(Lemma 14.36): at a table coupon followed by a node, when the key program reads the key of the table coupon at
the site and the permutation program reads the permutations of the output words of the arms at their root tokens. -/
theorem locSupE_run (ws : WordProgram) (wp : CExpr R₀.signature → List ℕ)
    (hwp : ∀ l s t e, X.table l (portWordAt ws s) (portWordAt ws t) = some e → wp (.table l s t) = readSlots e)
    (l : ℕ) (u v : ℕ × Bool) (g : CExpr R₀.signature)
    (hKLE : ∀ e, X.table l (portWordAt ws u) (portWordAt ws v) = some e → (l, portWordAt ws u, portWordAt ws v) ∈ KLE)
    (tk τ bf : ℕ) (col : Fin M.blocks)
    (hk : locKeyProgram.run ((x, y), (tk, off, ρ, σ)) = coreLocKeyOf KLE l (portWordAt ws u) (portWordAt ws v))
    (hpf : outPtP.run ((x, y), (tensFTokProgram (kEB eC eV) startP).run ((x, y), (tk, off, ρ, σ))) =
      Wk.outP (.table l u v))
    (hpg : outPtP.run ((x, y), (tensGTokProgram (kEB eC eV) (H := H)).run ((x, y), (tk, off, ρ, σ))) = Wk.outP g) :
    𝐊𝐄.locSupK.run ((x, y), ((((tk, off, ρ, σ), (pc, ρc)), τ), col)) =
      coreLocSup readers d Wk Ev (BaseP.run x) (rdsProgram.run x) (descPos (readP.run x) pc) (coreReadShapes shP y pc ρc)
        (fun _ => τ) (coreLTL code hrL ws wp Ev.P X wt Cons lift ty lmatL twistOf) (.comp (.table l u v) g) off ρ σ bf
        col := by
  have h := locSupTabP_run (eI := prodBitEncoding (kEB eC eV)
      (prodBitEncoding (prodBitEncoding (siteCorBits H) NB) (finBitEncoding M.blocks)))
    Wk Ev code hrL X wt Cons lift ty lmatL twistOf KLE (locKeyProgram.comp (kEP.fanout kSiteBP))
    (kShapeProgram shP kEnvProgram kScBP kTauProgram)
    (outPtP.comp (kEP.fanout ((tensFTokProgram (kEB eC eV) startP).comp (kEP.fanout kSiteBP))))
    (outPtP.comp (kEP.fanout ((tensGTokProgram (kEB eC eV)).comp (kEP.fanout kSiteBP)))) (stRhoProgram kSiteBP) (stSigProgram kSiteBP)
    ws wp hwp hKLE off ((x, y), ((((tk, off, ρ, σ), (pc, ρc)), τ), col)) hk hpf hpg
  rw [kShapeBP_run] at h
  exact locSupK_run readers d Wk Ev shP VC.classes BaseP rdsProgram readP lenP dirP _ _ _ _ _ _ _ _ _ x y off ρ σ pc ρc
    (.comp (.table l u v) g) _ tk τ bf col h

/-- **The program of the directions of the local composites at a core reads `coreLocDir`** (Lemma 14.36). -/
theorem locDirE_run (ws : WordProgram) (wp : CExpr R₀.signature → List ℕ)
    (hwp : ∀ l s t e, X.table l (portWordAt ws s) (portWordAt ws t) = some e → wp (.table l s t) = readSlots e)
    (l : ℕ) (u v : ℕ × Bool) (g : CExpr R₀.signature)
    (hKLE : ∀ e, X.table l (portWordAt ws u) (portWordAt ws v) = some e → (l, portWordAt ws u, portWordAt ws v) ∈ KLE)
    (tk τ bf : ℕ) (col : Fin M.blocks) (k : Fin (coreDirN Ev.P))
    (hk : locKeyProgram.run ((x, y), (tk, off, ρ, σ)) = coreLocKeyOf KLE l (portWordAt ws u) (portWordAt ws v))
    (hpf : outPtP.run ((x, y), (tensFTokProgram (kEB eC eV) startP).run ((x, y), (tk, off, ρ, σ))) =
      Wk.outP (.table l u v))
    (hpg : outPtP.run ((x, y), (tensGTokProgram (kEB eC eV) (H := H)).run ((x, y), (tk, off, ρ, σ))) = Wk.outP g) :
    𝐊𝐄.locDirK.run ((x, y), ((((tk, off, ρ, σ), (pc, ρc)), τ), (col, k))) =
      coreLocDir readers d Wk Ev (BaseP.run x) (rdsProgram.run x) (descPos (readP.run x) pc) (coreReadShapes shP y pc ρc)
        (fun _ => τ) (coreLTL code hrL ws wp Ev.P X wt Cons lift ty lmatL twistOf) (.comp (.table l u v) g) off ρ σ bf
        col k := by
  have h := locDirTabProgram_run (eI := prodBitEncoding (kEB eC eV)
      (prodBitEncoding (prodBitEncoding (siteCorBits H) NB)
        (prodBitEncoding (finBitEncoding M.blocks) (finBitEncoding (coreDirN Ev.P)))))
    Wk Ev code hrL X wt Cons lift ty lmatL twistOf KLE (locKeyProgram.comp (kEP.fanout kSiteBP))
    (kShapeProgram shP kEnvProgram kScBP kTauProgram)
    (outPtP.comp (kEP.fanout ((tensFTokProgram (kEB eC eV) startP).comp (kEP.fanout kSiteBP))))
    (outPtP.comp (kEP.fanout ((tensGTokProgram (kEB eC eV)).comp (kEP.fanout kSiteBP)))) (stRhoProgram kSiteBP) (stSigProgram kSiteBP)
    ws wp hwp hKLE off ((x, y), ((((tk, off, ρ, σ), (pc, ρc)), τ), (col, k))) hk hpf hpg
    ((projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond _ _)))
  rw [kShapeBP_run] at h
  exact locDirK_run readers d Wk Ev shP VC.classes BaseP rdsProgram readP lenP dirP _ _ _ _ _ _ _ _ _ x y off ρ σ pc ρc
    (.comp (.table l u v) g) _ tk τ bf col k h

end Runs

section Arms

variable {H : Type} [Fintype H] {E : Type} (eE : BitEncoding E)
  (tagP startP offP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
  (islP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB)
  (inPtP outPtP : Program (E × ℕ) H (prodBitEncoding eE NB) (liftBits H))

/-- **The permutations of the output words of the arms of a composite read at their root tokens** (the premises
`hpf`, `hpg` of `locSupE_run`, `locDirE_run`), when the data at the tokens are read by the programs. -/
theorem compArm_outPt {n : ℕ} {S : CouponSignature n} (inProgram outP : CExpr S → H) (carries : Fin S.coupons → Bool)
    (island : CExpr S → Bool) (e : E) (c : CExpr S)
    (Ht : SegTokens tagP startP offP islP inPtP outPtP inProgram outP carries island e c 0 0) {f g : CExpr S} {q v : ℕ}
    (hs : SubAt c 0 0 (.comp f g) q v) (off : ℕ) (ρ σ : H) :
    outPtP.run (e, (tensFTokProgram eE startP).run (e, (rootAt q (.comp f g), off, ρ, σ))) = outP f ∧
      outPtP.run (e, (tensGTokProgram eE (H := H)).run (e, (rootAt q (.comp f g), off, ρ, σ))) = outP g := by
  have hg : rootAt q (.comp f g) - 1 = rootAt (q + f.tokens.length) g := (EvenProg.rootAt_comp_g q f g).symm
  have hgR := SubAt.compR hs
  have hst : startP.run (e, rootAt q (.comp f g) - 1) = q + f.tokens.length := by
    rw [hg]; exact Ht.start g _ _ hgR
  have hf : q + f.tokens.length - 1 = rootAt q f := rfl
  simp only [tensFTokProgram, tensGTokProgram, Program.comp_run, Program.fanout_run, projectFirst_run, subP_run,
    siteRootProgram_run, constant_run, hst, hf]
  refine ⟨Ht.outPt f q v (SubAt.compL hs), ?_⟩
  rw [hg]
  exact Ht.outPt g _ _ hgR

end Arms

end SymPlGH.Evaluation.Odd.Record
