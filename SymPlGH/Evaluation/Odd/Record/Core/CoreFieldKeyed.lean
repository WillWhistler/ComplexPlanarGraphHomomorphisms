module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreFieldProgs
public import SymPlGH.Evaluation.Odd.Record.Core.CoreBlockKeyed

/-!
# The programs of the data of the blocks at a site and a core

Lemmas 14.36 and 14.37.

On a pair of a context and an environment, at a site and a core (its root token `pc` and the right lift `ρc` of its
site), the data of the blocks of the nested fold of the core are read at the readings of the context: the readings
`rdsProgram`, their descriptors `readP` and the base of their fibres `BaseP`, the shape of the reading at a token being the
input letter at the root token of the core and the shape read by `shP` at the token and `ρc` elsewhere
(`coreReadShapes`). With tables of the pieces at the codes of the values, the programs of the leaves and of the local
composites read the data `coreLSup`, `coreLDir`, `coreLOut`, `coreLocSup`, `coreLocDir` at the core
(`coreKeyedProgsOf`; `lSupK_run`, `lDirK_run`, `lOutK_run`, `locSupK_run`, `locDirK_run`, the local composites at the
token `τ` of the composite), and the labels of the directions of a word subdivision are read off the labels of the
context (`sLabK_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct (CExpr liftBits finTypeBits)
open SymPlGH.Record.Direct.CompileProg (NB BB)

/-- The encoding of a pair of a context and an environment. -/
abbrev kEB {Ctx Env : Type} (eC : BitEncoding Ctx) (eV : BitEncoding Env) : BitEncoding (Ctx × Env) :=
  prodBitEncoding eC eV

section Keyed

variable {Ctx Env : Type} {eC : BitEncoding Ctx} {eV : BitEncoding Env} {H : Type} [Fintype H]

/-- The context, at an input of a program at a site. -/
def kCtxProgram {Y : Type} {eY : BitEncoding Y} :
    Program ((Ctx × Env) × Y) Ctx (prodBitEncoding (kEB eC eV) eY) eC :=
  (projectFirst _ _).comp (projectFirst _ _)

/-- The environment, at an input of a program at a site. -/
def kEnvProgram {Y : Type} {eY : BitEncoding Y} :
    Program ((Ctx × Env) × Y) Env (prodBitEncoding (kEB eC eV) eY) eV :=
  (projectSecond _ _).comp (projectFirst _ _)

/-- The site and the core, at an input of a program at a site, a core and a key. -/
def kScProgram {X : Type} {eX : BitEncoding X} :
    Program ((Ctx × Env) × (((ℕ × ℕ × H × H) × (ℕ × H)) × X)) ((ℕ × ℕ × H × H) × (ℕ × H))
      (prodBitEncoding (kEB eC eV) (prodBitEncoding (siteCorBits H) eX)) (siteCorBits H) :=
  (projectFirst _ _).comp (projectSecond _ _)

/-- The site and the core, at an input of a program at a site, a core, a token and a key. -/
def kScBP {X : Type} {eX : BitEncoding X} :
    Program ((Ctx × Env) × ((((ℕ × ℕ × H × H) × (ℕ × H)) × ℕ) × X)) ((ℕ × ℕ × H × H) × (ℕ × H))
      (prodBitEncoding (kEB eC eV) (prodBitEncoding (prodBitEncoding (siteCorBits H) NB) eX))
      (siteCorBits H) :=
  (projectFirst _ _).comp ((projectFirst _ _).comp (projectSecond _ _))

/-- The token of the composite, at an input of a program at a site, a core, a token and a key. -/
def kTauProgram {X : Type} {eX : BitEncoding X} :
    Program ((Ctx × Env) × ((((ℕ × ℕ × H × H) × (ℕ × H)) × ℕ) × X)) ℕ
      (prodBitEncoding (kEB eC eV) (prodBitEncoding (prodBitEncoding (siteCorBits H) NB) eX)) NB :=
  (projectSecond _ _).comp ((projectFirst _ _).comp (projectSecond _ _))

variable {I : Type} {eI : BitEncoding I}

/-- The root token of the site. -/
def scTokProgram (sc : Program I ((ℕ × ℕ × H × H) × (ℕ × H)) eI (siteCorBits H)) : Program I ℕ eI NB :=
  (projectFirst _ _).comp ((projectFirst _ _).comp sc)

/-- The root token of the core. -/
def scPcProgram (sc : Program I ((ℕ × ℕ × H × H) × (ℕ × H)) eI (siteCorBits H)) : Program I ℕ eI NB :=
  (projectFirst _ _).comp ((projectSecond _ _).comp sc)

/-- The right lift of the site of the core. -/
def scRcProgram (sc : Program I ((ℕ × ℕ × H × H) × (ℕ × H)) eI (siteCorBits H)) : Program I H eI (liftBits H) :=
  (projectSecond _ _).comp ((projectSecond _ _).comp sc)

variable {Kmax Omax : ℕ}
  (shP : Program (Env × (ℕ × H)) (CoreShape Kmax Omax) (prodBitEncoding eV (prodBitEncoding NB (liftBits H)))
    (finTypeBits (CoreShape Kmax Omax)))

/-- **The shape of the reading at a token, at a core**: the input letter at the root token of the core, the shape
read by `shP` at the token and the right lift of the site of the core elsewhere. -/
def kShapeProgram (envProgram : Program I Env eI eV) (sc : Program I ((ℕ × ℕ × H × H) × (ℕ × H)) eI (siteCorBits H))
    (tP : Program I ℕ eI NB) : Program I (CoreShape Kmax Omax) eI (finTypeBits (CoreShape Kmax Omax)) :=
  headShapeProgram tP (scPcProgram sc) (shP.comp (envProgram.fanout (tP.fanout (scRcProgram sc))))

/-- **The shapes of the readings at a core**: the input letter at its root token, the shape read by `shP` at the token
and the right lift of the site of the core elsewhere. -/
abbrev coreReadShapes (y : Env) (pc : ℕ) (ρc : H) : ℕ → CoreShape Kmax Omax :=
  coreHeadShape CoreShape.inLetter pc fun t' => shP.run (y, (t', ρc))

/-- The keyed shape program computes the shape. -/
theorem kShapeProgram_run {X : Type} {eX : BitEncoding X} (x : Ctx) (y : Env) (t off : ℕ) (ρ σ : H) (pc : ℕ) (ρc : H)
    (k : X) :
    (kShapeProgram shP (kEnvProgram (eC := eC)) (kScProgram (eX := eX)) (scTokProgram kScProgram)).run ((x, y), (((t, off, ρ, σ), (pc, ρc)), k)) =
      coreReadShapes shP y pc ρc t :=
  headShapeProgram_run _ _ _ _ pc t _ rfl rfl rfl

/-- The keyed block shape program computes the shape. -/
theorem kShapeBP_run {X : Type} {eX : BitEncoding X} (x : Ctx) (y : Env) (t off : ℕ) (ρ σ : H) (pc : ℕ) (ρc : H)
    (τ : ℕ) (k : X) :
    (kShapeProgram shP (kEnvProgram (eC := eC)) (kScBP (eX := eX)) kTauProgram).run ((x, y), ((((t, off, ρ, σ), (pc, ρc)), τ), k)) =
      coreReadShapes shP y pc ρc τ :=
  headShapeProgram_run _ _ _ _ pc τ _ rfl rfl rfl

variable [Group H] (nb nP nC : ℕ) {n : ℕ} (readers : Fin n → ℕ) (d : ℕ) {r : ℕ} {Ξ : Type} {eΞ : BitEncoding Ξ}
  (BaseP : Program Ctx ℕ eC NB) (rdsProgram : Program Ctx (List (ℕ × List (Fin r))) eC (readingsBits r))
  (readP : Program Ctx (List (ℕ × ℕ × Ξ)) eC (listBitEncoding (prodBitEncoding NB (prodBitEncoding NB eΞ))))
  (lenP : Program Ctx ℕ eC NB) (dirP : Program Ctx (List (ℕ × ℕ × Fin nb)) eC (listBitEncoding (dirDescBits nb)))

variable
  (tabSup : Program ((Ctx × Env) × (((ℕ × ℕ × H × H) × (ℕ × H)) × Fin nb)) (List (List ℕ))
    (prodBitEncoding (kEB eC eV)
      (prodBitEncoding (siteCorBits H) (finBitEncoding nb))) (listBitEncoding (listBitEncoding NB)))
  (tabDir : Program ((Ctx × Env) × (((ℕ × ℕ × H × H) × (ℕ × H)) × (Fin nb × Fin nP))) (List (List ℕ))
    (prodBitEncoding (kEB eC eV)
      (prodBitEncoding (siteCorBits H) (prodBitEncoding (finBitEncoding nb) (finBitEncoding nP))))
    (listBitEncoding (listBitEncoding NB)))
  (tabOut : Program ((Ctx × Env) × (((ℕ × ℕ × H × H) × (ℕ × H)) × (Fin nb × Fin nC))) (List (List ℕ))
    (prodBitEncoding (kEB eC eV)
      (prodBitEncoding (siteCorBits H) (prodBitEncoding (finBitEncoding nb) (finBitEncoding nC))))
    (listBitEncoding (listBitEncoding NB)))
  (idIdxK wtIdxK : Program ((Ctx × Env) × (((ℕ × ℕ × H × H) × (ℕ × H)) × (Fin nb × Fin nC))) ℕ
    (prodBitEncoding (kEB eC eV)
      (prodBitEncoding (siteCorBits H) (prodBitEncoding (finBitEncoding nb) (finBitEncoding nC))))
    NB)
  (tabLSup : Program ((Ctx × Env) × ((((ℕ × ℕ × H × H) × (ℕ × H)) × ℕ) × Fin nb)) (List (ℕ × Fin nP))
    (prodBitEncoding (kEB eC eV) (prodBitEncoding (prodBitEncoding (siteCorBits H) NB) (finBitEncoding nb)))
    (listBitEncoding (prodBitEncoding NB (finBitEncoding nP))))
  (tabLDir : Program ((Ctx × Env) × ((((ℕ × ℕ × H × H) × (ℕ × H)) × ℕ) × (Fin nb × Fin nP))) (List (ℕ × Fin nP))
    (prodBitEncoding (kEB eC eV) (prodBitEncoding (prodBitEncoding (siteCorBits H) NB)
      (prodBitEncoding (finBitEncoding nb) (finBitEncoding nP))))
    (listBitEncoding (prodBitEncoding NB (finBitEncoding nP))))
  (tensPairsK : Program ((Ctx × Env) × (ℕ × ℕ × H × H)) (List (Fin nP × Fin nP)) (siteInBits (kEB eC eV) H)
    (listBitEncoding (prodBitEncoding (finBitEncoding nP) (finBitEncoding nP))))
  (tensDirK : Program ((Ctx × Env) × ((ℕ × ℕ × H × H) × Fin nP)) (List (Fin nP × Fin nP))
      (siteLabInBits (kEB eC eV) H nP)
    (listBitEncoding (prodBitEncoding (finBitEncoding nP) (finBitEncoding nP))))

/-- **The programs of the data of the blocks at a site and a core** (Lemmas 14.36 and 14.37): the data of the
leaves at the root token of the site and of the local composites at the token of the composite, read at the readings
of the context at the core with the tables of the pieces at the codes; the labels of the directions of the word
subdivisions read off the labels of the context; the word tables and the pairs of directions of the tensor products
given. -/
def coreKeyedProgsOf : CoreKeyedProgs (kEB eC eV) H nb nP nC where
  lSupK := coreLeafFP readers d (BaseP.comp kCtxProgram) (rdsProgram.comp kCtxProgram) (readP.comp kCtxProgram) (scPcProgram kScProgram) (scTokProgram kScProgram)
    (kShapeProgram shP kEnvProgram kScProgram (scTokProgram kScProgram)) tabSup
  lDirK := coreLeafFP readers d (BaseP.comp kCtxProgram) (rdsProgram.comp kCtxProgram) (readP.comp kCtxProgram) (scPcProgram kScProgram) (scTokProgram kScProgram)
    (kShapeProgram shP kEnvProgram kScProgram (scTokProgram kScProgram)) tabDir
  lOutK := coreLeafFP readers d (BaseP.comp kCtxProgram) (rdsProgram.comp kCtxProgram) (readP.comp kCtxProgram) (scPcProgram kScProgram) (scTokProgram kScProgram)
    (kShapeProgram shP kEnvProgram kScProgram (scTokProgram kScProgram)) tabOut
  idIdxK := idIdxK
  locSupK := coreLocalFP readers d (BaseP.comp kCtxProgram) (rdsProgram.comp kCtxProgram) (readP.comp kCtxProgram) (scPcProgram kScBP) kTauProgram
    (kShapeProgram shP kEnvProgram kScBP kTauProgram) tabLSup
  locDirK := coreLocalFP readers d (BaseP.comp kCtxProgram) (rdsProgram.comp kCtxProgram) (readP.comp kCtxProgram) (scPcProgram kScBP) kTauProgram
    (kShapeProgram shP kEnvProgram kScBP kTauProgram) tabLDir
  wtIdxK := wtIdxK
  sLabK := sLabFP (lenP.comp kCtxProgram) (readP.comp kCtxProgram) (dirP.comp kCtxProgram) (scPcProgram kScBP) kTauProgram
    ((projectSecond _ _).comp (projectSecond _ _))
  tensPairsK := tensPairsK
  tensDirK := tensDirK

omit [Group H] in
/-- **The labels of the directions of the word subdivisions** at a site, a core and the token of the composite: after
the labels of the first segment and of the read descriptors, the position of the direction descriptor of the root token
of the core, the token and the column. -/
theorem sLabK_run (x : Ctx) (y : Env) (t off : ℕ) (ρ σ : H) (pc : ℕ) (ρc : H) (τ : ℕ) (col : Fin nb) :
    (coreKeyedProgsOf shP nb nP nC readers d BaseP rdsProgram readP lenP dirP tabSup tabDir tabOut idIdxK wtIdxK tabLSup
        tabLDir tensPairsK tensDirK).sLabK.run ((x, y), ((((t, off, ρ, σ), (pc, ρc)), τ), col)) =
      lenP.run x + ((readP.run x).length + dirDescPos (dirP.run x) pc τ col) :=
  sLabFP_run _ _ _ _ _ _ _

end Keyed

section Runs

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] [Fintype H] (readers : Fin n → ℕ) (d : ℕ)
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q : ℕ}
  (Wk : CoreWalk R S H d mv (Fin N → Fin q)) (Ev : CoreEval Wk M hsize Λ val)
  {Ctx Env : Type} {eC : BitEncoding Ctx} {eV : BitEncoding Env} {Kmax Omax : ℕ}
  (shP : Program (Env × (ℕ × H)) (CoreShape Kmax Omax) (prodBitEncoding eV (prodBitEncoding NB (liftBits H)))
    (finTypeBits (CoreShape Kmax Omax)))
  (nC : ℕ) {r : ℕ} {Ξ : Type} {eΞ : BitEncoding Ξ}
  (BaseP : Program Ctx ℕ eC NB) (rdsProgram : Program Ctx (List (ℕ × List (Fin r))) eC (readingsBits r))
  (readP : Program Ctx (List (ℕ × ℕ × Ξ)) eC (listBitEncoding (prodBitEncoding NB (prodBitEncoding NB eΞ))))
  (lenP : Program Ctx ℕ eC NB)
  (dirP : Program Ctx (List (ℕ × ℕ × Fin M.blocks)) eC (listBitEncoding (dirDescBits M.blocks)))

variable
  (tabSup : Program ((Ctx × Env) × (((ℕ × ℕ × H × H) × (ℕ × H)) × Fin M.blocks)) (List (List ℕ))
    (prodBitEncoding (kEB eC eV) (prodBitEncoding (siteCorBits H) (finBitEncoding M.blocks)))
    (listBitEncoding (listBitEncoding NB)))
  (tabDir : Program ((Ctx × Env) × (((ℕ × ℕ × H × H) × (ℕ × H)) × (Fin M.blocks × Fin (coreDirN Ev.P))))
    (List (List ℕ))
    (prodBitEncoding (kEB eC eV) (prodBitEncoding (siteCorBits H)
      (prodBitEncoding (finBitEncoding M.blocks) (finBitEncoding (coreDirN Ev.P)))))
    (listBitEncoding (listBitEncoding NB)))
  (tabOut : Program ((Ctx × Env) × (((ℕ × ℕ × H × H) × (ℕ × H)) × (Fin M.blocks × Fin nC))) (List (List ℕ))
    (prodBitEncoding (kEB eC eV) (prodBitEncoding (siteCorBits H)
      (prodBitEncoding (finBitEncoding M.blocks) (finBitEncoding nC))))
    (listBitEncoding (listBitEncoding NB)))
  (idIdxK wtIdxK : Program ((Ctx × Env) × (((ℕ × ℕ × H × H) × (ℕ × H)) × (Fin M.blocks × Fin nC))) ℕ
    (prodBitEncoding (kEB eC eV) (prodBitEncoding (siteCorBits H)
      (prodBitEncoding (finBitEncoding M.blocks) (finBitEncoding nC)))) NB)
  (tabLSup : Program ((Ctx × Env) × ((((ℕ × ℕ × H × H) × (ℕ × H)) × ℕ) × Fin M.blocks))
    (List (ℕ × Fin (coreDirN Ev.P)))
    (prodBitEncoding (kEB eC eV) (prodBitEncoding (prodBitEncoding (siteCorBits H) NB) (finBitEncoding M.blocks)))
    (listBitEncoding (prodBitEncoding NB (finBitEncoding (coreDirN Ev.P)))))
  (tabLDir : Program ((Ctx × Env) × ((((ℕ × ℕ × H × H) × (ℕ × H)) × ℕ) × (Fin M.blocks × Fin (coreDirN Ev.P))))
    (List (ℕ × Fin (coreDirN Ev.P)))
    (prodBitEncoding (kEB eC eV) (prodBitEncoding (prodBitEncoding (siteCorBits H) NB)
      (prodBitEncoding (finBitEncoding M.blocks) (finBitEncoding (coreDirN Ev.P)))))
    (listBitEncoding (prodBitEncoding NB (finBitEncoding (coreDirN Ev.P)))))
  (tensPairsK : Program ((Ctx × Env) × (ℕ × ℕ × H × H)) (List (Fin (coreDirN Ev.P) × Fin (coreDirN Ev.P)))
    (siteInBits (kEB eC eV) H)
    (listBitEncoding (prodBitEncoding (finBitEncoding (coreDirN Ev.P)) (finBitEncoding (coreDirN Ev.P)))))
  (tensDirK : Program ((Ctx × Env) × ((ℕ × ℕ × H × H) × Fin (coreDirN Ev.P)))
    (List (Fin (coreDirN Ev.P) × Fin (coreDirN Ev.P))) (siteLabInBits (kEB eC eV) H (coreDirN Ev.P))
    (listBitEncoding (prodBitEncoding (finBitEncoding (coreDirN Ev.P)) (finBitEncoding (coreDirN Ev.P)))))

local notation "𝐊𝐩" => coreKeyedProgsOf shP M.blocks (coreDirN Ev.P) nC readers d BaseP rdsProgram readP lenP dirP tabSup
  tabDir tabOut idIdxK wtIdxK tabLSup tabLDir tensPairsK tensDirK

variable (x : Ctx) (y : Env) (off : ℕ) (ρ σ : H) (pc : ℕ) (ρc : H) (c : CExpr S)

omit [Group H] in
/-- **The program of the supports of the leaves at a core** (Lemma 14.36): at the root token `t` of the site,
the supports `coreLSup` of the readings of the context at the shapes of the core, when the table reads the pieces at
the codes. -/
theorem lSupK_run (ok : H → Fin M.blocks → Prop)
    (phT : CExpr S → ℕ → H → H → CoreValue readers d → Fin M.blocks → Ev.P.Entry) (t : ℕ) (col : Fin M.blocks)
    (htab : tabSup.run ((x, y), (((t, off, ρ, σ), (pc, ρc)), col)) =
      leafSupOf Wk Ev (ok ρ col) (shapeValues readers d (coreReadShapes shP y pc ρc t))
        (valueCode readers d (coreReadShapes shP y pc ρc t)) fun a => phT c off ρ σ a col) :
    𝐊𝐩.lSupK.run ((x, y), (((t, off, ρ, σ), (pc, ρc)), col)) =
      coreLSup readers d Wk Ev (BaseP.run x) (rdsProgram.run x) (descPos (readP.run x) pc) (coreReadShapes shP y pc ρc) ok
        phT c t off ρ σ col :=
  lSupFP_run readers d Wk Ev _ _ _ _ _ _ tabSup rfl rfl rfl rfl rfl (kShapeProgram_run shP x y t off ρ σ pc ρc col) ok phT
    c off ρ σ col htab

/-- **The program of the directions of the leaves at a core** (Lemma 14.36). -/
theorem lDirK_run (ok : H → Fin M.blocks → Prop)
    (phT : CExpr S → ℕ → H → H → CoreValue readers d → Fin M.blocks → Ev.P.Entry) (t : ℕ) (col : Fin M.blocks)
    (k : Fin (coreDirN Ev.P))
    (htab : tabDir.run ((x, y), (((t, off, ρ, σ), (pc, ρc)), (col, k))) =
      leafDirOf Wk Ev (ok ρ col) (shapeValues readers d (coreReadShapes shP y pc ρc t))
        (valueCode readers d (coreReadShapes shP y pc ρc t)) (fun a => phT c off ρ σ a col)
        (coreLeafTop readers d Wk c ρ) (fun a => coreTwistOf Wk.code a.2.1) k) :
    𝐊𝐩.lDirK.run ((x, y), (((t, off, ρ, σ), (pc, ρc)), (col, k))) =
      coreLDir readers d Wk Ev (BaseP.run x) (rdsProgram.run x) (descPos (readP.run x) pc) (coreReadShapes shP y pc ρc) ok
        phT c t off ρ σ col k :=
  lDirFP_run readers d Wk Ev _ _ _ _ _ _ tabDir rfl rfl rfl rfl rfl (kShapeProgram_run shP x y t off ρ σ pc ρc (col, k))
    ok phT c off ρ σ col k htab

omit [Group H] in
/-- **The program of the output classes of the leaves at a core** (Lemma 14.36). -/
theorem lOutK_run (ok : H → Fin M.blocks → Prop)
    (outT : CExpr S → ℕ → H → CoreValue readers d → Fin M.blocks → Option (Fin nC)) (t : ℕ) (col : Fin M.blocks)
    (K : Fin nC)
    (htab : tabOut.run ((x, y), (((t, off, ρ, σ), (pc, ρc)), (col, K))) =
      coreLeafOutOf (ok ρ col) (shapeValues readers d (coreReadShapes shP y pc ρc t))
        (valueCode readers d (coreReadShapes shP y pc ρc t)) (fun a => outT c off ρ a col) K) :
    𝐊𝐩.lOutK.run ((x, y), (((t, off, ρ, σ), (pc, ρc)), (col, K))) =
      coreLOut readers d (BaseP.run x) (rdsProgram.run x) (descPos (readP.run x) pc) (coreReadShapes shP y pc ρc) ok outT c t
        off ρ σ col K :=
  lOutFP_run readers d _ _ _ _ _ _ tabOut rfl rfl rfl rfl rfl (kShapeProgram_run shP x y t off ρ σ pc ρc (col, K)) ok outT
    c off ρ σ col K htab

/-- **The program of the supports of the local composites at a core** (Lemma 14.36): at the token `τ` of the
composite, the supports `coreLocSup` of the readings of the context at the shapes of the core, the reading of every
block at `τ`, when the table reads the pairs at the codes. -/
theorem locSupK_run (lhT : CExpr S → ℕ → H → H → CoreValue readers d → Ev.P.LEntry) (t τ bf : ℕ)
    (col : Fin M.blocks)
    (htab : tabLSup.run ((x, y), ((((t, off, ρ, σ), (pc, ρc)), τ), col)) =
      localPairs Ev.P (shapeValues readers d (coreReadShapes shP y pc ρc τ))
        (valueCode readers d (coreReadShapes shP y pc ρc τ))
        (lhT (coreFirstArm c) off ρ σ) (coreLocTop readers d Wk c ρ) fun a => coreTwistOf Wk.code a.2.1) :
    𝐊𝐩.locSupK.run ((x, y), ((((t, off, ρ, σ), (pc, ρc)), τ), col)) =
      coreLocSup readers d Wk Ev (BaseP.run x) (rdsProgram.run x) (descPos (readP.run x) pc) (coreReadShapes shP y pc ρc)
        (fun _ => τ) lhT c off ρ σ bf col :=
  locSupFP_run readers d Wk Ev _ _ _ _ _ _ rfl rfl rfl rfl rfl (kShapeBP_run shP x y t off ρ σ pc ρc τ col) tabLSup
    (fun _ => τ) lhT c off ρ σ bf col rfl htab

/-- **The program of the directions of the local composites at a core** (Lemma 14.36). -/
theorem locDirK_run (lhT : CExpr S → ℕ → H → H → CoreValue readers d → Ev.P.LEntry) (t τ bf : ℕ)
    (col : Fin M.blocks) (k : Fin (coreDirN Ev.P))
    (htab : tabLDir.run ((x, y), ((((t, off, ρ, σ), (pc, ρc)), τ), (col, k))) =
      localDirPairs Ev.P (shapeValues readers d (coreReadShapes shP y pc ρc τ))
        (valueCode readers d (coreReadShapes shP y pc ρc τ)) (lhT (coreFirstArm c) off ρ σ)
        (coreLocTop readers d Wk c ρ) (fun a => coreTwistOf Wk.code a.2.1) k) :
    𝐊𝐩.locDirK.run ((x, y), ((((t, off, ρ, σ), (pc, ρc)), τ), (col, k))) =
      coreLocDir readers d Wk Ev (BaseP.run x) (rdsProgram.run x) (descPos (readP.run x) pc) (coreReadShapes shP y pc ρc)
        (fun _ => τ) lhT c off ρ σ bf col k :=
  locDirFP_run readers d Wk Ev _ _ _ _ _ _ rfl rfl rfl rfl rfl (kShapeBP_run shP x y t off ρ σ pc ρc τ (col, k))
    tabLDir (fun _ => τ) lhT c off ρ σ bf col k rfl htab

end Runs

end SymPlGH.Evaluation.Odd.Record
