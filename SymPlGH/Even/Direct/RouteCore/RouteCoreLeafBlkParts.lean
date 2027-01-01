module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreBlockLeaf

/-!
# The parts of the program of the block of an island core of the route

Lemma 14.36.

The program of the block of an island core of the route (`routeCoreLeafBlkP`) is the block of unions of its triples
at the key of the closure (`routeCoreLeafTrProgram`), shifted by the offsets of the fibres of the closure reading and of the
input letter (`routeCoreLeafB₁P`, `routeCoreLeafB₂P`), with the root block of the segment of the core
(`routeCoreLeafBetaProgram`): `routeCoreLeafBlkP_parts`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CToken ctokenBits CompressedExpansion Word DecoProgram portWordAt eraseDecorated
  liftBits liftPairBits finTypeBits routeIslOccP)
open SymPlGH.Record.Direct.CompileProg (NB BB PB WInfo wIsB windowsOf)
open SymPlGH.Evaluation.Summation (FoldDefs foldDefsBits)
open EvenProg (SubAt rootAt rootAt_f WEnvL wenvLBits LedgerOps)

section Parts

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  (Tb : EvenTables M hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (H : Type)
  [Group H] [Fintype H] [DecidableEq H] (d : ℕ) {Ctx : Type} (bits : BitEncoding Ctx)

variable {readers : Fin R₀.letters → ℕ} (code : RT.Perms ↪ Fin d) (hrL : ∀ a, readers a ≤ d)
  (wp : CExpr R₀.signature → List ℕ) (P : ProbeTables M hsize Λ val) (X : CompressedExpansion R₀.signature)
  (wt : Λ → ℕ)
  (Cons : H → ∀ {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v), Expr.Labels RT.Perms readers e → Prop)
  (lift : Fin R₀.letters → H) (ty : List (Fin R₀.letters) → H → List (Fin RT.letters))
  (lmatL : H → ∀ {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v), Expr.Labels RT.Perms readers e →
    RT.Perms → H → M.LMat)
  (KLE : List (ℕ × Word × Word)) {Tt : EvenTables M hsize Λ val} (Rd : ReadTables P Tt) {Kmax Omax : ℕ}
  (tyLOf : H → (Σ a : Fin R₀.letters, Fin (readers a)) → Σ a : Fin RT.letters, Fin (RT.readerCount a))
  {r₀ : ℕ} (nC : ℕ) (KW : ℕ) (uW : Program (WEnvL Tb Gl R₀ H d) (List WInfo) (wenvLBits Tb LB Gl R₀ H d) wIsB)
  (SHP : Program (WEnvL Tb Gl R₀ H d × (ℕ × H)) (CoreShape Kmax Omax)
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (prodBitEncoding NB (liftBits H))) (finTypeBits (CoreShape Kmax Omax)))
  {r : ℕ} {Ξ : Type} {eΞ : BitEncoding Ξ} (BaseP : Program Ctx ℕ bits NB)
  (rdsProgram : Program Ctx (List (ℕ × List (Fin r))) bits (readingsBits r))
  (readP : Program Ctx (List (ℕ × ℕ × Ξ)) bits (listBitEncoding (readDescBits eΞ)))
  (islandTokProgram leafTokP : Program (List CToken) Bool (listBitEncoding ctokenBits) BB)
  (carriesC : Fin R₀.signature.coupons → Bool) (ρ₀ σ₀ : H)
  (β₀P : Program (Ctx × WEnvL Tb Gl R₀ H d) ℕ (prodBitEncoding bits (wenvLBits Tb LB Gl R₀ H d)) NB)

/-- The encoding of the pair of a context and the environment of the walk at the lifts. -/
local notation "𝔢" => prodBitEncoding bits (wenvLBits Tb LB Gl R₀ H d)

set_option quotPrecheck false in
/-- The environment of the walk at the lifts, at an input of a leaf block. -/
local notation "𝔢𝔓" => (projectSecond _ _).comp (projectFirst _ _)

set_option quotPrecheck false in
/-- The context, at an input of a leaf block. -/
local notation "𝔵𝔓" => (projectFirst _ _).comp (projectFirst _ _)

/-- The first tokens of the subterms, on the pair of a context and the environment. -/
local notation "𝔰𝔓" => envAtProgram Tb LB Gl R₀ H d bits (EvenProg.startELP Tb LB Gl R₀ H d)

attribute [local instance] routeCoreKeyDecEq

/-- **The program of the key of the closure of a core at a site**: the key of the closure read at its frame, the shape
of the closure reading and the right lift of the site. -/
abbrev routeCoreLeafKeyProgram :=
  routeCoreKeyProgram 𝔢 (EvenProg.clLocKeyProgram Tb LB Gl R₀ H d KLE KW uW 𝔢 𝔢𝔓 𝔰𝔓)
    (SHP.comp ((𝔢𝔓).fanout ((clTokProgram 𝔢 𝔰𝔓).fanout (siteLiftProgram 𝔢))))

/-- **The program of the triples of the block of a core**: the table `coreRawTab` at the key of the closure. -/
abbrev routeCoreLeafTrProgram :=
  coreTriplesTabProgram M.blocks (coreDirN P) (routeCoreKeyBits H Kmax Omax)
    (routeCoreLeafKeyProgram Tb LB Gl R₀ H d bits KLE KW uW SHP) (coreRawKeys KLE)
    (coreRawTab code hrL P X wt Cons lift ty lmatL Rd tyLOf)

/-- **The offset of the fibres of the closure reading.** -/
abbrev routeCoreLeafB₁P :
    Program ((Ctx × WEnvL Tb Gl R₀ H d) × (ℕ × ℕ × H × H)) ℕ (prodBitEncoding 𝔢 (EvenProg.siteDBits H)) NB :=
  readOffProgram (BaseP.comp 𝔵𝔓) (rdsProgram.comp 𝔵𝔓) (descPosProgram (readP.comp 𝔵𝔓) (siteRootProgram 𝔢) (clTokProgram 𝔢 𝔰𝔓))

/-- **The offset of the fibres of the input letter.** -/
abbrev routeCoreLeafB₂P :
    Program ((Ctx × WEnvL Tb Gl R₀ H d) × (ℕ × ℕ × H × H)) ℕ (prodBitEncoding 𝔢 (EvenProg.siteDBits H)) NB :=
  readOffProgram (BaseP.comp 𝔵𝔓) (rdsProgram.comp 𝔵𝔓) (descPosProgram (readP.comp 𝔵𝔓) (siteRootProgram 𝔢) (siteRootProgram 𝔢))

/-- **The root block of the segment of the core** among the segments of the visited cores from the index read by
`β₀P`. -/
abbrev routeCoreLeafBetaProgram :
    Program ((Ctx × WEnvL Tb Gl R₀ H d) × (ℕ × ℕ × H × H)) ℕ (prodBitEncoding 𝔢 (EvenProg.siteDBits H)) NB :=
  coreRootBaseProgram 𝔢 ctokenBits ((EvenProg.elToks Tb LB Gl R₀ H d).comp (projectSecond _ _))
    (envAtProgram Tb LB Gl R₀ H d bits (EvenProg.tagELP Tb LB Gl R₀ H d)) 𝔰𝔓
    (envAtProgram Tb LB Gl R₀ H d bits (routeIslOccP Tb LB Gl R₀ H d islandTokProgram carriesC))
    (envAtProgram Tb LB Gl R₀ H d bits (EvenProg.liftInPP (EvenProg.elLRecs Tb LB Gl R₀ H d)))
    (envAtProgram Tb LB Gl R₀ H d bits (EvenProg.liftOutPP (EvenProg.elLRecs Tb LB Gl R₀ H d)))
    (envAtProgram Tb LB Gl R₀ H d bits (EvenProg.islELP Tb LB Gl R₀ H d islandTokProgram)) ρ₀ σ₀
    (envAtProgram Tb LB Gl R₀ H d bits (routeIslOccP Tb LB Gl R₀ H d leafTokP carriesC)) M.blocks (coreDirN P) nC
    (eY := prodBitEncoding NB (liftPairBits H)) β₀P

/-- **The program of the block of an island core of the route is the block of its parts** (Lemma 14.36):
`coreLeafBlockP` at the triples of the closure, the two offsets and the root block. -/
theorem routeCoreLeafBlkP_parts :
    routeCoreLeafBlkP Tb LB Gl R₀ H d bits code hrL P X wt Cons lift ty lmatL KLE Rd tyLOf (r₀ := r₀) nC KW uW SHP
        BaseP rdsProgram readP islandTokProgram leafTokP carriesC ρ₀ σ₀ β₀P =
      coreLeafBlockP M.blocks (coreDirN P) nC
        (routeCoreLeafTrProgram Tb LB Gl R₀ H d bits code hrL P X wt Cons lift ty lmatL KLE Rd tyLOf KW uW SHP)
        (routeCoreLeafB₁P Tb LB Gl R₀ H d bits BaseP rdsProgram readP)
        (routeCoreLeafB₂P Tb LB Gl R₀ H d bits BaseP rdsProgram readP)
        (routeCoreLeafBetaProgram Tb LB Gl R₀ H d bits P nC islandTokProgram leafTokP carriesC ρ₀ σ₀ β₀P) := rfl

end Parts

end SymPlGH.Evaluation.Odd.Record
