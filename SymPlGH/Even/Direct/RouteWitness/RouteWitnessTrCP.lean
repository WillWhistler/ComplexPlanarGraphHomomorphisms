module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreLeafBlkParts
public import SymPlGH.Even.Direct.Route.RouteUntypedWindows

/-!
# The program of the triples of the blocks of the island cores at the route

See Lemmas 14.36 and 14.37, at the lifts of the letters (Lemma 13.25).

The triples of the block of an island core are read off the table `coreRawTab` at the key of the core
(`routeCoreLeafTrProgram`). At the route the key reads the shape of the closure reading with the shape program of the route
(`routeCoreShapeProgram`, `EvenProg.routeShapeProgram`) and the key of the closure with the decoded windows of the short port words
(`routeCoreWinProgram`, `uWinLP` at `routeDecProgram`), and the slots of the triples are the typed slots of the slots of the
letters at their left lifts (`routeCoreTyLOf`): the program of the triples of the route is `routeWitnessTrCP`. With the
offsets of the two readings and the root block it is the program of the block of the core, `routeCoreLeafBlkP`
(`routeWitnessTrCP_block`), whose run at the root token of a visited core is the block of the core
(`routeCoreLeafBlk_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CToken ctokenBits CompressedExpansion Word DecoProgram portWordAt eraseDecorated
  liftBits liftPairBits finTypeBits routeIslOccP uWinLP routeDecProgram)
open SymPlGH.Record.Direct.CompileProg (NB BB PB WInfo wIsB windowsOf)
open SymPlGH.Evaluation.Summation (FoldDefs foldDefsBits)
open EvenProg (SubAt rootAt rootAt_f WEnvL wenvLBits LedgerOps)

section TrC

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
  (KLE : List (ℕ × Word × Word)) {Tt : EvenTables M hsize Λ val} (Rd : ReadTables P Tt) (Kmax Omax : ℕ)
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
  {r₀ : ℕ} (nC : ℕ) (KW : ℕ) {d₀ : ℕ} (code₀ : R₀.Perms ↪ Fin d₀) (locLP stripLP leafLP : Program ℕ Bool NB BB)
  (turnLP : Program (WEnvL Tb Gl R₀ H d × ℕ) ℕ (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB) NB)
  (wlenP : Program (WEnvL Tb Gl R₀ H d × (ℕ × Bool)) ℕ (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d)
    (prodBitEncoding NB BB)) NB)
  {r : ℕ} {Ξ : Type} {eΞ : BitEncoding Ξ} (BaseP : Program Ctx ℕ bits NB)
  (rdsProgram : Program Ctx (List (ℕ × List (Fin r))) bits (readingsBits r))
  (readP : Program Ctx (List (ℕ × ℕ × Ξ)) bits (listBitEncoding (readDescBits eΞ)))
  (islandTokProgram leafTokP : Program (List CToken) Bool (listBitEncoding ctokenBits) BB)
  (carriesC : Fin R₀.signature.coupons → Bool) (ρ₀ σ₀ : H)
  (β₀P : Program (Ctx × WEnvL Tb Gl R₀ H d) ℕ (prodBitEncoding bits (wenvLBits Tb LB Gl R₀ H d)) NB)


/-- **The slots of the triples at a right lift**: the typed slot of a slot at the left lift of its letter. -/
def routeCoreTyLOf (ρ : H) (x : Σ a : Fin R₀.letters, Fin (readers a)) :
    Σ a : Fin RT.letters, Fin (RT.readerCount a) :=
  typedSlot T readers hreaders (leftLift T.σ [x.1] ρ) x

/-- **The shape program of the cores at the route** (`EvenProg.routeShapeProgram`). -/
abbrev routeCoreShapeProgram : Program (WEnvL Tb Gl R₀ H d × (ℕ × H)) (CoreShape Kmax Omax)
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (prodBitEncoding NB (liftBits H)))
    (finTypeBits (CoreShape Kmax Omax)) :=
  EvenProg.routeShapeProgram Tb LB Gl R₀ H d Kmax Omax code₀ locLP stripLP leafLP turnLP wlenP

/-- **The decoded windows of the short port words at the route** (`uWinLP` at `routeDecProgram`). -/
abbrev routeCoreWinProgram : Program (WEnvL Tb Gl R₀ H d) (List WInfo) (wenvLBits Tb LB Gl R₀ H d) wIsB :=
  uWinLP Tb LB Gl R₀ H d routeDecProgram KW

/-- **The program of the triples of the blocks of the island cores at the route**: `routeCoreLeafTrProgram` at the shape
program and the decoded windows of the route and the typed slots at the left lifts. -/
abbrev routeWitnessTrCP :=
  routeCoreLeafTrProgram Tb LB Gl R₀ H d bits code hrL P X wt Cons lift ty lmatL KLE Rd (routeCoreTyLOf R₀ H T hreaders)
    KW (routeCoreWinProgram Tb LB Gl R₀ H d KW) (routeCoreShapeProgram Tb LB Gl R₀ H d Kmax Omax code₀ locLP stripLP leafLP turnLP
      wlenP)

/-- **With the offsets of the readings and the root block, the triples give the program of the block of a core**
(Lemma 14.36): `coreLeafBlockP` at `routeWitnessTrCP` is `routeCoreLeafBlkP`, whose run at the root token of
a visited island core is the block of the core (`routeCoreLeafBlk_eq`, the field `hblk`). -/
theorem routeWitnessTrCP_block :
    coreLeafBlockP (r₀ := r₀) M.blocks (coreDirN P) nC
        (routeWitnessTrCP Tb LB Gl R₀ H d bits code hrL P X wt Cons lift ty lmatL KLE Rd Kmax Omax T hreaders KW code₀
          locLP stripLP leafLP turnLP wlenP)
        (routeCoreLeafB₁P Tb LB Gl R₀ H d bits BaseP rdsProgram readP)
        (routeCoreLeafB₂P Tb LB Gl R₀ H d bits BaseP rdsProgram readP)
        (routeCoreLeafBetaProgram Tb LB Gl R₀ H d bits P nC islandTokProgram leafTokP carriesC ρ₀ σ₀ β₀P) =
      routeCoreLeafBlkP Tb LB Gl R₀ H d bits code hrL P X wt Cons lift ty lmatL KLE Rd
        (routeCoreTyLOf R₀ H T hreaders) (r₀ := r₀) nC KW (routeCoreWinProgram Tb LB Gl R₀ H d KW)
        (routeCoreShapeProgram Tb LB Gl R₀ H d Kmax Omax code₀ locLP stripLP leafLP turnLP wlenP) BaseP rdsProgram readP islandTokProgram
        leafTokP carriesC ρ₀ σ₀ β₀P :=
  (routeCoreLeafBlkP_parts Tb LB Gl R₀ H d bits code hrL P X wt Cons lift ty lmatL KLE Rd
    (routeCoreTyLOf R₀ H T hreaders) (r₀ := r₀) nC KW (routeCoreWinProgram Tb LB Gl R₀ H d KW)
    (routeCoreShapeProgram Tb LB Gl R₀ H d Kmax Omax code₀ locLP stripLP leafLP turnLP wlenP) BaseP rdsProgram readP islandTokProgram
    leafTokP carriesC ρ₀ σ₀ β₀P).symm

end TrC

end SymPlGH.Evaluation.Odd.Record
