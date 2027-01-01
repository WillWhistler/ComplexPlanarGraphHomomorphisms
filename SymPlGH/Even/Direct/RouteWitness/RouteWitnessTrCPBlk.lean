module

public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessTrCP
public import SymPlGH.Even.Direct.RouteCore.RouteCoreBlockLeaf
public import SymPlGH.Evaluation.Odd.Record.Core.CoreSupportFold

/-!
# The block of an island core of the route at the program of the triples of the route

See Lemmas 14.36 and 14.37, at the lifts of
the letters (Lemma 13.25).

At the program of the triples of the blocks of the island cores of the route (`routeWitnessTrCP`) the program of the
block of a core is `routeCoreLeafBlkP` (`routeWitnessTrCP_block`), whose run at the root token of a visited island core
is the block of the core (`routeCoreLeafBlk_eq`). The relations of the visits of the arm of the core have one block per
visit (`length_walkRels`), so the root block of the segment of the core is read off them
(`routeWitnessTrCP_blk_eq`): the field `hblk` of the data of the block of a core at the route.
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


set_option hygiene false in
/-- The shape program of the cores at the route. -/
local notation "𝔰𝔥" => routeCoreShapeProgram Tb LB Gl R₀ H d Kmax Omax code₀ locLP stripLP leafLP turnLP wlenP
set_option hygiene false in
/-- The decoded windows of the short port words at the route. -/
local notation "𝔴𝔦" => routeCoreWinProgram Tb LB Gl R₀ H d KW

/-- **The block of an island core at the program of the triples of the route**
(Lemmas 14.36 and 14.37; the field `hblk` of
the data of the block of a core): `routeCoreLeafBlk_eq` at `routeWitnessTrCP`
(`routeWitnessTrCP_block`), the root block of the segment of the core read off the relations of the visits of the arm
`U` of the core, one block per visit (`length_walkRels`). -/
theorem routeWitnessTrCP_blk_eq {TL : LiftedLetters RT R₀.letters H} {act : H → RT.Perms → RT.Perms}
    {letterP : Program (ℕ × Bool) ℕ PB NB} {letter_run : ∀ x, letterP.run x = (X.letterOf x).val} {d₀' : ℕ}
    {code₀' : R₀.Perms ↪ Fin d₀'} {c : CExpr R₀.signature} {P₀ : DecoProgram} {y : List (Fin d)}
    {b : EvenProg.TDBase Tb Gl} {e : WEnvL Tb Gl R₀ H d}
    (he : (EvenProg.envLP Tb LB Gl TL X letterP letter_run code act code₀').run (((c, P₀), y), b) = e)
    (isIslandC : CExpr R₀.signature → Bool) (hisl : ∀ s : CExpr R₀.signature, islandTokProgram.run s.tokens = isIslandC s)
    (leafL : ℕ → Bool) (hleaf : ∀ s : CExpr R₀.signature, leafTokP.run s.tokens = isLeafC leafL s)
    {l : ℕ} {s t : ℕ × Bool} {U : CExpr R₀.signature} {q v : ℕ}
    (hs : SubAt c 0 0 (.comp (.table l s t) U) q v)
    (hag : EvenProg.PortsAgree KW ((𝔴𝔦).run e) (windowsOf KW (eraseDecorated P₀)) (2, l, s, t))
    (hKLEK : ∀ k ∈ KLE, k.2.1.length ≤ KW ∧ k.2.2.length ≤ KW)
    (hwp : ∀ l s t e, X.table l (portWordAt (eraseDecorated P₀) s) (portWordAt (eraseDecorated P₀) t) = some e →
      wp (.table l s t) = readSlots e)
    (hKLE : ∀ e, X.table l (portWordAt (eraseDecorated P₀) s) (portWordAt (eraseDecorated P₀) t) = some e →
      (l, portWordAt (eraseDecorated P₀) s, portWordAt (eraseDecorated P₀) t) ∈ KLE)
    (i : ℕ) (hi : i < (visitedCores (EvenProg.inPC TL X (eraseDecorated P₀)) (EvenProg.outPC TL X (eraseDecorated P₀))
      carriesC isIslandC c ρ₀ σ₀).length)
    (hvi : (visitedCores (EvenProg.inPC TL X (eraseDecorated P₀)) (EvenProg.outPC TL X (eraseDecorated P₀)) carriesC
      isIslandC c ρ₀ σ₀)[i] = (rootAt q (.comp (.table l s t) U), U,
        q + (CExpr.table (S := R₀.signature) l s t).tokens.length,
        (visitedCores (EvenProg.inPC TL X (eraseDecorated P₀)) (EvenProg.outPC TL X (eraseDecorated P₀)) carriesC
          isIslandC c ρ₀ σ₀)[i].2.2.2))
    (x : Ctx) (β : ℕ)
    (hβ : β = placeBase (coreSegLen carriesC (coreWidth M.blocks (coreDirN P) nC) (isLeafC leafL))
      (visitedCores (EvenProg.inPC TL X (eraseDecorated P₀)) (EvenProg.outPC TL X (eraseDecorated P₀)) carriesC
        isIslandC c ρ₀ σ₀) (β₀P.run (x, e)) i)
    (off off' : ℕ) (ρ σ : H) {V Z : Type} (armCL armCR armTL armTR : V → CExpr R₀.signature → CExpr R₀.signature → V)
    (nz : V → Fin M.blocks → Z → Prop) (dr : V → Fin M.blocks → Fin (coreDirN P) → Z → Prop)
    (oc : V → Fin M.blocks → Fin nC → Z → Prop) (w : V) :
    (coreLeafBlockP (r₀ := r₀) M.blocks (coreDirN P) nC
        (routeWitnessTrCP Tb LB Gl R₀ H d bits code hrL P X wt Cons lift ty lmatL KLE Rd Kmax Omax T hreaders KW code₀
          locLP stripLP leafLP turnLP wlenP)
        (routeCoreLeafB₁P Tb LB Gl R₀ H d bits BaseP rdsProgram readP)
        (routeCoreLeafB₂P Tb LB Gl R₀ H d bits BaseP rdsProgram readP)
        (routeCoreLeafBetaProgram Tb LB Gl R₀ H d bits P nC islandTokProgram leafTokP carriesC ρ₀ σ₀ β₀P)).run
        ((x, e), (rootAt q (.comp (.table l s t) U), off, ρ, σ)) =
      coreLeafBlock (r₀ := r₀) M.blocks (coreDirN P) nC
        (coreTriples P Rd
          (shapeValues readers d (coreHeadShape CoreShape.inLetter (rootAt q (.comp (.table l s t) U))
            (fun t' => (𝔰𝔥).run (e, (t', ρ))) (q + (CExpr.table (S := R₀.signature) l s t).tokens.length - 1)))
          (coreReadIdx readers d (BaseP.run x) (rdsProgram.run x) (descPos (readP.run x) (rootAt q (.comp (.table l s t) U)))
            (coreHeadShape CoreShape.inLetter (rootAt q (.comp (.table l s t) U)) (fun t' => (𝔰𝔥).run (e, (t', ρ))))
            (q + (CExpr.table (S := R₀.signature) l s t).tokens.length - 1))
          (fun a => coreLTL code hrL (eraseDecorated P₀) wp P X wt Cons lift ty lmatL (coreTwistOf code)
            (.table l s t) off' ρ 1 (a.1, (code 1 : ℕ), []))
          (readerSlotList readers)
          (fun s' => coreReadIdx readers d (BaseP.run x) (rdsProgram.run x)
            (descPos (readP.run x) (rootAt q (.comp (.table l s t) U)))
            (coreHeadShape CoreShape.inLetter (rootAt q (.comp (.table l s t) U)) (fun t' => (𝔰𝔥).run (e, (t', ρ))))
            (rootAt q (.comp (.table l s t) U)) (coreInValue s'))
          (routeCoreTyLOf R₀ H T hreaders ρ))
        (β + (walkRels carriesC (isLeafC leafL) armCL armCR armTL armTR M.blocks (coreDirN P) nC nz dr oc U w).length -
          coreWidth M.blocks (coreDirN P) nC) := by
  rw [routeWitnessTrCP_block, length_walkRels]
  exact routeCoreLeafBlk_eq Tb LB Gl R₀ H d bits (code := code) (hrL := hrL) (P := P) (X := X) (wt := wt)
    (Cons := Cons) (lift := lift) (ty := ty) (lmatL := lmatL) (wp := wp) (KLE := KLE) (Rd := Rd)
    (tyLOf := routeCoreTyLOf R₀ H T hreaders) (r₀ := r₀) (nC := nC) (KW := KW) (uW := 𝔴𝔦)
    (SHP := 𝔰𝔥) (BaseP := BaseP)
    (rdsProgram := rdsProgram) (readP := readP) (islandTokProgram := islandTokProgram) (leafTokP := leafTokP) (carriesC := carriesC)
    (ρ₀ := ρ₀) (σ₀ := σ₀) (β₀P := β₀P) he isIslandC hisl leafL hleaf hs hag hKLEK hwp hKLE i hi hvi x β hβ _ rfl off
    off' ρ σ

end TrC

end SymPlGH.Evaluation.Odd.Record
