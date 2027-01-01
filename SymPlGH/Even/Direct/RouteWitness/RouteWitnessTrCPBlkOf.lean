module

public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessTrCPBlk
public import SymPlGH.Even.Direct.RouteCore.RouteCoreBlockAt

/-!
# The block of an island core of the route read at the site of the walk

See Lemmas 14.36 and 14.37.

The block of a visited island core read at its site, `coreBlkOf` at the program of the blocks of the cores over the
program of the triples of the route, is the block of the core (`routeWitnessTrCP_blk_eq`), with the node of the
visit, the lifts of the slots, the first code and the orientations of the visited cores given in any spelling equal
to those of the core (`routeWitnessTrCP_blkOf_eq`).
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

/-- **The block of a visited island core read at its site** (Lemmas 14.36 and 14.37):
`routeWitnessTrCP_blk_eq` at the site of the visit, the environment of the input being the pair of the input and the
environment of the walk, the node of the visit the core, the orientation `ρ'` of the lifts equal to `ρ`, the first code
`c₁` equal to the code of `1`, and the orientations of the visited cores read at any `inProgram`, `outP` equal to those of the
route. -/
theorem routeWitnessTrCP_blkOf_eq {TL : LiftedLetters RT R₀.letters H} {act : H → RT.Perms → RT.Perms}
    {letterP : Program (ℕ × Bool) ℕ PB NB} {letter_run : ∀ x, letterP.run x = (X.letterOf x).val} {d₀' : ℕ}
    {code₀' : R₀.Perms ↪ Fin d₀'} {c : CExpr R₀.signature} {P₀ : DecoProgram} {y : List (Fin d)}
    {b : EvenProg.TDBase Tb Gl} {e : WEnvL Tb Gl R₀ H d}
    (he : (EvenProg.envLP Tb LB Gl TL X letterP letter_run code act code₀').run (((c, P₀), y), b) = e)
    {Context : Type} {cbits : BitEncoding Context}
    (eP : Program Context (Ctx × WEnvL Tb Gl R₀ H d) cbits (prodBitEncoding bits (wenvLBits Tb LB Gl R₀ H d)))
    (x₀ : Context)
    (isIslandC : CExpr R₀.signature → Bool) (hisl : ∀ s : CExpr R₀.signature, islandTokProgram.run s.tokens = isIslandC s)
    (leafL : ℕ → Bool) (hleaf : ∀ s : CExpr R₀.signature, leafTokP.run s.tokens = isLeafC leafL s)
    {l : ℕ} {s t : ℕ × Bool} {U : CExpr R₀.signature} {q v : ℕ}
    (hs : SubAt c 0 0 (.comp (.table l s t) U) q v)
    (hag : EvenProg.PortsAgree KW ((routeCoreWinProgram Tb LB Gl R₀ H d KW).run e) (windowsOf KW (eraseDecorated P₀))
      (2, l, s, t))
    (hKLEK : ∀ k ∈ KLE, k.2.1.length ≤ KW ∧ k.2.2.length ≤ KW)
    (hwp : ∀ l s t e, X.table l (portWordAt (eraseDecorated P₀) s) (portWordAt (eraseDecorated P₀) t) = some e →
      wp (.table l s t) = readSlots e)
    (hKLE : ∀ e, X.table l (portWordAt (eraseDecorated P₀) s) (portWordAt (eraseDecorated P₀) t) = some e →
      (l, portWordAt (eraseDecorated P₀) s, portWordAt (eraseDecorated P₀) t) ∈ KLE)
    (inProgram outP : CExpr R₀.signature → H) (hin : inProgram = EvenProg.inPC TL X (eraseDecorated P₀))
    (hout : outP = EvenProg.outPC TL X (eraseDecorated P₀))
    (i : ℕ) (hi : i < (visitedCores inProgram outP carriesC isIslandC c ρ₀ σ₀).length)
    (y' : ℕ × CExpr R₀.signature × ℕ × H) (hvi : (visitedCores inProgram outP carriesC isIslandC c ρ₀ σ₀)[i] = y')
    (node : CExpr R₀.signature) (tq : ℕ) (cl : CExpr R₀.signature) (ρ : H)
    (hy : y' = (rootAt tq node, U, tq + cl.tokens.length, ρ)) (hnode : node = .comp cl U)
    (hcl : cl = .table l s t) (hq : tq = q)
    (x : Ctx) (hE : eP.run x₀ = (x, e))
    (off off' : ℕ) (ρ' σ : H) (hρ : ρ' = ρ) (c₁ : ℕ) (hc₁ : c₁ = (code 1 : ℕ))
    {V Z : Type} (armCL armCR armTL armTR : V → CExpr R₀.signature → CExpr R₀.signature → V)
    (nz : V → Fin M.blocks → Z → Prop) (dr : V → Fin M.blocks → Fin (coreDirN P) → Z → Prop)
    (oc : V → Fin M.blocks → Fin nC → Z → Prop) (w : V) :
    coreBlkOf (S := R₀.signature) eP (coreLeafBlockP (r₀ := r₀) M.blocks (coreDirN P) nC
        (routeWitnessTrCP Tb LB Gl R₀ H d bits code hrL P X wt Cons lift ty lmatL KLE Rd Kmax Omax T hreaders KW code₀
          locLP stripLP leafLP turnLP wlenP)
        (routeCoreLeafB₁P Tb LB Gl R₀ H d bits BaseP rdsProgram readP)
        (routeCoreLeafB₂P Tb LB Gl R₀ H d bits BaseP rdsProgram readP)
        (routeCoreLeafBetaProgram Tb LB Gl R₀ H d bits P nC islandTokProgram leafTokP carriesC ρ₀ σ₀ β₀P))
        x₀ node (rootAt tq node) off ρ σ =
      coreLeafBlock (r₀ := r₀) M.blocks (coreDirN P) nC
        (coreTriples P Rd
          (shapeValues readers d (coreHeadShape CoreShape.inLetter (rootAt tq (.comp (.table l s t) U))
            (fun t' => (routeCoreShapeProgram Tb LB Gl R₀ H d Kmax Omax code₀ locLP stripLP leafLP turnLP wlenP).run
              (e, (t', ρ))) (tq + (CExpr.table (S := R₀.signature) l s t).tokens.length - 1)))
          (coreReadIdx readers d (BaseP.run x) (rdsProgram.run x) (descPos (readP.run x) (rootAt tq (.comp (.table l s t) U)))
            (coreHeadShape CoreShape.inLetter (rootAt tq (.comp (.table l s t) U))
              (fun t' => (routeCoreShapeProgram Tb LB Gl R₀ H d Kmax Omax code₀ locLP stripLP leafLP turnLP wlenP).run
                (e, (t', ρ))))
            (tq + (CExpr.table (S := R₀.signature) l s t).tokens.length - 1))
          (fun a => coreLTL code hrL (eraseDecorated P₀) wp P X wt Cons lift ty lmatL (coreTwistOf code)
            (.table l s t) off' ρ' 1 (a.1, c₁, []))
          (readerSlotList readers)
          (fun s' => coreReadIdx readers d (BaseP.run x) (rdsProgram.run x)
            (descPos (readP.run x) (rootAt tq (.comp (.table l s t) U)))
            (coreHeadShape CoreShape.inLetter (rootAt tq (.comp (.table l s t) U))
              (fun t' => (routeCoreShapeProgram Tb LB Gl R₀ H d Kmax Omax code₀ locLP stripLP leafLP turnLP wlenP).run
                (e, (t', ρ))))
            (rootAt tq (.comp (.table l s t) U)) (coreInValue s'))
          (fun x' => typedSlot T readers hreaders (leftLift T.σ [x'.1] ρ') x'))
        (placeBase (coreSegLen carriesC (coreWidth M.blocks (coreDirN P) nC) (isLeafC leafL))
          (visitedCores inProgram outP carriesC isIslandC c ρ₀ σ₀) (β₀P.run (eP.run x₀)) i +
          (walkRels carriesC (isLeafC leafL) armCL armCR armTL armTR M.blocks (coreDirN P) nC nz dr oc U w).length -
          coreWidth M.blocks (coreDirN P) nC) := by
  subst hin hout hρ hc₁ hnode hcl hq hy
  rw [← coreBlkOf_run, hE]
  exact routeWitnessTrCP_blk_eq Tb LB Gl R₀ H d bits code hrL wp P X wt Cons lift ty lmatL KLE Rd Kmax Omax T hreaders
    nC KW code₀ locLP stripLP leafLP turnLP wlenP BaseP rdsProgram readP islandTokProgram leafTokP carriesC ρ₀ σ₀ β₀P he
    isIslandC hisl leafL hleaf hs hag hKLEK hwp hKLE i hi (by rw [hvi]) x _ rfl off off' ρ' σ armCL armCR armTL
    armTR nz dr oc w

end TrC

end SymPlGH.Evaluation.Odd.Record
