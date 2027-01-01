module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreBlockAt
public import SymPlGH.Even.Direct.RouteCore.RouteCoreSegTokens
public import SymPlGH.Even.Direct.RouteCore.RouteCoreHeadReads

/-!
# The block of an island core of the route at its visit

Lemmas 14.36 and 14.37, at the lifts of the letters (Section 14).

The leaf blocks of the route are read at a context paired with the environment of the walk at the lifts. At that
input the program of the block of an island core (`routeCoreLeafBlkP`) reads the key of the closure, the shape of the
closure reading by a program of the shapes, the offsets of the fibres of the two readings off the readings and the
read descriptors of the context, and the index of the root block of the segment of the core among the segments of
the visited cores. At the root token of a visited island core `.table l s t; U` of the expression of the environment
it runs the block of the core of Lemma 14.36 (`routeCoreLeafBlk_eq`): `coreLeafBlock` at the triples of `coreTriples`
at the fibres `coreReadIdx` of the closure reading and the input letter, the shapes of the readings being the input
letter at the root token and the shape program elsewhere, at the table `coreLTL` of the closure, and at the root block
`β + Lw - coreWidth` of the segment of the core placed at `β` with `Lw` definitions.

* `envAtProgram`, `SegTokens.env_at`: the programs of the data at the tokens of the environment, at the pair of a context and
  the environment;
* `routeCoreLeafBlkP`, `routeCoreLeafBlk_eq`: the program of the block of an island core and the block it runs.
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

section Leaf

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  (Tb : EvenTables M hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (H : Type)
  [Group H] [Fintype H] [DecidableEq H] (d : ℕ) {Ctx : Type} (bits : BitEncoding Ctx)

/-- **A program of the data at the tokens of the environment, at the pair of a context and the environment.** -/
def envAtProgram {α : Type} {eα : BitEncoding α}
    (p : Program (WEnvL Tb Gl R₀ H d × ℕ) α (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB) eα) :
    Program ((Ctx × WEnvL Tb Gl R₀ H d) × ℕ) α (prodBitEncoding (prodBitEncoding bits (wenvLBits Tb LB Gl R₀ H d)) NB)
      eα :=
  p.comp (((projectSecond _ _).comp (projectFirst _ _)).fanout (projectSecond _ _))

omit [Group H] in
/-- The data at the tokens of the environment are those read at the pair of a context and the environment. -/
theorem SegTokens.env_at (tagP startP offP : Program (WEnvL Tb Gl R₀ H d × ℕ) ℕ
      (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB) NB)
    (islP : Program (WEnvL Tb Gl R₀ H d × ℕ) Bool (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB) BB)
    (inPtP outPtP : Program (WEnvL Tb Gl R₀ H d × ℕ) H (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB) (liftBits H))
    (inProgram outP : CExpr R₀.signature → H) (carries : Fin R₀.signature.coupons → Bool)
    (island : CExpr R₀.signature → Bool) (x : Ctx) (e : WEnvL Tb Gl R₀ H d) (U : CExpr R₀.signature) (a w : ℕ)
    (h : SegTokens tagP startP offP islP inPtP outPtP inProgram outP carries island e U a w) :
    SegTokens (envAtProgram Tb LB Gl R₀ H d bits tagP) (envAtProgram Tb LB Gl R₀ H d bits startP)
      (envAtProgram Tb LB Gl R₀ H d bits offP) (envAtProgram Tb LB Gl R₀ H d bits islP) (envAtProgram Tb LB Gl R₀ H d bits inPtP)
      (envAtProgram Tb LB Gl R₀ H d bits outPtP) inProgram outP carries island (x, e) U a w :=
  h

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

/-- **The program of the block of an island core of the route at a site** (Lemmas 14.36 and 14.37): the program
`routeCoreBlkP` with the key of the closure read at the frame of the closure, the shape of the closure reading read
by `SHP` at the root token of the closure and the right lift of the site, the offsets of the fibres of the closure
reading and of the input letter after the base `BaseP` and the values of the readings `rdsProgram` before the places of
their descriptors among `readP`, and the root block of the segment of the core among the segments of the visited
cores from the index read by `β₀P`. -/
def routeCoreLeafBlkP :
    Program ((Ctx × WEnvL Tb Gl R₀ H d) × (ℕ × ℕ × H × H)) (FoldDefs r₀) (prodBitEncoding 𝔢 (EvenProg.siteDBits H))
      (foldDefsBits r₀) :=
  routeCoreBlkP code hrL P X wt Cons lift ty lmatL KLE Rd tyLOf 𝔢 (r₀ := r₀) nC
    (EvenProg.clLocKeyProgram Tb LB Gl R₀ H d KLE KW uW 𝔢 𝔢𝔓 𝔰𝔓)
    (SHP.comp ((𝔢𝔓).fanout ((clTokProgram 𝔢 𝔰𝔓).fanout (siteLiftProgram 𝔢))))
    (readOffProgram (BaseP.comp 𝔵𝔓) (rdsProgram.comp 𝔵𝔓) (descPosProgram (readP.comp 𝔵𝔓) (siteRootProgram 𝔢) (clTokProgram 𝔢 𝔰𝔓)))
    (readOffProgram (BaseP.comp 𝔵𝔓) (rdsProgram.comp 𝔵𝔓) (descPosProgram (readP.comp 𝔵𝔓) (siteRootProgram 𝔢) (siteRootProgram 𝔢)))
    (coreRootBaseProgram 𝔢 ctokenBits ((EvenProg.elToks Tb LB Gl R₀ H d).comp (projectSecond _ _))
      (envAtProgram Tb LB Gl R₀ H d bits (EvenProg.tagELP Tb LB Gl R₀ H d)) 𝔰𝔓
      (envAtProgram Tb LB Gl R₀ H d bits (routeIslOccP Tb LB Gl R₀ H d islandTokProgram carriesC))
      (envAtProgram Tb LB Gl R₀ H d bits (EvenProg.liftInPP (EvenProg.elLRecs Tb LB Gl R₀ H d)))
      (envAtProgram Tb LB Gl R₀ H d bits (EvenProg.liftOutPP (EvenProg.elLRecs Tb LB Gl R₀ H d)))
      (envAtProgram Tb LB Gl R₀ H d bits (EvenProg.islELP Tb LB Gl R₀ H d islandTokProgram)) ρ₀ σ₀
      (envAtProgram Tb LB Gl R₀ H d bits (routeIslOccP Tb LB Gl R₀ H d leafTokP carriesC)) M.blocks (coreDirN P) nC
      (eY := prodBitEncoding NB (liftPairBits H)) β₀P)

/-- **The program of the block of an island core runs the block of the core at its visit** (Lemmas 14.36 and 14.37;
the field `hblk` of the data of the block of a core): on the environment `e` of the walk at the lifts of an
expression `c` with the island test `isIslandC` and the leaf test `isLeafC leafL` computed on tokens, at the root
token of a visited island core `.table l s t; U` (the visited core `i` from the site `(ρ₀, σ₀)`), when the windows
`uW` agree at the ports of the closure with those of the short port words of the untyped word program, the listed
keys have short port words and the word coordinates of the table entries are their reader slots, and the segment of
the core is placed at `β = placeBase … i` from the index read by `β₀P` with `Lw` definitions, the program runs
`coreLeafBlock` at the triples of `coreTriples` at the fibres `coreReadIdx` of the closure reading at the token
`q + |cl| - 1` and of the input letter at the root token, the shapes of the readings being the input letter at the
root token and `SHP` elsewhere, at the table `coreLTL` of the closure and the root block `β + Lw - coreWidth`. -/
theorem routeCoreLeafBlk_eq {TL : LiftedLetters RT R₀.letters H} {act : H → RT.Perms → RT.Perms}
    {letterP : Program (ℕ × Bool) ℕ PB NB} {letter_run : ∀ x, letterP.run x = (X.letterOf x).val} {d₀ : ℕ}
    {code₀ : R₀.Perms ↪ Fin d₀} {c : CExpr R₀.signature} {P₀ : DecoProgram} {y : List (Fin d)}
    {b : EvenProg.TDBase Tb Gl} {e : WEnvL Tb Gl R₀ H d}
    (he : (EvenProg.envLP Tb LB Gl TL X letterP letter_run code act code₀).run (((c, P₀), y), b) = e)
    (isIslandC : CExpr R₀.signature → Bool) (hisl : ∀ s : CExpr R₀.signature, islandTokProgram.run s.tokens = isIslandC s)
    (leafL : ℕ → Bool) (hleaf : ∀ s : CExpr R₀.signature, leafTokP.run s.tokens = isLeafC leafL s)
    {l : ℕ} {s t : ℕ × Bool} {U : CExpr R₀.signature} {q v : ℕ}
    (hs : SubAt c 0 0 (.comp (.table l s t) U) q v)
    (hag : EvenProg.PortsAgree KW (uW.run e) (windowsOf KW (eraseDecorated P₀)) (2, l, s, t))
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
    (Lw : ℕ) (hLw : Lw = coreWidth M.blocks (coreDirN P) nC * evalVisits carriesC (isLeafC leafL) U)
    (off off' : ℕ) (ρ σ : H) :
    (routeCoreLeafBlkP Tb LB Gl R₀ H d bits code hrL P X wt Cons lift ty lmatL KLE Rd tyLOf (r₀ := r₀) nC KW uW SHP
        BaseP rdsProgram readP islandTokProgram leafTokP carriesC ρ₀ σ₀ β₀P).run
        ((x, e), (rootAt q (.comp (.table l s t) U), off, ρ, σ)) =
      coreLeafBlock (r₀ := r₀) M.blocks (coreDirN P) nC
        (coreTriples P Rd
          (shapeValues readers d (coreHeadShape CoreShape.inLetter (rootAt q (.comp (.table l s t) U))
            (fun t' => SHP.run (e, (t', ρ))) (q + (CExpr.table (S := R₀.signature) l s t).tokens.length - 1)))
          (coreReadIdx readers d (BaseP.run x) (rdsProgram.run x) (descPos (readP.run x) (rootAt q (.comp (.table l s t) U)))
            (coreHeadShape CoreShape.inLetter (rootAt q (.comp (.table l s t) U)) (fun t' => SHP.run (e, (t', ρ))))
            (q + (CExpr.table (S := R₀.signature) l s t).tokens.length - 1))
          (fun a => coreLTL code hrL (eraseDecorated P₀) wp P X wt Cons lift ty lmatL (coreTwistOf code)
            (.table l s t) off' ρ 1 (a.1, (code 1 : ℕ), []))
          (readerSlotList readers)
          (fun s' => coreReadIdx readers d (BaseP.run x) (rdsProgram.run x)
            (descPos (readP.run x) (rootAt q (.comp (.table l s t) U)))
            (coreHeadShape CoreShape.inLetter (rootAt q (.comp (.table l s t) U)) (fun t' => SHP.run (e, (t', ρ))))
            (rootAt q (.comp (.table l s t) U)) (coreInValue s'))
          (tyLOf ρ))
        (β + Lw - coreWidth M.blocks (coreDirN P) nC) := by
  have Ht := SegTokens.env_at Tb LB Gl R₀ H d bits _ _ _ _ _ _ _ _ _ _ x e c 0 0
    (SymPlGH.Record.Direct.routeSegTokens he islandTokProgram isIslandC hisl carriesC SubAt.refl)
  have hcl := clTokProgram_run (prodBitEncoding bits (wenvLBits Tb LB Gl R₀ H d)) _ _ _ _ _ _ _ _ _ _ (x, e) c Ht hs off ρ σ
  have hne : q + (CExpr.table (S := R₀.signature) l s t).tokens.length - 1 ≠ rootAt q (.comp (.table l s t) U) := by
    have := EvenProg.tokens_length_pos U
    simp only [rootAt_f, EvenProg.tokens_length_comp]
    omega
  refine routeCoreBlkP_run code hrL (eraseDecorated P₀) wp P X wt Cons lift ty lmatL KLE Rd tyLOf _ (r₀ := r₀) nC
    _ _ _ _ _ (x, e) _ off ρ σ hwp hKLE ?_ (BaseP.run x) (rdsProgram.run x)
    (descPos (readP.run x) (rootAt q (.comp (.table l s t) U)))
    (coreHeadShape CoreShape.inLetter (rootAt q (.comp (.table l s t) U)) (fun t' => SHP.run (e, (t', ρ))))
    (q + (CExpr.table (S := R₀.signature) l s t).tokens.length - 1) ?_ (coreHeadShape_root _ _ _) ?_ ?_ _ ?_ off'
  · exact EvenProg.clLocKeyP_run Tb LB Gl R₀ H d KLE KW uW _ _ _ _ _ _ _ _ _ _ _ _ (x, e) Ht hs off ρ σ
      (by
        simp only [Program.comp_run, projectFirst_run, projectSecond_run]
        rw [← SymPlGH.Record.Direct.routeTok_toks he]
        rfl)
      (by simpa only [Program.comp_run, projectFirst_run, projectSecond_run] using hag) hKLEK
  · simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, siteLiftProgram_run, hcl]
    rw [coreHeadShape_of_ne _ _ hne]
  · rw [readOffProgram_run, descPosProgram_run]
    simp only [Program.comp_run, projectFirst_run, siteRootProgram_run, hcl]
  · rw [readOffProgram_run, descPosProgram_run]
    simp only [Program.comp_run, projectFirst_run, siteRootProgram_run]
  · have hv1 := congrArg Prod.fst hvi
    have hv2 := congrArg (fun z => z.2.1) hvi
    simp only at hv1 hv2
    rw [← hv1]
    rw [coreRootBaseProgram_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (x, e) c
      (by simp only [Program.comp_run, projectSecond_run]; exact SymPlGH.Record.Direct.routeTok_len he) Ht
      (fun f g q' v' h => by
        have hlay := EvenProg.walkLayoutL_envL (T := Tb) (LB := LB) (Gl := Gl) (TL := TL) (X := X)
          (letterP := letterP) (letter_run := letter_run) (code := code) (act := act) (code₀ := code₀) c P₀ y b
          carriesC isIslandC islandTokProgram hisl
        have h₁ := hlay.island_comp f g q' v' h
        rw [he] at h₁
        exact h₁)
      (fun cl U' q' v' h _ => SegTokens.env_at Tb LB Gl R₀ H d bits _ _ _ _ _ _ _ _ _ _ x e U' _ _
        (SymPlGH.Record.Direct.routeSegTokens he leafTokP (isLeafC leafL) hleaf carriesC (SubAt.compR h)))
      i hi (off, ρ, σ), hβ, hLw, hv2]

end Leaf

end SymPlGH.Evaluation.Odd.Record
