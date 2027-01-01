module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreBlockP

/-!
# The blocks of the island cores of the route at the sites of the walk

Lemmas 14.36 and 14.37, at the lifts of the letters (Section 14).

The leaf blocks of the walk of the route are read at an environment and a site `(t, off, ρ, σ)` (a root token, an
offset of the word nodes, a right lift and a twist). At the root token of an island core `.table l s t ; U` the block
of the core is the program `routeCoreBlkP`: the table of the triples at the key of the core (the key of its closure,
the shape of its closure reading and the right lift of the site), with the offsets of the fibres of its two readings
and the index of the root block of its segment:

* `siteRootProgram`, `siteLiftProgram`, `clTokProgram`, `clTokProgram_run`: the root token and the right lift of the site, and the root token
  of the closure of the core (the first token of its enlarged root, less one);
* `clFrameProgram`, `clLocKeyProgram`, `clLocKeyP_run`: the frame at the closure of a core and the key of the closure read there;
* `routeCoreKeyProgram`, `routeCoreBlkP`, `routeCoreBlkP_run`: **the program of the block of an island core runs the block
  of Lemma 14.36** at the fibres `coreReadIdx` of its readings and the table `coreLTL` of its closure;
* `coreBlkOf`, `coreBlkOf_run`, `length_coreBlkOf`, `coreBlkOf_unions`: the blocks of the island cores read by the
  program at the environment of an input, of the width of a row, blocks of unions.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion WordProgram Word portWordAt liftBits finTypeBits)
open SymPlGH.Record.Direct.CompileProg (NB BB WInfo wIsB windowsOf)
open SymPlGH.Evaluation.Summation (FoldDefs foldDefsBits)
open EvenProg (SubAt rootAt rootAt_f subP subP_run)

/-! ## The site of a leaf block -/

section Site

variable {H : Type} [Fintype H] {E : Type} (eE : BitEncoding E)

/-- The root token of the site. -/
def siteRootProgram : Program (E × (ℕ × ℕ × H × H)) ℕ (prodBitEncoding eE (EvenProg.siteDBits H)) NB :=
  (projectFirst _ _).comp (projectSecond _ _)

/-- The right lift of the site. -/
def siteLiftProgram : Program (E × (ℕ × ℕ × H × H)) H (prodBitEncoding eE (EvenProg.siteDBits H)) (liftBits H) :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond _ _)))

@[simp] theorem siteRootProgram_run (e : E) (t off : ℕ) (ρ σ : H) : (siteRootProgram eE).run (e, (t, off, ρ, σ)) = t := rfl

@[simp] theorem siteLiftProgram_run (e : E) (t off : ℕ) (ρ σ : H) : (siteLiftProgram eE).run (e, (t, off, ρ, σ)) = ρ := rfl

/-- **The root token of the closure of a core**: the first token of the subterm rooted at the token before the root
token of the site (the enlarged root), less one. -/
def clTokProgram (startP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB) :
    Program (E × (ℕ × ℕ × H × H)) ℕ (prodBitEncoding eE (EvenProg.siteDBits H)) NB :=
  subP (startP.comp ((projectFirst _ _).fanout (subP (siteRootProgram eE) (constant _ NB 1)))) (constant _ NB 1)

/-- **The program reads the root token of the closure of a core** at the root token of the core, when the first tokens
of the subterms are those read by `startP`. -/
theorem clTokProgram_run [Group H] {n : ℕ} {S : CouponSignature n}
    (tagP startP offP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
    (islP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB)
    (inPtP outPtP : Program (E × ℕ) H (prodBitEncoding eE NB) (liftBits H)) (inProgram outP : CExpr S → H)
    (carries : Fin S.coupons → Bool) (island : CExpr S → Bool) (e : E) (c : CExpr S)
    (Ht : SegTokens tagP startP offP islP inPtP outPtP inProgram outP carries island e c 0 0) {cl U : CExpr S} {q v : ℕ}
    (hs : SubAt c 0 0 (.comp cl U) q v) (off : ℕ) (ρ σ : H) :
    (clTokProgram eE startP).run (e, (rootAt q (.comp cl U), off, ρ, σ)) = q + cl.tokens.length - 1 := by
  simp only [clTokProgram, subP_run, Program.comp_run, Program.fanout_run, projectFirst_run, siteRootProgram_run, constant_run]
  rw [← EvenProg.rootAt_comp_g, Ht.start U _ _ (SubAt.compR hs)]

end Site

/-! ## The key of the closure of a core at a site -/

namespace EvenProg

section ClKey

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  (Tb : EvenTables M hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (H : Type)
  [Group H] [Fintype H] [DecidableEq H] (d : ℕ) (KLE : List (ℕ × Word × Word)) (KW : ℕ)
  (uW : Program (WEnvL Tb Gl R₀ H d) (List WInfo) (wenvLBits Tb LB Gl R₀ H d) wIsB) {E : Type}
  (eE : BitEncoding E)

/-- **The frame at the closure of a core**: the environment of the walk at the lifts read by `envProgram`, the root token
of the closure, the offset of the site, the right lift of the site with the label and the twist `1`, no term. -/
def clFrameProgram (envProgram : Program (E × (ℕ × ℕ × H × H)) (WEnvL Tb Gl R₀ H d) (prodBitEncoding eE (siteDBits H))
      (wenvLBits Tb LB Gl R₀ H d))
    (startP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB) :
    Program (E × (ℕ × ℕ × H × H)) (LInL Tb Gl R₀ H d) (prodBitEncoding eE (siteDBits H)) (linLBits Tb LB Gl R₀ H d) :=
  envProgram.fanout ((constant _ NB 0).fanout ((clTokProgram eE startP).fanout ((constant _ NB 0).fanout
    (((projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _))).fanout
      (((siteLiftProgram eE).fanout ((constant _ (permsBits (R := RT)) 1).fanout (constant _ (liftBits H) 1))).fanout
        (constant _ (SymPlGH.Record.Direct.aToksBits RT H) []))))))

/-- **The key of the closure of a core at a site, as a program**: the key of the closure (`coreLocKeyPL`) at the frame
at the closure. -/
def clLocKeyProgram (envProgram : Program (E × (ℕ × ℕ × H × H)) (WEnvL Tb Gl R₀ H d) (prodBitEncoding eE (siteDBits H))
      (wenvLBits Tb LB Gl R₀ H d))
    (startP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB) :
    Program (E × (ℕ × ℕ × H × H)) (Option (ℕ × Word × Word)) (prodBitEncoding eE (siteDBits H)) locOptKeyBits :=
  (coreLocKeyPL Tb LB Gl R₀ H d KLE KW uW).comp (clFrameProgram Tb LB Gl R₀ H d eE envProgram startP)

/-- **The program reads the key of the closure of a core at its root token** (Lemma 14.37): at an island core
`.table l s t; U` of the expression of the environment read by `envProgram`, when the first tokens of the subterms are
read by `startP`, the windows `uW` agree at the ports of the closure with those of the short port words of at most
`KW` letters of the untyped word program, and the listed keys have port words of at most `KW` letters. -/
theorem clLocKeyP_run (envProgram : Program (E × (ℕ × ℕ × H × H)) (WEnvL Tb Gl R₀ H d) (prodBitEncoding eE (siteDBits H))
      (wenvLBits Tb LB Gl R₀ H d))
    (tagP startP offP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
    (islP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB)
    (inPtP outPtP : Program (E × ℕ) H (prodBitEncoding eE NB) (liftBits H)) (inProgram outP : CExpr R₀.signature → H)
    (carries : Fin R₀.signature.coupons → Bool) (island : CExpr R₀.signature → Bool) (e : E)
    {c : CExpr R₀.signature} (Ht : SegTokens tagP startP offP islP inPtP outPtP inProgram outP carries island e c 0 0)
    {P₀ : SymPlGH.Record.Direct.DecoProgram} {l : ℕ} {s t : ℕ × Bool} {U : CExpr R₀.signature} {q v : ℕ}
    (hs : SubAt c 0 0 (.comp (.table l s t) U) q v) (off : ℕ) (ρ σ : H)
    (htoks : (envProgram.run (e, (rootAt q (.comp (.table l s t) U), off, ρ, σ))).1.1.1 = c.tokens)
    (hag : PortsAgree KW (uW.run (envProgram.run (e, (rootAt q (.comp (.table l s t) U), off, ρ, σ))))
      (windowsOf KW (SymPlGH.Record.Direct.eraseDecorated P₀)) (2, l, s, t))
    (hKLEK : ∀ k ∈ KLE, k.2.1.length ≤ KW ∧ k.2.2.length ≤ KW) :
    (clLocKeyProgram Tb LB Gl R₀ H d KLE KW uW eE envProgram startP).run (e, (rootAt q (.comp (.table l s t) U), off, ρ, σ)) =
      coreLocKeyOf KLE l (portWordAt (SymPlGH.Record.Direct.eraseDecorated P₀) s)
        (portWordAt (SymPlGH.Record.Direct.eraseDecorated P₀) t) := by
  have htok : (clTokProgram eE startP).run (e, (rootAt q (.comp (.table l s t) U), off, ρ, σ)) =
      rootAt q (CExpr.table (S := R₀.signature) l s t) := by
    rw [clTokProgram_run eE tagP startP offP islP inPtP outPtP inProgram outP carries island e c Ht hs off ρ σ, rootAt_f]
  rw [clLocKeyProgram, Program.comp_run]
  exact coreLocKeyPL_run Tb LB Gl R₀ H d KLE KW uW htoks (SubAt.compL hs) htok hag hKLEK

end ClKey

end EvenProg

/-! ## The block of an island core at a site -/

section Block

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] [Fintype H] [DecidableEq H] {readers : Fin n → ℕ}
  {d : ℕ} (code : R.Perms ↪ Fin d) (hrL : ∀ a, readers a ≤ d) (ws : WordProgram) (wp : CExpr S → List ℕ)
  (P : ProbeTables M hsize Λ val) (X : CompressedExpansion S) (wt : Λ → ℕ)
  (Cons : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → Prop) (lift : Fin n → H)
  (ty : List (Fin n) → H → List (Fin R.letters))
  (lmatL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → R.Perms → H → M.LMat)
  (KLE : List (ℕ × Word × Word)) {T : EvenTables M hsize Λ val} (Rd : ReadTables P T) {Kmax Omax : ℕ}
  (tyLOf : H → (Σ a : Fin n, Fin (readers a)) → Σ a : Fin R.letters, Fin (R.readerCount a))
  {E : Type} (eE : BitEncoding E) {r₀ : ℕ} (nC : ℕ)

variable (H Kmax Omax) in
/-- The encoding of the key of a core: the key of its closure, a shape and a right lift. -/
abbrev routeCoreKeyBits : BitEncoding (Option (ℕ × Word × Word) × CoreShape Kmax Omax × H) :=
  prodBitEncoding EvenProg.locOptKeyBits (prodBitEncoding (finTypeBits (CoreShape Kmax Omax)) (liftBits H))

variable (H Kmax Omax) in
/-- The decidable equality of the keys of a core. -/
@[instance_reducible] def routeCoreKeyDecEq : DecidableEq (Option (ℕ × Word × Word) × CoreShape Kmax Omax × H) :=
  instDecidableEqProd

attribute [local instance] routeCoreKeyDecEq

/-- **The key of a core at a site**: the key of its closure read by `lkP`, the shape of its closure reading read by
`ξP` and the right lift of the site. -/
def routeCoreKeyProgram
    (lkP : Program (E × (ℕ × ℕ × H × H)) (Option (ℕ × Word × Word)) (prodBitEncoding eE (EvenProg.siteDBits H))
      EvenProg.locOptKeyBits)
    (ξP : Program (E × (ℕ × ℕ × H × H)) (CoreShape Kmax Omax) (prodBitEncoding eE (EvenProg.siteDBits H))
      (finTypeBits (CoreShape Kmax Omax))) :
    Program (E × (ℕ × ℕ × H × H)) (Option (ℕ × Word × Word) × CoreShape Kmax Omax × H)
      (prodBitEncoding eE (EvenProg.siteDBits H)) (routeCoreKeyBits H Kmax Omax) :=
  lkP.fanout (ξP.fanout (siteLiftProgram eE))

/-- **The program of the block of an island core at a site** (Lemma 14.36): the block of unions with the triples of
the table `coreRawTab` at the key of the core, shifted by the offsets read by `b₁P` and `b₂P`, and the root block at
the index read by `βP`. -/
def routeCoreBlkP
    (lkP : Program (E × (ℕ × ℕ × H × H)) (Option (ℕ × Word × Word)) (prodBitEncoding eE (EvenProg.siteDBits H))
      EvenProg.locOptKeyBits)
    (ξP : Program (E × (ℕ × ℕ × H × H)) (CoreShape Kmax Omax) (prodBitEncoding eE (EvenProg.siteDBits H))
      (finTypeBits (CoreShape Kmax Omax)))
    (b₁P b₂P βP : Program (E × (ℕ × ℕ × H × H)) ℕ (prodBitEncoding eE (EvenProg.siteDBits H)) NB) :
    Program (E × (ℕ × ℕ × H × H)) (FoldDefs r₀) (prodBitEncoding eE (EvenProg.siteDBits H)) (foldDefsBits r₀) :=
  coreLeafBlockP M.blocks (coreDirN P) nC
    (coreTriplesTabProgram M.blocks (coreDirN P) (routeCoreKeyBits H Kmax Omax) (routeCoreKeyProgram eE lkP ξP)
      (coreRawKeys KLE) (coreRawTab code hrL P X wt Cons lift ty lmatL Rd tyLOf))
    b₁P b₂P βP

/-- **The program of the block of an island core runs the block of Lemma 14.36** (Lemmas 14.36 and 14.37): at the
root token `pc` of a core whose closure is the table coupon `.table l s t` with its listed entries in the list of
keys, when `lkP` reads the key of the closure, `ξP` the shape `ξ tcl` of the closure reading at its token `tcl`, the
shape at the root token is that of the input letter, the offset programs read the offsets of the fibres of the two
readings and `βP` reads `βU`, the program runs `coreLeafBlock` at the triples whose fibres are at `coreReadIdx`, at
the table `coreLTL` of the closure at the right lift of the site, the twist `1` and the label `1`. -/
theorem routeCoreBlkP_run
    (lkP : Program (E × (ℕ × ℕ × H × H)) (Option (ℕ × Word × Word)) (prodBitEncoding eE (EvenProg.siteDBits H))
      EvenProg.locOptKeyBits)
    (ξP : Program (E × (ℕ × ℕ × H × H)) (CoreShape Kmax Omax) (prodBitEncoding eE (EvenProg.siteDBits H))
      (finTypeBits (CoreShape Kmax Omax)))
    (b₁P b₂P βP : Program (E × (ℕ × ℕ × H × H)) ℕ (prodBitEncoding eE (EvenProg.siteDBits H)) NB)
    (e : E) (pc off : ℕ) (ρ σ : H)
    (hwp : ∀ l s t e, X.table l (portWordAt ws s) (portWordAt ws t) = some e → wp (.table l s t) = readSlots e)
    {l : ℕ} {s t : ℕ × Bool}
    (hKLE : ∀ e, X.table l (portWordAt ws s) (portWordAt ws t) = some e → (l, portWordAt ws s, portWordAt ws t) ∈ KLE)
    (hlk : lkP.run (e, (pc, off, ρ, σ)) = coreLocKeyOf KLE l (portWordAt ws s) (portWordAt ws t))
    {r : ℕ} (base : ℕ) (rdsK : List (ℕ × List (Fin r))) (posR : ℕ → ℕ) (ξ : ℕ → CoreShape Kmax Omax) (tcl : ℕ)
    (hξ : ξP.run (e, (pc, off, ρ, σ)) = ξ tcl) (hξpc : ξ pc = CoreShape.inLetter)
    (hb₁ : b₁P.run (e, (pc, off, ρ, σ)) = base + valueCount (rdsK.take (posR tcl)))
    (hb₂ : b₂P.run (e, (pc, off, ρ, σ)) = base + valueCount (rdsK.take (posR pc))) (βU : ℕ)
    (hβ : βP.run (e, (pc, off, ρ, σ)) = βU) (off' : ℕ) :
    (routeCoreBlkP code hrL P X wt Cons lift ty lmatL KLE Rd tyLOf eE (r₀ := r₀) nC lkP ξP b₁P b₂P βP).run
        (e, (pc, off, ρ, σ)) =
      coreLeafBlock (r₀ := r₀) M.blocks (coreDirN P) nC
        (coreTriples P Rd (shapeValues readers d (ξ tcl)) (coreReadIdx readers d base rdsK posR ξ tcl)
          (fun a => coreLTL code hrL ws wp P X wt Cons lift ty lmatL (coreTwistOf code) (.table l s t) off' ρ 1
            (a.1, (code 1 : ℕ), []))
          (readerSlotList readers) (fun s' => coreReadIdx readers d base rdsK posR ξ pc (coreInValue s'))
          (tyLOf ρ)) βU := by
  have hkey : (routeCoreKeyProgram eE lkP ξP).run (e, (pc, off, ρ, σ)) =
      (coreLocKeyOf KLE l (portWordAt ws s) (portWordAt ws t), ξ tcl, ρ) := by
    simp only [routeCoreKeyProgram, Program.fanout_run, siteLiftProgram_run, hlk, hξ]
  refine coreLeafBlockP_run_reads P Rd readers d nC (routeCoreKeyBits H Kmax Omax) (routeCoreKeyProgram eE lkP ξP)
    (coreRawKeys KLE) (coreRawTab code hrL P X wt Cons lift ty lmatL Rd tyLOf) b₁P b₂P βP _ ?_ base rdsK posR ξ tcl pc
    _ (tyLOf ρ) ?_ hb₁ hb₂ βU hβ
  · rw [hkey]
    exact mem_coreRawKeys KLE (coreLocKeyOf_mem KLE _ _ _) _ _
  · intro col
    rw [hkey, coreRawTab_closure code hrL ws wp P X wt Cons lift ty lmatL KLE Rd tyLOf hwp hKLE (ξ tcl) ρ off' col,
      hξpc]

end Block

/-! ## The blocks of the island cores at the inputs -/

section At

variable {H : Type} [Fintype H] {E : Type} {eE : BitEncoding E} {r₀ : ℕ} {Context : Type} {bits : BitEncoding Context}
  {n : ℕ} {S : CouponSignature n}

/-- **The blocks of the island cores at the inputs**: the program of the blocks read at the environment of the input
and the site. -/
def coreBlkOf (eP : Program Context E bits eE)
    (pC : Program (E × (ℕ × ℕ × H × H)) (FoldDefs r₀) (prodBitEncoding eE (EvenProg.siteDBits H)) (foldDefsBits r₀)) :
    Context → CExpr S → ℕ → ℕ → H → H → FoldDefs r₀ :=
  fun x _ t off ρ σ => pC.run (eP.run x, (t, off, ρ, σ))

/-- **The program reads the blocks of the island cores** at every site (the field `hC` of the leaf blocks). -/
theorem coreBlkOf_run (eP : Program Context E bits eE)
    (pC : Program (E × (ℕ × ℕ × H × H)) (FoldDefs r₀) (prodBitEncoding eE (EvenProg.siteDBits H)) (foldDefsBits r₀))
    (x : Context) (c : CExpr S) (t off : ℕ) (ρ σ : H) :
    pC.run (eP.run x, (t, off, ρ, σ)) = coreBlkOf (S := S) eP pC x c t off ρ σ := rfl

variable (nb nP nC : ℕ)

/-- **The blocks of the island cores have the width of a row** (the field `hCl` of the leaf blocks). -/
theorem length_coreBlkOf (eP : Program Context E bits eE)
    (trProgram : Program (Fin nb × (E × (ℕ × ℕ × H × H))) (List (ℕ × ℕ × Fin nP))
      (prodBitEncoding (finBitEncoding nb) (prodBitEncoding eE (EvenProg.siteDBits H)))
      (listBitEncoding (coreTripleBits nP)))
    (b₁P b₂P βP : Program (E × (ℕ × ℕ × H × H)) ℕ (prodBitEncoding eE (EvenProg.siteDBits H)) NB) :
    ∀ x (c : CExpr S) t off ρ σ,
      (coreBlkOf eP (coreLeafBlockP (r₀ := r₀) nb nP nC trProgram b₁P b₂P βP) x c t off ρ σ).length = rowWidth nb nC :=
  fun _ _ _ _ _ _ => length_coreLeafBlockP_run nb nP nC trProgram b₁P b₂P βP _

/-- **The blocks of the island cores are blocks of unions** (the field `hCu` of the leaf blocks). -/
theorem coreBlkOf_unions (eP : Program Context E bits eE)
    (trProgram : Program (Fin nb × (E × (ℕ × ℕ × H × H))) (List (ℕ × ℕ × Fin nP))
      (prodBitEncoding (finBitEncoding nb) (prodBitEncoding eE (EvenProg.siteDBits H)))
      (listBitEncoding (coreTripleBits nP)))
    (b₁P b₂P βP : Program (E × (ℕ × ℕ × H × H)) ℕ (prodBitEncoding eE (EvenProg.siteDBits H)) NB) :
    ∀ x (c : CExpr S) t off ρ σ,
      ∀ df ∈ coreBlkOf eP (coreLeafBlockP (r₀ := r₀) nb nP nC trProgram b₁P b₂P βP) x c t off ρ σ, df.2 = none :=
  fun _ _ _ _ _ _ => coreLeafBlockProgram_run_unions nb nP nC trProgram b₁P b₂P βP _

end At

end SymPlGH.Evaluation.Odd.Record
