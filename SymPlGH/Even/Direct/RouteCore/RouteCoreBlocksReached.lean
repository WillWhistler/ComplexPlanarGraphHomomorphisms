module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreFieldCalls
public import SymPlGH.Evaluation.Odd.Record.Core.CoreBlockAssembly

/-!
# The definitions of the nested folds of the island cores at the data of the cores

Lemma 14.36, at the lifts of the letters (Section 14).

At the core `i` of the walk the definitions of its nested fold at the programs of the data of the blocks on the
environment of the walk (`coreBlockProgsOf` at `routeCoreEnvProgs`) are its definitions at the data of the core: the
supports, directions and output classes of the leaves `coreLSup`, `coreLDir`, `coreLOut` at the tables `corePTL`,
`coreOutT`, the pairs of the local composites `coreLocSup`, `coreLocDir` at the table `coreLTL` and the token of the
block of the first arm, and the labels `coreSLab` of the word subdivisions, all read at the readings of the context at
the root token of the core and the right lift of its site (`routeCoreBlocks_reached`), given the word tables of the
outer identities and of the word subdivisions at the calls.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CToken CompressedExpansion OExpr WordProgram Word DecoProgram eraseDecorated
  portWordAt liftBits finTypeBits routeKeyTP routeKeyTP_run routeLocKeyTP routeLocKeyTP_run)
open SymPlGH.Record.Direct.CompileProg (NB BB WInfo wIsB windowsOf)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps WEnvL wenvLBits SubAt rootAt)

section Reached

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

variable (tagP offP : Program ((Ctx × WEnvL Tb Gl R₀ H d) × ℕ) ℕ
    (prodBitEncoding (kEB eC (wenvLBits Tb LB Gl R₀ H d)) NB) NB)
  (islP : Program ((Ctx × WEnvL Tb Gl R₀ H d) × ℕ) Bool (prodBitEncoding (kEB eC (wenvLBits Tb LB Gl R₀ H d)) NB) BB)
  (carries : Fin R₀.signature.coupons → Bool) (island : CExpr R₀.signature → Bool)
  (Ht : SegTokens tagP startP offP islP inPtP outPtP Wk.inProgram Wk.outP carries island (x, e) c 0 0)


variable (localL stripL leafL : ℕ → Bool) {A : Type} {eA : BitEncoding A}
  (toksP : Program (Ctx × WEnvL Tb Gl R₀ H d) (List A) (kEB eC (wenvLBits Tb LB Gl R₀ H d)) (listBitEncoding eA))
  (coreP islCP wordTP : Program ((Ctx × WEnvL Tb Gl R₀ H d) × ℕ) Bool
    (prodBitEncoding (kEB eC (wenvLBits Tb LB Gl R₀ H d)) NB) BB) (ρ₀ σ₀ : H)
  (β₀P : Program (Ctx × WEnvL Tb Gl R₀ H d) ℕ (kEB eC (wenvLBits Tb LB Gl R₀ H d)) NB)

include htoks hrecs Ht

local notation "𝐋" => visitedCores Wk.inProgram Wk.outP carries island c ρ₀ σ₀
local notation "𝐖" => coreWidth M.blocks (coreDirN Ev.P) VC.classes
local notation "𝐄" => kEB eC (wenvLBits Tb LB Gl R₀ H d)
local notation "𝐂𝐓" => coreTokProgram 𝐄 eA toksP tagP startP islP inPtP outPtP ρ₀ σ₀
local notation "𝐂𝐋" => coreLiftProgram 𝐄 eA toksP tagP startP islP inPtP outPtP ρ₀ σ₀
local notation "𝐁𝐓" => tokOfBlockGP 𝐄 eA toksP tagP startP offP islP inPtP outPtP coreP ρ₀ σ₀ islCP M.blocks
  (coreDirN Ev.P) VC.classes β₀P
local notation "𝐎𝐓" => tokOfOffProgram 𝐄 eA toksP offP wordTP

/-- **At the core `i` the definitions of its nested fold at the programs of the data are its definitions at the data
of the core** (Lemma 14.36): `coreBlockProgsOf_reached` at the programs `routeCoreEnvProgs`, the data
of the leaves, of the local composites and of the word subdivisions being read at the readings of the context at the
root token of the core and the right lift of its site, the token of the block of the first arm of a composite being read
by `tokOfBlock`. -/
theorem routeCoreBlocks_reached {r₀ : ℕ} (repB : Fin VC.classes → Fin M.blocks) (dcode : Fin (coreDirN Ev.P) → Fin r₀)
    (outLeftB : Fin (coreDirN Ev.P) → Fin M.blocks) (repO : Fin VC.classes → Fin M.blocks)
    (tensPairs : CExpr R₀.signature → ℕ → H → H → List (Fin (coreDirN Ev.P) × Fin (coreDirN Ev.P)))
    (tensDir : CExpr R₀.signature → ℕ → H → H → Fin (coreDirN Ev.P) → List (Fin (coreDirN Ev.P) × Fin (coreDirN Ev.P)))
    (hW : 1 ≤ 𝐖) (hlen : (toksP.run (x, e)).length = c.tokens.length)
    (hcore : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → coreP.run ((x, e), rootAt q (.comp f g)) = island (.comp f g))
    (htok : ∀ cl U q v, SubAt c 0 0 (.comp cl U) q v → island (.comp cl U) = true →
      SegTokens tagP startP offP islCP inPtP outPtP Wk.inProgram Wk.outP carries (isLeafC leafL) (x, e) U
        (q + cl.tokens.length) (v + nVars cl)) (i : ℕ) (hi : i < 𝐋.length) (ρ s : H)
    (idIdx₂ wtIdx₂ : CExpr R₀.signature → ℕ → H → H → Fin M.blocks → Fin VC.classes → ℕ) (tokOfBlock : ℕ → ℕ)
    (hmono : ∀ p q, p < q → wordTP.run ((x, e), p) = true → offP.run ((x, e), p) < offP.run ((x, e), q))
    (hident : ∀ c' q' off' ρ' s' st', SiteCall 𝐖 Wk.inProgram Wk.outP carries (isLeafC leafL) 𝐋[i].2.1 𝐋[i].2.2.1
      (offP.run ((x, e), 𝐋[i].2.2.1)) ρ s (placeBase (coreSegLen carries 𝐖 (isLeafC leafL)) 𝐋 (β₀P.run (x, e)) i)
        c' q' off' ρ' s' st' →
      coreKind localL stripL leafL c' = .ident → wordTP.run ((x, e), q') = true ∧
      ∀ col K, idIdxK.run ((x, e), (((q', off', ρ', s'), (𝐋[i].1, 𝐋[i].2.2.2)), (col, K))) = idIdx₂ c' off' ρ' s' col K)
    (hwt : ∀ f g q' off' ρ' s' st', SiteCall 𝐖 Wk.inProgram Wk.outP carries (isLeafC leafL) 𝐋[i].2.1 𝐋[i].2.2.1
      (offP.run ((x, e), 𝐋[i].2.2.1)) ρ s (placeBase (coreSegLen carries 𝐖 (isLeafC leafL)) 𝐋 (β₀P.run (x, e)) i)
        (.comp f g) q' off' ρ' s' st' →
      (isLeafC leafL (.comp f g) || occReadNode carries f g) = false →
      coreKind localL stripL leafL (.comp f g) = .strip → wordTP.run ((x, e), q') = true ∧
      ∀ col K, wtIdxK.run ((x, e), (((q', off', ρ', s'), (𝐋[i].1, 𝐋[i].2.2.2)), (col, K))) =
        wtIdx₂ (.comp f g) off' ρ' s' col K)
    (htob : ∀ f g q' off' ρ' s' st', SiteCall 𝐖 Wk.inProgram Wk.outP carries (isLeafC leafL) 𝐋[i].2.1 𝐋[i].2.2.1
      (offP.run ((x, e), 𝐋[i].2.2.1)) ρ s (placeBase (coreSegLen carries 𝐖 (isLeafC leafL)) 𝐋 (β₀P.run (x, e)) i)
        (.comp f g) q' off' ρ' s' st' → (isLeafC leafL (.comp f g) || occReadNode carries f g) = false →
      tokOfBlock (st' + 𝐖 * evalVisits carries (isLeafC leafL) f - 𝐖) = rootAt q' (.comp f g))
    (hKL : ∀ s q v, SubAt c 0 0 s q v → coreKind localL stripL leafL s = .leaf →
      (∀ t ∈ s.tokens, EvenProg.PortsAgree KW (uW.run e) (windowsOf KW (eraseDecorated P₀)) t) ∧
      (∀ p ∈ CExpr.portWords (eraseDecorated P₀) s, p.1.length ≤ KW ∧ p.2.length ≤ KW) ∧
      (shapeKey (eraseDecorated P₀) s, nVars s) ∈ keys ∧
      expK (shapeKey (eraseDecorated P₀) s) = CExpr.expandVars X (eraseDecorated P₀) s ∧
      coordsK (shapeKey (eraseDecorated P₀) s) = wordCoords (eraseDecorated P₀) X wp s)
    (hin : Wk.inProgram = EvenProg.inPC T X' (eraseDecorated P₀)) (hout : Wk.outP = EvenProg.outPC T X' (eraseDecorated P₀))
    (hKF : ∀ l u v g q p, SubAt c 0 0 (.comp (.table l u v) g) q p →
      coreKind localL stripL leafL (.comp (.table l u v) g) = .local →
      EvenProg.PortsAgree KW (uW.run e) (windowsOf KW (eraseDecorated P₀)) (2, l, u, v) ∧
      ∀ e', X.table l (portWordAt (eraseDecorated P₀) u) (portWordAt (eraseDecorated P₀) v) = some e' →
        (l, portWordAt (eraseDecorated P₀) u, portWordAt (eraseDecorated P₀) v) ∈ KLE)
    (hKLEK : ∀ k ∈ KLE, k.2.1.length ≤ KW ∧ k.2.2.length ≤ KW)
    (hwp : ∀ l s t e, X.table l (portWordAt (eraseDecorated P₀) s) (portWordAt (eraseDecorated P₀) t) = some e →
      wp (.table l s t) = readSlots e) :
    siteDefs 𝐖 Wk.inProgram Wk.outP carries (isLeafC leafL)
        (coreBlkC localL stripL leafL M.blocks (coreDirN Ev.P) VC.classes (𝐑𝐊.locSupG 𝐂𝐓 𝐂𝐋 𝐁𝐓 (x, e))
          (𝐑𝐊.locDirG 𝐂𝐓 𝐂𝐋 𝐁𝐓 (x, e)) (𝐑𝐊.wtIdxG 𝐂𝐓 𝐂𝐋 𝐎𝐓 (x, e)) repB (𝐑𝐊.sLabG 𝐂𝐓 𝐂𝐋 𝐁𝐓 (x, e)) dcode)
        (coreBlkT localL stripL leafL M.blocks (coreDirN Ev.P) VC.classes tensPairs tensDir outLeftB repO)
        (coreBlkL localL stripL leafL M.blocks (coreDirN Ev.P) VC.classes (𝐑𝐊.lSupG 𝐂𝐓 𝐂𝐋 (x, e))
          (𝐑𝐊.lDirG 𝐂𝐓 𝐂𝐋 (x, e)) (𝐑𝐊.lOutG 𝐂𝐓 𝐂𝐋 (x, e)) (𝐑𝐊.idIdxG 𝐂𝐓 𝐂𝐋 𝐎𝐓 (x, e)))
        𝐋[i].2.1 𝐋[i].2.2.1 (offP.run ((x, e), 𝐋[i].2.2.1)) ρ s
        (placeBase (coreSegLen carries 𝐖 (isLeafC leafL)) 𝐋 (β₀P.run (x, e)) i) =
      siteDefs 𝐖 Wk.inProgram Wk.outP carries (isLeafC leafL)
        (coreBlkC localL stripL leafL M.blocks (coreDirN Ev.P) VC.classes
          (coreLocSup readers d Wk Ev (BaseP.run x) (rdsProgram.run x) (descPos (readP.run x) 𝐋[i].1)
            (coreReadShapes shP e 𝐋[i].1 𝐋[i].2.2.2) tokOfBlock
            (coreLTL code hrL (eraseDecorated P₀) wp Ev.P X wt Cons lift ty lmatL twistOf))
          (coreLocDir readers d Wk Ev (BaseP.run x) (rdsProgram.run x) (descPos (readP.run x) 𝐋[i].1)
            (coreReadShapes shP e 𝐋[i].1 𝐋[i].2.2.2) tokOfBlock
            (coreLTL code hrL (eraseDecorated P₀) wp Ev.P X wt Cons lift ty lmatL twistOf)) wtIdx₂ repB
          (coreSLab R₀.signature H (lenP.run x) (readP.run x).length
            (fun blk col => dirDescPos (dirP.run x) 𝐋[i].1 (tokOfBlock blk) col)) dcode)
        (coreBlkT localL stripL leafL M.blocks (coreDirN Ev.P) VC.classes tensPairs tensDir outLeftB repO)
        (coreBlkL localL stripL leafL M.blocks (coreDirN Ev.P) VC.classes
          (coreLSup readers d Wk Ev (BaseP.run x) (rdsProgram.run x) (descPos (readP.run x) 𝐋[i].1)
            (coreReadShapes shP e 𝐋[i].1 𝐋[i].2.2.2) ok
            (corePTL code hrL (eraseDecorated P₀) wp Ev.P X wt Cons prowL twistOf))
          (coreLDir readers d Wk Ev (BaseP.run x) (rdsProgram.run x) (descPos (readP.run x) 𝐋[i].1)
            (coreReadShapes shP e 𝐋[i].1 𝐋[i].2.2.2) ok
            (corePTL code hrL (eraseDecorated P₀) wp Ev.P X wt Cons prowL twistOf))
          (coreLOut readers d (BaseP.run x) (rdsProgram.run x) (descPos (readP.run x) 𝐋[i].1)
            (coreReadShapes shP e 𝐋[i].1 𝐋[i].2.2.2) ok (coreOutT T readers hreaders VC Wk)) idIdx₂)
        𝐋[i].2.1 𝐋[i].2.2.1 (offP.run ((x, e), 𝐋[i].2.2.1)) ρ s
        (placeBase (coreSegLen carries 𝐖 (isLeafC leafL)) 𝐋 (β₀P.run (x, e)) i) := by
  obtain ⟨cl, q, v, -, -, -, hU⟩ := visitedCores_place Wk.inProgram Wk.outP carries island (List.getElem_mem hi)
  exact coreBlockProgsOf_reached 𝐄 eA toksP tagP startP offP islP inPtP outPtP coreP ρ₀ σ₀ islCP M.blocks
    (coreDirN Ev.P) VC.classes 𝐑𝐊 β₀P wordTP Wk.inProgram Wk.outP carries island localL stripL leafL repB dcode outLeftB
    repO tensPairs tensDir (x, e) c hW hlen Ht hcore htok i hi ρ s _ _ _ _ _ _ idIdx₂ wtIdx₂ hmono hident hwt
    (routeCore_hleaf
      (T := T) (readers := readers) (hreaders := hreaders) (VC := VC) (Wk := Wk) (Ev := Ev) (code := code)
      (hrL := hrL) (X := X) (wt := wt) (Cons := Cons) (prowL := prowL) (lift := lift) (ty := ty) (lmatL := lmatL)
      (expK := expK) (coordsK := coordsK) (twistOf := twistOf) (X' := X') (ok := ok) (keys := keys) (KLE := KLE)
      (Tb := Tb) (LB := LB) (Gl := Gl) (KW := KW) (uW := uW) (shP := shP) (BaseP := BaseP) (rdsProgram := rdsProgram)
      (readP := readP) (lenP := lenP) (dirP := dirP) (startP := startP) (inPtP := inPtP) (outPtP := outPtP)
      (idIdxK := idIdxK) (wtIdxK := wtIdxK) (x := x) (e := e) (code₀ := code₀) (htoks := htoks) (hrecs := hrecs)
      (wp := wp) (tagP := tagP) (offP := offP) (islP := islP) (carries := carries) (island := island) (Ht := Ht)
      (localL := localL) (stripL := stripL) (leafL := leafL) (hU := hU) (hin := hin) (hout := hout) (pc := 𝐋[i].1)
      (ρc := 𝐋[i].2.2.2) (off₀ := offP.run ((x, e), 𝐋[i].2.2.1)) (ρ₀ := ρ) (s₀ := s)
      (st₀ := placeBase (coreSegLen carries 𝐖 (isLeafC leafL)) 𝐋 (β₀P.run (x, e)) i) (Wd := 𝐖) (hK := hKL))
    (routeCore_hloc
      (T := T) (readers := readers) (hreaders := hreaders) (VC := VC) (Wk := Wk) (Ev := Ev) (code := code)
      (hrL := hrL) (X := X) (wt := wt) (Cons := Cons) (prowL := prowL) (lift := lift) (ty := ty) (lmatL := lmatL)
      (expK := expK) (coordsK := coordsK) (twistOf := twistOf) (X' := X') (ok := ok) (keys := keys) (KLE := KLE)
      (Tb := Tb) (LB := LB) (Gl := Gl) (KW := KW) (uW := uW) (shP := shP) (BaseP := BaseP) (rdsProgram := rdsProgram)
      (readP := readP) (lenP := lenP) (dirP := dirP) (startP := startP) (inPtP := inPtP) (outPtP := outPtP)
      (idIdxK := idIdxK) (wtIdxK := wtIdxK) (x := x) (e := e) (code₀ := code₀) (htoks := htoks) (hrecs := hrecs)
      (wp := wp) (tagP := tagP) (offP := offP) (islP := islP) (carries := carries) (island := island) (Ht := Ht)
      (localL := localL) (stripL := stripL) (leafL := leafL) (hU := hU) (tokOfBlock := tokOfBlock) (htob := htob)
      (hKLEK := hKLEK) (hwp := hwp) (pc := 𝐋[i].1) (ρc := 𝐋[i].2.2.2) (off₀ := offP.run ((x, e), 𝐋[i].2.2.1))
      (ρ₀ := ρ) (s₀ := s) (st₀ := placeBase (coreSegLen carries 𝐖 (isLeafC leafL)) 𝐋 (β₀P.run (x, e)) i) (Wd := 𝐖)
      (hK := hKF))
    (routeCore_hstrip
      (T := T) (readers := readers) (hreaders := hreaders) (VC := VC) (Wk := Wk) (Ev := Ev) (code := code)
      (hrL := hrL) (X := X) (wt := wt) (Cons := Cons) (prowL := prowL) (lift := lift) (ty := ty) (lmatL := lmatL)
      (expK := expK) (coordsK := coordsK) (twistOf := twistOf) (X' := X') (ok := ok) (keys := keys) (KLE := KLE)
      (Tb := Tb) (LB := LB) (Gl := Gl) (KW := KW) (uW := uW) (shP := shP) (BaseP := BaseP) (rdsProgram := rdsProgram)
      (readP := readP) (lenP := lenP) (dirP := dirP) (startP := startP) (inPtP := inPtP) (outPtP := outPtP)
      (idIdxK := idIdxK) (wtIdxK := wtIdxK) (x := x) (e := e) (carries := carries) (localL := localL)
      (stripL := stripL) (leafL := leafL) (tokOfBlock := tokOfBlock) (htob := htob) (pc := 𝐋[i].1) (ρc := 𝐋[i].2.2.2)
      (off₀ := offP.run ((x, e), 𝐋[i].2.2.1)) (ρ₀ := ρ) (s₀ := s)
      (st₀ := placeBase (coreSegLen carries 𝐖 (isLeafC leafL)) 𝐋 (β₀P.run (x, e)) i) (Wd := 𝐖))

end Reached

end SymPlGH.Evaluation.Odd.Record
