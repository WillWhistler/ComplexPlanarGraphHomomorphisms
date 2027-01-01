module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreFieldEnv
public import SymPlGH.Evaluation.Odd.Record.Core.CoreSegCalls

/-!
# The data of the blocks of an island core at the calls of its definitions

Lemma 14.36, at the lifts of the letters (Section 14).

The nodes called by the definitions of a subterm are subterms (`siteCall_subAt`). So at every call of the definitions
of the enlarged root of an island core the programs of the data at a site and a core on the environment of the walk
(`routeCoreEnvProgs`) read the data of the core: at the leaves `coreLSup`, `coreLDir`, `coreLOut`
(`routeCore_hleaf`), at the local coupons followed by a node `coreLocSup`, `coreLocDir` at the token of the block of
the first arm (`routeCore_hloc`), at the word subdivisions the labels `coreSLab` (`routeCore_hstrip`), and at the tensor
products of nodes the pairs of directions at the twist of the left arm (`routeCore_htP`, `routeCore_htD`): the premises
of `coreBlockProgsOf_reached` and `coreBlockProgsOf_spec`.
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

section Sub

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] (W : ℕ) (inProgram outP : CExpr S → H)
  (carries : Fin S.coupons → Bool) (island : CExpr S → Bool)

/-- **The nodes called by the definitions of a subterm are subterms of it.** -/
theorem siteCall_subAt {U : CExpr S} {a off : ℕ} {ρ s : H} {st : ℕ} {c' : CExpr S} {q' off' : ℕ} {ρ' s' : H}
    {st' : ℕ} (h : SiteCall W inProgram outP carries island U a off ρ s st c' q' off' ρ' s' st') (w : ℕ) :
    ∃ v', SubAt U a w c' q' v' := by
  induction h with
  | root => exact ⟨w, .refl⟩
  | compL _ _ ih =>
      obtain ⟨v', hv⟩ := ih
      exact ⟨v', .compL hv⟩
  | compR _ _ ih =>
      obtain ⟨v', hv⟩ := ih
      exact ⟨_, .compR hv⟩
  | tens_l _ ih =>
      obtain ⟨v', hv⟩ := ih
      exact ⟨v', .tens_l hv⟩
  | tens_r _ ih =>
      obtain ⟨v', hv⟩ := ih
      exact ⟨_, .tens_r hv⟩

end Sub

section Calls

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

variable (tagP offP : Program ((Ctx × WEnvL Tb Gl R₀ H d) × ℕ) ℕ
    (prodBitEncoding (kEB eC (wenvLBits Tb LB Gl R₀ H d)) NB) NB)
  (islP : Program ((Ctx × WEnvL Tb Gl R₀ H d) × ℕ) Bool (prodBitEncoding (kEB eC (wenvLBits Tb LB Gl R₀ H d)) NB) BB)
  (carries : Fin R₀.signature.coupons → Bool) (island : CExpr R₀.signature → Bool)
  (Ht : SegTokens tagP startP offP islP inPtP outPtP Wk.inProgram Wk.outP carries island (x, e) c 0 0)
include Ht

variable (localL stripL leafL : ℕ → Bool) (Wd : ℕ) {U : CExpr R₀.signature} {a w : ℕ} (hU : SubAt c 0 0 U a w)
  (off₀ : ℕ) (ρ₀ s₀ : H) (st₀ : ℕ)
include hU

/-- **At every called leaf the programs read the data of the leaves of the core** (the premise `hleaf` of
`coreBlockProgsOf_reached`), when at every leaf of the expression the port words are short with agreeing windows, the
key is listed and the key functions give its expansion and coordinates, and the permutations of the words of the walk
are those of the untyped word program. -/
theorem routeCore_hleaf
    (hK : ∀ s q v, SubAt c 0 0 s q v → coreKind localL stripL leafL s = .leaf →
      (∀ t ∈ s.tokens, EvenProg.PortsAgree KW (uW.run e) (windowsOf KW (eraseDecorated P₀)) t) ∧
      (∀ p ∈ CExpr.portWords (eraseDecorated P₀) s, p.1.length ≤ KW ∧ p.2.length ≤ KW) ∧
      (shapeKey (eraseDecorated P₀) s, nVars s) ∈ keys ∧
      expK (shapeKey (eraseDecorated P₀) s) = CExpr.expandVars X (eraseDecorated P₀) s ∧
      coordsK (shapeKey (eraseDecorated P₀) s) = wordCoords (eraseDecorated P₀) X wp s)
    (hin : Wk.inProgram = EvenProg.inPC T X' (eraseDecorated P₀)) (hout : Wk.outP = EvenProg.outPC T X' (eraseDecorated P₀)) :
    ∀ c' q' off' ρ' s' st', SiteCall Wd Wk.inProgram Wk.outP carries (isLeafC leafL) U a off₀ ρ₀ s₀ st₀ c' q' off' ρ' s' st' →
      coreKind localL stripL leafL c' = .leaf →
      (∀ col, 𝐑𝐊.lSupK.run ((x, e), (((rootAt q' c', off', ρ', s'), (pc, ρc)), col)) =
        coreLSup readers d Wk Ev (BaseP.run x) (rdsProgram.run x) (descPos (readP.run x) pc) (coreReadShapes shP e pc ρc) ok
          (corePTL code hrL (eraseDecorated P₀) wp Ev.P X wt Cons prowL twistOf) c' (rootAt q' c') off' ρ' s' col) ∧
      (∀ col r, 𝐑𝐊.lDirK.run ((x, e), (((rootAt q' c', off', ρ', s'), (pc, ρc)), (col, r))) =
        coreLDir readers d Wk Ev (BaseP.run x) (rdsProgram.run x) (descPos (readP.run x) pc) (coreReadShapes shP e pc ρc) ok
          (corePTL code hrL (eraseDecorated P₀) wp Ev.P X wt Cons prowL twistOf) c' (rootAt q' c') off' ρ' s' col r) ∧
      (∀ col K, 𝐑𝐊.lOutK.run ((x, e), (((rootAt q' c', off', ρ', s'), (pc, ρc)), (col, K))) =
        coreLOut readers d (BaseP.run x) (rdsProgram.run x) (descPos (readP.run x) pc) (coreReadShapes shP e pc ρc) ok
          (coreOutT T readers hreaders VC Wk) c' (rootAt q' c') off' ρ' s' col K) := by
  intro c' q' off' ρ' s' st' hc hk
  obtain ⟨v', hv⟩ := siteCall_subAt Wd Wk.inProgram Wk.outP carries (isLeafC leafL) hc w
  have hs := subAt_trans hU hv
  obtain ⟨hag, hKW, hmem, hexp, hco⟩ := hK c' q' v' hs hk
  refine ⟨fun col => ?_, fun col r => ?_, fun col K => ?_⟩
  · exact routeLSup_sub (Wk := Wk) (Ev := Ev) (Tb := Tb) (LB := LB) (Gl := Gl) (KW := KW) (uW := uW) (X' := X')
      (off := off') (ρ := ρ') (σ := s') (htoks := htoks) (hrecs := hrecs)
      (hs := hs) (hag := hag) (hKW := hKW) (hmem := hmem) (hexp := hexp) (hco := hco) (col := col) ..
  · exact routeLDir_sub (Wk := Wk) (Ev := Ev) (Tb := Tb) (LB := LB) (Gl := Gl) (KW := KW) (uW := uW) (X' := X')
      (off := off') (ρ := ρ') (σ := s') (htoks := htoks) (hrecs := hrecs)
      (hs := hs) (hag := hag) (hKW := hKW) (hmem := hmem) (hexp := hexp) (hco := hco) (hin := hin) (hout := hout)
      (col := col) (k := r) ..
  · exact routeLOut_sub (Wk := Wk) (Ev := Ev) (off := off') (ρ := ρ') (σ := s') (Ht := Ht) (hs := hs) (col := col)
      (K := K) ..

omit [Fintype H] [DecidableEq H] htoks hrecs Ht hU in
/-- The supports of the local composites read the reading of a block at its token. -/
theorem coreLocSup_tok (tokOfBlock : ℕ → ℕ) (lhT : CExpr R₀.signature → ℕ → H → H → CoreValue readers d → Ev.P.LEntry)
    (base : ℕ) (rdsK : List (ℕ × List (Fin r))) (posR : ℕ → ℕ) (ξ : ℕ → CoreShape Kmax Omax) (c' : CExpr R₀.signature)
    (o : ℕ) (ρ' s' : H) (bf : ℕ) (col : Fin M.blocks) :
    coreLocSup readers d Wk Ev base rdsK posR ξ tokOfBlock lhT c' o ρ' s' bf col =
      coreLocSup readers d Wk Ev base rdsK posR ξ (fun _ => tokOfBlock bf) lhT c' o ρ' s' bf col := rfl

omit [Fintype H] [DecidableEq H] htoks hrecs Ht hU in
/-- The directions of the local composites read the reading of a block at its token. -/
theorem coreLocDir_tok (tokOfBlock : ℕ → ℕ) (lhT : CExpr R₀.signature → ℕ → H → H → CoreValue readers d → Ev.P.LEntry)
    (base : ℕ) (rdsK : List (ℕ × List (Fin r))) (posR : ℕ → ℕ) (ξ : ℕ → CoreShape Kmax Omax) (c' : CExpr R₀.signature)
    (o : ℕ) (ρ' s' : H) (bf : ℕ) (col : Fin M.blocks) (k : Fin (coreDirN Ev.P)) :
    coreLocDir readers d Wk Ev base rdsK posR ξ tokOfBlock lhT c' o ρ' s' bf col k =
      coreLocDir readers d Wk Ev base rdsK posR ξ (fun _ => tokOfBlock bf) lhT c' o ρ' s' bf col k := rfl

/-- **At every called local coupon followed by a node the programs read the data of the local composites of the core**
at the token of the block of its first arm (the premise `hloc` of `coreBlockProgsOf_reached`), when the token of the
block of the first arm of every called composite is its root token. -/
theorem routeCore_hloc (tokOfBlock : ℕ → ℕ)
    (htob : ∀ f g q' off' ρ' s' st', SiteCall Wd Wk.inProgram Wk.outP carries (isLeafC leafL) U a off₀ ρ₀ s₀ st₀ (.comp f g)
      q' off' ρ' s' st' → (isLeafC leafL (.comp f g) || occReadNode carries f g) = false →
      tokOfBlock (st' + Wd * evalVisits carries (isLeafC leafL) f - Wd) = rootAt q' (.comp f g))
    (hK : ∀ l u v g q p, SubAt c 0 0 (.comp (.table l u v) g) q p →
      coreKind localL stripL leafL (.comp (.table l u v) g) = .local →
      EvenProg.PortsAgree KW (uW.run e) (windowsOf KW (eraseDecorated P₀)) (2, l, u, v) ∧
      ∀ e', X.table l (portWordAt (eraseDecorated P₀) u) (portWordAt (eraseDecorated P₀) v) = some e' →
        (l, portWordAt (eraseDecorated P₀) u, portWordAt (eraseDecorated P₀) v) ∈ KLE)
    (hKLEK : ∀ k ∈ KLE, k.2.1.length ≤ KW ∧ k.2.2.length ≤ KW)
    (hwp : ∀ l s t e, X.table l (portWordAt (eraseDecorated P₀) s) (portWordAt (eraseDecorated P₀) t) = some e →
      wp (.table l s t) = readSlots e) :
    ∀ f g q' off' ρ' s' st', SiteCall Wd Wk.inProgram Wk.outP carries (isLeafC leafL) U a off₀ ρ₀ s₀ st₀ (.comp f g) q' off'
      ρ' s' st' → (isLeafC leafL (.comp f g) || occReadNode carries f g) = false →
      coreKind localL stripL leafL (.comp f g) = .local →
      (∀ col, 𝐑𝐊.locSupK.run ((x, e), ((((rootAt q' (.comp f g), off', ρ', s'), (pc, ρc)), rootAt q' (.comp f g)),
          col)) =
        coreLocSup readers d Wk Ev (BaseP.run x) (rdsProgram.run x) (descPos (readP.run x) pc) (coreReadShapes shP e pc ρc)
          tokOfBlock (coreLTL code hrL (eraseDecorated P₀) wp Ev.P X wt Cons lift ty lmatL twistOf) (.comp f g) off'
          ρ' s'
          (st' + Wd * evalVisits carries (isLeafC leafL) f - Wd) col) ∧
      (∀ col r, 𝐑𝐊.locDirK.run ((x, e), ((((rootAt q' (.comp f g), off', ρ', s'), (pc, ρc)), rootAt q' (.comp f g)),
          (col, r))) =
        coreLocDir readers d Wk Ev (BaseP.run x) (rdsProgram.run x) (descPos (readP.run x) pc) (coreReadShapes shP e pc ρc)
          tokOfBlock (coreLTL code hrL (eraseDecorated P₀) wp Ev.P X wt Cons lift ty lmatL twistOf) (.comp f g) off'
          ρ' s'
          (st' + Wd * evalVisits carries (isLeafC leafL) f - Wd) col r) := by
  intro f g q' off' ρ' s' st' hc hni hk
  have htb := htob f g q' off' ρ' s' st' hc hni
  obtain ⟨v', hv⟩ := siteCall_subAt Wd Wk.inProgram Wk.outP carries (isLeafC leafL) hc w
  have hs := subAt_trans hU hv
  obtain ⟨l, u, v, g', hfg⟩ := exists_local_of_coreKind hk
  obtain ⟨rfl, rfl⟩ := CExpr.comp.inj hfg
  obtain ⟨hag, hKLE⟩ := hK l u v g q' v' hs hk
  refine ⟨fun col => ?_, fun col r => ?_⟩
  · rw [coreLocSup_tok, htb]
    exact routeLocSup_sub (Wk := Wk) (Ev := Ev) (off := off') (ρ := ρ') (σ := s') (htoks := htoks) (hrecs := hrecs)
      (Ht := Ht) (hs := hs) (hag := hag) (hKLEK := hKLEK) (hwp := hwp) (hKLE := hKLE) (col := col) ..
  · rw [coreLocDir_tok, htb]
    exact routeLocDir_sub (Wk := Wk) (Ev := Ev) (off := off') (ρ := ρ') (σ := s') (htoks := htoks) (hrecs := hrecs)
      (Ht := Ht) (hs := hs) (hag := hag) (hKLEK := hKLEK) (hwp := hwp) (hKLE := hKLE) (col := col) (k := r) ..

omit htoks hrecs Ht hU in
/-- **At every called word subdivision the program reads the labels of the directions of the core** (the premise
`hstrip` of `coreBlockProgsOf_reached`): `coreSLab` at the position of the direction descriptor of the token of the
block of its first arm. -/
theorem routeCore_hstrip (tokOfBlock : ℕ → ℕ)
    (htob : ∀ f g q' off' ρ' s' st', SiteCall Wd Wk.inProgram Wk.outP carries (isLeafC leafL) U a off₀ ρ₀ s₀ st₀ (.comp f g)
      q' off' ρ' s' st' → (isLeafC leafL (.comp f g) || occReadNode carries f g) = false →
      tokOfBlock (st' + Wd * evalVisits carries (isLeafC leafL) f - Wd) = rootAt q' (.comp f g)) :
    ∀ f g q' off' ρ' s' st', SiteCall Wd Wk.inProgram Wk.outP carries (isLeafC leafL) U a off₀ ρ₀ s₀ st₀ (.comp f g) q' off'
      ρ' s' st' → (isLeafC leafL (.comp f g) || occReadNode carries f g) = false →
      coreKind localL stripL leafL (.comp f g) = .strip →
      ∀ col, 𝐑𝐊.sLabK.run ((x, e), ((((rootAt q' (.comp f g), off', ρ', s'), (pc, ρc)), rootAt q' (.comp f g)),
          col)) =
        coreSLab R₀.signature H (lenP.run x) (readP.run x).length
          (fun blk col' => dirDescPos (dirP.run x) pc (tokOfBlock blk) col') (.comp f g) off' ρ' s'
          (st' + Wd * evalVisits carries (isLeafC leafL) f - Wd) col := by
  intro f g q' off' ρ' s' st' hc hni _ col
  unfold routeCoreEnvProgs coreEnvProgs
  rw [sLabK_run, coreSLab, htob f g q' off' ρ' s' st' hc hni]

end Calls

end SymPlGH.Evaluation.Odd.Record
