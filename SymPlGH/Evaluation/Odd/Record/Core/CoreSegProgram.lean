module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreSupportFamily
public import SymPlGH.Evaluation.Odd.Record.TokenWalkP
public import SymPlGH.Even.Direct.Core.CoreListOps

/-!
# The program of the segment of the nested fold of an island core

Lemma 14.36 (the supports of the nodes and their witness sets are
computed in polynomial time, from the leaves upwards; the support of the enlarged root row of an island core,
Lemma 14.37) and Lemmas 14.36 and 14.37, over the postfix tokens of the compressed expression of
Section 14.

The definitions of the nested fold of an island core (`siteDefs` over its enlarged tree, with the blocks `coreBlkL`,
`coreBlkC` and `coreBlkT`) are computed by a program from the environment of the walk, the segment of the tokens of
the enlarged root, the site at which the root is read and the index of the first definition:

* `subAt_shift`, `subAt_trans`, `add_rootAt`: the places of the subterms of a subterm placed at `(a, w)`;
* `TokenFacts`, `SegTokens`: the data of the nodes at their root tokens (the tags, the block tests, the first tokens,
  the permutations of the input and output words, the offsets of the word nodes), at the subterms of a subterm placed
  at the tokens from `a`, as in the fold of the supports; `TokenFacts.shift`: the same data read from the token `a` on;
* `siteDefs_shift`: the definitions of a subterm whose tokens start later read the leaf blocks at the shifted root
  tokens;
* `segDefsP`, `segDefsP_run`: **the definitions of the nodes of a subterm over the segment of its tokens** are
  `siteDefs` of the subterm, the block programs reading the environment at the tokens of the environment (the two
  passes of `siteDefsT_eq` on the environment of the segment); `segLenProgram`, `segLenProgram_run`: their number;
* `unionsBlockProgram`, `fibresBlockProgram`: the programs of the blocks of unions and of the blocks whose directions are fibres;
* `CoreBlockProgs`, `CoreBlockProgs.Spec`: the programs of the data of the blocks of the nested fold, and the facts
  that they read the kind and the data of the node rooted at the root token of every subterm;
* `coreBlkLP`, `coreBlkCP`, `coreBlkTP`: **the programs of the blocks** `coreBlkL`, `coreBlkC`, `coreBlkT`;
* `coreSegP`, `coreSegP_run`, `coreSegLenProgram`, `coreSegLenProgram_run`: **the program of the segment of the nested fold of a
  core**, the leaf blocks read at the root tokens of the leaves in the environment, and the program of its length.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct (CExpr liftBits liftPairBits)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run)
open SymPlGH.Evaluation.Summation (FramePiece FoldDef FoldDefs foldDefBits foldDefsBits framePieceBits fibreRefBits)
open EvenProg (SubAt rootAt tokens_length_pos addP addP_run subP subP_run appP appP_run singleProgram singleProgram_run consP
  consP_run isNatProgram isNatProgram_run)

/-! ## The places of the subterms of a subterm -/

section Places

variable {n : ℕ} {S : CouponSignature n}

/-- **The places of the subterms shift with the place of the term.** -/
theorem subAt_shift (a w : ℕ) {c s : CExpr S} {q v q' v' : ℕ} (h : SubAt c q v s q' v') :
    SubAt c (a + q) (w + v) s (a + q') (w + v') := by
  induction h with
  | refl => exact .refl
  | compL _ ih => exact .compL ih
  | compR _ ih =>
      have h' := SubAt.compR ih
      rwa [Nat.add_assoc, Nat.add_assoc] at h'
  | tens_l _ ih => exact .tens_l ih
  | tens_r _ ih =>
      have h' := SubAt.tens_r ih
      rwa [Nat.add_assoc, Nat.add_assoc] at h'

/-- A subterm of a term placed at `(0, 0)` is a subterm of the term placed at `(a, w)`, its place shifted by
`(a, w)`. -/
theorem subAt_place (a w : ℕ) {c s : CExpr S} {q v : ℕ} (h : SubAt c 0 0 s q v) : SubAt c a w s (a + q) (w + v) := by
  have h' := subAt_shift a w h
  rwa [Nat.add_zero, Nat.add_zero] at h'

/-- **A subterm of a subterm at its place is a subterm at that place.** -/
theorem subAt_trans {c U s : CExpr S} {q v a w q' v' : ℕ} (hU : SubAt c q v U a w) (hs : SubAt U a w s q' v') :
    SubAt c q v s q' v' := by
  induction hs with
  | refl => exact hU
  | compL _ ih => exact .compL ih
  | compR _ ih => exact .compR ih
  | tens_l _ ih => exact .tens_l ih
  | tens_r _ ih => exact .tens_r ih

/-- The root token of a subterm whose tokens start `a` tokens later. -/
theorem add_rootAt (a q : ℕ) (s : CExpr S) : a + rootAt q s = rootAt (a + q) s := by
  have := tokens_length_pos s
  simp only [rootAt]
  omega

end Places

/-! ## The data of the nodes of a subterm at their root tokens -/

section Tokens

variable {n : ℕ} {S : CouponSignature n} {H : Type} (tag start : ℕ → ℕ) (isl : ℕ → Bool) (inPt outPt : ℕ → H)
  (off : ℕ → ℕ) (inProgram outP : CExpr S → H) (carries : Fin S.coupons → Bool) (island : CExpr S → Bool)

/-- **The data of the nodes of a subterm at their root tokens** (Section 14, the records of the tokens), the subterm
`U` placed at the tokens from `a` and the variables from `w`: at the root token of every subterm of `U` the tag of a
composite or of a tensor product and a tag of neither at the other nodes, whether a composite is read as one block,
the first token of the subterm, the permutations of its input and output words; the offset of the word nodes grows by
the word nodes of the first arm of a composite or a tensor product. These are the facts of the fold of the supports on
the data at the tokens, at the subterms of `U`. -/
structure TokenFacts (U : CExpr S) (a w : ℕ) : Prop where
  tagC : ∀ f g q v, SubAt U a w (.comp f g) q v → tag (rootAt q (.comp f g)) = 8
  tagT : ∀ f g q v, SubAt U a w (.tensor f g) q v → tag (rootAt q (.tensor f g)) = 9
  tagL : ∀ s q v, SubAt U a w s q v → IsLeafC s → tag (rootAt q s) ≠ 8 ∧ tag (rootAt q s) ≠ 9
  isl : ∀ f g q v, SubAt U a w (.comp f g) q v →
    isl (rootAt q (.comp f g)) = (island (.comp f g) || occReadNode carries f g)
  start : ∀ s q v, SubAt U a w s q v → start (rootAt q s) = q
  inPt : ∀ s q v, SubAt U a w s q v → inPt (rootAt q s) = inProgram s
  outPt : ∀ s q v, SubAt U a w s q v → outPt (rootAt q s) = outP s
  offC : ∀ f g q v, SubAt U a w (.comp f g) q v → off (q + f.tokens.length) = off q + nWord f
  offT : ∀ f g q v, SubAt U a w (.tensor f g) q v → off (q + f.tokens.length) = off q + nWord f

variable {tag start isl inPt outPt off inProgram outP carries island}

/-- **The data at the subterms of a subterm**: the facts at the subterms of a term give those at the subterms of every
subterm, at its place. -/
theorem TokenFacts.sub {c U : CExpr S} {q v a w : ℕ}
    (Hf : TokenFacts tag start isl inPt outPt off inProgram outP carries island c q v) (hU : SubAt c q v U a w) :
    TokenFacts tag start isl inPt outPt off inProgram outP carries island U a w where
  tagC f g q' v' h := Hf.tagC f g q' v' (subAt_trans hU h)
  tagT f g q' v' h := Hf.tagT f g q' v' (subAt_trans hU h)
  tagL s q' v' h := Hf.tagL s q' v' (subAt_trans hU h)
  isl f g q' v' h := Hf.isl f g q' v' (subAt_trans hU h)
  start s q' v' h := Hf.start s q' v' (subAt_trans hU h)
  inPt s q' v' h := Hf.inPt s q' v' (subAt_trans hU h)
  outPt s q' v' h := Hf.outPt s q' v' (subAt_trans hU h)
  offC f g q' v' h := Hf.offC f g q' v' (subAt_trans hU h)
  offT f g q' v' h := Hf.offT f g q' v' (subAt_trans hU h)

/-- **The data read from the token `a` on**: the facts at the subterms of `U` placed at the tokens from `a` are the
facts at the subterms of `U` placed at `0`, every datum read `a` tokens later and the first tokens counted from `a`. -/
theorem TokenFacts.shift {U : CExpr S} {a w : ℕ}
    (Hf : TokenFacts tag start isl inPt outPt off inProgram outP carries island U a w) :
    TokenFacts (fun p => tag (a + p)) (fun p => start (a + p) - a) (fun p => isl (a + p)) (fun p => inPt (a + p))
      (fun p => outPt (a + p)) (fun p => off (a + p)) inProgram outP carries island U 0 0 where
  tagC f g q v h := by
    show tag (a + rootAt q _) = 8
    rw [add_rootAt]
    exact Hf.tagC f g _ _ (subAt_place a w h)
  tagT f g q v h := by
    show tag (a + rootAt q _) = 9
    rw [add_rootAt]
    exact Hf.tagT f g _ _ (subAt_place a w h)
  tagL s q v h hl := by
    show tag (a + rootAt q s) ≠ 8 ∧ tag (a + rootAt q s) ≠ 9
    rw [add_rootAt]
    exact Hf.tagL s _ _ (subAt_place a w h) hl
  isl f g q v h := by
    show isl (a + rootAt q _) = _
    rw [add_rootAt]
    exact Hf.isl f g _ _ (subAt_place a w h)
  start s q v h := by
    show start (a + rootAt q s) - a = q
    rw [add_rootAt, Hf.start s _ _ (subAt_place a w h), Nat.add_sub_cancel_left]
  inPt s q v h := by
    show inPt (a + rootAt q s) = inProgram s
    rw [add_rootAt]
    exact Hf.inPt s _ _ (subAt_place a w h)
  outPt s q v h := by
    show outPt (a + rootAt q s) = outP s
    rw [add_rootAt]
    exact Hf.outPt s _ _ (subAt_place a w h)
  offC f g q v h := by
    show off (a + (q + f.tokens.length)) = off (a + q) + nWord f
    rw [← Nat.add_assoc]
    exact Hf.offC f g _ _ (subAt_place a w h)
  offT f g q v h := by
    show off (a + (q + f.tokens.length)) = off (a + q) + nWord f
    rw [← Nat.add_assoc]
    exact Hf.offT f g _ _ (subAt_place a w h)

variable [Fintype H] {E : Type} {eE : BitEncoding E}

/-- **The data of the nodes of a subterm at their root tokens, read off an environment by programs**: the facts of
`TokenFacts` for the data read by the programs at the environment `e`. -/
abbrev SegTokens (tagP startP offP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
    (islP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB)
    (inPtP outPtP : Program (E × ℕ) H (prodBitEncoding eE NB) (liftBits H)) (inProgram outP : CExpr S → H)
    (carries : Fin S.coupons → Bool) (island : CExpr S → Bool) (e : E) (U : CExpr S) (a w : ℕ) : Prop :=
  TokenFacts (fun p => tagP.run (e, p)) (fun p => startP.run (e, p)) (fun p => islP.run (e, p))
    (fun p => inPtP.run (e, p)) (fun p => outPtP.run (e, p)) (fun p => offP.run (e, p)) inProgram outP carries island U a w

end Tokens

/-! ## The definitions of a subterm at shifted root tokens -/

section Shift

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {r₀ : ℕ} (W : ℕ) (inProgram outP : CExpr S → H)
  (carries : Fin S.coupons → Bool) (island : CExpr S → Bool)
  (blkC blkT : CExpr S → ℕ → H → H → ℕ → ℕ → FoldDefs r₀) (blkL : CExpr S → ℕ → ℕ → H → H → FoldDefs r₀)

/-- **The definitions of a subterm whose tokens start `a` tokens later**: the leaf blocks read at the root tokens
shifted by `a`. -/
theorem siteDefs_shift (a : ℕ) : ∀ (c : CExpr S) (q off : ℕ) (ρ s : H) (start : ℕ),
    siteDefs W inProgram outP carries island blkC blkT (fun c t => blkL c (a + t)) c q off ρ s start =
      siteDefs W inProgram outP carries island blkC blkT blkL c (a + q) off ρ s start := by
  intro c
  induction c with
  | comp f g ihf ihg =>
      intro q off ρ s start
      by_cases hi : (island (.comp f g) || occReadNode carries f g) = true
      · rw [siteDefs_comp_of_island _ _ _ _ _ _ _ _ hi, siteDefs_comp_of_island _ _ _ _ _ _ _ _ hi, add_rootAt]
      · have hni : (island (.comp f g) || occReadNode carries f g) = false := by simpa using hi
        rw [siteDefs_comp _ _ _ _ _ _ _ _ hni, siteDefs_comp _ _ _ _ _ _ _ _ hni, ihf]
        congr 1
        funext st
        rw [ihg, Nat.add_assoc]
  | tensor f g ihf ihg =>
      intro q off ρ s start
      rw [siteDefs_tensor, siteDefs_tensor, ihf]
      congr 1
      funext st
      rw [ihg, Nat.add_assoc]
  | _ =>
      intro q off ρ s start
      rw [siteDefs_of_isEvalLeaf _ _ _ _ _ _ _ _ (by trivial), siteDefs_of_isEvalLeaf _ _ _ _ _ _ _ _ (by trivial),
        add_rootAt]

end Shift

/-! ## The definitions of the nodes of a subterm over the segment of its tokens -/

/-- **The bits of the input of a segment**: the environment of the segment of the tokens of a subterm, the site at
which the subterm is read, and the index of its first definition. -/
abbrev segDefsInBits {E : Type} (eE : BitEncoding E) (H : Type) [Fintype H] :
    BitEncoding ((E × ℕ × ℕ) × (H × H) × ℕ) :=
  prodBitEncoding (EvenProg.segEnvBits eE) (prodBitEncoding (liftPairBits H) NB)

section Generic

variable {H : Type} [Group H] [Fintype H] {E A : Type} (eE : BitEncoding E) (eA : BitEncoding A)
  (toksP : Program E (List A) eE (listBitEncoding eA))
  (tagP startP offP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
  (islP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB)
  (inPtP outPtP : Program (E × ℕ) H (prodBitEncoding eE NB) (liftBits H)) {r₀ : ℕ} (W : ℕ)
  (blockCP blockTP : Program (E × ((ℕ × ℕ × H × H) × (ℕ × ℕ))) (FoldDefs r₀)
    (prodBitEncoding eE (prodBitEncoding (EvenProg.siteDBits H) (prodBitEncoding NB NB))) (foldDefsBits r₀))
  (blockLP : Program (E × (ℕ × ℕ × H × H)) (FoldDefs r₀) (prodBitEncoding eE (EvenProg.siteDBits H))
    (foldDefsBits r₀))

omit [Group H] in
/-- **The site of a token of a segment at the token of the environment**: the token `p` of the segment from the token
`a` is the token `a + p`. -/
def segSiteAtProgram : Program ((E × ℕ × ℕ) × (ℕ × ℕ × H × H)) (E × (ℕ × ℕ × H × H))
    (prodBitEncoding (EvenProg.segEnvBits eE) (EvenProg.siteDBits H)) (prodBitEncoding eE (EvenProg.siteDBits H)) :=
  ((projectFirst _ _).comp (projectFirst _ _)).fanout
    ((addP ((projectFirst _ _).comp ((projectSecond _ _).comp (projectFirst _ _)))
      ((projectFirst _ _).comp (projectSecond _ _))).fanout ((projectSecond _ _).comp (projectSecond _ _)))

omit [Group H] in
/-- The site program computes the site. -/
@[simp] theorem segSiteAtProgram_run (e : E) (a m : ℕ) (y : ℕ × ℕ × H × H) :
    (segSiteAtProgram eE).run ((e, a, m), y) = (e, (a + y.1, y.2)) := by
  simp [segSiteAtProgram]

omit [Group H] in
/-- **The block of a node with two arms at a token of a segment**: the block program at the token of the
environment. -/
def segBlock2Program (blockP : Program (E × ((ℕ × ℕ × H × H) × (ℕ × ℕ))) (FoldDefs r₀)
    (prodBitEncoding eE (prodBitEncoding (EvenProg.siteDBits H) (prodBitEncoding NB NB))) (foldDefsBits r₀)) :
    Program ((E × ℕ × ℕ) × ((ℕ × ℕ × H × H) × (ℕ × ℕ))) (FoldDefs r₀)
      (prodBitEncoding (EvenProg.segEnvBits eE) (prodBitEncoding (EvenProg.siteDBits H) (prodBitEncoding NB NB)))
      (foldDefsBits r₀) :=
  let s : Program ((E × ℕ × ℕ) × ((ℕ × ℕ × H × H) × (ℕ × ℕ))) (E × (ℕ × ℕ × H × H))
      (prodBitEncoding (EvenProg.segEnvBits eE) (prodBitEncoding (EvenProg.siteDBits H) (prodBitEncoding NB NB)))
      (prodBitEncoding eE (EvenProg.siteDBits H)) :=
    (segSiteAtProgram eE).comp ((projectFirst _ _).fanout ((projectFirst _ _).comp (projectSecond _ _)))
  blockP.comp (((projectFirst _ _).comp s).fanout
    (((projectSecond _ _).comp s).fanout ((projectSecond _ _).comp (projectSecond _ _))))

omit [Group H] in
/-- The two-block program computes the block. -/
@[simp] theorem segBlock2Program_run (blockP : Program (E × ((ℕ × ℕ × H × H) × (ℕ × ℕ))) (FoldDefs r₀)
    (prodBitEncoding eE (prodBitEncoding (EvenProg.siteDBits H) (prodBitEncoding NB NB))) (foldDefsBits r₀))
    (e : E) (a m : ℕ) (y : ℕ × ℕ × H × H) (b : ℕ × ℕ) :
    (segBlock2Program eE blockP).run ((e, a, m), (y, b)) = blockP.run (e, ((a + y.1, y.2), b)) := by
  simp [segBlock2Program]

/-- **The definitions of the nodes of a subterm over the segment of its tokens, as a program** (Lemma 14.36): the blocks
of the tokens of the segment (`EvenProg.siteDefsProgram` on the environment of the segment) at
the sites of the segment from the site read off the input (`EvenProg.segSitesProgram`), from the index read off the input;
the block programs read the environment at the tokens of the environment. -/
def segDefsP : Program ((E × ℕ × ℕ) × (H × H) × ℕ) (FoldDefs r₀) (segDefsInBits eE H) (foldDefsBits r₀) :=
  (EvenProg.siteDefsProgram (EvenProg.segEnvBits eE) eA (EvenProg.segToksProgram eE eA toksP) (EvenProg.segTagProgram eE tagP)
    (EvenProg.segStartProgram eE startP) (EvenProg.segOffProgram eE offP) (EvenProg.segIslProgram eE islP) W (segBlock2Program eE blockCP)
    (segBlock2Program eE blockTP) (blockLP.comp (segSiteAtProgram eE))).comp ((projectFirst _ _).fanout
      (((projectSecond _ _).comp (projectSecond _ _)).fanout ((EvenProg.segSitesProgram eE eA toksP tagP startP islP inPtP
        outPtP).comp ((projectFirst _ _).fanout ((projectFirst _ _).comp (projectSecond _ _))))))

/-- **The definitions over the segment of the tokens of a subterm are the definitions of its nodes**
(Lemma 14.36): for a
subterm `U` whose `m` tokens are those of the environment from the token `a`, with the data of
its nodes at their root tokens (`SegTokens`) and block programs computing the blocks of its nodes at their root tokens
and offsets, the program at the site `(ρ, σ)` and the index `base` gives `siteDefs` of `U` at the offset of its first
token. -/
theorem segDefsP_run {n : ℕ} {S : CouponSignature n} (inProgram outP : CExpr S → H) (carries : Fin S.coupons → Bool)
    (island : CExpr S → Bool) (blkC blkT : CExpr S → ℕ → H → H → ℕ → ℕ → FoldDefs r₀)
    (blkL : CExpr S → ℕ → ℕ → H → H → FoldDefs r₀) (e : E) (a m w : ℕ) (U : CExpr S) (ρ σ : H) (base : ℕ)
    (hm : m = U.tokens.length) (hlen : a + m ≤ (toksP.run e).length)
    (Ht : SegTokens tagP startP offP islP inPtP outPtP inProgram outP carries island e U a w)
    (hblockC : ∀ f g q v, SubAt U a w (.comp f g) q v → ∀ (ρ' σ' : H) (bf bg : ℕ),
      blockCP.run (e, ((rootAt q (.comp f g), offP.run (e, q), ρ', σ'), (bf, bg))) =
        blkC (.comp f g) (offP.run (e, q)) ρ' σ' bf bg)
    (hblockT : ∀ f g q v, SubAt U a w (.tensor f g) q v → ∀ (ρ' σ' : H) (bf bg : ℕ),
      blockTP.run (e, ((rootAt q (.tensor f g), offP.run (e, q), ρ', σ'), (bf, bg))) =
        blkT (.tensor f g) (offP.run (e, q)) ρ' σ' bf bg)
    (hblockL : ∀ s q v, SubAt U a w s q v → IsEvalLeaf carries island s → ∀ ρ' σ' : H,
      blockLP.run (e, (rootAt q s, offP.run (e, q), ρ', σ')) = blkL s (rootAt q s) (offP.run (e, q)) ρ' σ')
    (hlenC : ∀ c off ρ' s bf bg, (blkC c off ρ' s bf bg).length = W)
    (hlenT : ∀ c off ρ' s bf bg, (blkT c off ρ' s bf bg).length = W)
    (hlenL : ∀ c t off ρ' s, (blkL c t off ρ' s).length = W) :
    (segDefsP eE eA toksP tagP startP offP islP inPtP outPtP W blockCP blockTP blockLP).run ((e, a, m), (ρ, σ), base) =
      siteDefs W inProgram outP carries island blkC blkT blkL U a (offP.run (e, a)) ρ σ base := by
  have hN : (((toksP.run e).drop a).take m).length = U.tokens.length := by
    rw [List.length_take, List.length_drop]
    omega
  have Hs := TokenFacts.shift Ht
  simp only [segDefsP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run]
  rw [EvenProg.siteDefsProgram_run, EvenProg.segSitesProgram_run, EvenProg.segToksProgram_run, hN]
  simp only [EvenProg.segTagProgram_run, EvenProg.segStartProgram_run, EvenProg.segOffProgram_run, EvenProg.segIslProgram_run,
    segBlock2Program_run, Program.comp_run, segSiteAtProgram_run]
  have key := siteDefsT_eq W inProgram outP carries island blkC blkT (fun c t => blkL c (a + t))
    (fun p => tagP.run (e, a + p)) (fun p => startP.run (e, a + p) - a) (fun p => islP.run (e, a + p))
    (fun p => inPtP.run (e, a + p)) (fun p => outPtP.run (e, a + p)) (fun p => offP.run (e, a + p))
    (fun y bf bg => blockCP.run (e, ((a + y.1, y.2), (bf, bg))))
    (fun y bf bg => blockTP.run (e, ((a + y.1, y.2), (bf, bg)))) (fun y => blockLP.run (e, (a + y.1, y.2))) U
    Hs.tagC Hs.tagT Hs.tagL Hs.isl Hs.start Hs.inPt Hs.outPt Hs.offC Hs.offT
    (fun f g q v hs ρ' σ' bf bg => by
      show blockCP.run (e, ((a + rootAt q (.comp f g), offP.run (e, a + q), ρ', σ'), (bf, bg))) = _
      rw [add_rootAt]
      exact hblockC f g _ _ (subAt_place a w hs) ρ' σ' bf bg)
    (fun f g q v hs ρ' σ' bf bg => by
      show blockTP.run (e, ((a + rootAt q (.tensor f g), offP.run (e, a + q), ρ', σ'), (bf, bg))) = _
      rw [add_rootAt]
      exact hblockT f g _ _ (subAt_place a w hs) ρ' σ' bf bg)
    (fun s q v hs hl ρ' σ' => by
      show blockLP.run (e, (a + rootAt q s, offP.run (e, a + q), ρ', σ')) =
        blkL s (a + rootAt q s) (offP.run (e, a + q)) ρ' σ'
      rw [add_rootAt]
      exact hblockL s _ _ (subAt_place a w hs) hl ρ' σ')
    hlenC hlenT (fun c t => hlenL c (a + t)) base ρ σ
  rw [key, siteDefs_shift, Nat.add_zero]

/-- **The number of the definitions of a segment, as a program**: the width times the number of the tokens of the
segment with a site (from the site `(1, 1)` of the root; the number does not depend on it). -/
def segLenProgram : Program (E × ℕ × ℕ) ℕ (EvenProg.segEnvBits eE) NB :=
  let sites := (EvenProg.segSitesProgram eE eA toksP tagP startP islP inPtP outPtP).comp
    ((Program.identity (EvenProg.segEnvBits eE)).fanout (constant _ (liftPairBits H) (1, 1)))
  multiplication.comp ((constant _ NB W).fanout
    (EvenProg.siteCountProgram sites ((lengthFramedList eA).comp (EvenProg.segToksProgram eE eA toksP))))

/-- **The program of the number of the definitions of a segment** gives the width times the number of the visits of
the evaluator in the subterm of the segment. -/
theorem segLenProgram_run {n : ℕ} {S : CouponSignature n} (inProgram outP : CExpr S → H) (carries : Fin S.coupons → Bool)
    (island : CExpr S → Bool) (e : E) (a m w : ℕ) (U : CExpr S) (hm : m = U.tokens.length)
    (hlen : a + m ≤ (toksP.run e).length)
    (Ht : SegTokens tagP startP offP islP inPtP outPtP inProgram outP carries island e U a w) :
    (segLenProgram eE eA toksP tagP startP islP inPtP outPtP W).run (e, a, m) = W * evalVisits carries island U := by
  have hN : (((toksP.run e).drop a).take m).length = U.tokens.length := by
    rw [List.length_take, List.length_drop]
    omega
  have Hs := TokenFacts.shift Ht
  simp only [segLenProgram, Program.comp_run, Program.fanout_run, Program.identity_run, constant_run,
    EvenProg.siteCountProgram_run, lengthFramedList_run, multiplication_run]
  rw [EvenProg.segSitesProgram_run, EvenProg.segToksProgram_run, hN]
  rw [tokenSites_eq inProgram outP carries island (fun p => tagP.run (e, a + p)) (fun p => startP.run (e, a + p) - a)
    (fun p => islP.run (e, a + p)) (fun p => inPtP.run (e, a + p)) (fun p => outPtP.run (e, a + p)) U Hs.tagC
    Hs.tagT Hs.tagL Hs.isl Hs.start Hs.inPt Hs.outPt, siteCount_tokenSitesOf]

end Generic

/-! ## The programs of the blocks of unions and of the blocks with fibres -/

section BlockPrograms

variable {I : Type} {eI : BitEncoding I} {r₀ : ℕ} (nb nP nC : ℕ)

/-- **A union of pieces as a program** (`unionDef`). -/
def unionDefProgram : Program (List (List ℕ)) (FoldDef r₀) (listBitEncoding (listBitEncoding NB)) (foldDefBits r₀) :=
  (mapFramedList ((constant (listBitEncoding NB) (listBitEncoding NB) []).fanout
    (Program.identity (listBitEncoding NB)))).fanout (constant _ (optionBitEncoding (fibreRefBits r₀)) none)

/-- The union program computes the union definitions. -/
@[simp] theorem unionDefProgram_run (pcs : List (List ℕ)) : (unionDefProgram (r₀ := r₀)).run pcs = unionDef pcs := by
  simp [unionDefProgram, unionDef]

/-- **The pairs of a column and a label or a class**, in the order of the blocks: the entry `p` is
`(outCol p, outCls p)`. -/
def colPairs (k : ℕ) : List (Fin nb × Fin k) := List.ofFn fun p : Fin (nb * k) => (outCol nb k p, outCls nb k p)

/-- **The program of a block of unions** (`unionsBlock`): at every column, every column and label, and every column
and class, the union of the pieces whose lists of definitions a program reads at the column (with the label or the
class) and the input. -/
def unionsBlockProgram
    (supP : Program (Fin nb × I) (List (List ℕ)) (prodBitEncoding (finBitEncoding nb) eI)
      (listBitEncoding (listBitEncoding NB)))
    (dirP : Program ((Fin nb × Fin nP) × I) (List (List ℕ))
      (prodBitEncoding (prodBitEncoding (finBitEncoding nb) (finBitEncoding nP)) eI)
      (listBitEncoding (listBitEncoding NB)))
    (outP : Program ((Fin nb × Fin nC) × I) (List (List ℕ))
      (prodBitEncoding (prodBitEncoding (finBitEncoding nb) (finBitEncoding nC)) eI)
      (listBitEncoding (listBitEncoding NB))) :
    Program I (FoldDefs r₀) eI (foldDefsBits r₀) :=
  appP (appP (mapWithProgram (constant eI (listBitEncoding (finBitEncoding nb)) (List.finRange nb)) (unionDefProgram.comp supP))
      (mapWithProgram (constant eI (listBitEncoding (prodBitEncoding (finBitEncoding nb) (finBitEncoding nP)))
        (colPairs nb nP)) (unionDefProgram.comp dirP)))
    (mapWithProgram (constant eI (listBitEncoding (prodBitEncoding (finBitEncoding nb) (finBitEncoding nC)))
      (colPairs nb nC)) (unionDefProgram.comp outP))

/-- The unions block program computes the block. -/
theorem unionsBlockProgram_run
    (supP : Program (Fin nb × I) (List (List ℕ)) (prodBitEncoding (finBitEncoding nb) eI)
      (listBitEncoding (listBitEncoding NB)))
    (dirP : Program ((Fin nb × Fin nP) × I) (List (List ℕ))
      (prodBitEncoding (prodBitEncoding (finBitEncoding nb) (finBitEncoding nP)) eI)
      (listBitEncoding (listBitEncoding NB)))
    (outP : Program ((Fin nb × Fin nC) × I) (List (List ℕ))
      (prodBitEncoding (prodBitEncoding (finBitEncoding nb) (finBitEncoding nC)) eI)
      (listBitEncoding (listBitEncoding NB))) (i : I) :
    (unionsBlockProgram (r₀ := r₀) nb nP nC supP dirP outP).run i =
      unionsBlock nb nP nC (fun col => supP.run (col, i)) (fun col r => dirP.run ((col, r), i))
        (fun col K => outP.run ((col, K), i)) := by
  simp [unionsBlockProgram, unionsBlock, block3, colPairs, List.ofFn_eq_map, Function.comp_def]

/-- **The program of a block whose directions are fibres of a label on its supports** (`fibresBlock`), the block placed
at the index read by `BP`: the supports and the output classes as in `unionsBlockProgram`, the direction at a column and a
label the fibre, at the code of the label, of the label read by `lbP` at the column on the support at the column. -/
def fibresBlockProgram (BP : Program I ℕ eI NB)
    (supP : Program (Fin nb × I) (List (List ℕ)) (prodBitEncoding (finBitEncoding nb) eI)
      (listBitEncoding (listBitEncoding NB)))
    (lbP : Program (Fin nb × I) ℕ (prodBitEncoding (finBitEncoding nb) eI) NB) (code : Fin nP → Fin r₀)
    (outP : Program ((Fin nb × Fin nC) × I) (List (List ℕ))
      (prodBitEncoding (prodBitEncoding (finBitEncoding nb) (finBitEncoding nC)) eI)
      (listBitEncoding (listBitEncoding NB))) :
    Program I (FoldDefs r₀) eI (foldDefsBits r₀) :=
  let XB := prodBitEncoding (prodBitEncoding (finBitEncoding nb) (finBitEncoding nP)) eI
  let colP : Program ((Fin nb × Fin nP) × I) (Fin nb) XB (finBitEncoding nb) :=
    (projectFirst _ _).comp (projectFirst _ _)
  let refP : Program ((Fin nb × Fin nP) × I) (ℕ × ℕ × Fin r₀) XB (fibreRefBits r₀) :=
    (addP (BP.comp (projectSecond _ _)) ((ofFiniteDomain (finBitEncoding nb) NB fun col => (col : ℕ)).comp colP)).fanout
      ((lbP.comp (colP.fanout (projectSecond _ _))).fanout
        ((ofFiniteDomain (finBitEncoding nP) (finBitEncoding r₀) code).comp
          ((projectSecond _ _).comp (projectFirst _ _))))
  let dirDef : Program ((Fin nb × Fin nP) × I) (FoldDef r₀) XB (foldDefBits r₀) :=
    (constant _ (listBitEncoding framePieceBits) []).fanout ((optionSome (fibreRefBits r₀)).comp refP)
  appP (appP (mapWithProgram (constant eI (listBitEncoding (finBitEncoding nb)) (List.finRange nb)) (unionDefProgram.comp supP))
      (mapWithProgram (constant eI (listBitEncoding (prodBitEncoding (finBitEncoding nb) (finBitEncoding nP)))
        (colPairs nb nP)) dirDef))
    (mapWithProgram (constant eI (listBitEncoding (prodBitEncoding (finBitEncoding nb) (finBitEncoding nC)))
      (colPairs nb nC)) (unionDefProgram.comp outP))

/-- The fibres block program computes the block. -/
theorem fibresBlockProgram_run (BP : Program I ℕ eI NB)
    (supP : Program (Fin nb × I) (List (List ℕ)) (prodBitEncoding (finBitEncoding nb) eI)
      (listBitEncoding (listBitEncoding NB)))
    (lbP : Program (Fin nb × I) ℕ (prodBitEncoding (finBitEncoding nb) eI) NB) (code : Fin nP → Fin r₀)
    (outP : Program ((Fin nb × Fin nC) × I) (List (List ℕ))
      (prodBitEncoding (prodBitEncoding (finBitEncoding nb) (finBitEncoding nC)) eI)
      (listBitEncoding (listBitEncoding NB))) (i : I) :
    (fibresBlockProgram nb nP nC BP supP lbP code outP).run i =
      fibresBlock nb nP nC (BP.run i) (fun col => supP.run (col, i)) (fun col => lbP.run (col, i)) code
        (fun col K => outP.run ((col, K), i)) := by
  simp [fibresBlockProgram, fibresBlock, block3, colPairs, fibreDef, List.ofFn_eq_map, Function.comp_def]

end BlockPrograms

/-! ## The programs of the data of the blocks of the nested fold -/

/-- **The code of the kind of a node** of the enlarged tree of an island core (`coreKind`). -/
def coreNodeKindCode : CoreNodeKind → ℕ
  | .leaf => 0
  | .local => 1
  | .strip => 2
  | .tensor => 3
  | .outer => 4
  | .inner => 5
  | .ident => 6
  | .none => 7

/-- The bits of the input of a program of the data of a block at a column: the environment, the site (the token, the
offset of the word nodes, the right lift and the twist) and the column. -/
abbrev colInBits {E : Type} (eE : BitEncoding E) (H : Type) [Fintype H] (nb : ℕ) :
    BitEncoding (E × ((ℕ × ℕ × H × H) × Fin nb)) :=
  prodBitEncoding eE (prodBitEncoding (EvenProg.siteDBits H) (finBitEncoding nb))

/-- The bits of the input of a program of the data of a block at a column and a label of the directions or a visible
class. -/
abbrev colPairInBits {E : Type} (eE : BitEncoding E) (H : Type) [Fintype H] (nb k : ℕ) :
    BitEncoding (E × ((ℕ × ℕ × H × H) × (Fin nb × Fin k))) :=
  prodBitEncoding eE (prodBitEncoding (EvenProg.siteDBits H) (prodBitEncoding (finBitEncoding nb) (finBitEncoding k)))

/-- The bits of the input of a program of the data of the block of a composite at a column: the environment, the site,
the start of the block of the first arm, and the column. -/
abbrev colBfInBits {E : Type} (eE : BitEncoding E) (H : Type) [Fintype H] (nb : ℕ) :
    BitEncoding (E × (((ℕ × ℕ × H × H) × ℕ) × Fin nb)) :=
  prodBitEncoding eE (prodBitEncoding (prodBitEncoding (EvenProg.siteDBits H) NB) (finBitEncoding nb))

/-- The bits of the input of a program of the data of the block of a composite at a column and a label of the
directions. -/
abbrev colPairBfInBits {E : Type} (eE : BitEncoding E) (H : Type) [Fintype H] (nb k : ℕ) :
    BitEncoding (E × (((ℕ × ℕ × H × H) × ℕ) × (Fin nb × Fin k))) :=
  prodBitEncoding eE (prodBitEncoding (prodBitEncoding (EvenProg.siteDBits H) NB)
    (prodBitEncoding (finBitEncoding nb) (finBitEncoding k)))

/-- The bits of the input of a program of the data of a block at its site: the environment and the site. -/
abbrev siteInBits {E : Type} (eE : BitEncoding E) (H : Type) [Fintype H] : BitEncoding (E × (ℕ × ℕ × H × H)) :=
  prodBitEncoding eE (EvenProg.siteDBits H)

/-- The bits of the input of a program of the data of a block at its site and a label of the directions. -/
abbrev siteLabInBits {E : Type} (eE : BitEncoding E) (H : Type) [Fintype H] (nP : ℕ) :
    BitEncoding (E × ((ℕ × ℕ × H × H) × Fin nP)) :=
  prodBitEncoding eE (prodBitEncoding (EvenProg.siteDBits H) (finBitEncoding nP))

/-- **The programs of the data of the blocks of the nested fold** (Lemmas 14.36 and 14.37), on an environment, at a
token and its site: the code of the kind of the node rooted at the token (`kindP`); the unions of the fibres of the
readings of a leaf coupon or a decoder leaf (`lSupP`, `lDirP`, `lOutP`); the word table of an outer identity
(`idIdxP`); the pairs of a fibre of the local reading and a direction of the node of a local coupon followed by a node
(`locSupP`, `locDirP`) and the labels of the directions of a word subdivision (`sLabP`), these three also at the start
of the block of the first arm of the composite; the word tables of the right outer word of a word subdivision
(`wtIdxP`); at a column, a column and a label of the directions, or a column and a visible class; and the pairs of
directions of a tensor product of nodes at its site (`tensPairsP`) and at a label of the directions (`tensDirP`). -/
structure CoreBlockProgs (E : Type) (eE : BitEncoding E) (H : Type) [Fintype H] (nb nP nC : ℕ) where
  kindP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB
  lSupP : Program (E × ((ℕ × ℕ × H × H) × Fin nb)) (List (List ℕ)) (colInBits eE H nb)
    (listBitEncoding (listBitEncoding NB))
  lDirP : Program (E × ((ℕ × ℕ × H × H) × (Fin nb × Fin nP))) (List (List ℕ)) (colPairInBits eE H nb nP)
    (listBitEncoding (listBitEncoding NB))
  lOutP : Program (E × ((ℕ × ℕ × H × H) × (Fin nb × Fin nC))) (List (List ℕ)) (colPairInBits eE H nb nC)
    (listBitEncoding (listBitEncoding NB))
  idIdxP : Program (E × ((ℕ × ℕ × H × H) × (Fin nb × Fin nC))) ℕ (colPairInBits eE H nb nC) NB
  locSupP : Program (E × (((ℕ × ℕ × H × H) × ℕ) × Fin nb)) (List (ℕ × Fin nP)) (colBfInBits eE H nb)
    (listBitEncoding (prodBitEncoding NB (finBitEncoding nP)))
  locDirP : Program (E × (((ℕ × ℕ × H × H) × ℕ) × (Fin nb × Fin nP))) (List (ℕ × Fin nP))
    (colPairBfInBits eE H nb nP) (listBitEncoding (prodBitEncoding NB (finBitEncoding nP)))
  wtIdxP : Program (E × ((ℕ × ℕ × H × H) × (Fin nb × Fin nC))) ℕ (colPairInBits eE H nb nC) NB
  sLabP : Program (E × (((ℕ × ℕ × H × H) × ℕ) × Fin nb)) ℕ (colBfInBits eE H nb) NB
  tensPairsP : Program (E × (ℕ × ℕ × H × H)) (List (Fin nP × Fin nP)) (siteInBits eE H)
    (listBitEncoding (prodBitEncoding (finBitEncoding nP) (finBitEncoding nP)))
  tensDirP : Program (E × ((ℕ × ℕ × H × H) × Fin nP)) (List (Fin nP × Fin nP)) (siteLabInBits eE H nP)
    (listBitEncoding (prodBitEncoding (finBitEncoding nP) (finBitEncoding nP)))

section Spec

variable {E : Type} {eE : BitEncoding E} {H : Type} [Fintype H] {nb nP nC : ℕ} {n : ℕ} {S : CouponSignature n}

/-- **The programs of the data read the kinds and the data of the nodes** of a subterm `U` placed at the tokens from
`a` and the variables from `w`: at the root token of every subterm the code of its kind, and at the root token and the
offset of the word nodes of a leaf, of an outer identity, of a local coupon followed by a node and of a word
subdivision, at every right lift and twist (and every start of the block of the first arm of a composite), the data of
its block in `coreBlkL` or `coreBlkC`; the data of a leaf are read at its root token. -/
structure CoreBlockProgs.Spec (Cp : CoreBlockProgs E eE H nb nP nC)
    (offP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB) (localL stripL leafL : ℕ → Bool)
    (lSup : CExpr S → ℕ → ℕ → H → H → Fin nb → List (List ℕ))
    (lDir : CExpr S → ℕ → ℕ → H → H → Fin nb → Fin nP → List (List ℕ))
    (lOut : CExpr S → ℕ → ℕ → H → H → Fin nb → Fin nC → List (List ℕ))
    (idIdx : CExpr S → ℕ → H → H → Fin nb → Fin nC → ℕ)
    (locSup : CExpr S → ℕ → H → H → ℕ → Fin nb → List (ℕ × Fin nP))
    (locDir : CExpr S → ℕ → H → H → ℕ → Fin nb → Fin nP → List (ℕ × Fin nP))
    (wtIdx : CExpr S → ℕ → H → H → Fin nb → Fin nC → ℕ) (sLab : CExpr S → ℕ → H → H → ℕ → Fin nb → ℕ)
    (tensPairs : CExpr S → ℕ → H → H → List (Fin nP × Fin nP))
    (tensDir : CExpr S → ℕ → H → H → Fin nP → List (Fin nP × Fin nP)) (e : E) (U : CExpr S) (a w : ℕ) : Prop where
  kind : ∀ s q v, SubAt U a w s q v → Cp.kindP.run (e, rootAt q s) = coreNodeKindCode (coreKind localL stripL leafL s)
  leafSup : ∀ s q v, SubAt U a w s q v → coreKind localL stripL leafL s = .leaf → ∀ (ρ σ : H) col,
    Cp.lSupP.run (e, ((rootAt q s, offP.run (e, q), ρ, σ), col)) = lSup s (rootAt q s) (offP.run (e, q)) ρ σ col
  leafDir : ∀ s q v, SubAt U a w s q v → coreKind localL stripL leafL s = .leaf → ∀ (ρ σ : H) col r,
    Cp.lDirP.run (e, ((rootAt q s, offP.run (e, q), ρ, σ), (col, r))) =
      lDir s (rootAt q s) (offP.run (e, q)) ρ σ col r
  leafOut : ∀ s q v, SubAt U a w s q v → coreKind localL stripL leafL s = .leaf → ∀ (ρ σ : H) col K,
    Cp.lOutP.run (e, ((rootAt q s, offP.run (e, q), ρ, σ), (col, K))) =
      lOut s (rootAt q s) (offP.run (e, q)) ρ σ col K
  identIdx : ∀ s q v, SubAt U a w s q v → coreKind localL stripL leafL s = .ident → ∀ (ρ σ : H) col K,
    Cp.idIdxP.run (e, ((rootAt q s, offP.run (e, q), ρ, σ), (col, K))) = idIdx s (offP.run (e, q)) ρ σ col K
  localSup : ∀ s q v, SubAt U a w s q v → coreKind localL stripL leafL s = .local → ∀ (ρ σ : H) (bf : ℕ) col,
    Cp.locSupP.run (e, (((rootAt q s, offP.run (e, q), ρ, σ), bf), col)) = locSup s (offP.run (e, q)) ρ σ bf col
  localDir : ∀ s q v, SubAt U a w s q v → coreKind localL stripL leafL s = .local → ∀ (ρ σ : H) (bf : ℕ) col r,
    Cp.locDirP.run (e, (((rootAt q s, offP.run (e, q), ρ, σ), bf), (col, r))) =
      locDir s (offP.run (e, q)) ρ σ bf col r
  stripIdx : ∀ s q v, SubAt U a w s q v → coreKind localL stripL leafL s = .strip → ∀ (ρ σ : H) col K,
    Cp.wtIdxP.run (e, ((rootAt q s, offP.run (e, q), ρ, σ), (col, K))) = wtIdx s (offP.run (e, q)) ρ σ col K
  stripLab : ∀ s q v, SubAt U a w s q v → coreKind localL stripL leafL s = .strip → ∀ (ρ σ : H) (bf : ℕ) col,
    Cp.sLabP.run (e, (((rootAt q s, offP.run (e, q), ρ, σ), bf), col)) = sLab s (offP.run (e, q)) ρ σ bf col
  tensP : ∀ s q v, SubAt U a w s q v → coreKind localL stripL leafL s = .tensor → ∀ (ρ σ : H),
    Cp.tensPairsP.run (e, (rootAt q s, offP.run (e, q), ρ, σ)) = tensPairs s (offP.run (e, q)) ρ σ
  tensD : ∀ s q v, SubAt U a w s q v → coreKind localL stripL leafL s = .tensor → ∀ (ρ σ : H) r,
    Cp.tensDirP.run (e, ((rootAt q s, offP.run (e, q), ρ, σ), r)) = tensDir s (offP.run (e, q)) ρ σ r

variable {Cp : CoreBlockProgs E eE H nb nP nC} {offP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB}
  {localL stripL leafL : ℕ → Bool} {lSup : CExpr S → ℕ → ℕ → H → H → Fin nb → List (List ℕ)}
  {lDir : CExpr S → ℕ → ℕ → H → H → Fin nb → Fin nP → List (List ℕ)}
  {lOut : CExpr S → ℕ → ℕ → H → H → Fin nb → Fin nC → List (List ℕ)}
  {idIdx : CExpr S → ℕ → H → H → Fin nb → Fin nC → ℕ} {locSup : CExpr S → ℕ → H → H → ℕ → Fin nb → List (ℕ × Fin nP)}
  {locDir : CExpr S → ℕ → H → H → ℕ → Fin nb → Fin nP → List (ℕ × Fin nP)}
  {wtIdx : CExpr S → ℕ → H → H → Fin nb → Fin nC → ℕ} {sLab : CExpr S → ℕ → H → H → ℕ → Fin nb → ℕ}
  {tensPairs : CExpr S → ℕ → H → H → List (Fin nP × Fin nP)}
  {tensDir : CExpr S → ℕ → H → H → Fin nP → List (Fin nP × Fin nP)} {e : E}

/-- **The data at the subterms of a subterm**: the facts at the subterms of a term give those at the subterms of every
subterm, at its place. -/
theorem CoreBlockProgs.Spec.sub {c U : CExpr S} {q v a w : ℕ}
    (Hd : Cp.Spec offP localL stripL leafL lSup lDir lOut idIdx locSup locDir wtIdx sLab tensPairs tensDir e c q v)
    (hU : SubAt c q v U a w) :
    Cp.Spec offP localL stripL leafL lSup lDir lOut idIdx locSup locDir wtIdx sLab tensPairs tensDir e U a w where
  kind s q' v' h := Hd.kind s q' v' (subAt_trans hU h)
  leafSup s q' v' h := Hd.leafSup s q' v' (subAt_trans hU h)
  leafDir s q' v' h := Hd.leafDir s q' v' (subAt_trans hU h)
  leafOut s q' v' h := Hd.leafOut s q' v' (subAt_trans hU h)
  identIdx s q' v' h := Hd.identIdx s q' v' (subAt_trans hU h)
  localSup s q' v' h := Hd.localSup s q' v' (subAt_trans hU h)
  localDir s q' v' h := Hd.localDir s q' v' (subAt_trans hU h)
  stripIdx s q' v' h := Hd.stripIdx s q' v' (subAt_trans hU h)
  stripLab s q' v' h := Hd.stripLab s q' v' (subAt_trans hU h)
  tensP s q' v' h := Hd.tensP s q' v' (subAt_trans hU h)
  tensD s q' v' h := Hd.tensD s q' v' (subAt_trans hU h)

end Spec

/-! ## The programs of the blocks of the nested fold -/

section CoreBlocks

variable {E : Type} (eE : BitEncoding E) {H : Type} [Fintype H] (nb nP nC : ℕ) {r₀ : ℕ}

/-- The input of a program of the data at a column: the environment and the key (the site, possibly with the start of
the block of the first arm) read off an input, and the column. -/
def atColProgram {I K : Type} {eI : BitEncoding I} {eK : BitEncoding K} (eP : Program I E eI eE) (yP : Program I K eI eK) :
    Program (Fin nb × I) (E × (K × Fin nb)) (prodBitEncoding (finBitEncoding nb) eI)
      (prodBitEncoding eE (prodBitEncoding eK (finBitEncoding nb))) :=
  (eP.comp (projectSecond _ _)).fanout ((yP.comp (projectSecond _ _)).fanout (projectFirst _ _))

/-- The column program reads the column. -/
@[simp] theorem atColProgram_run {I K : Type} {eI : BitEncoding I} {eK : BitEncoding K} (eP : Program I E eI eE)
    (yP : Program I K eI eK) (col : Fin nb) (i : I) :
    (atColProgram eE nb eP yP).run (col, i) = (eP.run i, (yP.run i, col)) := by
  simp [atColProgram]

/-- The input of a program of the data at a column and a label or a class: the environment and the key read off an
input, and the pair. -/
def atColPairProgram {I K : Type} {eI : BitEncoding I} {eK : BitEncoding K} (k : ℕ) (eP : Program I E eI eE)
    (yP : Program I K eI eK) :
    Program ((Fin nb × Fin k) × I) (E × (K × (Fin nb × Fin k)))
      (prodBitEncoding (prodBitEncoding (finBitEncoding nb) (finBitEncoding k)) eI)
      (prodBitEncoding eE (prodBitEncoding eK (prodBitEncoding (finBitEncoding nb) (finBitEncoding k)))) :=
  (eP.comp (projectSecond _ _)).fanout ((yP.comp (projectSecond _ _)).fanout (projectFirst _ _))

/-- The column pair program reads the pair. -/
@[simp] theorem atColPairProgram_run {I K : Type} {eI : BitEncoding I} {eK : BitEncoding K} (k : ℕ)
    (eP : Program I E eI eE) (yP : Program I K eI eK) (x : Fin nb × Fin k) (i : I) :
    (atColPairProgram eE nb k eP yP).run (x, i) = (eP.run i, (yP.run i, x)) := by
  simp [atColPairProgram]

/-- **The pieces of the local block** at a column: a fibre `x.1` of the local reading and the direction `x.2` of the
node at the column, in the block of the second arm starting at the index read by `bgP`. -/
def locPieceProgram {Y : Type} {eY : BitEncoding Y} (colP : Program Y (Fin nb) eY (finBitEncoding nb))
    (bgP : Program Y ℕ eY NB) :
    Program ((ℕ × Fin nP) × Y) (List ℕ) (prodBitEncoding (prodBitEncoding NB (finBitEncoding nP)) eY)
      (listBitEncoding NB) :=
  consP ((projectFirst _ _).comp (projectFirst _ _)) (singleProgram (addP (addP (bgP.comp (projectSecond _ _))
    (constant _ NB nb)) ((ofFiniteDomain (prodBitEncoding (finBitEncoding nb) (finBitEncoding nP)) NB
      fun z => (z.1 : ℕ) * nP + z.2).comp ((colP.comp (projectSecond _ _)).fanout
        ((projectSecond _ _).comp (projectFirst _ _))))))

/-- The local piece program computes the piece. -/
@[simp] theorem locPieceProgram_run {Y : Type} {eY : BitEncoding Y} (colP : Program Y (Fin nb) eY (finBitEncoding nb))
    (bgP : Program Y ℕ eY NB) (x : ℕ × Fin nP) (y : Y) :
    (locPieceProgram nb nP colP bgP).run (x, y) = [x.1, bgP.run y + nb + ((colP.run y : ℕ) * nP + x.2)] := by
  simp [locPieceProgram]

/-- **The pieces of the support of a word subdivision** at a column: at a class `K` the word table of the right outer
word read by `wP`, and the support of the child at the representative of `K` in the block of the second arm starting
at the index read by `bgP`. -/
def stripPieceProgram {Y : Type} {eY : BitEncoding Y} (repB : Fin nC → Fin nb)
    (wP : Program (Fin nC × Y) ℕ (prodBitEncoding (finBitEncoding nC) eY) NB) (bgP : Program Y ℕ eY NB) :
    Program (Fin nC × Y) (List ℕ) (prodBitEncoding (finBitEncoding nC) eY) (listBitEncoding NB) :=
  consP wP (singleProgram (addP (bgP.comp (projectSecond _ _))
    ((ofFiniteDomain (finBitEncoding nC) NB fun K => (repB K : ℕ)).comp (projectFirst _ _))))

/-- The strip piece program computes the piece. -/
@[simp] theorem stripPieceProgram_run {Y : Type} {eY : BitEncoding Y} (repB : Fin nC → Fin nb)
    (wP : Program (Fin nC × Y) ℕ (prodBitEncoding (finBitEncoding nC) eY) NB) (bgP : Program Y ℕ eY NB) (K : Fin nC)
    (y : Y) : (stripPieceProgram nb nC repB wP bgP).run (K, y) = [wP.run (K, y), bgP.run y + repB K] := by
  simp [stripPieceProgram]

/-- **The output class of the second arm** at a column and a class, its block starting at the index read by
`bgP`. -/
def outClsProgram {Y : Type} {eY : BitEncoding Y} (bgP : Program Y ℕ eY NB) :
    Program ((Fin nb × Fin nC) × Y) (List (List ℕ))
      (prodBitEncoding (prodBitEncoding (finBitEncoding nb) (finBitEncoding nC)) eY)
      (listBitEncoding (listBitEncoding NB)) :=
  singleProgram (singleProgram (addP (addP (addP (bgP.comp (projectSecond _ _)) (constant _ NB nb)) (constant _ NB (nb * nP)))
    ((ofFiniteDomain (prodBitEncoding (finBitEncoding nb) (finBitEncoding nC)) NB fun z => (z.1 : ℕ) * nC + z.2).comp
      (projectFirst _ _))))

/-- The output class program computes the class. -/
@[simp] theorem outClsProgram_run {Y : Type} {eY : BitEncoding Y} (bgP : Program Y ℕ eY NB) (x : Fin nb × Fin nC) (y : Y) :
    (outClsProgram nb nP nC bgP).run (x, y) = [[bgP.run y + nb + nb * nP + ((x.1 : ℕ) * nC + x.2)]] := by
  simp [outClsProgram]

/-- **The pieces of a tensor product of nodes** at a column: a direction `x.1` of the right arm at the column, in the
block starting at the index read by `bgP`, and a direction `x.2` of the left arm at the output left block of `x.1`, in
the block starting at the index read by `bfP`. -/
def tensPieceProgram {Y : Type} {eY : BitEncoding Y} (outLeftB : Fin nP → Fin nb)
    (colP : Program Y (Fin nb) eY (finBitEncoding nb)) (bfP bgP : Program Y ℕ eY NB) :
    Program ((Fin nP × Fin nP) × Y) (List ℕ)
      (prodBitEncoding (prodBitEncoding (finBitEncoding nP) (finBitEncoding nP)) eY) (listBitEncoding NB) :=
  consP (addP (addP (bgP.comp (projectSecond _ _)) (constant _ NB nb))
      ((ofFiniteDomain (prodBitEncoding (finBitEncoding nb) (finBitEncoding nP)) NB fun z => (z.1 : ℕ) * nP + z.2).comp
        ((colP.comp (projectSecond _ _)).fanout ((projectFirst _ _).comp (projectFirst _ _)))))
    (singleProgram (addP (addP (bfP.comp (projectSecond _ _)) (constant _ NB nb))
      ((ofFiniteDomain (prodBitEncoding (finBitEncoding nP) (finBitEncoding nP)) NB
        fun x => (outLeftB x.1 : ℕ) * nP + x.2).comp (projectFirst _ _))))

/-- The tensor piece program computes the piece. -/
@[simp] theorem tensPieceProgram_run {Y : Type} {eY : BitEncoding Y} (outLeftB : Fin nP → Fin nb)
    (colP : Program Y (Fin nb) eY (finBitEncoding nb)) (bfP bgP : Program Y ℕ eY NB) (x : Fin nP × Fin nP) (y : Y) :
    (tensPieceProgram nb nP outLeftB colP bfP bgP).run (x, y) =
      [bgP.run y + nb + ((colP.run y : ℕ) * nP + x.1), bfP.run y + nb + ((outLeftB x.1 : ℕ) * nP + x.2)] := by
  simp [tensPieceProgram]

/-- **The output classes of a tensor product** (`tensorOut`) at a column and a class, the blocks of the arms starting
at the indices read by `bfP` and `bgP`. -/
def tensOutProgram {Y : Type} {eY : BitEncoding Y} (repO : Fin nC → Fin nb) (bfP bgP : Program Y ℕ eY NB) :
    Program ((Fin nb × Fin nC) × Y) (List (List ℕ))
      (prodBitEncoding (prodBitEncoding (finBitEncoding nb) (finBitEncoding nC)) eY)
      (listBitEncoding (listBitEncoding NB)) :=
  let XB := prodBitEncoding (prodBitEncoding (finBitEncoding nb) (finBitEncoding nC)) eY
  let yP : Program (Fin nC × ((Fin nb × Fin nC) × Y)) Y (prodBitEncoding (finBitEncoding nC) XB) eY :=
    (projectSecond _ _).comp (projectSecond _ _)
  let xP : Program (Fin nC × ((Fin nb × Fin nC) × Y)) (Fin nb × Fin nC) (prodBitEncoding (finBitEncoding nC) XB)
      (prodBitEncoding (finBitEncoding nb) (finBitEncoding nC)) :=
    (projectFirst _ _).comp (projectSecond _ _)
  mapWithProgram (constant XB (listBitEncoding (finBitEncoding nC)) (List.finRange nC))
    (consP (addP (addP (addP (bgP.comp yP) (constant _ NB nb)) (constant _ NB (nb * nP)))
        ((ofFiniteDomain (prodBitEncoding (finBitEncoding nb) (finBitEncoding nC)) NB
          fun z => (z.1 : ℕ) * nC + z.2).comp (((projectFirst _ _).comp xP).fanout (projectFirst _ _))))
      (singleProgram (addP (addP (addP (bfP.comp yP) (constant _ NB nb)) (constant _ NB (nb * nP)))
        ((ofFiniteDomain (prodBitEncoding (finBitEncoding nC) (finBitEncoding nC)) NB
          fun z => (repO z.1 : ℕ) * nC + z.2).comp ((projectFirst _ _).fanout ((projectSecond _ _).comp xP))))))

/-- The tensor output program computes the output. -/
@[simp] theorem tensOutProgram_run {Y : Type} {eY : BitEncoding Y} (repO : Fin nC → Fin nb) (bfP bgP : Program Y ℕ eY NB)
    (x : Fin nb × Fin nC) (y : Y) :
    (tensOutProgram nb nP nC repO bfP bgP).run (x, y) = tensorOut nb nP nC repO (bfP.run y) (bgP.run y) x.1 x.2 := by
  simp [tensOutProgram, tensorOut]

/-- **The block copying the supports and the directions of the child of a word subdivision**, its block starting at
the index read by `bP`, with the output classes of a tensor product whose arms start at the indices read by `bfP`
and `bgP`. -/
def copyBlockProgram {Y : Type} {eY : BitEncoding Y} (repO : Fin nC → Fin nb) (bP bfP bgP : Program Y ℕ eY NB) :
    Program Y (FoldDefs r₀) eY (foldDefsBits r₀) :=
  unionsBlockProgram nb nP nC
    (singleProgram (singleProgram (addP (bP.comp (projectSecond _ _))
      ((ofFiniteDomain (finBitEncoding nb) NB fun col => (col : ℕ)).comp (projectFirst _ _)))))
    (singleProgram (singleProgram (addP (addP (bP.comp (projectSecond _ _)) (constant _ NB nb))
      ((ofFiniteDomain (prodBitEncoding (finBitEncoding nb) (finBitEncoding nP)) NB fun z => (z.1 : ℕ) * nP + z.2).comp
        (projectFirst _ _)))))
    (tensOutProgram nb nP nC repO bfP bgP)

/-- The copy block program computes the block. -/
theorem copyBlockProgram_run {Y : Type} {eY : BitEncoding Y} (repO : Fin nC → Fin nb) (bP bfP bgP : Program Y ℕ eY NB)
    (y : Y) :
    (copyBlockProgram (r₀ := r₀) nb nP nC repO bP bfP bgP).run y =
      unionsBlock nb nP nC (fun col => [[bP.run y + col]]) (fun col r => [[bP.run y + nb + (col * nP + r)]])
        (tensorOut nb nP nC repO (bfP.run y) (bgP.run y)) := by
  rw [copyBlockProgram, unionsBlockProgram_run]
  simp

/-- **The program of the blocks of the leaves of the nested fold** (`coreBlkL`) at a token and its site: by the code
of the kind of the node at the token, the unions of the fibres of the readings of a leaf coupon or a decoder leaf, the
word tables of an outer identity, and the empty block otherwise. -/
def coreBlkLP (Cp : CoreBlockProgs E eE H nb nP nC) :
    Program (E × (ℕ × ℕ × H × H)) (FoldDefs r₀) (prodBitEncoding eE (EvenProg.siteDBits H)) (foldDefsBits r₀) :=
  let eI := prodBitEncoding eE (EvenProg.siteDBits H)
  let eP : Program (E × (ℕ × ℕ × H × H)) E eI eE := projectFirst _ _
  let yP : Program (E × (ℕ × ℕ × H × H)) (ℕ × ℕ × H × H) eI (EvenProg.siteDBits H) := projectSecond _ _
  let kd : Program (E × (ℕ × ℕ × H × H)) ℕ eI NB := Cp.kindP.comp (eP.fanout ((projectFirst _ _).comp yP))
  let leafB : Program (E × (ℕ × ℕ × H × H)) (FoldDefs r₀) eI (foldDefsBits r₀) :=
    unionsBlockProgram nb nP nC (Cp.lSupP.comp (atColProgram eE nb eP yP)) (Cp.lDirP.comp (atColPairProgram eE nb nP eP yP))
      (Cp.lOutP.comp (atColPairProgram eE nb nC eP yP))
  let identB : Program (E × (ℕ × ℕ × H × H)) (FoldDefs r₀) eI (foldDefsBits r₀) :=
    unionsBlockProgram nb nP nC (constant _ _ []) (constant _ _ [])
      (singleProgram (singleProgram (Cp.idIdxP.comp (atColPairProgram eE nb nC eP yP))))
  ifProgram (isNatProgram kd (coreNodeKindCode .leaf)) leafB
    (ifProgram (isNatProgram kd (coreNodeKindCode .ident)) identB (constant _ _ (emptyBlock nb nP nC)))

/-- **The program of the blocks of the composites of the nested fold** (`coreBlkC`) at a token, its site and the
starts of the blocks of the arms: by the code of the kind of the node at the token, the unions at a fixed local map of
a local coupon followed by a node, the block of a word subdivision with its directions as fibres, and the empty block
otherwise. -/
def coreBlkCP (Cp : CoreBlockProgs E eE H nb nP nC) (repB : Fin nC → Fin nb) (dcode : Fin nP → Fin r₀) :
    Program (E × ((ℕ × ℕ × H × H) × (ℕ × ℕ))) (FoldDefs r₀)
      (prodBitEncoding eE (prodBitEncoding (EvenProg.siteDBits H) (prodBitEncoding NB NB))) (foldDefsBits r₀) :=
  let eI := prodBitEncoding eE (prodBitEncoding (EvenProg.siteDBits H) (prodBitEncoding NB NB))
  let eP : Program (E × ((ℕ × ℕ × H × H) × (ℕ × ℕ))) E eI eE := projectFirst _ _
  let yP : Program (E × ((ℕ × ℕ × H × H) × (ℕ × ℕ))) (ℕ × ℕ × H × H) eI (EvenProg.siteDBits H) :=
    (projectFirst _ _).comp (projectSecond _ _)
  let bgP : Program (E × ((ℕ × ℕ × H × H) × (ℕ × ℕ))) ℕ eI NB :=
    (projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond _ _))
  let yfP : Program (E × ((ℕ × ℕ × H × H) × (ℕ × ℕ))) ((ℕ × ℕ × H × H) × ℕ) eI
      (prodBitEncoding (EvenProg.siteDBits H) NB) :=
    yP.fanout ((projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _)))
  let kd : Program (E × ((ℕ × ℕ × H × H) × (ℕ × ℕ))) ℕ eI NB := Cp.kindP.comp (eP.fanout ((projectFirst _ _).comp yP))
  let localB : Program (E × ((ℕ × ℕ × H × H) × (ℕ × ℕ))) (FoldDefs r₀) eI (foldDefsBits r₀) :=
    unionsBlockProgram nb nP nC (mapWithProgram (Cp.locSupP.comp (atColProgram eE nb eP yfP))
        (locPieceProgram nb nP (projectFirst _ _) (bgP.comp (projectSecond _ _))))
      (mapWithProgram (Cp.locDirP.comp (atColPairProgram eE nb nP eP yfP))
        (locPieceProgram nb nP ((projectFirst _ _).comp (projectFirst _ _)) (bgP.comp (projectSecond _ _))))
      (outClsProgram nb nP nC bgP)
  let stripB : Program (E × ((ℕ × ℕ × H × H) × (ℕ × ℕ))) (FoldDefs r₀) eI (foldDefsBits r₀) :=
    fibresBlockProgram nb nP nC (addP bgP (constant _ NB (coreWidth nb nP nC)))
      (mapWithProgram (constant _ (listBitEncoding (finBitEncoding nC)) (List.finRange nC))
        (stripPieceProgram nb nC repB (Cp.wtIdxP.comp ((eP.comp ((projectSecond _ _).comp (projectSecond _ _))).fanout
          ((yP.comp ((projectSecond _ _).comp (projectSecond _ _))).fanout
            (((projectFirst _ _).comp (projectSecond _ _)).fanout (projectFirst _ _)))))
          (bgP.comp (projectSecond _ _))))
      (Cp.sLabP.comp (atColProgram eE nb eP yfP)) dcode (outClsProgram nb nP nC bgP)
  ifProgram (isNatProgram kd (coreNodeKindCode .local)) localB
    (ifProgram (isNatProgram kd (coreNodeKindCode .strip)) stripB (constant _ _ (emptyBlock nb nP nC)))

/-- **The program of the blocks of the tensor products of the nested fold** (`coreBlkT`) at a token, its site and the
starts of the blocks of the arms: by the code of the kind of the node at the token, the unions at a fixed local map of
a tensor product of nodes, the copies of the supports and directions of the child at the two tensor products inside a
word subdivision, all with the output classes of `tensorOut`, and the empty block otherwise. -/
def coreBlkTP (Cp : CoreBlockProgs E eE H nb nP nC) (outLeftB : Fin nP → Fin nb) (repO : Fin nC → Fin nb) :
    Program (E × ((ℕ × ℕ × H × H) × (ℕ × ℕ))) (FoldDefs r₀)
      (prodBitEncoding eE (prodBitEncoding (EvenProg.siteDBits H) (prodBitEncoding NB NB))) (foldDefsBits r₀) :=
  let eI := prodBitEncoding eE (prodBitEncoding (EvenProg.siteDBits H) (prodBitEncoding NB NB))
  let eP : Program (E × ((ℕ × ℕ × H × H) × (ℕ × ℕ))) E eI eE := projectFirst _ _
  let yP : Program (E × ((ℕ × ℕ × H × H) × (ℕ × ℕ))) (ℕ × ℕ × H × H) eI (EvenProg.siteDBits H) :=
    (projectFirst _ _).comp (projectSecond _ _)
  let bfP : Program (E × ((ℕ × ℕ × H × H) × (ℕ × ℕ))) ℕ eI NB :=
    (projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _))
  let bgP : Program (E × ((ℕ × ℕ × H × H) × (ℕ × ℕ))) ℕ eI NB :=
    (projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond _ _))
  let kd : Program (E × ((ℕ × ℕ × H × H) × (ℕ × ℕ))) ℕ eI NB := Cp.kindP.comp (eP.fanout ((projectFirst _ _).comp yP))
  let tensorB : Program (E × ((ℕ × ℕ × H × H) × (ℕ × ℕ))) (FoldDefs r₀) eI (foldDefsBits r₀) :=
    unionsBlockProgram nb nP nC
      (mapWithProgram (Cp.tensPairsP.comp ((eP.comp (projectSecond _ _)).fanout (yP.comp (projectSecond _ _))))
        (tensPieceProgram nb nP outLeftB (projectFirst _ _) (bfP.comp (projectSecond _ _)) (bgP.comp (projectSecond _ _))))
      (mapWithProgram (Cp.tensDirP.comp ((eP.comp (projectSecond _ _)).fanout ((yP.comp (projectSecond _ _)).fanout
          ((projectSecond _ _).comp (projectFirst _ _)))))
        (tensPieceProgram nb nP outLeftB ((projectFirst _ _).comp (projectFirst _ _)) (bfP.comp (projectSecond _ _))
          (bgP.comp (projectSecond _ _))))
      (tensOutProgram nb nP nC repO bfP bgP)
  ifProgram (isNatProgram kd (coreNodeKindCode .tensor)) tensorB
    (ifProgram (isNatProgram kd (coreNodeKindCode .outer)) (copyBlockProgram nb nP nC repO bgP bfP bgP)
      (ifProgram (isNatProgram kd (coreNodeKindCode .inner)) (copyBlockProgram nb nP nC repO bfP bfP bgP)
        (constant _ _ (emptyBlock nb nP nC))))

end CoreBlocks

section CoreBlockRuns

variable {E : Type} (eE : BitEncoding E) {H : Type} [Fintype H] (nb nP nC : ℕ) {r₀ : ℕ} {n : ℕ}
  {S : CouponSignature n} (Cp : CoreBlockProgs E eE H nb nP nC) (localL stripL leafL : ℕ → Bool)

/-- **The program of the blocks of the leaves gives the blocks `coreBlkL`** at a token whose kind code is that of a
node `c` and whose data are those of `c` at the token. -/
theorem coreBlkLP_run (lSup : CExpr S → ℕ → ℕ → H → H → Fin nb → List (List ℕ))
    (lDir : CExpr S → ℕ → ℕ → H → H → Fin nb → Fin nP → List (List ℕ))
    (lOut : CExpr S → ℕ → ℕ → H → H → Fin nb → Fin nC → List (List ℕ))
    (idIdx : CExpr S → ℕ → H → H → Fin nb → Fin nC → ℕ) (e : E) (t off : ℕ) (ρ σ : H) (c : CExpr S)
    (hk : Cp.kindP.run (e, t) = coreNodeKindCode (coreKind localL stripL leafL c))
    (hS : coreKind localL stripL leafL c = .leaf → ∀ col,
      Cp.lSupP.run (e, ((t, off, ρ, σ), col)) = lSup c t off ρ σ col)
    (hD : coreKind localL stripL leafL c = .leaf → ∀ col r,
      Cp.lDirP.run (e, ((t, off, ρ, σ), (col, r))) = lDir c t off ρ σ col r)
    (hO : coreKind localL stripL leafL c = .leaf → ∀ col K,
      Cp.lOutP.run (e, ((t, off, ρ, σ), (col, K))) = lOut c t off ρ σ col K)
    (hI : coreKind localL stripL leafL c = .ident → ∀ col K,
      Cp.idIdxP.run (e, ((t, off, ρ, σ), (col, K))) = idIdx c off ρ σ col K) :
    (coreBlkLP (r₀ := r₀) eE nb nP nC Cp).run (e, (t, off, ρ, σ)) =
      coreBlkL localL stripL leafL nb nP nC lSup lDir lOut idIdx c t off ρ σ := by
  unfold coreBlkL
  simp only [coreBlkLP, ifProgram_run, isNatProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, hk]
  cases h : coreKind localL stripL leafL c with
  | leaf => simp [coreNodeKindCode, unionsBlockProgram_run, hS h, hD h, hO h]
  | ident => simp [coreNodeKindCode, unionsBlockProgram_run, hI h]
  | _ => simp [coreNodeKindCode]

/-- **The program of the blocks of the composites gives the blocks `coreBlkC`** at a token whose kind code is that of
a node `c` and whose data are those of `c`, at the start of the block of the first arm. -/
theorem coreBlkCP_run (repB : Fin nC → Fin nb) (dcode : Fin nP → Fin r₀)
    (locSup : CExpr S → ℕ → H → H → ℕ → Fin nb → List (ℕ × Fin nP))
    (locDir : CExpr S → ℕ → H → H → ℕ → Fin nb → Fin nP → List (ℕ × Fin nP))
    (wtIdx : CExpr S → ℕ → H → H → Fin nb → Fin nC → ℕ) (sLab : CExpr S → ℕ → H → H → ℕ → Fin nb → ℕ)
    (e : E) (t off : ℕ) (ρ σ : H) (bf bg : ℕ) (c : CExpr S)
    (hk : Cp.kindP.run (e, t) = coreNodeKindCode (coreKind localL stripL leafL c))
    (hLS : coreKind localL stripL leafL c = .local → ∀ col,
      Cp.locSupP.run (e, (((t, off, ρ, σ), bf), col)) = locSup c off ρ σ bf col)
    (hLD : coreKind localL stripL leafL c = .local → ∀ col r,
      Cp.locDirP.run (e, (((t, off, ρ, σ), bf), (col, r))) = locDir c off ρ σ bf col r)
    (hSI : coreKind localL stripL leafL c = .strip → ∀ col K,
      Cp.wtIdxP.run (e, ((t, off, ρ, σ), (col, K))) = wtIdx c off ρ σ col K)
    (hSL : coreKind localL stripL leafL c = .strip → ∀ col,
      Cp.sLabP.run (e, (((t, off, ρ, σ), bf), col)) = sLab c off ρ σ bf col) :
    (coreBlkCP eE nb nP nC Cp repB dcode).run (e, ((t, off, ρ, σ), (bf, bg))) =
      coreBlkC localL stripL leafL nb nP nC locSup locDir wtIdx repB sLab dcode c off ρ σ bf bg := by
  unfold coreBlkC
  simp only [coreBlkCP, ifProgram_run, isNatProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, hk]
  cases h : coreKind localL stripL leafL c with
  | «local» => simp [coreNodeKindCode, unionsBlockProgram_run, hLS h, hLD h]
  | strip => simp [coreNodeKindCode, fibresBlockProgram_run, hSI h, hSL h]
  | _ => simp [coreNodeKindCode]

/-- **The program of the blocks of the tensor products gives the blocks `coreBlkT`** at a token whose kind code is
that of a node `c`. -/
theorem coreBlkTP_run (tensPairs : CExpr S → ℕ → H → H → List (Fin nP × Fin nP))
    (tensDir : CExpr S → ℕ → H → H → Fin nP → List (Fin nP × Fin nP)) (outLeftB : Fin nP → Fin nb)
    (repO : Fin nC → Fin nb) (e : E) (t off : ℕ) (ρ σ : H) (bf bg : ℕ) (c : CExpr S)
    (hk : Cp.kindP.run (e, t) = coreNodeKindCode (coreKind localL stripL leafL c))
    (hTP : coreKind localL stripL leafL c = .tensor →
      Cp.tensPairsP.run (e, (t, off, ρ, σ)) = tensPairs c off ρ σ)
    (hTD : coreKind localL stripL leafL c = .tensor → ∀ r,
      Cp.tensDirP.run (e, ((t, off, ρ, σ), r)) = tensDir c off ρ σ r) :
    (coreBlkTP (r₀ := r₀) eE nb nP nC Cp outLeftB repO).run (e, ((t, off, ρ, σ), (bf, bg))) =
      coreBlkT localL stripL leafL nb nP nC tensPairs tensDir outLeftB repO c off ρ σ bf bg := by
  unfold coreBlkT
  simp only [coreBlkTP, ifProgram_run, isNatProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, hk]
  cases h : coreKind localL stripL leafL c with
  | tensor => simp [coreNodeKindCode, unionsBlockProgram_run, hTP h, hTD h]
  | outer => simp [coreNodeKindCode, copyBlockProgram_run]
  | inner => simp [coreNodeKindCode, copyBlockProgram_run]
  | _ => simp [coreNodeKindCode]

end CoreBlockRuns

/-! ## The program of the segment of the nested fold of a core -/

section CoreSegment

variable {H : Type} [Group H] [Fintype H] {E A : Type} (eE : BitEncoding E) (eA : BitEncoding A)
  (toksP : Program E (List A) eE (listBitEncoding eA))
  (tagP startP offP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
  (islP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB)
  (inPtP outPtP : Program (E × ℕ) H (prodBitEncoding eE NB) (liftBits H)) (nb nP nC : ℕ) {r₀ : ℕ}
  (Cp : CoreBlockProgs E eE H nb nP nC) (repB : Fin nC → Fin nb) (dcode : Fin nP → Fin r₀)
  (outLeftB : Fin nP → Fin nb) (repO : Fin nC → Fin nb)

/-- **The program of the segment of the nested fold of an island core** (Lemmas 14.36 and 14.37): the definitions over
the segment of the tokens of the enlarged root (`segDefsP`), every block of the
width `coreWidth`, with the programs of the blocks `coreBlkC`, `coreBlkT` and `coreBlkL`. -/
def coreSegP : Program ((E × ℕ × ℕ) × (H × H) × ℕ) (FoldDefs r₀) (segDefsInBits eE H) (foldDefsBits r₀) :=
  segDefsP eE eA toksP tagP startP offP islP inPtP outPtP (coreWidth nb nP nC) (coreBlkCP eE nb nP nC Cp repB dcode)
    (coreBlkTP eE nb nP nC Cp outLeftB repO) (coreBlkLP eE nb nP nC Cp)

/-- **The program of the segment of a core gives the definitions of its nested fold** (Lemmas 14.36 and 14.37): for the
enlarged root `U` whose `m` tokens are those of the environment from the token `a`, with the data
of its nodes at their root tokens for the walk of the nested fold (`SegTokens`, the block test `isLeafC leafL`) and
programs reading the kinds and the data of its nodes (`CoreBlockProgs.Spec`), the program at the site `(ρ, σ)` and the
index `base` gives `siteDefs` over `U` with the blocks `coreBlkC`, `coreBlkT` and `coreBlkL`, the tokens of `U`
starting at `a` (so the leaf blocks are read at the root tokens of the leaves in the environment), at the offset of the
word nodes at the first token of `U`. -/
theorem coreSegP_run {n : ℕ} {S : CouponSignature n} (inProgram outP : CExpr S → H) (carries : Fin S.coupons → Bool)
    (localL stripL leafL : ℕ → Bool) (lSup : CExpr S → ℕ → ℕ → H → H → Fin nb → List (List ℕ))
    (lDir : CExpr S → ℕ → ℕ → H → H → Fin nb → Fin nP → List (List ℕ))
    (lOut : CExpr S → ℕ → ℕ → H → H → Fin nb → Fin nC → List (List ℕ))
    (idIdx : CExpr S → ℕ → H → H → Fin nb → Fin nC → ℕ) (locSup : CExpr S → ℕ → H → H → ℕ → Fin nb → List (ℕ × Fin nP))
    (locDir : CExpr S → ℕ → H → H → ℕ → Fin nb → Fin nP → List (ℕ × Fin nP))
    (wtIdx : CExpr S → ℕ → H → H → Fin nb → Fin nC → ℕ) (sLab : CExpr S → ℕ → H → H → ℕ → Fin nb → ℕ)
    (tensPairs : CExpr S → ℕ → H → H → List (Fin nP × Fin nP))
    (tensDir : CExpr S → ℕ → H → H → Fin nP → List (Fin nP × Fin nP))
    (e : E) (a m w : ℕ) (U : CExpr S) (ρ σ : H) (base : ℕ) (hm : m = U.tokens.length)
    (hlen : a + m ≤ (toksP.run e).length)
    (Ht : SegTokens tagP startP offP islP inPtP outPtP inProgram outP carries (isLeafC leafL) e U a w)
    (Hd : Cp.Spec offP localL stripL leafL lSup lDir lOut idIdx locSup locDir wtIdx sLab tensPairs tensDir e U a w) :
    (coreSegP eE eA toksP tagP startP offP islP inPtP outPtP nb nP nC Cp repB dcode outLeftB repO).run
        ((e, a, m), (ρ, σ), base) =
      siteDefs (coreWidth nb nP nC) inProgram outP carries (isLeafC leafL)
        (coreBlkC localL stripL leafL nb nP nC locSup locDir wtIdx repB sLab dcode)
        (coreBlkT localL stripL leafL nb nP nC tensPairs tensDir outLeftB repO)
        (coreBlkL localL stripL leafL nb nP nC lSup lDir lOut idIdx) U a (offP.run (e, a)) ρ σ base := by
  rw [coreSegP, segDefsP_run eE eA toksP tagP startP offP islP inPtP outPtP (coreWidth nb nP nC)
    (coreBlkCP eE nb nP nC Cp repB dcode) (coreBlkTP eE nb nP nC Cp outLeftB repO)
    (coreBlkLP eE nb nP nC Cp) inProgram outP carries (isLeafC leafL)
    (coreBlkC localL stripL leafL nb nP nC locSup locDir wtIdx repB sLab dcode)
    (coreBlkT localL stripL leafL nb nP nC tensPairs tensDir outLeftB repO)
    (coreBlkL localL stripL leafL nb nP nC lSup lDir lOut idIdx) e a m w U ρ σ base hm hlen Ht
    (fun f g q v hs ρ' σ' bf bg => coreBlkCP_run eE nb nP nC Cp localL stripL leafL repB dcode locSup locDir wtIdx
      sLab e _ _ ρ' σ' bf bg _ (Hd.kind _ _ _ hs) (fun hc => Hd.localSup _ _ _ hs hc ρ' σ' bf)
      (fun hc => Hd.localDir _ _ _ hs hc ρ' σ' bf) (fun hc => Hd.stripIdx _ _ _ hs hc ρ' σ')
      (fun hc => Hd.stripLab _ _ _ hs hc ρ' σ' bf))
    (fun f g q v hs ρ' σ' bf bg => coreBlkTP_run eE nb nP nC Cp localL stripL leafL tensPairs tensDir outLeftB repO e
      _ _ ρ' σ' bf bg _ (Hd.kind _ _ _ hs) (fun hc => Hd.tensP _ _ _ hs hc ρ' σ')
      (fun hc => Hd.tensD _ _ _ hs hc ρ' σ'))
    (fun s q v hs _ ρ' σ' => coreBlkLP_run eE nb nP nC Cp localL stripL leafL lSup lDir lOut idIdx e _ _ ρ' σ' s
      (Hd.kind _ _ _ hs) (fun hc => Hd.leafSup _ _ _ hs hc ρ' σ') (fun hc => Hd.leafDir _ _ _ hs hc ρ' σ')
      (fun hc => Hd.leafOut _ _ _ hs hc ρ' σ') (fun hc => Hd.identIdx _ _ _ hs hc ρ' σ'))
    (length_coreBlkC localL stripL leafL nb nP nC locSup locDir wtIdx repB sLab dcode)
    (length_coreBlkT localL stripL leafL nb nP nC tensPairs tensDir outLeftB repO)
    (length_coreBlkL localL stripL leafL nb nP nC lSup lDir lOut idIdx)]

/-- **The program of the length of the segment of the nested fold of a core**: the width `coreWidth` times the number
of the tokens of the segment with a site (`segLenProgram`). -/
def coreSegLenProgram : Program (E × ℕ × ℕ) ℕ (EvenProg.segEnvBits eE) NB :=
  segLenProgram eE eA toksP tagP startP islP inPtP outPtP (coreWidth nb nP nC)

/-- **The program of the length of the segment of a core** gives the width times the number of the visits of the
evaluator in the enlarged root. -/
theorem coreSegLenProgram_run {n : ℕ} {S : CouponSignature n} (inProgram outP : CExpr S → H) (carries : Fin S.coupons → Bool)
    (leafL : ℕ → Bool) (e : E) (a m w : ℕ) (U : CExpr S) (hm : m = U.tokens.length)
    (hlen : a + m ≤ (toksP.run e).length)
    (Ht : SegTokens tagP startP offP islP inPtP outPtP inProgram outP carries (isLeafC leafL) e U a w) :
    (coreSegLenProgram eE eA toksP tagP startP islP inPtP outPtP nb nP nC).run (e, a, m) =
      coreWidth nb nP nC * evalVisits carries (isLeafC leafL) U :=
  segLenProgram_run eE eA toksP tagP startP offP islP inPtP outPtP (coreWidth nb nP nC) inProgram outP carries (isLeafC leafL) e a
    m w U hm hlen Ht

end CoreSegment

end SymPlGH.Evaluation.Odd.Record
