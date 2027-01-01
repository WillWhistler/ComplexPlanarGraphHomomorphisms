module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreBlockKeyed
public import SymPlGH.Evaluation.Odd.Record.Core.CoreSegTokOfBlock
public import SymPlGH.Evaluation.Odd.Record.Core.CoreSegLookup

/-!
# The programs of the data of the blocks of the nested folds of the visited cores

Lemma 14.36 (the nested fold of an island core; the supports are computed from the leaves to the root,
in polynomial time).

The programs of the data at a site and a core give the programs of the data of the blocks of the nested folds
(`coreBlockProgsOf`), the core of a token read as the root token and the right lift of the first token with a site
at or after it (`coreTokProgram`, `coreLiftProgram`), and the token of a composite read off the block of its first arm among the
segments of the visited cores (`tokOfBlockGP`). They read their data at every subterm (`coreBlockProgsOf_spec`). At the
segment of a visited core the definitions of its nested fold at these data are its definitions at any data agreeing
with the programs at the root tokens of the called nodes and at the core (`coreBlockProgsOf_reached`): the calls lie
in the tokens of the enlarged root (`siteCall_range`), whose core is the visited core, and the block of the first arm
of a called composite reads its root token.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct (CExpr liftBits liftPairBits)
open SymPlGH.Record.Direct.CompileProg (NB BB)
open SymPlGH.Evaluation.Summation (FoldDefs)
open EvenProg (SubAt rootAt tokens_length_comp tokens_length_tensor tokens_length_pos)

/-! ## The calls lie in the tokens of the subterm -/

section Range

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] (W : ℕ) (inProgram outP : CExpr S → H)
  (carries : Fin S.coupons → Bool) (island : CExpr S → Bool)

/-- **The called nodes lie in the tokens of the subterm.** -/
theorem siteCall_range {c : CExpr S} {q off : ℕ} {ρ s : H} {st : ℕ} {c' : CExpr S} {q' off' : ℕ} {ρ' s' : H}
    {st' : ℕ} (h : SiteCall W inProgram outP carries island c q off ρ s st c' q' off' ρ' s' st') :
    q ≤ q' ∧ q' + c'.tokens.length ≤ q + c.tokens.length := by
  induction h with
  | root => exact ⟨le_refl _, le_refl _⟩
  | @compL f g _ _ _ _ _ _ _ ih =>
      have := tokens_length_comp f g
      omega
  | @compR f g _ _ _ _ _ _ _ ih =>
      have := tokens_length_comp f g
      omega
  | @tens_l f g _ _ _ _ _ _ ih =>
      have := tokens_length_tensor f g
      omega
  | @tens_r f g _ _ _ _ _ _ ih =>
      have := tokens_length_tensor f g
      omega

/-- **The root token of a called node lies in the tokens of the subterm.** -/
theorem siteCall_root {c : CExpr S} {q off : ℕ} {ρ s : H} {st : ℕ} {c' : CExpr S} {q' off' : ℕ} {ρ' s' : H}
    {st' : ℕ} (h : SiteCall W inProgram outP carries island c q off ρ s st c' q' off' ρ' s' st') :
    q ≤ rootAt q' c' ∧ rootAt q' c' < q + c.tokens.length := by
  have := siteCall_range W inProgram outP carries island h
  have := tokens_length_pos c'
  simp only [rootAt]
  omega

end Range

/-! ## The token of an offset of the word nodes -/

section Offsets

variable {E A : Type} (eE : BitEncoding E) (eA : BitEncoding A) (toksP : Program E (List A) eE (listBitEncoding eA))
  (offP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB) (wordTP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB)

/-- **The first word token at an offset of the word nodes, as a program** (`0` when there is none): the first token of
the outer identity or of the word subdivision at the offset. -/
def tokOfOffProgram : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB :=
  let I := prodBitEncoding NB (prodBitEncoding eE NB)
  let pP : Program (ℕ × (E × ℕ)) ℕ I NB := projectFirst _ _
  let eP : Program (ℕ × (E × ℕ)) E I eE := (projectFirst _ _).comp (projectSecond _ _)
  let oP : Program (ℕ × (E × ℕ)) ℕ I NB := (projectSecond _ _).comp (projectSecond _ _)
  EvenProg.getDP (constant _ NB 0) (SymPlGH.Record.Direct.CoreProg.flatMapWithProgram
    ((EvenProg.rangeOfProgram eA).comp (toksP.comp (projectFirst _ _)))
    (SymPlGH.Record.Direct.CompileProg.ifProgram (EvenProg.andBP (wordTP.comp (eP.fanout pP))
        (equal.comp ((offP.comp (eP.fanout pP)).fanout oP)))
      (EvenProg.singleProgram pP) (constant _ _ []))) 0

/-- **The program reads the first token of a node starting with a word token off its offset**, when the offsets grow
strictly after every word token. -/
theorem tokOfOffProgram_eq (e : E) {q : ℕ} (hq : q < (toksP.run e).length) (hw : wordTP.run (e, q) = true)
    (hmono : ∀ p, p < q → wordTP.run (e, p) = true → offP.run (e, p) < offP.run (e, q)) :
    (tokOfOffProgram eE eA toksP offP wordTP).run (e, offP.run (e, q)) = q := by
  simp only [tokOfOffProgram, EvenProg.getDP_run, constant_run, SymPlGH.Record.Direct.CoreProg.flatMapWithProgram_run,
    Program.comp_run, projectFirst_run, EvenProg.rangeOfProgram_run]
  have h : ((List.range (toksP.run e).length).flatMap fun p =>
      (SymPlGH.Record.Direct.CompileProg.ifProgram (EvenProg.andBP (wordTP.comp
        (((projectFirst _ _).comp (projectSecond _ _)).fanout (projectFirst _ _)))
        (equal.comp ((offP.comp (((projectFirst _ _).comp (projectSecond _ _)).fanout (projectFirst _ _))).fanout
          ((projectSecond _ _).comp (projectSecond _ _)))))
        (EvenProg.singleProgram (projectFirst _ _)) (constant _ (listBitEncoding NB) [])).run (p, (e, offP.run (e, q)))) =
      (List.range (toksP.run e).length).filter fun p =>
        wordTP.run (e, p) && decide (offP.run (e, p) = offP.run (e, q)) := by
    rw [← flatMap_ite_singleton]
    refine List.flatMap_congr fun p _ => ?_
    simp only [SymPlGH.Record.Direct.CompileProg.ifProgram_run, EvenProg.andBP_run, Program.comp_run,
      Program.fanout_run, projectFirst_run, projectSecond_run, equal_run, EvenProg.singleProgram_run, constant_run]
  rw [h]
  refine filter_range_getD _ hq (by simp [hw]) fun p hp => ?_
  by_cases hwp : wordTP.run (e, p) = true
  · have := hmono p hp hwp
    simp [hwp, Nat.ne_of_lt this]
  · simp [hwp]

end Offsets

/-! ## The offsets of the calls -/

section CallOffsets

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] (W : ℕ) (inProgram outP : CExpr S → H)
  (carries : Fin S.coupons → Bool) (island : CExpr S → Bool)

/-- **The called nodes are subterms, at the offsets of their first tokens**, when the offsets grow by the word nodes
of the first arms. -/
theorem siteCall_off {U : CExpr S} {a w : ℕ} (offFn : ℕ → ℕ)
    (hoffC : ∀ f g q v, SubAt U a w (.comp f g) q v → offFn (q + f.tokens.length) = offFn q + nWord f)
    (hoffT : ∀ f g q v, SubAt U a w (.tensor f g) q v → offFn (q + f.tokens.length) = offFn q + nWord f)
    {ρ s : H} {st : ℕ} {c' : CExpr S} {q' off' : ℕ} {ρ' s' : H} {st' : ℕ}
    (h : SiteCall W inProgram outP carries island U a (offFn a) ρ s st c' q' off' ρ' s' st') :
    (∃ v', SubAt U a w c' q' v') ∧ off' = offFn q' := by
  induction h with
  | root => exact ⟨⟨w, .refl⟩, rfl⟩
  | compL _ _ ih =>
      obtain ⟨⟨v', hv⟩, ho⟩ := ih
      exact ⟨⟨v', .compL hv⟩, ho⟩
  | @compR f g q₁ off₁ ρ₁ s₁ st₁ _ _ ih =>
      obtain ⟨⟨v', hv⟩, ho⟩ := ih
      exact ⟨⟨_, .compR hv⟩, by rw [ho, hoffC f g q₁ v' hv]⟩
  | tens_l _ ih =>
      obtain ⟨⟨v', hv⟩, ho⟩ := ih
      exact ⟨⟨v', .tens_l hv⟩, ho⟩
  | @tens_r f g q₁ off₁ ρ₁ s₁ st₁ _ ih =>
      obtain ⟨⟨v', hv⟩, ho⟩ := ih
      exact ⟨⟨_, .tens_r hv⟩, by rw [ho, hoffT f g q₁ v' hv]⟩

end CallOffsets

/-! ## The programs of the data of the blocks -/

section Programs

variable {H : Type} [Group H] [Fintype H] {E A : Type} (eE : BitEncoding E) (eA : BitEncoding A)
  (toksP : Program E (List A) eE (listBitEncoding eA))
  (tagP startP offP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
  (islP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB)
  (inPtP outPtP : Program (E × ℕ) H (prodBitEncoding eE NB) (liftBits H))
  (coreP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB) (ρ₀ σ₀ : H)
  (islCP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB) (nb nP nC : ℕ)
  (Kp : CoreKeyedProgs eE H nb nP nC) (kindP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
  (β₀P : Program E ℕ eE NB) (wordTP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB)

/-- **The programs of the data of the blocks of the nested folds of the visited cores** (Lemma 14.36): the programs
of the data at a site and a core, at the core holding the token (`coreTokProgram`, `coreLiftProgram`) and, at a local coupon or a
word subdivision, at the token of the composite whose first arm has the block (`tokOfBlockGP` from the index read by
`β₀P`), and, for the word tables, at the word token of the offset (`tokOfOffProgram`). -/
def coreBlockProgsOf : CoreBlockProgs E eE H nb nP nC :=
  Kp.toBlockProgs kindP (coreTokProgram eE eA toksP tagP startP islP inPtP outPtP ρ₀ σ₀)
    (coreLiftProgram eE eA toksP tagP startP islP inPtP outPtP ρ₀ σ₀)
    (tokOfBlockGP eE eA toksP tagP startP offP islP inPtP outPtP coreP ρ₀ σ₀ islCP nb nP nC β₀P)
    (tokOfOffProgram eE eA toksP offP wordTP)

/-- **The programs of the data read the data at the core of the tokens** at every subterm of a subterm `U` placed at
the tokens from `a` (`CoreKeyedProgs.toBlockProgs_spec`). -/
theorem coreBlockProgsOf_spec {n : ℕ} {S : CouponSignature n} (e : E) (localL stripL leafL : ℕ → Bool)
    (tensPairs : CExpr S → ℕ → H → H → List (Fin nP × Fin nP))
    (tensDir : CExpr S → ℕ → H → H → Fin nP → List (Fin nP × Fin nP)) (U : CExpr S) (a w : ℕ)
    (hkind : ∀ s q v, SubAt U a w s q v →
      kindP.run (e, rootAt q s) = coreNodeKindCode (coreKind localL stripL leafL s))
    (htP : ∀ s q v, SubAt U a w s q v → coreKind localL stripL leafL s = .tensor → ∀ (ρ σ : H),
      Kp.tensPairsK.run (e, (rootAt q s, offP.run (e, q), ρ, σ)) = tensPairs s (offP.run (e, q)) ρ σ)
    (htD : ∀ s q v, SubAt U a w s q v → coreKind localL stripL leafL s = .tensor → ∀ (ρ σ : H) r,
      Kp.tensDirK.run (e, ((rootAt q s, offP.run (e, q), ρ, σ), r)) = tensDir s (offP.run (e, q)) ρ σ r) :
    (coreBlockProgsOf eE eA toksP tagP startP offP islP inPtP outPtP coreP ρ₀ σ₀ islCP nb nP nC Kp kindP β₀P
      wordTP).Spec offP
      localL stripL leafL
      (Kp.lSupG (coreTokProgram eE eA toksP tagP startP islP inPtP outPtP ρ₀ σ₀)
        (coreLiftProgram eE eA toksP tagP startP islP inPtP outPtP ρ₀ σ₀) e)
      (Kp.lDirG (coreTokProgram eE eA toksP tagP startP islP inPtP outPtP ρ₀ σ₀)
        (coreLiftProgram eE eA toksP tagP startP islP inPtP outPtP ρ₀ σ₀) e)
      (Kp.lOutG (coreTokProgram eE eA toksP tagP startP islP inPtP outPtP ρ₀ σ₀)
        (coreLiftProgram eE eA toksP tagP startP islP inPtP outPtP ρ₀ σ₀) e)
      (Kp.idIdxG (coreTokProgram eE eA toksP tagP startP islP inPtP outPtP ρ₀ σ₀) (coreLiftProgram eE eA toksP tagP startP islP
          inPtP outPtP ρ₀ σ₀)
        (tokOfOffProgram eE eA toksP offP wordTP) e)
      (Kp.locSupG (coreTokProgram eE eA toksP tagP startP islP inPtP outPtP ρ₀ σ₀)
        (coreLiftProgram eE eA toksP tagP startP islP inPtP outPtP ρ₀ σ₀)
        (tokOfBlockGP eE eA toksP tagP startP offP islP inPtP outPtP coreP ρ₀ σ₀ islCP nb nP nC β₀P) e)
      (Kp.locDirG (coreTokProgram eE eA toksP tagP startP islP inPtP outPtP ρ₀ σ₀)
        (coreLiftProgram eE eA toksP tagP startP islP inPtP outPtP ρ₀ σ₀)
        (tokOfBlockGP eE eA toksP tagP startP offP islP inPtP outPtP coreP ρ₀ σ₀ islCP nb nP nC β₀P) e)
      (Kp.wtIdxG (coreTokProgram eE eA toksP tagP startP islP inPtP outPtP ρ₀ σ₀) (coreLiftProgram eE eA toksP tagP startP islP
          inPtP outPtP ρ₀ σ₀)
        (tokOfOffProgram eE eA toksP offP wordTP) e)
      (Kp.sLabG (coreTokProgram eE eA toksP tagP startP islP inPtP outPtP ρ₀ σ₀)
        (coreLiftProgram eE eA toksP tagP startP islP inPtP outPtP ρ₀ σ₀)
        (tokOfBlockGP eE eA toksP tagP startP offP islP inPtP outPtP coreP ρ₀ σ₀ islCP nb nP nC β₀P) e)
      tensPairs tensDir e U a w :=
  Kp.toBlockProgs_spec kindP _ _ _ _ e offP localL stripL leafL tensPairs tensDir U a w hkind htP htD

/-- **At the segment of a visited core the definitions of its nested fold at the data of the programs are its
definitions at data agreeing with the programs at the called nodes** (Lemma 14.36): at the core `i` of the walk
from `(ρ₀, σ₀)`, its segment placed at `placeBase … i` from the index read by `β₀P`, read from the first token of its
enlarged root at an offset and a site, when the programs of the data at the root token of every called leaf, local
coupon and word subdivision and at the core (its root token and the right lift of its site) give the data `lSup₂`, …,
the word tables `idIdx₂`, `wtIdx₂` are those of the programs, and the blocks of the tensor products are read by the
same pairs of directions. -/
theorem coreBlockProgsOf_reached {n : ℕ} {S : CouponSignature n} (inProgram outP : CExpr S → H)
    (carries : Fin S.coupons → Bool) (island : CExpr S → Bool) (localL stripL leafL : ℕ → Bool) {r₀ : ℕ}
    (repB : Fin nC → Fin nb) (dcode : Fin nP → Fin r₀) (outLeftB : Fin nP → Fin nb) (repO : Fin nC → Fin nb)
    (tensPairs : CExpr S → ℕ → H → H → List (Fin nP × Fin nP))
    (tensDir : CExpr S → ℕ → H → H → Fin nP → List (Fin nP × Fin nP)) (e : E) (c : CExpr S)
    (hW : 1 ≤ coreWidth nb nP nC) (hlen : (toksP.run e).length = c.tokens.length)
    (Ht : SegTokens tagP startP offP islP inPtP outPtP inProgram outP carries island e c 0 0)
    (hcore : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → coreP.run (e, rootAt q (.comp f g)) = island (.comp f g))
    (htok : ∀ cl U q v, SubAt c 0 0 (.comp cl U) q v → island (.comp cl U) = true →
      SegTokens tagP startP offP islCP inPtP outPtP inProgram outP carries (isLeafC leafL) e U (q + cl.tokens.length)
        (v + nVars cl)) (i : ℕ) (hi : i < (visitedCores inProgram outP carries island c ρ₀ σ₀).length) (ρ s : H)
    (lSup₂ : CExpr S → ℕ → ℕ → H → H → Fin nb → List (List ℕ))
    (lDir₂ : CExpr S → ℕ → ℕ → H → H → Fin nb → Fin nP → List (List ℕ))
    (lOut₂ : CExpr S → ℕ → ℕ → H → H → Fin nb → Fin nC → List (List ℕ))
    (locSup₂ : CExpr S → ℕ → H → H → ℕ → Fin nb → List (ℕ × Fin nP))
    (locDir₂ : CExpr S → ℕ → H → H → ℕ → Fin nb → Fin nP → List (ℕ × Fin nP))
    (sLab₂ : CExpr S → ℕ → H → H → ℕ → Fin nb → ℕ) (idIdx₂ wtIdx₂ : CExpr S → ℕ → H → H → Fin nb → Fin nC → ℕ)
    (hmono : ∀ p q, p < q → wordTP.run (e, p) = true → offP.run (e, p) < offP.run (e, q))
    (hident : ∀ c' q' off' ρ' s' st', SiteCall (coreWidth nb nP nC) inProgram outP carries (isLeafC leafL)
      ((visitedCores inProgram outP carries island c ρ₀ σ₀)[i]).2.1 ((visitedCores inProgram outP carries island c ρ₀ σ₀)[i]).2.2.1
      (offP.run (e, ((visitedCores inProgram outP carries island c ρ₀ σ₀)[i]).2.2.1)) ρ s
      (placeBase (coreSegLen carries (coreWidth nb nP nC) (isLeafC leafL))
        (visitedCores inProgram outP carries island c ρ₀ σ₀) (β₀P.run e) i) c' q' off' ρ' s' st' →
      coreKind localL stripL leafL c' = .ident → wordTP.run (e, q') = true ∧
      ∀ col K, Kp.idIdxK.run (e, (((q', off', ρ', s'), (((visitedCores inProgram outP carries island c ρ₀ σ₀)[i]).1,
          ((visitedCores inProgram outP carries island c ρ₀ σ₀)[i]).2.2.2)), (col, K))) =
        idIdx₂ c' off' ρ' s' col K)
    (hwt : ∀ f g q' off' ρ' s' st', SiteCall (coreWidth nb nP nC) inProgram outP carries (isLeafC leafL)
      ((visitedCores inProgram outP carries island c ρ₀ σ₀)[i]).2.1 ((visitedCores inProgram outP carries island c ρ₀ σ₀)[i]).2.2.1
      (offP.run (e, ((visitedCores inProgram outP carries island c ρ₀ σ₀)[i]).2.2.1)) ρ s
      (placeBase (coreSegLen carries (coreWidth nb nP nC) (isLeafC leafL))
        (visitedCores inProgram outP carries island c ρ₀ σ₀) (β₀P.run e) i) (.comp f g) q' off' ρ' s' st' →
      (isLeafC leafL (.comp f g) || occReadNode carries f g) = false →
      coreKind localL stripL leafL (.comp f g) = .strip → wordTP.run (e, q') = true ∧
      ∀ col K, Kp.wtIdxK.run (e, (((q', off', ρ', s'), (((visitedCores inProgram outP carries island c ρ₀ σ₀)[i]).1,
          ((visitedCores inProgram outP carries island c ρ₀ σ₀)[i]).2.2.2)), (col, K))) =
        wtIdx₂ (.comp f g) off' ρ' s' col K)
    (hleaf : ∀ c' q' off' ρ' s' st', SiteCall (coreWidth nb nP nC) inProgram outP carries (isLeafC leafL)
      ((visitedCores inProgram outP carries island c ρ₀ σ₀)[i]).2.1 ((visitedCores inProgram outP carries island c ρ₀ σ₀)[i]).2.2.1
      (offP.run (e, ((visitedCores inProgram outP carries island c ρ₀ σ₀)[i]).2.2.1)) ρ s
      (placeBase (coreSegLen carries (coreWidth nb nP nC) (isLeafC leafL))
        (visitedCores inProgram outP carries island c ρ₀ σ₀) (β₀P.run e) i) c' q' off' ρ' s' st' →
      coreKind localL stripL leafL c' = .leaf →
      (∀ col, Kp.lSupK.run (e, (((rootAt q' c', off', ρ', s'), (((visitedCores inProgram outP carries island c ρ₀ σ₀)[i]).1,
          ((visitedCores inProgram outP carries island c ρ₀ σ₀)[i]).2.2.2)), col)) = lSup₂ c' (rootAt q' c') off' ρ' s' col) ∧
      (∀ col r, Kp.lDirK.run (e, (((rootAt q' c', off', ρ', s'), (((visitedCores inProgram outP carries island c ρ₀ σ₀)[i]).1,
          ((visitedCores inProgram outP carries island c ρ₀ σ₀)[i]).2.2.2)), (col, r))) =
        lDir₂ c' (rootAt q' c') off' ρ' s' col r) ∧
      (∀ col K, Kp.lOutK.run (e, (((rootAt q' c', off', ρ', s'), (((visitedCores inProgram outP carries island c ρ₀ σ₀)[i]).1,
          ((visitedCores inProgram outP carries island c ρ₀ σ₀)[i]).2.2.2)), (col, K))) =
        lOut₂ c' (rootAt q' c') off' ρ' s' col K))
    (hloc : ∀ f g q' off' ρ' s' st', SiteCall (coreWidth nb nP nC) inProgram outP carries (isLeafC leafL)
      ((visitedCores inProgram outP carries island c ρ₀ σ₀)[i]).2.1 ((visitedCores inProgram outP carries island c ρ₀ σ₀)[i]).2.2.1
      (offP.run (e, ((visitedCores inProgram outP carries island c ρ₀ σ₀)[i]).2.2.1)) ρ s
      (placeBase (coreSegLen carries (coreWidth nb nP nC) (isLeafC leafL))
        (visitedCores inProgram outP carries island c ρ₀ σ₀) (β₀P.run e) i) (.comp f g) q' off' ρ' s' st' →
      (isLeafC leafL (.comp f g) || occReadNode carries f g) = false →
      coreKind localL stripL leafL (.comp f g) = .local →
      (∀ col, Kp.locSupK.run (e, ((((rootAt q' (.comp f g), off', ρ', s'),
          (((visitedCores inProgram outP carries island c ρ₀ σ₀)[i]).1,
            ((visitedCores inProgram outP carries island c ρ₀ σ₀)[i]).2.2.2)), rootAt q' (.comp f g)), col)) =
        locSup₂ (.comp f g) off' ρ' s' (st' + coreWidth nb nP nC * evalVisits carries (isLeafC leafL) f -
          coreWidth nb nP nC) col) ∧
      (∀ col r, Kp.locDirK.run (e, ((((rootAt q' (.comp f g), off', ρ', s'),
          (((visitedCores inProgram outP carries island c ρ₀ σ₀)[i]).1,
            ((visitedCores inProgram outP carries island c ρ₀ σ₀)[i]).2.2.2)), rootAt q' (.comp f g)), (col, r))) =
        locDir₂ (.comp f g) off' ρ' s' (st' + coreWidth nb nP nC * evalVisits carries (isLeafC leafL) f -
          coreWidth nb nP nC) col r))
    (hstrip : ∀ f g q' off' ρ' s' st', SiteCall (coreWidth nb nP nC) inProgram outP carries (isLeafC leafL)
      ((visitedCores inProgram outP carries island c ρ₀ σ₀)[i]).2.1 ((visitedCores inProgram outP carries island c ρ₀ σ₀)[i]).2.2.1
      (offP.run (e, ((visitedCores inProgram outP carries island c ρ₀ σ₀)[i]).2.2.1)) ρ s
      (placeBase (coreSegLen carries (coreWidth nb nP nC) (isLeafC leafL))
        (visitedCores inProgram outP carries island c ρ₀ σ₀) (β₀P.run e) i) (.comp f g) q' off' ρ' s' st' →
      (isLeafC leafL (.comp f g) || occReadNode carries f g) = false →
      coreKind localL stripL leafL (.comp f g) = .strip →
      ∀ col, Kp.sLabK.run (e, ((((rootAt q' (.comp f g), off', ρ', s'),
          (((visitedCores inProgram outP carries island c ρ₀ σ₀)[i]).1,
            ((visitedCores inProgram outP carries island c ρ₀ σ₀)[i]).2.2.2)), rootAt q' (.comp f g)), col)) =
        sLab₂ (.comp f g) off' ρ' s' (st' + coreWidth nb nP nC * evalVisits carries (isLeafC leafL) f -
          coreWidth nb nP nC) col) :
    siteDefs (coreWidth nb nP nC) inProgram outP carries (isLeafC leafL)
        (coreBlkC localL stripL leafL nb nP nC
          (Kp.locSupG (coreTokProgram eE eA toksP tagP startP islP inPtP outPtP ρ₀ σ₀)
            (coreLiftProgram eE eA toksP tagP startP islP inPtP outPtP ρ₀ σ₀)
            (tokOfBlockGP eE eA toksP tagP startP offP islP inPtP outPtP coreP ρ₀ σ₀ islCP nb nP nC β₀P) e)
          (Kp.locDirG (coreTokProgram eE eA toksP tagP startP islP inPtP outPtP ρ₀ σ₀)
            (coreLiftProgram eE eA toksP tagP startP islP inPtP outPtP ρ₀ σ₀)
            (tokOfBlockGP eE eA toksP tagP startP offP islP inPtP outPtP coreP ρ₀ σ₀ islCP nb nP nC β₀P) e)
          (Kp.wtIdxG (coreTokProgram eE eA toksP tagP startP islP inPtP outPtP ρ₀ σ₀) (coreLiftProgram eE eA toksP tagP startP
              islP inPtP outPtP ρ₀ σ₀)
            (tokOfOffProgram eE eA toksP offP wordTP) e) repB
          (Kp.sLabG (coreTokProgram eE eA toksP tagP startP islP inPtP outPtP ρ₀ σ₀)
            (coreLiftProgram eE eA toksP tagP startP islP inPtP outPtP ρ₀ σ₀)
            (tokOfBlockGP eE eA toksP tagP startP offP islP inPtP outPtP coreP ρ₀ σ₀ islCP nb nP nC β₀P) e) dcode)
        (coreBlkT localL stripL leafL nb nP nC tensPairs tensDir outLeftB repO)
        (coreBlkL localL stripL leafL nb nP nC
          (Kp.lSupG (coreTokProgram eE eA toksP tagP startP islP inPtP outPtP ρ₀ σ₀)
            (coreLiftProgram eE eA toksP tagP startP islP inPtP outPtP ρ₀ σ₀) e)
          (Kp.lDirG (coreTokProgram eE eA toksP tagP startP islP inPtP outPtP ρ₀ σ₀)
            (coreLiftProgram eE eA toksP tagP startP islP inPtP outPtP ρ₀ σ₀) e)
          (Kp.lOutG (coreTokProgram eE eA toksP tagP startP islP inPtP outPtP ρ₀ σ₀)
            (coreLiftProgram eE eA toksP tagP startP islP inPtP outPtP ρ₀ σ₀) e)
          (Kp.idIdxG (coreTokProgram eE eA toksP tagP startP islP inPtP outPtP ρ₀ σ₀) (coreLiftProgram eE eA toksP tagP startP
              islP inPtP outPtP ρ₀ σ₀)
            (tokOfOffProgram eE eA toksP offP wordTP) e))
        ((visitedCores inProgram outP carries island c ρ₀ σ₀)[i]).2.1
        ((visitedCores inProgram outP carries island c ρ₀ σ₀)[i]).2.2.1
        (offP.run (e, ((visitedCores inProgram outP carries island c ρ₀ σ₀)[i]).2.2.1)) ρ s
        (placeBase (coreSegLen carries (coreWidth nb nP nC) (isLeafC leafL))
          (visitedCores inProgram outP carries island c ρ₀ σ₀) (β₀P.run e) i) =
      siteDefs (coreWidth nb nP nC) inProgram outP carries (isLeafC leafL)
        (coreBlkC localL stripL leafL nb nP nC locSup₂ locDir₂ wtIdx₂ repB sLab₂ dcode)
        (coreBlkT localL stripL leafL nb nP nC tensPairs tensDir outLeftB repO)
        (coreBlkL localL stripL leafL nb nP nC lSup₂ lDir₂ lOut₂ idIdx₂)
        ((visitedCores inProgram outP carries island c ρ₀ σ₀)[i]).2.1
        ((visitedCores inProgram outP carries island c ρ₀ σ₀)[i]).2.2.1
        (offP.run (e, ((visitedCores inProgram outP carries island c ρ₀ σ₀)[i]).2.2.1)) ρ s
        (placeBase (coreSegLen carries (coreWidth nb nP nC) (isLeafC leafL))
          (visitedCores inProgram outP carries island c ρ₀ σ₀) (β₀P.run e) i) := by
  have hmem : (visitedCores inProgram outP carries island c ρ₀ σ₀)[i] ∈ visitedCores inProgram outP carries island c ρ₀ σ₀ :=
      List.getElem_mem hi
  obtain ⟨cl, q, v, σ', hsub, hisl, hroot, ha, -⟩ := mem_visitedCores inProgram outP carries island hmem
  have HT := htok cl (visitedCores inProgram outP carries island c ρ₀ σ₀)[i].2.1 q v hsub hisl
  rw [← ha] at HT
  have hN : (visitedCores inProgram outP carries island c ρ₀ σ₀)[i].1 < (toksP.run e).length := by
    rw [hlen, hroot]
    have := subAt_tokens_le hsub
    have := tokens_length_pos (.comp cl (visitedCores inProgram outP carries island c ρ₀ σ₀)[i].2.1)
    simp only [rootAt]
    omega
  have hend : (visitedCores inProgram outP carries island c ρ₀ σ₀)[i].2.2.1 + (visitedCores inProgram outP carries island c ρ₀
      σ₀)[i].2.1.tokens.length = (visitedCores inProgram outP carries island c ρ₀ σ₀)[i].1 := by
    rw [hroot, ha]
    have := tokens_length_comp cl (visitedCores inProgram outP carries island c ρ₀ σ₀)[i].2.1
    have := tokens_length_pos (visitedCores inProgram outP carries island c ρ₀ σ₀)[i].2.1
    simp only [rootAt]
    omega
  have hcor : ∀ t, (visitedCores inProgram outP carries island c ρ₀ σ₀)[i].2.2.1 ≤ t → t < (visitedCores inProgram outP carries
      island c ρ₀ σ₀)[i].2.2.1 + (visitedCores inProgram outP carries island c ρ₀ σ₀)[i].2.1.tokens.length →
      (coreTokProgram eE eA toksP tagP startP islP inPtP outPtP ρ₀ σ₀).run (e, t) = (visitedCores inProgram outP carries island c
          ρ₀ σ₀)[i].1 ∧
        (coreLiftProgram eE eA toksP tagP startP islP inPtP outPtP ρ₀ σ₀).run (e, t) = (visitedCores inProgram outP carries
            island c ρ₀ σ₀)[i].2.2.2 := fun t h1 h2 =>
    coreTokProgram_core eE eA toksP tagP startP islP inPtP outPtP ρ₀ σ₀ offP inProgram outP carries island e c hlen Ht hmem h1
      (by omega)
  apply siteDefs_coreBlk_congr
  · intro f g q' off' ρ' s' st' hc hni hk
    have htob := tokOfBlockGP_call eE eA toksP tagP startP offP islP inPtP outPtP coreP ρ₀ σ₀ islCP nb nP nC inProgram outP
      carries island leafL β₀P e c hW hlen Ht hcore htok i hi hc hni
    obtain ⟨hr1, hr2⟩ := siteCall_root _ inProgram outP carries (isLeafC leafL) hc
    obtain ⟨hct, hcl⟩ := hcor _ hr1 hr2
    obtain ⟨h1, h2⟩ := hloc f g q' off' ρ' s' st' hc hni hk
    refine ⟨fun col => ?_, fun col r => ?_⟩
    · simp only [CoreKeyedProgs.locSupG, htob, hct, hcl]
      exact h1 col
    · simp only [CoreKeyedProgs.locDirG, htob, hct, hcl]
      exact h2 col r
  · intro f g q' off' ρ' s' st' hc hni hk
    have htob := tokOfBlockGP_call eE eA toksP tagP startP offP islP inPtP outPtP coreP ρ₀ σ₀ islCP nb nP nC inProgram outP
      carries island leafL β₀P e c hW hlen Ht hcore htok i hi hc hni
    obtain ⟨hr1, hr2⟩ := siteCall_root _ inProgram outP carries (isLeafC leafL) hc
    obtain ⟨hct, hcl⟩ := hcor _ hr1 hr2
    obtain ⟨hw, hwt'⟩ := hwt f g q' off' ρ' s' st' hc hni hk
    obtain ⟨-, ho⟩ := siteCall_off _ inProgram outP carries (isLeafC leafL) (fun t => offP.run (e, t)) HT.offC HT.offT hc
    obtain ⟨hq1, hq2⟩ := siteCall_range _ inProgram outP carries (isLeafC leafL) hc
    have hpos := tokens_length_pos (.comp f g)
    have hto : (tokOfOffProgram eE eA toksP offP wordTP).run (e, off') = q' := by
      rw [ho]
      exact tokOfOffProgram_eq eE eA toksP offP wordTP e (by omega) hw fun p hp hwp => hmono p q' hp hwp
    obtain ⟨hct', hcl'⟩ := hcor q' hq1 (by omega)
    refine ⟨fun col K => ?_, fun col => ?_⟩
    · simp only [CoreKeyedProgs.wtIdxG, hto, hct', hcl']
      exact hwt' col K
    · simp only [CoreKeyedProgs.sLabG, htob, hct, hcl]
      exact hstrip f g q' off' ρ' s' st' hc hni hk col
  · intro f g q' off' ρ' s' st' _ _
    exact ⟨rfl, fun _ => rfl⟩
  · intro c' q' off' ρ' s' st' hc hk
    obtain ⟨hr1, hr2⟩ := siteCall_root _ inProgram outP carries (isLeafC leafL) hc
    obtain ⟨hct, hcl⟩ := hcor _ hr1 hr2
    obtain ⟨h1, h2, h3⟩ := hleaf c' q' off' ρ' s' st' hc hk
    refine ⟨fun col => ?_, fun col r => ?_, fun col K => ?_⟩
    · simp only [CoreKeyedProgs.lSupG, hct, hcl]
      exact h1 col
    · simp only [CoreKeyedProgs.lDirG, hct, hcl]
      exact h2 col r
    · simp only [CoreKeyedProgs.lOutG, hct, hcl]
      exact h3 col K
  · intro c' q' off' ρ' s' st' hc hk col K
    obtain ⟨hw, hid⟩ := hident c' q' off' ρ' s' st' hc hk
    obtain ⟨-, ho⟩ := siteCall_off _ inProgram outP carries (isLeafC leafL) (fun t => offP.run (e, t)) HT.offC HT.offT hc
    obtain ⟨hq1, hq2⟩ := siteCall_range _ inProgram outP carries (isLeafC leafL) hc
    have hpos := tokens_length_pos c'
    have hto : (tokOfOffProgram eE eA toksP offP wordTP).run (e, off') = q' := by
      rw [ho]
      exact tokOfOffProgram_eq eE eA toksP offP wordTP e (by omega) hw fun p hp hwp => hmono p q' hp hwp
    obtain ⟨hct', hcl'⟩ := hcor q' hq1 (by omega)
    simp only [CoreKeyedProgs.idIdxG, hto, hct', hcl']
    exact hid col K

end Programs

end SymPlGH.Evaluation.Odd.Record
