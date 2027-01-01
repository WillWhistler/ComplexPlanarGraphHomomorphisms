module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreSegCalls

/-!
# The programs of the data of the blocks of the nested fold read at the core of a token

Lemma 14.36 (the supports of the nested fold of an island core,
computed in polynomial time, from the leaves upwards).

The data of the blocks of the nested folds of the island cores depend on the core: on its root token and on the right
lift of its site. Programs of the data at a site and a core (`CoreKeyedProgs`) give the programs of the data of the
blocks (`CoreKeyedProgs.toBlockProgs`) when the core is read off the token by programs, and the token of a local
coupon or of a word subdivision off the block of its first arm. Their data are the data at the core read off the
token (`CoreKeyedProgs.lSupG`, …), and the programs read them at every subterm (`CoreKeyedProgs.toBlockProgs_spec`).
Two families of data agreeing at the calls of the definitions of a subterm give the same definitions
(`siteDefs_coreBlk_congr`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct (CExpr liftBits liftPairBits)
open SymPlGH.Record.Direct.CompileProg (NB BB)
open SymPlGH.Evaluation.Summation (FoldDefs)
open EvenProg (SubAt rootAt)

/-! ## The programs of the data at a site and a core -/

section Keyed

variable {E : Type} (eE : BitEncoding E) (H : Type) [Fintype H] (nb nP nC : ℕ)

/-- The bits of a core: its root token and the right lift of its site. -/
abbrev corBits : BitEncoding (ℕ × H) := prodBitEncoding NB (liftBits H)

/-- The bits of a site and a core. -/
abbrev siteCorBits : BitEncoding ((ℕ × ℕ × H × H) × (ℕ × H)) :=
  prodBitEncoding (EvenProg.siteDBits H) (corBits H)

/-- **The programs of the data of the blocks at a site and a core** (Lemmas 14.36 and 14.37): the data of the leaves
(`lSupK`, `lDirK`, `lOutK`) and the word tables of the outer identities (`idIdxK`) at a site, a core and a column; the
data of the local coupons followed by a node (`locSupK`, `locDirK`) and the labels of the directions of the word
subdivisions (`sLabK`) at a site, a core, the token of the composite and a column; the word tables of the word
subdivisions (`wtIdxK`); and the pairs of directions of the tensor products of nodes at a site. -/
structure CoreKeyedProgs where
  lSupK : Program (E × (((ℕ × ℕ × H × H) × (ℕ × H)) × Fin nb)) (List (List ℕ))
    (prodBitEncoding eE (prodBitEncoding (siteCorBits H) (finBitEncoding nb))) (listBitEncoding (listBitEncoding NB))
  lDirK : Program (E × (((ℕ × ℕ × H × H) × (ℕ × H)) × (Fin nb × Fin nP))) (List (List ℕ))
    (prodBitEncoding eE (prodBitEncoding (siteCorBits H) (prodBitEncoding (finBitEncoding nb) (finBitEncoding nP))))
    (listBitEncoding (listBitEncoding NB))
  lOutK : Program (E × (((ℕ × ℕ × H × H) × (ℕ × H)) × (Fin nb × Fin nC))) (List (List ℕ))
    (prodBitEncoding eE (prodBitEncoding (siteCorBits H) (prodBitEncoding (finBitEncoding nb) (finBitEncoding nC))))
    (listBitEncoding (listBitEncoding NB))
  idIdxK : Program (E × (((ℕ × ℕ × H × H) × (ℕ × H)) × (Fin nb × Fin nC))) ℕ
    (prodBitEncoding eE (prodBitEncoding (siteCorBits H) (prodBitEncoding (finBitEncoding nb) (finBitEncoding nC))))
    NB
  locSupK : Program (E × ((((ℕ × ℕ × H × H) × (ℕ × H)) × ℕ) × Fin nb)) (List (ℕ × Fin nP))
    (prodBitEncoding eE (prodBitEncoding (prodBitEncoding (siteCorBits H) NB) (finBitEncoding nb)))
    (listBitEncoding (prodBitEncoding NB (finBitEncoding nP)))
  locDirK : Program (E × ((((ℕ × ℕ × H × H) × (ℕ × H)) × ℕ) × (Fin nb × Fin nP))) (List (ℕ × Fin nP))
    (prodBitEncoding eE (prodBitEncoding (prodBitEncoding (siteCorBits H) NB)
      (prodBitEncoding (finBitEncoding nb) (finBitEncoding nP))))
    (listBitEncoding (prodBitEncoding NB (finBitEncoding nP)))
  wtIdxK : Program (E × (((ℕ × ℕ × H × H) × (ℕ × H)) × (Fin nb × Fin nC))) ℕ
    (prodBitEncoding eE (prodBitEncoding (siteCorBits H) (prodBitEncoding (finBitEncoding nb) (finBitEncoding nC))))
    NB
  sLabK : Program (E × ((((ℕ × ℕ × H × H) × (ℕ × H)) × ℕ) × Fin nb)) ℕ
    (prodBitEncoding eE (prodBitEncoding (prodBitEncoding (siteCorBits H) NB) (finBitEncoding nb))) NB
  tensPairsK : Program (E × (ℕ × ℕ × H × H)) (List (Fin nP × Fin nP)) (siteInBits eE H)
    (listBitEncoding (prodBitEncoding (finBitEncoding nP) (finBitEncoding nP)))
  tensDirK : Program (E × ((ℕ × ℕ × H × H) × Fin nP)) (List (Fin nP × Fin nP)) (siteLabInBits eE H nP)
    (listBitEncoding (prodBitEncoding (finBitEncoding nP) (finBitEncoding nP)))

variable {eE H nb nP nC}

section Reshape

variable (corTP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
  (corLP : Program (E × ℕ) H (prodBitEncoding eE NB) (liftBits H))
  (tobP tooP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)

/-- **The site and the core of its token**, at an input of a program of the data at a site. -/
def atCorProgram {X : Type} {eX : BitEncoding X} :
    Program (E × ((ℕ × ℕ × H × H) × X)) (E × (((ℕ × ℕ × H × H) × (ℕ × H)) × X))
      (prodBitEncoding eE (prodBitEncoding (EvenProg.siteDBits H) eX))
      (prodBitEncoding eE (prodBitEncoding (siteCorBits H) eX)) :=
  let eP : Program (E × ((ℕ × ℕ × H × H) × X)) E (prodBitEncoding eE (prodBitEncoding (EvenProg.siteDBits H) eX)) eE :=
    projectFirst _ _
  let yP : Program (E × ((ℕ × ℕ × H × H) × X)) (ℕ × ℕ × H × H)
      (prodBitEncoding eE (prodBitEncoding (EvenProg.siteDBits H) eX)) (EvenProg.siteDBits H) :=
    (projectFirst _ _).comp (projectSecond _ _)
  let tP := (projectFirst _ _).comp yP
  eP.fanout ((yP.fanout ((corTP.comp (eP.fanout tP)).fanout (corLP.comp (eP.fanout tP)))).fanout
    ((projectSecond _ _).comp (projectSecond _ _)))

/-- The core program reads the data at the core. -/
@[simp] theorem atCorProgram_run {X : Type} {eX : BitEncoding X} (e : E) (y : ℕ × ℕ × H × H) (x : X) :
    (atCorProgram (eX := eX) corTP corLP).run (e, (y, x)) =
      (e, ((y, (corTP.run (e, y.1), corLP.run (e, y.1))), x)) := by
  simp [atCorProgram]

/-- **The site at the token read off its offset, and the core of that token**, at an input of a program of the data
at a site. -/
def atOffProgram {X : Type} {eX : BitEncoding X} :
    Program (E × ((ℕ × ℕ × H × H) × X)) (E × (((ℕ × ℕ × H × H) × (ℕ × H)) × X))
      (prodBitEncoding eE (prodBitEncoding (EvenProg.siteDBits H) eX))
      (prodBitEncoding eE (prodBitEncoding (siteCorBits H) eX)) :=
  let I := prodBitEncoding eE (prodBitEncoding (EvenProg.siteDBits H) eX)
  let eP : Program (E × ((ℕ × ℕ × H × H) × X)) E I eE := projectFirst _ _
  let yP : Program (E × ((ℕ × ℕ × H × H) × X)) (ℕ × ℕ × H × H) I (EvenProg.siteDBits H) :=
    (projectFirst _ _).comp (projectSecond _ _)
  let τP := tooP.comp (eP.fanout ((projectFirst _ _).comp ((projectSecond _ _).comp yP)))
  eP.fanout (((τP.fanout ((projectSecond _ _).comp yP)).fanout
      ((corTP.comp (eP.fanout τP)).fanout (corLP.comp (eP.fanout τP)))).fanout
    ((projectSecond _ _).comp (projectSecond _ _)))

/-- The offset program reads the data at the offset. -/
@[simp] theorem atOffProgram_run {X : Type} {eX : BitEncoding X} (e : E) (y : ℕ × ℕ × H × H) (x : X) :
    (atOffProgram (eX := eX) corTP corLP tooP).run (e, (y, x)) =
      (e, (((tooP.run (e, y.2.1), y.2),
        (corTP.run (e, tooP.run (e, y.2.1)), corLP.run (e, tooP.run (e, y.2.1)))), x)) := by
  simp [atOffProgram]

/-- **The site at the token of the block of the first arm, its core and the token**, at an input of a program of the
data at a site and the block of the first arm. -/
def atBlkProgram {X : Type} {eX : BitEncoding X} :
    Program (E × (((ℕ × ℕ × H × H) × ℕ) × X)) (E × ((((ℕ × ℕ × H × H) × (ℕ × H)) × ℕ) × X))
      (prodBitEncoding eE (prodBitEncoding (prodBitEncoding (EvenProg.siteDBits H) NB) eX))
      (prodBitEncoding eE (prodBitEncoding (prodBitEncoding (siteCorBits H) NB) eX)) :=
  let I := prodBitEncoding eE (prodBitEncoding (prodBitEncoding (EvenProg.siteDBits H) NB) eX)
  let eP : Program (E × (((ℕ × ℕ × H × H) × ℕ) × X)) E I eE := projectFirst _ _
  let yP : Program (E × (((ℕ × ℕ × H × H) × ℕ) × X)) (ℕ × ℕ × H × H) I (EvenProg.siteDBits H) :=
    (projectFirst _ _).comp ((projectFirst _ _).comp (projectSecond _ _))
  let bP : Program (E × (((ℕ × ℕ × H × H) × ℕ) × X)) ℕ I NB :=
    (projectSecond _ _).comp ((projectFirst _ _).comp (projectSecond _ _))
  let τP := tobP.comp (eP.fanout bP)
  eP.fanout ((((τP.fanout ((projectSecond _ _).comp yP)).fanout
      ((corTP.comp (eP.fanout τP)).fanout (corLP.comp (eP.fanout τP)))).fanout τP).fanout
    ((projectSecond _ _).comp (projectSecond _ _)))

/-- The block program reads the data at the block. -/
@[simp] theorem atBlkProgram_run {X : Type} {eX : BitEncoding X} (e : E) (y : ℕ × ℕ × H × H) (b : ℕ) (x : X) :
    (atBlkProgram (eX := eX) corTP corLP tobP).run (e, ((y, b), x)) =
      (e, ((((tobP.run (e, b), y.2), (corTP.run (e, tobP.run (e, b)), corLP.run (e, tobP.run (e, b)))),
        tobP.run (e, b)), x)) := by
  simp [atBlkProgram]

end Reshape

variable (Kp : CoreKeyedProgs eE H nb nP nC) (kindP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
  (corTP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
  (corLP : Program (E × ℕ) H (prodBitEncoding eE NB) (liftBits H))
  (tobP tooP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)

/-- **The programs of the data of the blocks** (Lemma 14.36): the programs of the data at a site and a core, the core
read off the token of the site by `corTP` and `corLP`; at a local coupon or a word subdivision the token read off the
block of the first arm by `tobP`; at an outer identity or a word subdivision, for the word tables, the token read off
the offset of the word nodes by `tooP`. -/
def CoreKeyedProgs.toBlockProgs : CoreBlockProgs E eE H nb nP nC where
  kindP := kindP
  lSupP := Kp.lSupK.comp (atCorProgram corTP corLP)
  lDirP := Kp.lDirK.comp (atCorProgram corTP corLP)
  lOutP := Kp.lOutK.comp (atCorProgram corTP corLP)
  idIdxP := Kp.idIdxK.comp (atOffProgram corTP corLP tooP)
  locSupP := Kp.locSupK.comp (atBlkProgram corTP corLP tobP)
  locDirP := Kp.locDirK.comp (atBlkProgram corTP corLP tobP)
  wtIdxP := Kp.wtIdxK.comp (atOffProgram corTP corLP tooP)
  sLabP := Kp.sLabK.comp (atBlkProgram corTP corLP tobP)
  tensPairsP := Kp.tensPairsK
  tensDirP := Kp.tensDirK

variable {n : ℕ} {S : CouponSignature n} (e : E)

/-- **The supports of the leaves at the core of their tokens.** -/
def CoreKeyedProgs.lSupG (_ : CExpr S) (t off : ℕ) (ρ σ : H) (col : Fin nb) : List (List ℕ) :=
  Kp.lSupK.run (e, (((t, off, ρ, σ), (corTP.run (e, t), corLP.run (e, t))), col))

/-- **The directions of the leaves at the core of their tokens.** -/
def CoreKeyedProgs.lDirG (_ : CExpr S) (t off : ℕ) (ρ σ : H) (col : Fin nb) (r : Fin nP) : List (List ℕ) :=
  Kp.lDirK.run (e, (((t, off, ρ, σ), (corTP.run (e, t), corLP.run (e, t))), (col, r)))

/-- **The output classes of the leaves at the core of their tokens.** -/
def CoreKeyedProgs.lOutG (_ : CExpr S) (t off : ℕ) (ρ σ : H) (col : Fin nb) (K : Fin nC) : List (List ℕ) :=
  Kp.lOutK.run (e, (((t, off, ρ, σ), (corTP.run (e, t), corLP.run (e, t))), (col, K)))

/-- **The word tables of the outer identities at the token of their offset.** -/
def CoreKeyedProgs.idIdxG (_ : CExpr S) (off : ℕ) (ρ σ : H) (col : Fin nb) (K : Fin nC) : ℕ :=
  Kp.idIdxK.run (e, (((tooP.run (e, off), off, ρ, σ), (corTP.run (e, tooP.run (e, off)),
    corLP.run (e, tooP.run (e, off)))), (col, K)))

/-- **The word tables of the word subdivisions at the token of their offset.** -/
def CoreKeyedProgs.wtIdxG (_ : CExpr S) (off : ℕ) (ρ σ : H) (col : Fin nb) (K : Fin nC) : ℕ :=
  Kp.wtIdxK.run (e, (((tooP.run (e, off), off, ρ, σ), (corTP.run (e, tooP.run (e, off)),
    corLP.run (e, tooP.run (e, off)))), (col, K)))

/-- **The supports of the local coupons followed by a node at the token of the block of their first arm.** -/
def CoreKeyedProgs.locSupG (_ : CExpr S) (off : ℕ) (ρ σ : H) (bf : ℕ) (col : Fin nb) : List (ℕ × Fin nP) :=
  Kp.locSupK.run (e, ((((tobP.run (e, bf), off, ρ, σ), (corTP.run (e, tobP.run (e, bf)),
    corLP.run (e, tobP.run (e, bf)))), tobP.run (e, bf)), col))

/-- **The directions of the local coupons followed by a node at the token of the block of their first arm.** -/
def CoreKeyedProgs.locDirG (_ : CExpr S) (off : ℕ) (ρ σ : H) (bf : ℕ) (col : Fin nb) (r : Fin nP) :
    List (ℕ × Fin nP) :=
  Kp.locDirK.run (e, ((((tobP.run (e, bf), off, ρ, σ), (corTP.run (e, tobP.run (e, bf)),
    corLP.run (e, tobP.run (e, bf)))), tobP.run (e, bf)), (col, r)))

/-- **The labels of the directions of the word subdivisions at the token of the block of their first arm.** -/
def CoreKeyedProgs.sLabG (_ : CExpr S) (off : ℕ) (ρ σ : H) (bf : ℕ) (col : Fin nb) : ℕ :=
  Kp.sLabK.run (e, ((((tobP.run (e, bf), off, ρ, σ), (corTP.run (e, tobP.run (e, bf)),
    corLP.run (e, tobP.run (e, bf)))), tobP.run (e, bf)), col))

/-- **The programs of the data read the data at the core of the tokens** at every subterm of a subterm `U` placed at
the tokens from `a`, when the kind program reads the kinds and the programs of the tensor products read the pairs of
directions `tensPairs`, `tensDir` at the tensor products of nodes. -/
theorem CoreKeyedProgs.toBlockProgs_spec (offP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
    (localL stripL leafL : ℕ → Bool) (tensPairs : CExpr S → ℕ → H → H → List (Fin nP × Fin nP))
    (tensDir : CExpr S → ℕ → H → H → Fin nP → List (Fin nP × Fin nP)) (U : CExpr S) (a w : ℕ)
    (hkind : ∀ s q v, SubAt U a w s q v →
      kindP.run (e, rootAt q s) = coreNodeKindCode (coreKind localL stripL leafL s))
    (htP : ∀ s q v, SubAt U a w s q v → coreKind localL stripL leafL s = .tensor → ∀ (ρ σ : H),
      Kp.tensPairsK.run (e, (rootAt q s, offP.run (e, q), ρ, σ)) = tensPairs s (offP.run (e, q)) ρ σ)
    (htD : ∀ s q v, SubAt U a w s q v → coreKind localL stripL leafL s = .tensor → ∀ (ρ σ : H) r,
      Kp.tensDirK.run (e, ((rootAt q s, offP.run (e, q), ρ, σ), r)) = tensDir s (offP.run (e, q)) ρ σ r) :
    (Kp.toBlockProgs kindP corTP corLP tobP tooP).Spec offP localL stripL leafL (Kp.lSupG corTP corLP e)
      (Kp.lDirG corTP corLP e) (Kp.lOutG corTP corLP e) (Kp.idIdxG corTP corLP tooP e)
      (Kp.locSupG corTP corLP tobP e) (Kp.locDirG corTP corLP tobP e) (Kp.wtIdxG corTP corLP tooP e)
      (Kp.sLabG corTP corLP tobP e) tensPairs tensDir e U a w where
  kind := hkind
  leafSup _ _ _ _ _ _ _ _ := by simp [CoreKeyedProgs.toBlockProgs, CoreKeyedProgs.lSupG]
  leafDir _ _ _ _ _ _ _ _ _ := by simp [CoreKeyedProgs.toBlockProgs, CoreKeyedProgs.lDirG]
  leafOut _ _ _ _ _ _ _ _ _ := by simp [CoreKeyedProgs.toBlockProgs, CoreKeyedProgs.lOutG]
  identIdx _ _ _ _ _ _ _ _ _ := by simp [CoreKeyedProgs.toBlockProgs, CoreKeyedProgs.idIdxG]
  localSup _ _ _ _ _ _ _ _ _ := by simp [CoreKeyedProgs.toBlockProgs, CoreKeyedProgs.locSupG]
  localDir _ _ _ _ _ _ _ _ _ _ := by simp [CoreKeyedProgs.toBlockProgs, CoreKeyedProgs.locDirG]
  stripIdx _ _ _ _ _ _ _ _ _ := by simp [CoreKeyedProgs.toBlockProgs, CoreKeyedProgs.wtIdxG]
  stripLab _ _ _ _ _ _ _ _ _ := by simp [CoreKeyedProgs.toBlockProgs, CoreKeyedProgs.sLabG]
  tensP s q v h hk ρ σ := htP s q v h hk ρ σ
  tensD s q v h hk ρ σ r := htD s q v h hk ρ σ r

end Keyed

/-! ## The definitions at data agreeing at the calls -/

section Congr

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] (inProgram outP : CExpr S → H)
  (carries : Fin S.coupons → Bool) (localL stripL leafL : ℕ → Bool) (nb nP nC : ℕ) {r₀ : ℕ}
  (repB : Fin nC → Fin nb) (dcode : Fin nP → Fin r₀) (outLeftB : Fin nP → Fin nb) (repO : Fin nC → Fin nb)
  (lSup₁ lSup₂ : CExpr S → ℕ → ℕ → H → H → Fin nb → List (List ℕ))
  (lDir₁ lDir₂ : CExpr S → ℕ → ℕ → H → H → Fin nb → Fin nP → List (List ℕ))
  (lOut₁ lOut₂ : CExpr S → ℕ → ℕ → H → H → Fin nb → Fin nC → List (List ℕ))
  (idIdx₁ idIdx₂ : CExpr S → ℕ → H → H → Fin nb → Fin nC → ℕ)
  (locSup₁ locSup₂ : CExpr S → ℕ → H → H → ℕ → Fin nb → List (ℕ × Fin nP))
  (locDir₁ locDir₂ : CExpr S → ℕ → H → H → ℕ → Fin nb → Fin nP → List (ℕ × Fin nP))
  (wtIdx₁ wtIdx₂ : CExpr S → ℕ → H → H → Fin nb → Fin nC → ℕ)
  (sLab₁ sLab₂ : CExpr S → ℕ → H → H → ℕ → Fin nb → ℕ)
  (tensPairs₁ tensPairs₂ : CExpr S → ℕ → H → H → List (Fin nP × Fin nP))
  (tensDir₁ tensDir₂ : CExpr S → ℕ → H → H → Fin nP → List (Fin nP × Fin nP))

/-- **The definitions of the nested fold at data agreeing at the calls** (Lemma 14.36): the blocks `coreBlkC`,
`coreBlkT`, `coreBlkL` at two families of data give the same definitions of a subterm when the data of every called
local coupon, word subdivision, tensor product of nodes, leaf and outer identity agree there, at the block of the
first arm of the composites. -/
theorem siteDefs_coreBlk_congr (c : CExpr S) (q off : ℕ) (ρ s : H) (st : ℕ)
    (hloc : ∀ f g q' off' ρ' s' st', SiteCall (coreWidth nb nP nC) inProgram outP carries (isLeafC leafL) c q off ρ s st
      (.comp f g) q' off' ρ' s' st' → (isLeafC leafL (.comp f g) || occReadNode carries f g) = false →
      coreKind localL stripL leafL (.comp f g) = .local →
      (∀ col, locSup₁ (.comp f g) off' ρ' s' (st' + coreWidth nb nP nC * evalVisits carries (isLeafC leafL) f -
          coreWidth nb nP nC) col = locSup₂ (.comp f g) off' ρ' s' (st' + coreWidth nb nP nC *
            evalVisits carries (isLeafC leafL) f - coreWidth nb nP nC) col) ∧
      (∀ col r, locDir₁ (.comp f g) off' ρ' s' (st' + coreWidth nb nP nC * evalVisits carries (isLeafC leafL) f -
          coreWidth nb nP nC) col r = locDir₂ (.comp f g) off' ρ' s' (st' + coreWidth nb nP nC *
            evalVisits carries (isLeafC leafL) f - coreWidth nb nP nC) col r))
    (hstrip : ∀ f g q' off' ρ' s' st', SiteCall (coreWidth nb nP nC) inProgram outP carries (isLeafC leafL) c q off ρ s st
      (.comp f g) q' off' ρ' s' st' → (isLeafC leafL (.comp f g) || occReadNode carries f g) = false →
      coreKind localL stripL leafL (.comp f g) = .strip →
      (∀ col K, wtIdx₁ (.comp f g) off' ρ' s' col K = wtIdx₂ (.comp f g) off' ρ' s' col K) ∧
      (∀ col, sLab₁ (.comp f g) off' ρ' s' (st' + coreWidth nb nP nC * evalVisits carries (isLeafC leafL) f -
          coreWidth nb nP nC) col = sLab₂ (.comp f g) off' ρ' s' (st' + coreWidth nb nP nC *
            evalVisits carries (isLeafC leafL) f - coreWidth nb nP nC) col))
    (htens : ∀ f g q' off' ρ' s' st', SiteCall (coreWidth nb nP nC) inProgram outP carries (isLeafC leafL) c q off ρ s st
      (.tensor f g) q' off' ρ' s' st' → coreKind localL stripL leafL (.tensor f g) = .tensor →
      tensPairs₁ (.tensor f g) off' ρ' s' = tensPairs₂ (.tensor f g) off' ρ' s' ∧
      ∀ r, tensDir₁ (.tensor f g) off' ρ' s' r = tensDir₂ (.tensor f g) off' ρ' s' r)
    (hleaf : ∀ c' q' off' ρ' s' st', SiteCall (coreWidth nb nP nC) inProgram outP carries (isLeafC leafL) c q off ρ s st
      c' q' off' ρ' s' st' → coreKind localL stripL leafL c' = .leaf →
      (∀ col, lSup₁ c' (rootAt q' c') off' ρ' s' col = lSup₂ c' (rootAt q' c') off' ρ' s' col) ∧
      (∀ col r, lDir₁ c' (rootAt q' c') off' ρ' s' col r = lDir₂ c' (rootAt q' c') off' ρ' s' col r) ∧
      (∀ col K, lOut₁ c' (rootAt q' c') off' ρ' s' col K = lOut₂ c' (rootAt q' c') off' ρ' s' col K))
    (hident : ∀ c' q' off' ρ' s' st', SiteCall (coreWidth nb nP nC) inProgram outP carries (isLeafC leafL) c q off ρ s st
      c' q' off' ρ' s' st' → coreKind localL stripL leafL c' = .ident →
      ∀ col K, idIdx₁ c' off' ρ' s' col K = idIdx₂ c' off' ρ' s' col K) :
    siteDefs (coreWidth nb nP nC) inProgram outP carries (isLeafC leafL)
        (coreBlkC localL stripL leafL nb nP nC locSup₁ locDir₁ wtIdx₁ repB sLab₁ dcode)
        (coreBlkT localL stripL leafL nb nP nC tensPairs₁ tensDir₁ outLeftB repO)
        (coreBlkL localL stripL leafL nb nP nC lSup₁ lDir₁ lOut₁ idIdx₁) c q off ρ s st =
      siteDefs (coreWidth nb nP nC) inProgram outP carries (isLeafC leafL)
        (coreBlkC localL stripL leafL nb nP nC locSup₂ locDir₂ wtIdx₂ repB sLab₂ dcode)
        (coreBlkT localL stripL leafL nb nP nC tensPairs₂ tensDir₂ outLeftB repO)
        (coreBlkL localL stripL leafL nb nP nC lSup₂ lDir₂ lOut₂ idIdx₂) c q off ρ s st := by
  refine siteDefs_congr_calls (coreWidth nb nP nC) inProgram outP carries (isLeafC leafL) _ _ _ _ _ _
    (length_coreBlkC localL stripL leafL nb nP nC locSup₂ locDir₂ wtIdx₂ repB sLab₂ dcode)
    (length_coreBlkT localL stripL leafL nb nP nC tensPairs₂ tensDir₂ outLeftB repO)
    (length_coreBlkL localL stripL leafL nb nP nC lSup₂ lDir₂ lOut₂ idIdx₂) c q off ρ s st ?_ ?_ ?_
  · intro f g q' off' ρ' s' st' hc hni
    unfold coreBlkC
    cases hk : coreKind localL stripL leafL (.comp f g) with
    | «local» =>
        obtain ⟨h1, h2⟩ := hloc f g q' off' ρ' s' st' hc hni hk
        simp only [h1, h2]
    | strip =>
        obtain ⟨h1, h2⟩ := hstrip f g q' off' ρ' s' st' hc hni hk
        rw [funext h2]
        simp only [h1]
    | _ => rfl
  · intro f g q' off' ρ' s' st' hc
    unfold coreBlkT
    cases hk : coreKind localL stripL leafL (.tensor f g) with
    | tensor =>
        obtain ⟨h1, h2⟩ := htens f g q' off' ρ' s' st' hc hk
        simp only [h1, h2]
    | _ => rfl
  · intro c' q' off' ρ' s' st' hc _
    unfold coreBlkL
    cases hk : coreKind localL stripL leafL c' with
    | leaf =>
        obtain ⟨h1, h2, h3⟩ := hleaf c' q' off' ρ' s' st' hc hk
        rw [funext h1, funext fun col => funext (h2 col), funext fun col => funext (h3 col)]
    | ident =>
        simp only [hident c' q' off' ρ' s' st' hc hk]
    | _ => rfl

end Congr

end SymPlGH.Evaluation.Odd.Record
