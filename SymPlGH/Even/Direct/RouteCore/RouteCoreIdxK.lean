module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreFieldIdx
public import SymPlGH.Evaluation.Odd.Record.Core.CoreBlockKeyed
public import SymPlGH.Evaluation.Odd.Record.Core.CoreWtBaseP
public import SymPlGH.Even.Direct.RouteCore.RouteCoreIdentLt
public import SymPlGH.Even.Direct.RouteStrip.RouteStripLiftP
public import SymPlGH.Even.Direct.RouteCore.Notation

/-!
# The indices of the word tables of the outer identities and of the word subdivisions at a site and a core

Lemma 14.36 (the word tables of the outer words of a word subdivision), Lemma 14.36.

The two index fields of the programs of the blocks of a core are read at an environment, a site `(t, off, ρ, σ)`, a
core `(pc, ρc)` (its root token and the right lift of its site), a column and a class:

* the word table of a word subdivision (`coreWtIdxKP`): the program `wtIdxFP` at the start of the part of the core
  rooted at `pc` (`coreWtBaseP`), the number of the readings (`coreWtMP`) and the sites of that core
  (`coreWtSitesAtProgram`); at the root token of the core `i` it reads `coreWtIdx` at the start, the bound and the sites of
  the core `i` (`coreWtIdxKP_run`);
* the word table of an outer identity at the route (`routeIdIdxKP`): the program `idIdxFP` at the fibres of the
  readings of the labels, the number of the nodes of the program, the token of the site carrying the node read by
  `jbOfP` at the offset of the site (`idxTokJbProgram`: the node of the strip value of the word subdivision of the identity)
  and the lift of the typed copy of that node (`routeStripLiftProgram`), and the union read by `uIP` where the node is read
  in the orientation `true`; at the token of an identity it reads `routeCoreIdIdxIn` at the nodes read by `jbOfP`
  (`routeIdIdxKP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct (CExpr liftBits)
open SymPlGH.Record.Direct.CompileProg (NB BB)

section Strip

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type}
  [Group H] [Fintype H] {T : LiftedLetters R n H} {M : MoritaLines R laws} (VC : WordClasses T M)
  {δ : Type} {E : Type} {eE : BitEncoding E} {eδ : BitEncoding δ}
  (coresP : Program E (List (ℕ × ℕ × ℕ × H)) eE (listBitEncoding (coreDataBits H)))
  (sitesP : Program ((ℕ × ℕ × ℕ × H) × E) (List (ℕ × H × (ℕ × Bool) × ℕ)) (prodBitEncoding (coreDataBits H) eE)
    (listBitEncoding (stripSiteBits (prodBitEncoding NB BB))))
  (descsP : Program E (List δ) eE (listBitEncoding eδ)) (bP : Program E ℕ eE NB) (dummy : ℕ × H × (ℕ × Bool) × ℕ)
  (nt : ℕ)

set_option hygiene false in
/-- The inputs of the index fields: an environment, a site and a core, a column and a class. -/
local notation "𝕀" => E × (((ℕ × ℕ × H × H) × (ℕ × H)) × (Fin M.blocks × Fin VC.classes))

set_option hygiene false in
/-- The encoding of the inputs of the index fields. -/
local notation "𝕀𝔹" => prodBitEncoding eE (prodBitEncoding (siteCorBits H)
  (prodBitEncoding (finBitEncoding M.blocks) (finBitEncoding VC.classes)))

/-- The environment and the root token of the core of an input of the index fields. -/
def idxCorProgram : Program 𝕀 (E × ℕ) 𝕀𝔹 (prodBitEncoding eE NB) :=
  (projectFirst _ _).fanout ((projectFirst _ _).comp ((projectSecond _ _).comp ((projectFirst _ _).comp
    (projectSecond _ _))))

/-- The offset of the site of an input of the index fields. -/
def idxOffProgram : Program 𝕀 ℕ 𝕀𝔹 NB :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectFirst _ _).comp ((projectFirst _ _).comp
    (projectSecond _ _))))

/-- The column of an input of the index fields. -/
def idxColProgram : Program 𝕀 (Fin M.blocks) 𝕀𝔹 (finBitEncoding M.blocks) :=
  (projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _))

/-- The class of an input of the index fields. -/
def idxClsProgram : Program 𝕀 (Fin VC.classes) 𝕀𝔹 (finBitEncoding VC.classes) :=
  (projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond _ _))

@[simp] theorem idxCorProgram_run (e : E) (t off pc : ℕ) (ρ σ ρc : H) (col : Fin M.blocks) (K : Fin VC.classes) :
    (idxCorProgram VC (eE := eE)).run (e, (((t, off, ρ, σ), (pc, ρc)), (col, K))) = (e, pc) := rfl

@[simp] theorem idxOffProgram_run (e : E) (t off pc : ℕ) (ρ σ ρc : H) (col : Fin M.blocks) (K : Fin VC.classes) :
    (idxOffProgram VC (eE := eE)).run (e, (((t, off, ρ, σ), (pc, ρc)), (col, K))) = off := rfl

@[simp] theorem idxColProgram_run (e : E) (t off pc : ℕ) (ρ σ ρc : H) (col : Fin M.blocks) (K : Fin VC.classes) :
    (idxColProgram VC (eE := eE)).run (e, (((t, off, ρ, σ), (pc, ρc)), (col, K))) = col := rfl

@[simp] theorem idxClsProgram_run (e : E) (t off pc : ℕ) (ρ σ ρc : H) (col : Fin M.blocks) (K : Fin VC.classes) :
    (idxClsProgram VC (eE := eE)).run (e, (((t, off, ρ, σ), (pc, ρc)), (col, K))) = K := rfl

/-- **The index of the word table of a word subdivision at a site and a core, as a program** (Lemma 14.36): `wtIdxFP`
at the start of the part of the core rooted at the root token of the core, the number of the readings and its sites.
-/
def coreWtIdxKP : Program 𝕀 ℕ 𝕀𝔹 NB :=
  wtIdxFP VC nt ((coreWtBaseP coresP sitesP descsP bP dummy nt).comp (idxCorProgram VC))
    ((coreWtMP descsP).comp (idxCorProgram VC)) (idxOffProgram VC) ((coreWtSitesAtProgram coresP sitesP).comp (idxCorProgram VC))
    (idxColProgram VC) (idxClsProgram VC)

/-- **At the root token of the core `i` the program reads the word table of a word subdivision** (`coreWtIdx` at the
start `bW` of the part of the core, the bound `mW` of the readings and the sites of the core), when the cores are
listed in the order of their root tokens. -/
theorem coreWtIdxKP_run (e : E) (hpw : (coresP.run e).Pairwise fun x y => x.1 < y.1) {i : ℕ}
    (hi : i < (coresP.run e).length) {pc : ℕ} (hpc : ((coresP.run e)[i]).1 = pc) (t off : ℕ) (ρ σ ρc : H)
    (col : Fin M.blocks) (K : Fin VC.classes) {S : CouponSignature n} (c : CExpr S) :
    (coreWtIdxKP VC coresP sitesP descsP bP dummy nt).run (e, (((t, off, ρ, σ), (pc, ρc)), (col, K))) =
      coreWtIdx VC (bP.run e + (((coresP.run e).take i).flatMap fun y => sitesP.run (y, e) ++ [dummy]).length *
          coreWtWidth (descsP.run e).length nt) (descsP.run e).length nt
        (coreWtKeyOf (sitesP.run ((coresP.run e)[i], e))) coreWtTOf c off ρ σ col K := by
  rw [coreWtIdxKP, wtIdxFP_run (S := S) VC nt _ _ _ _ _ _ _ c ρ σ]
  simp only [Program.comp_run, idxCorProgram_run, idxOffProgram_run, idxColProgram_run, idxClsProgram_run]
  subst hpc
  rw [coreWtBaseProgram_run_getElem coresP sitesP descsP bP dummy nt e hpw hi, coreWtMP_run,
    coreWtSitesAtProgram_run_getElem coresP sitesP e hpw hi]

end Strip

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.TwoSorted
open SymPlGH.Record SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation
open SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record
open SymPlGH.Record.Direct.CompileProg (NB BB nameLetterProgram ifProgram ifProgram_run)
open PlanarCounting.Statement (ExactFieldPresentation)

attribute [local instance] SymPlGH.Statement.Presentation.numberField
  PlanarCounting.Statement.ExactFieldPresentation.numberField

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

open scoped Notation.𝔗 Notation.𝔏 Notation.𝔘 Notation.𝔛 Notation.𝔞 Notation.𝔊

variable (M : MoritaLines (routeTDatum X) (routeTD_laws X (routeTyping X)))

variable (hML : M.isLine = EvenDatumCore.nameIsLine (typedNameCarriers
    (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X) (routeLabelledName X (routeTyping X))))
  (hcol : ∀ x, M.isLine x → ∀ i c, ∃ b, 0 < M.mult x i b c)
  (hrow : ∀ x, M.isLine x → ∀ i b, ∃ c, 0 < M.mult x i b c)

open scoped Notation.𝔎 Notation.𝔱 Notation.𝔙

variable {Ctx : Type} {bits : BitEncoding Ctx} (arity : Ctx → ℕ) (stP : Program Ctx MacroState bits macroStateBits)
  (cutsP : Program Ctx (List (ℕ × ℕ)) bits (listBitEncoding (prodBitEncoding NB NB)))
  {b : ℕ} (NTP : CompileProg.NodeTablePrograms (routeTableSide X).NT b)
  (KDP : Program Ctx (List (Fin ((routeTDatum X).letters + 1))) bits (kindListBits (routeTDatum X).letters))
  (S : Ctx → SharedPositions 𝔘)

variable (st : Ctx → MacroState) (mk : Ctx → StartMarks)
  (letterCup : ∀ a : Letter, OExpr (𝔘).signature [] [(𝔛).letterOf a, (𝔛).letterOf (dualLetter a)])

open scoped Notation.𝔴 Notation.𝔠

variable (PP : Program Ctx DecoProgram bits decoProgramBits)

variable (MKP : Program Ctx (List ((ℕ × ℕ) × ℕ)) bits (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB)))
  (WP : Program Ctx (List GroupWordNode) bits (listBitEncoding EvenProg.gwBits))

variable (hpos₀ : ∀ a, 0 < (𝔘).readerCount a) (hMK : ∀ x, MKP.run x = (mk x).1)
  (hWP : ∀ x, WP.run x = (S x).words)

variable {r : ℕ} (hrS : Fintype.card (Σ a : Fin (routeTDatum X).letters, Fin ((routeTDatum X).readerCount a)) ≤ r)
  [Fintype 𝔊] (hrG : Fintype.card 𝔊 ≤ r) (dflt : Fin r)

open scoped Notation.𝔚 Notation.𝔭_routeCore Notation.𝔡

variable (e₀ : Ctx → OExpr (𝔘).signature [] []) (ps : Ctx → List ℕ)
  (hE : ∀ x, CExpr.expandVars 𝔛 (𝔴 x) (𝔠 x) = some (⟨[], [], e₀ x⟩, ps x))

variable (K F : LabelSegment bits (routeTDatum X).slotWidth r arity)
  (Dom : (x : Ctx) → (Fin (arity x) → Fin (routeTDatum X).slotWidth) → Prop)

open scoped Notation.𝔇_routeCore

variable {E : Type} {eE : BitEncoding E} (ctxP : Program E Ctx eE bits)
  (tokAtP : Program (E × ℕ) CToken (prodBitEncoding eE NB) ctokenBits)
  (jbOfP : Program (E × ℕ) (ℕ × Bool) (prodBitEncoding eE NB) (prodBitEncoding NB BB))

set_option hygiene false in
/-- The inputs of the index fields at the route. -/
local notation "𝕀" => E × (((ℕ × ℕ × Equiv.Perm (ClassVariant D DL DR C) × Equiv.Perm (ClassVariant D DL DR C)) ×
  (ℕ × Equiv.Perm (ClassVariant D DL DR C))) × (Fin M.blocks × Fin (routeWordClasses X M hML hcol hrow).classes))

set_option hygiene false in
/-- The encoding of the inputs of the index fields at the route. -/
local notation "𝕀𝔹" => prodBitEncoding eE (prodBitEncoding (siteCorBits (Equiv.Perm (ClassVariant D DL DR C)))
  (prodBitEncoding (finBitEncoding M.blocks) (finBitEncoding (routeWordClasses X M hML hcol hrow).classes)))

/-- The context of an input of the index fields. -/
def idxCtxProgram : Program 𝕀 Ctx 𝕀𝔹 bits := ctxP.comp (projectFirst _ _)

/-- The token of the site of an input of the index fields. -/
def idxTokProgram : Program 𝕀 CToken 𝕀𝔹 ctokenBits :=
  tokAtP.comp ((projectFirst _ _).fanout ((projectFirst _ _).comp ((projectFirst _ _).comp ((projectFirst _ _).comp
    (projectSecond _ _)))))

/-- The right lift of the site of an input of the index fields. -/
def idxRhoProgram : Program 𝕀 (Equiv.Perm (ClassVariant D DL DR C)) 𝕀𝔹 (liftBits (Equiv.Perm (ClassVariant D DL DR C))) :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectFirst _ _).comp
    ((projectFirst _ _).comp (projectSecond _ _)))))

/-- The node read by `jbOfP` at the offset of the site of an input of the index fields. -/
def idxJbProgram : Program 𝕀 (ℕ × Bool) 𝕀𝔹 (prodBitEncoding NB BB) :=
  jbOfP.comp ((projectFirst _ _).fanout (idxOffProgram (routeWordClasses X M hML hcol hrow)))

/-- The token of the site of an input of the index fields with the node read at its offset in place of its port. -/
def idxTokJbProgram : Program 𝕀 CToken 𝕀𝔹 ctokenBits :=
  ((projectFirst _ _).comp (idxTokProgram X M hML hcol hrow tokAtP)).fanout ((constant _ NB 0).fanout
    ((idxJbProgram X M hML hcol hrow jbOfP).fanout (constant _ (prodBitEncoding NB BB) (0, false))))

/-- **The index of the word table of an outer identity at a site, as a program** (Lemma 14.36): `idIdxFP` after the
fibres of the readings of the labels of the context, below the number of the nodes of its program, at the token of
the site carrying the node read by `jbOfP` at its offset, the lift of the typed copy of that node at the right lift of
the site (`routeStripLiftProgram`) and the member `1`; where the node is read in the orientation `true` (a left outer
identity) and is a node of the program, the index `uIP` of the union at the site. -/
def routeIdIdxKP (uIP : Program 𝕀 ℕ 𝕀𝔹 NB) : Program 𝕀 ℕ 𝕀𝔹 NB :=
  ifProgram (EvenProg.andBP ((projectSecond _ _).comp (idxJbProgram X M hML hcol hrow jbOfP))
      (EvenProg.ltP ((projectFirst _ _).comp (idxJbProgram X M hML hcol hrow jbOfP))
        (CoreProg.lengthProgram (PP.comp (idxCtxProgram X M hML hcol hrow ctxP)))))
    uIP
    (idIdxFP (routeWordClasses X M hML hcol hrow) (Fintype.equivFin (Equiv.Perm (ClassVariant D DL DR C)))
      (Fintype.equivFin 𝔊) 1 ((labelsFibreLenProgram 𝔚 K F).comp (idxCtxProgram X M hML hcol hrow ctxP))
      (CoreProg.lengthProgram (PP.comp (idxCtxProgram X M hML hcol hrow ctxP))) (idxTokJbProgram X M hML hcol hrow tokAtP jbOfP)
      (routeStripLiftProgram X PP (idxCtxProgram X M hML hcol hrow ctxP) (idxJbProgram X M hML hcol hrow jbOfP)
        (idxRhoProgram X M hML hcol hrow))
      (idxRhoProgram X M hML hcol hrow) (idxColProgram (routeWordClasses X M hML hcol hrow))
      (idxClsProgram (routeWordClasses X M hML hcol hrow)))

/-- **At the token of an outer identity the program reads the index `routeCoreIdIdxIn`** (the index `routeCoreIdIdx`
at the node read at the offset of the identity when it is a node of the program, `0` otherwise), at the context read
by `ctxP`, the nodes `jbOf` read by `jbOfP` and the unions `uI` read by `uIP`. -/
theorem routeIdIdxKP_run (e : E) (x : Ctx) (hctx : ctxP.run e = x) (jbOf : ℕ → ℕ × Bool)
    (hjb : ∀ o, jbOfP.run (e, o) = jbOf o)
    (uI : ℕ → Fin M.blocks → Fin (routeWordClasses X M hML hcol hrow).classes → ℕ) (uIP : Program 𝕀 ℕ 𝕀𝔹 NB)
    (huI : ∀ t off ρ σ cor col K', uIP.run (e, (((t, off, ρ, σ), cor), (col, K'))) = uI off col K')
    (t : ℕ) (jb : ℕ × Bool)
    (htok : tokAtP.run (e, t) = idTok jb) (off : ℕ) (ρ σ : Equiv.Perm (ClassVariant D DL DR C))
    (cor : ℕ × Equiv.Perm (ClassVariant D DL DR C)) (col : Fin M.blocks)
    (K' : Fin (routeWordClasses X M hML hcol hrow).classes) :
    (routeIdIdxKP X M hML hcol hrow arity stP cutsP NTP KDP S st mk letterCup PP MKP WP hpos₀ hMK hWP hrS hrG dflt
        K F ctxP tokAtP jbOfP uIP).run (e, (((t, off, ρ, σ), cor), (col, K'))) =
      routeCoreIdIdxIn X M hML hcol hrow arity stP cutsP NTP KDP S st mk letterCup PP MKP WP hpos₀ hMK hWP hrS hrG
        dflt K F x jbOf uI (.identity jb) off ρ σ col K' := by
  obtain ⟨pc, ρc⟩ := cor
  have hj : (idxJbProgram X M hML hcol hrow jbOfP).run (e, (((t, off, ρ, σ), (pc, ρc)), (col, K'))) = jbOf off := by
    simp only [idxJbProgram, Program.comp_run, Program.fanout_run, projectFirst_run, idxOffProgram_run, hjb]
  have ht : (idxTokJbProgram X M hML hcol hrow tokAtP jbOfP).run (e, (((t, off, ρ, σ), (pc, ρc)), (col, K'))) =
      idTok (jbOf off) := by
    simp only [idxTokJbProgram, idxTokProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, htok,
      constant_run, hj]
  have hc : (idxCtxProgram X M hML hcol hrow ctxP).run (e, (((t, off, ρ, σ), (pc, ρc)), (col, K'))) = x := by
    simp only [idxCtxProgram, Program.comp_run, projectFirst_run, hctx]
  rw [routeIdIdxKP, ifProgram_run]
  by_cases hL : (jbOf off).2 = true ∧ (jbOf off).1 < (PP.run x).length
  · have hb : (EvenProg.andBP ((projectSecond _ _).comp (idxJbProgram X M hML hcol hrow jbOfP))
        (EvenProg.ltP ((projectFirst _ _).comp (idxJbProgram X M hML hcol hrow jbOfP))
          (CoreProg.lengthProgram (PP.comp (idxCtxProgram X M hML hcol hrow ctxP))))).run
          (e, (((t, off, ρ, σ), (pc, ρc)), (col, K'))) = true := by
      simp only [EvenProg.andBP_run, EvenProg.ltP_run, Program.comp_run, projectFirst_run, projectSecond_run, hj,
        CoreProg.lengthProgram_run, hc, hL.1, hL.2, decide_true, Bool.and_self]
    rw [hb]
    simp only [↓reduceIte]
    rw [huI]
    simp only [routeCoreIdIdxIn, routeCoreIdIdx, hL.2, ↓reduceIte, hL.1]
  have hb : (EvenProg.andBP ((projectSecond _ _).comp (idxJbProgram X M hML hcol hrow jbOfP))
      (EvenProg.ltP ((projectFirst _ _).comp (idxJbProgram X M hML hcol hrow jbOfP))
        (CoreProg.lengthProgram (PP.comp (idxCtxProgram X M hML hcol hrow ctxP))))).run
        (e, (((t, off, ρ, σ), (pc, ρc)), (col, K'))) = false := by
    simp only [EvenProg.andBP_run, EvenProg.ltP_run, Program.comp_run, projectFirst_run, projectSecond_run, hj,
      CoreProg.lengthProgram_run, hc, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    by_cases h₁ : (jbOf off).2 = true
    · exact Or.inr fun h₂ => hL ⟨h₁, h₂⟩
    · exact Or.inl (by simpa using h₁)
  rw [hb]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [idIdxFP_run _ _ _ _ _ _ _ _ _ _ _ _ (jbOf off) ht]
  have hl := routeStripLiftProgram_run X PP (idxCtxProgram X M hML hcol hrow ctxP) (idxJbProgram X M hML hcol hrow jbOfP)
    (idxRhoProgram X M hML hcol hrow) (e, (((t, off, ρ, σ), (pc, ρc)), (col, K'))) x hc
  rw [hl, hj]
  simp only [Program.comp_run, projectFirst_run, projectSecond_run, hc, CoreProg.lengthProgram_run, idxRhoProgram,
    routeCoreIdIdxIn, routeCoreIdIdx]
  by_cases h₁ : (jbOf off).1 < (PP.run x).length
  · have h₂ : (jbOf off).2 = false := by simpa using fun h => hL ⟨h, h₁⟩
    simp only [h₁, h₂, ↓reduceIte, Bool.false_eq_true, idxColProgram_run, idxClsProgram_run]
  · simp only [h₁, ↓reduceIte, idxColProgram_run, idxClsProgram_run]

end Route

end SymPlGH.Record.Direct
