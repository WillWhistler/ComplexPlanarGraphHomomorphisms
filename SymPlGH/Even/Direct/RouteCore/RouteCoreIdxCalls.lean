module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreIdxK
public import SymPlGH.Even.Direct.RouteCore.RouteCoreFieldCalls
public import SymPlGH.Even.Direct.RouteStrip.RouteStripDiagFits
public import SymPlGH.Even.Direct.RouteCore.Notation

/-!
# The word tables of the outer identities and of the word subdivisions at the calls of an island core

Lemma 14.36 (the word tables of the outer words of a word subdivision), Lemma 14.36.

The nodes called by the definitions of the enlarged root of an island core are subterms (`siteCall_subAt`); at the
first token of a subterm the environment of the expression reads the first token of the subterm (`tokAt_first`). So at
every called outer identity and word subdivision the token of the site is a word token, an identity token or a table
token, and the index programs read the word tables of the core:

* at the word subdivisions `coreWtIdx` at the start of the part of the core, the bound of the readings and its sites
  (`coreWt_hwt`, the premise `hwt` of `coreBlockProgsOf_reached`);
* at the outer identities at the route `routeCoreIdIdxIn` (`routeCore_hident`, the premise `hident`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct (CExpr CToken liftBits coreKind_strip_shapeL)
open SymPlGH.Record.Direct.CompileProg (NB BB)
open EvenProg (SubAt tokAt)

section First

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L}

/-- **At the first token of a subterm the tokens of the expression read the first token of the subterm.** -/
theorem tokAt_first {c s : CExpr R.signature} {q v : ℕ} (hs : SubAt c 0 0 s q v) :
    tokAt c.tokens q = s.tokens.getD 0 (10, 0, (0, false), (0, false)) := by
  obtain ⟨pre, post, hc, hl⟩ := EvenProg.toks_decomp c hs
  have hp := EvenProg.tokens_length_pos s
  unfold tokAt
  rw [hc, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.append_assoc,
    List.getElem?_append_right (by omega), hl, Nat.sub_self, List.getElem?_append_left hp]

end First

section Strip

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R₀ : RecordDatum L} {R : RecordDatum L}
  {laws : R.Laws} {H : Type} [Group H] [Fintype H] {T : LiftedLetters R R₀.letters H} {M : MoritaLines R laws}
  (VC : WordClasses T M)
  {δ : Type} {E : Type} {eE : BitEncoding E} {eδ : BitEncoding δ}
  (coresP : Program E (List (ℕ × ℕ × ℕ × H)) eE (listBitEncoding (coreDataBits H)))
  (sitesP : Program ((ℕ × ℕ × ℕ × H) × E) (List (ℕ × H × (ℕ × Bool) × ℕ)) (prodBitEncoding (coreDataBits H) eE)
    (listBitEncoding (stripSiteBits (prodBitEncoding NB BB))))
  (descsP : Program E (List δ) eE (listBitEncoding eδ)) (bP : Program E ℕ eE NB) (dummy : ℕ × H × (ℕ × Bool) × ℕ)
  (nt : ℕ) (wordTP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB)
  (W : ℕ) (inProgram outP : CExpr R₀.signature → H) (carries : Fin R₀.signature.coupons → Bool)
  (island : CExpr R₀.signature → Bool) (localL stripL leafL : ℕ → Bool)

/-- **At every called word subdivision the site is a word token and the program reads the word table of the core**
(the premise `hwt` of `coreBlockProgsOf_reached`): `coreWtIdx` at the start of the part of the core `i`, the bound of
the readings and the sites of the core, when the cores are listed in the order of their root tokens, the root token of
the core `i` is `pc` and the word test holds at the tokens of the tables and the identities of the expression. -/
theorem coreWt_hwt (e : E) (hpw : (coresP.run e).Pairwise fun x y => x.1 < y.1) {i : ℕ}
    (hi : i < (coresP.run e).length) {pc : ℕ} (hpc : ((coresP.run e)[i]).1 = pc) (ρc : H) {c U : CExpr R₀.signature}
    (hword : ∀ q, (tokAt c.tokens q).1 = 2 ∨ (tokAt c.tokens q).1 = 3 → wordTP.run (e, q) = true)
    {a w : ℕ} (hU : SubAt c 0 0 U a w) (off₀ : ℕ) (ρ₀ s₀ : H) (st₀ : ℕ) :
    ∀ f g q' off' ρ' s' st', SiteCall W inProgram outP carries island U a off₀ ρ₀ s₀ st₀ (.comp f g) q' off' ρ' s' st' →
      (island (.comp f g) || occReadNode carries f g) = false →
      coreKind localL stripL leafL (.comp f g) = .strip → wordTP.run (e, q') = true ∧
      ∀ col K, (coreWtIdxKP VC coresP sitesP descsP bP dummy nt).run (e, (((q', off', ρ', s'), (pc, ρc)), (col, K))) =
        coreWtIdx VC (bP.run e + (((coresP.run e).take i).flatMap fun y => sitesP.run (y, e) ++ [dummy]).length *
            coreWtWidth (descsP.run e).length nt) (descsP.run e).length nt
          (coreWtKeyOf (sitesP.run ((coresP.run e)[i], e))) coreWtTOf (.comp f g) off' ρ' s' col K := by
  intro f g q' off' ρ' s' st' hc _ hk
  refine ⟨?_, fun col K => coreWtIdxKP_run VC coresP sitesP descsP bP dummy nt e hpw hi hpc q' off' ρ' s' ρc col K
    (.comp f g)⟩
  obtain ⟨v', hv⟩ := siteCall_subAt W inProgram outP carries island hc w
  have hs := subAt_trans hU hv
  obtain ⟨l, a', b', w₁, Cc, w₂, rfl, rfl, -⟩ := coreKind_strip_shapeL hk
  refine hword q' (Or.inl ?_)
  rw [tokAt_first hs]
  simp [CExpr.tokens]

end Strip

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.TwoSorted
open SymPlGH.Record SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation
open SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record
open SymPlGH.Record.Direct.CompileProg (NB BB nameLetterProgram)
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
  (wordTP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB)
  (W : ℕ) (inProgram outP : CExpr (𝔘).signature → Equiv.Perm (ClassVariant D DL DR C))
  (carries : Fin (𝔘).signature.coupons → Bool) (island : CExpr (𝔘).signature → Bool) (localL stripL leafL : ℕ → Bool)

/-- **At every called outer identity the site is a word token and the program reads the word table of the identity**
(the premise `hident` of `coreBlockProgsOf_reached`): `routeCoreIdIdxIn` at the context read by `ctxP`, when the
token program reads the tokens of the expression and the word test holds at its tables and identities, at the nodes
`jbOf` read by `jbOfP` and the unions `uI` read by `uIP`. -/
theorem routeCore_hident (e : E) (x : Ctx) (hctx : ctxP.run e = x) (jbOf : ℕ → ℕ × Bool)
    (hjb : ∀ o, jbOfP.run (e, o) = jbOf o)
    (uI : ℕ → Fin M.blocks → Fin (routeWordClasses X M hML hcol hrow).classes → ℕ)
    (uIP : Program (E × (((ℕ × ℕ × Equiv.Perm (ClassVariant D DL DR C) × Equiv.Perm (ClassVariant D DL DR C)) ×
      (ℕ × Equiv.Perm (ClassVariant D DL DR C))) × (Fin M.blocks × Fin (routeWordClasses X M hML hcol hrow).classes)))
      ℕ (prodBitEncoding eE (prodBitEncoding (siteCorBits (Equiv.Perm (ClassVariant D DL DR C)))
        (prodBitEncoding (finBitEncoding M.blocks) (finBitEncoding (routeWordClasses X M hML hcol hrow).classes)))) NB)
    (huI : ∀ t off ρ σ cor col K', uIP.run (e, (((t, off, ρ, σ), cor), (col, K'))) = uI off col K')
    {c U : CExpr (𝔘).signature}
    (htokE : ∀ q, tokAtP.run (e, q) = EvenProg.tokAt c.tokens q)
    (hword : ∀ q, (EvenProg.tokAt c.tokens q).1 = 2 ∨ (EvenProg.tokAt c.tokens q).1 = 3 → wordTP.run (e, q) = true)
    {a w : ℕ} (hU : EvenProg.SubAt c 0 0 U a w) (off₀ : ℕ) (ρ₀ s₀ : Equiv.Perm (ClassVariant D DL DR C)) (st₀ : ℕ)
    (pc : ℕ) (ρc : Equiv.Perm (ClassVariant D DL DR C)) :
    ∀ c' q' off' ρ' s' st', SiteCall W inProgram outP carries island U a off₀ ρ₀ s₀ st₀ c' q' off' ρ' s' st' →
      coreKind localL stripL leafL c' = .ident → wordTP.run (e, q') = true ∧
      ∀ col K', (routeIdIdxKP X M hML hcol hrow arity stP cutsP NTP KDP S st mk letterCup PP MKP WP hpos₀ hMK hWP hrS
          hrG dflt K F ctxP tokAtP jbOfP uIP).run (e, (((q', off', ρ', s'), (pc, ρc)), (col, K'))) =
        routeCoreIdIdxIn X M hML hcol hrow arity stP cutsP NTP KDP S st mk letterCup PP MKP WP hpos₀ hMK hWP hrS hrG
          dflt K F x jbOf uI c' off' ρ' s' col K' := by
  intro c' q' off' ρ' s' st' hc hk
  obtain ⟨v', hv⟩ := siteCall_subAt W inProgram outP carries island hc w
  have hs := subAt_trans hU hv
  obtain ⟨jb, rfl⟩ := coreKind_eq_ident localL stripL leafL hk
  have ht : EvenProg.tokAt c.tokens q' = idTok jb := by
    rw [tokAt_first hs]
    rfl
  refine ⟨hword q' (Or.inr (by rw [ht])), fun col K' => ?_⟩
  exact routeIdIdxKP_run X M hML hcol hrow arity stP cutsP NTP KDP S st mk letterCup PP MKP WP hpos₀ hMK hWP hrS hrG
    dflt K F ctxP tokAtP jbOfP e x hctx jbOf hjb uI uIP huI q' jb ((htokE q').trans ht) off' ρ' s' (pc, ρc) col K'

end Route

end SymPlGH.Record.Direct
