module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreLeafInputs
public import SymPlGH.Even.Direct.RouteCore.RouteCoreLeafHKey
public import SymPlGH.Even.Direct.Core.CoreStripNodes
public import SymPlGH.Even.Direct.RouteStrip.RouteStripKeyRoot
public import SymPlGH.Even.Direct.Core.CoreRootWordFits
public import SymPlGH.Even.Direct.RouteCore.Notation

/-!
# The keys of the word tables at the word subdivisions of an island core from the root of the text

Lemmas 14.36 and 14.37. The premises of the
word tables at the keys of the word subdivisions of an island core (`routeCoreLeaf_hkey`) that concern the strip
tables follow from the facts at the root of the walk of the text: at every strip table other than the transports the
merged table lists a node read forward and then as its dual, a node of the program passing the sort condition, and the
oracle table of the environment holds the typed oracle below the word nodes of the text. Carried to the root of the core
(`stripKeyFit_root`, `wordNodesFit_coreRoot`), they give the condition of the keys at every reached word subdivision,
and the node read there is a node of the program passing the sort condition (`coreReached_stripNode`):
`routeCoreLeaf_hkey_of_root`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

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


set_option hygiene false in
/-- The untyped datum of the route with mirrors. -/
local notation "𝔐" => ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)).withMirrors


set_option hygiene false in
/-- The column map of the word subdivisions of a core at the route, at the lengths `sL` of their words. -/
local notation "𝔰" => stripColMap (M := M) (routePerm X)
  (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) Wk id sL

omit [Fintype 𝔊] in
/-- **The premises of the word tables at the keys of the word subdivisions of an island core, from the root of the
text** (Lemmas 14.36 and 14.37): at an island core `.comp cl U` reached by the walk of the text from a root at the
offset `0`, when the strip labels are not the label of the transports, at every strip table of the root the merged
table lists a node read forward and then as its dual, a node of the program passing the sort condition (`hroot`),
and the oracle table of the environment holds the typed oracle over the split table at every offset below the word
nodes of the root (`hot`), the premises of the word tables hold at the key read at the root token of every reached
word subdivision, at its lines (`hTN`) and its typing, column map and child lift (`hV`). -/
theorem routeCoreLeaf_hkey_of_root (x : Ctx) {dW : ℕ}
    {mvW : (routeTDatum X).Perms → Equiv.Perm (ClassVariant D DL DR C) →
      List (Σ a : Fin (𝔐).letters, Fin ((routeReaders X) a)) → List (Σ a : Fin (𝔐).letters, Fin ((routeReaders X) a))}
    (Wk : CoreWalk (routeTDatum X) (𝔐).signature (Equiv.Perm (ClassVariant D DL DR C)) dW mvW
      (Fin (arity x) → Fin (routeTDatum X).slotWidth))
    {Λ : Type} [CommGroup Λ] {val : Λ →* (routeLetters X).K.Kˣ} {hsize : ∀ b, 0 < M.size b}
    (Ev : CoreEval Wk M hsize Λ val) (localL stripL leafL : ℕ → Bool) (carries : Fin (𝔐).signature.coupons → Bool)
    (sL : CoreVisit.Of Wk → ℕ)
    {lawsE : (routeTDatum X).Laws} {ME : MoritaLines (routeTDatum X) lawsE} {hsizeE : ∀ b, 0 < ME.size b}
    {ΛE : Type} [CommGroup ΛE] {valE : ΛE →* (routeLetters X).K.Kˣ} {Tb : EvenTables ME hsizeE ΛE valE}
    {LB : EvenProg.LedgerOps ΛE} {Gl : List ℕ} {dE : ℕ}
    {act_e : Equiv.Perm (ClassVariant D DL DR C) → (routeTDatum X).Perms → (routeTDatum X).Perms}
    {XE : CompressedExpansion (𝔐).signature} {letterP : Program (ℕ × Bool) ℕ CompileProg.PB NB}
    {letter_run : ∀ a, letterP.run a = (XE.letterOf a).val} {codeE : (routeTDatum X).Perms ↪ Fin dE} {d₀ : ℕ}
    {code₀ : (𝔐).Perms ↪ Fin d₀} {c : CExpr (𝔐).signature} {P₀ : DecoProgram} {yE : List (Fin dE)}
    {TE : LiftedLetters (routeTDatum X) (𝔐).letters (Equiv.Perm (ClassVariant D DL DR C))}
    {bE : EvenProg.TDBase Tb Gl} {e : EvenProg.WEnvL Tb Gl 𝔐 (Equiv.Perm (ClassVariant D DL DR C)) dE}
    (he : (EvenProg.envLP Tb LB Gl TE XE letterP letter_run codeE act_e code₀).run (((c, P₀), yE), bE) = e)
    {island : CExpr (𝔐).signature → Bool}
    {v₀ vR : RowVisit (𝔐).signature (Equiv.Perm (ClassVariant D DL DR C))
      (Fin (arity x) → Fin (routeTDatum X).slotWidth) (fun z => (Wk.AL z).Sel) dW}
    (hv : RowVisits Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL carries island v₀ vR) (hoff₀ : v₀.off = 0)
    {cl U : CExpr (𝔐).signature} (hn : vR.node = .comp cl U) {t β : ℕ}
    (h₀ : ∃ vv, EvenProg.SubAt c 0 0 U t vv)
    (hoffp : vR.off + nWord cl = (EvenProg.envOffProgram Tb LB Gl 𝔐 (Equiv.Perm (ClassVariant D DL DR C)) dE).run (e, t))
    (TL : LiftedLetters (routeTDatum X) (𝔐).letters (Equiv.Perm (ClassVariant D DL DR C)))
    (X' : CompressedExpansion (𝔐).signature) (ws : WordProgram) (lo : Letter → Fin (𝔐).letters)
    (hreaders₀ : ∀ l a, (routeTDatum X).readerCount (TL.lo l a) = (𝔐).readerCount a) (Pd : DecoProgram)
    (Tm : List (ℕ × DecoSel 𝔐 ℕ)) (vals : ℕ → (routeTDatum X).Perms)
    (lifts : List (List (Equiv.Perm (ClassVariant D DL DR C))))
    (houtP : ∀ g, Wk.outP g = EvenProg.outPC TL X' ws g)
    (trLabel : ℕ) (htr : ∀ l, stripL l = true → l ≠ trLabel)
    (hroot : WordNodesFit TL X' ws (fun _ J off => ∀ l a b, J = .table l a b → stripL l = true → l ≠ trLabel →
      ∃ n, (Tm.lookup off).getD (.lit []) = .cat (.ref n 0 true) (.ref n 0 false) ∧
        (n < (PP.run x).length ∧ TabNodeSorts 𝔗 (𝔛).letterOf (routeWordLabelStarts X st mk PP x) (PP.run x) n))
      v₀.ρ v₀.node v₀.off)
    (hot : ∀ off, off < nWord v₀.node → EvenProg.otAt e.2.2.2.2.1 off =
      (tdOracleL TL lo hreaders₀ Pd (tableOracle (normTurns Pd.len (wordKinds stripL trLabel v₀.node) Tm) vals) lifts
        off).tokens)
    (hTN : ∀ w tv st' l a b w₁ Cc w₂ n, CoreReachedAt Wk Ev leafL (routeWordClasses X M hML hcol hrow).classes carries
      (CoreVisit.armCR Wk (CoreVisit.ofRow Wk vR) cl U, t, β) (w, tv, st') →
      w.row.node = .comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂))) → stripL l = true →
      (Tm.lookup w.row.off).getD (.lit []) = .cat (.ref n 0 true) (.ref n 0 false) →
      TabNodeLines 𝔗 (𝔛).letterOf (PP.run x) (M := M) n)
    (hV : ∀ w tv st' l a b w₁ Cc w₂ n, CoreReachedAt Wk Ev leafL (routeWordClasses X M hML hcol hrow).classes carries
      (CoreVisit.armCR Wk (CoreVisit.ofRow Wk vR) cl U, t, β) (w, tv, st') →
      w.row.node = .comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂))) → stripL l = true →
      (Tm.lookup w.row.off).getD (.lit []) = .cat (.ref n 0 true) (.ref n 0 false) →
        TypesNode 𝔗 (𝔛).letterOf (routeWordLabelStarts X st mk PP x) (routeWordTwists X S st x) (PP.run x) n
          (stripLift 𝔗 (𝔛).letterOf (PP.run x) n false w.row.ρ) ∧
        (∀ z, Dom x z → ∀ col, M.leftOf (DecoSel.den
          (typedDecoProgram 𝔗 (𝔛).letterOf (routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X))
            (PP.run x))
          (typedRd (routeTD X (routeTyping X)).lo (routeSlotTwistR X) (PP.run x) (routeUntyped X (routeTyping X))
            (routeUntyped_readerCount X (routeTyping X) _ _) (routeWordKappa X S st mk PP x) (𝔡 x) (𝔭 x) z)
          (.ref (typedAddr n (stripLift 𝔗 (𝔛).letterOf (PP.run x) n false w.row.ρ)) 1 false)) col =
            𝔰 w z col) ∧
        tabNodeLift (𝔗).σ (fun y => routeUntyped X (routeTyping X) ((routeTD X (routeTyping X)).lo y))
          (typedDecoProgram 𝔗 (𝔛).letterOf (routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X))
            (PP.run x)) (typedAddr n (stripLift 𝔗 (𝔛).letterOf (PP.run x) n false w.row.ρ)) false w.row.ρ =
          (CoreVisit.stripChild Wk (CoreVisit.armCR Wk w (.table l a b)
            (.tensor (.identity w₁) (.tensor Cc (.identity w₂))))).row.ρ) :
    ∀ w tv st' f g, CoreReachedAt Wk Ev leafL (routeWordClasses X M hML hcol hrow).classes carries
      (CoreVisit.armCR Wk (CoreVisit.ofRow Wk vR) cl U, t, β)
      (w, tv, st') → w.row.node = .comp f g → coreKind localL stripL leafL (.comp f g) = .strip →
      ∀ jb, jb = EvenProg.routeStripJbAt LB e (EvenProg.rootAt tv (.comp f g)) →
        jb.1 < (PP.run x).length ∧
        TypesNode 𝔗 (𝔛).letterOf (routeWordLabelStarts X st mk PP x) (routeWordTwists X S st x) (PP.run x) jb.1
          (stripLift 𝔗 (𝔛).letterOf (PP.run x) jb.1 jb.2 w.row.ρ) ∧
        TabNodeLines 𝔗 (𝔛).letterOf (PP.run x) (M := M) jb.1 ∧
        TabNodeSorts 𝔗 (𝔛).letterOf (routeWordLabelStarts X st mk PP x) (PP.run x) jb.1 ∧
        (∀ z, Dom x z → ∀ col, M.leftOf (DecoSel.den
          (typedDecoProgram 𝔗 (𝔛).letterOf (routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X))
            (PP.run x))
          (typedRd (routeTD X (routeTyping X)).lo (routeSlotTwistR X) (PP.run x) (routeUntyped X (routeTyping X))
            (routeUntyped_readerCount X (routeTyping X) _ _) (routeWordKappa X S st mk PP x) (𝔡 x) (𝔭 x) z)
          (.ref (typedAddr jb.1 (stripLift 𝔗 (𝔛).letterOf (PP.run x) jb.1 jb.2 w.row.ρ)) 1 jb.2)) col =
            𝔰 w z col) ∧
        tabNodeLift (𝔗).σ (fun y => routeUntyped X (routeTyping X) ((routeTD X (routeTyping X)).lo y))
          (typedDecoProgram 𝔗 (𝔛).letterOf (routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X))
            (PP.run x)) (typedAddr jb.1 (stripLift 𝔗 (𝔛).letterOf (PP.run x) jb.1 jb.2 w.row.ρ)) jb.2 w.row.ρ =
          (CoreVisit.stripChild Wk (CoreVisit.armCR Wk w f g)).row.ρ := by
  have hroot₀ := hroot
  rw [hoff₀] at hroot₀
  have hfit₀ := stripKeyFit_root TL X' ws stripL trLabel htr (Ot := fun off => EvenProg.otAt e.2.2.2.2.1 off =
      (tdOracleL TL lo hreaders₀ Pd (tableOracle (normTurns Pd.len (wordKinds stripL trLabel v₀.node) Tm) vals) lifts
        off).tokens) v₀.ρ v₀.node hroot₀ hot
  have hkey₀ : ∀ o (_ : o = 0), WordNodesFit TL X' ws _ v₀.ρ v₀.node o := fun o h => by
    subst h
    exact hfit₀
  have hfit₁ := hkey₀ v₀.off hoff₀
  have hfitP := wordNodesFit_coreRoot TL X' ws Wk carries island houtP hv hfit₁ hn
  have hsortP := wordNodesFit_coreRoot TL X' ws Wk carries island houtP hv hroot hn
  refine routeCoreLeaf_hkey (x := x) (Wk := Wk) (Ev := Ev) (localL := localL) (stripL := stripL) (leafL := leafL)
    (carries := carries) (p₀ := (CoreVisit.armCR Wk (CoreVisit.ofRow Wk vR) cl U, t, β)) (sL := sL)
    (he := he) (h₀ := h₀) (hoffp := hoffp) (TL := TL) (X' := X') (ws := ws) (lo := lo) (hreaders₀ := hreaders₀)
    (Pd := Pd) (Tm := Tm) (kinds := wordKinds stripL trLabel v₀.node) (vals := vals) (lifts := lifts)
    (houtP := houtP) (hfit := hfitP) (hlt := fun w tv st' l a b w₁ Cc w₂ n hR hn' hsl hlk => ?_) (hTN := hTN)
    (hTS := fun w tv st' l a b w₁ Cc w₂ n hR hn' hsl hlk => ?_) (hV := hV)
  · exact (coreReached_stripNode TL X' ws Wk Ev leafL _ carries houtP (side := fun l => l ≠ trLabel) hsortP htr
      w tv st' l a b _ n hR hn' hsl hlk).1
  · exact (coreReached_stripNode TL X' ws Wk Ev leafL _ carries houtP (side := fun l => l ≠ trLabel) hsortP htr
      w tv st' l a b _ n hR hn' hsl hlk).2

end Route

end SymPlGH.Record.Direct
