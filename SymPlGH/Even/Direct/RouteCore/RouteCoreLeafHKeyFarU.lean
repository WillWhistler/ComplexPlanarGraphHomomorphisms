module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreLeafHKeyFar
public import SymPlGH.Even.Direct.DecoSelMirrors
public import SymPlGH.Even.Direct.RouteCore.Notation

/-!
# The keys of the word tables at the word subdivisions of an island core, from the merged table over the datum

Lemmas 14.36 and 14.37, read
along the embedding of the coupons of the datum into the datum with mirrors.

The merged table of the route lists selected words over the datum; read over the datum with mirrors
(`turnsToMirrors`) it lists the same nodes at the same keys (`getD_lookup_turnsToMirrors_iff`) and has the same typed
oracle (`tdOracleL_tableOracle_toMirrors`), so the premises of `routeCoreLeaf_hkey_mirrorF` hold for it when they hold
for the table over the datum: `routeCoreLeaf_hkey_mirrorU`.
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
/-- The walk of a core with its coupons mapped into the signature with mirrors, at the input permutations `i` and the
output permutations of the expressions with mirrors. -/
local notation "𝕎ₘ" => CoreWalk.mapSigWith (𝔘).embedIdx Wk (i) (EvenProg.outPC TL X' ws)

set_option hygiene false in
/-- The column map of the word subdivisions of a core at the walk with mirrors, at the lengths `sL` of their words. -/
local notation "𝔰ₘ" => stripColMap (M := M) (routePerm X)
  (routeTD_readerCount_lifted X (routeTyping X) _ _ (routePerm X)) (𝕎ₘ) id sL

omit [Fintype 𝔊] in
/-- **The premises of the word tables at the keys of the word subdivisions of an island core at the walk with
mirrors, from a merged table over the datum** (Lemmas 14.36 and 14.37):
`routeCoreLeaf_hkey_mirrorF` at the merged table `Tm` over the datum read over the datum with mirrors. -/
theorem routeCoreLeaf_hkey_mirrorU (x : Ctx) {dW : ℕ}
    {mvW : (routeTDatum X).Perms → Equiv.Perm (ClassVariant D DL DR C) →
      List (Σ a : Fin (𝔐).letters, Fin ((routeReaders X) a)) → List (Σ a : Fin (𝔐).letters, Fin ((routeReaders X) a))}
    (Wk : CoreWalk (routeTDatum X) (𝔘).signature (Equiv.Perm (ClassVariant D DL DR C)) dW mvW
      (Fin (arity x) → Fin (routeTDatum X).slotWidth))
    {Λ : Type} [CommGroup Λ] {val : Λ →* (routeLetters X).K.Kˣ} {hsize : ∀ b, 0 < M.size b}
    (Ev : CoreEval Wk M hsize Λ val) (localL stripL leafL : ℕ → Bool) {carries₀ : Fin (𝔘).signature.coupons → Bool}
    (carries : Fin (𝔐).signature.coupons → Bool) (hcar : ∀ k, carries ((𝔘).embedIdx k) = carries₀ k)
    {island₀ : CExpr (𝔘).signature → Bool} {island : CExpr (𝔐).signature → Bool}
    (hisl : ∀ c, island (CExpr.mapSig (𝔘).embedIdx c) = island₀ c)
    (TL : LiftedLetters (routeTDatum X) (𝔐).letters (Equiv.Perm (ClassVariant D DL DR C)))
    (X₀ : CompressedExpansion (𝔘).signature) (X' : CompressedExpansion (𝔐).signature) (ws : WordProgram)
    (hlet : ∀ y, X'.letterOf y = X₀.letterOf y)
    (i : CExpr (𝔐).signature → Equiv.Perm (ClassVariant D DL DR C))
    (hi : ∀ c, i (CExpr.mapSig (𝔘).embedIdx c) = Wk.inProgram c)
    (ho : ∀ c, EvenProg.outPC TL X' ws (CExpr.mapSig (𝔘).embedIdx c) = Wk.outP c)
    (sL : CoreVisit.Of (𝕎ₘ) → ℕ)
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
    {v₀ V : RowVisit (𝔘).signature (Equiv.Perm (ClassVariant D DL DR C))
      (Fin (arity x) → Fin (routeTDatum X).slotWidth) (fun z => (Wk.AL z).Sel) dW}
    (hv : RowVisits Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL carries₀ island₀ v₀ V) (hoff₀ : v₀.off = 0)
    {cl U : CExpr (𝔘).signature} (hn : V.node = .comp cl U) {t β : ℕ}
    (h₀ : ∃ vv, EvenProg.SubAt c 0 0 (CExpr.mapSig (𝔘).embedIdx U) t vv)
    (hoffp : V.off + nWord (CExpr.mapSig (𝔘).embedIdx cl) =
      (EvenProg.envOffProgram Tb LB Gl 𝔐 (Equiv.Perm (ClassVariant D DL DR C)) dE).run (e, t))
    (lo : Letter → Fin (𝔐).letters)
    (hreaders₀ : ∀ l a, (routeTDatum X).readerCount (TL.lo l a) = (𝔐).readerCount a) (Pd : DecoProgram)
    (Tm : List (ℕ × DecoSel 𝔘 ℕ)) (vals : ℕ → (routeTDatum X).Perms)
    (lifts : List (List (Equiv.Perm (ClassVariant D DL DR C))))
    (trLabel : ℕ) (htr : ∀ l, stripL l = true → l ≠ trLabel)
    (hroot : WordNodesFit (R₀ := 𝔘) TL X₀ ws (fun _ J off => ∀ l a b, J = .table l a b → stripL l = true →
      l ≠ trLabel → ∃ n, (Tm.lookup off).getD (.lit []) = .cat (.ref n 0 true) (.ref n 0 false) ∧
        (n < (PP.run x).length ∧ TabNodeSorts 𝔗 (𝔛).letterOf (routeWordLabelStarts X st mk PP x) (PP.run x) n))
      v₀.ρ v₀.node v₀.off)
    (hot₀ : ∀ off, off < nWord v₀.node → EvenProg.otAt e.2.2.2.2.1 off =
      (tdOracleL (R₀ := 𝔘) TL lo hreaders₀ Pd (tableOracle (normTurns Pd.len
        (wordKinds (R₀ := 𝔘) stripL trLabel v₀.node) Tm) vals) lifts off).tokens)
    (XW : CompressedExpansion (𝔐).signature)
    (htab : ∀ l u v e', XW.table l u v = some e' → ∃ e, (routeTableSide X).table l u v = some e)
    (hstrip : ∀ l, stripL l = true → routeStripL X l = true)
    (hXW : ∃ E ps, CExpr.expandVars XW Wk.ws (CExpr.mapSig (𝔘).embedIdx v₀.node) = some (E, ps))
    (hfar : WordNodesFit (R₀ := 𝔘) TL X₀ ws (fun _ J off => ∀ l a b, J = .table l a b → stripL l = true → ∀ n,
      (Tm.lookup off).getD (.lit []) = .cat (.ref n 0 true) (.ref n 0 false) →
      ∀ A Y, portWordAt Wk.ws b = Y ++ (enlargedLegWord A ++ WordNode.dualWord Y) →
        (((PP.run x).word n).map Prod.fst).map (routeEx X).letterOf = Y.map (routeEx X).letterOf) v₀.ρ v₀.node v₀.off)
    (hV : ∀ w tv st' l a b w₁ Cc w₂ n, CoreReachedAt (𝕎ₘ) (Ev.mapSigWith (f := (𝔘).embedIdx) i
      (EvenProg.outPC TL X' ws)) leafL (routeWordClasses X M hML hcol hrow).classes carries
      (CoreVisit.armCR (𝕎ₘ) (CoreVisit.ofRow (𝕎ₘ) (V.mapNode (𝔘).embedIdx)) (CExpr.mapSig (𝔘).embedIdx cl)
        (CExpr.mapSig (𝔘).embedIdx U), t, β) (w, tv, st') →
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
            𝔰ₘ w z col) ∧
        tabNodeLift (𝔗).σ (fun y => routeUntyped X (routeTyping X) ((routeTD X (routeTyping X)).lo y))
          (typedDecoProgram 𝔗 (𝔛).letterOf (routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X))
            (PP.run x)) (typedAddr n (stripLift 𝔗 (𝔛).letterOf (PP.run x) n false w.row.ρ)) false w.row.ρ =
          (CoreVisit.stripChild (𝕎ₘ) (CoreVisit.armCR (𝕎ₘ) w (.table l a b)
            (.tensor (.identity w₁) (.tensor Cc (.identity w₂))))).row.ρ)
    (jbAt : ℕ → ℕ × Bool)
    (hjb : ∀ t', (EvenProg.routeStripJbAt LB e t').1 < (PP.run x).length →
      jbAt t' = EvenProg.routeStripJbAt LB e t') :
    ∀ w tv st' f g, CoreReachedAt (𝕎ₘ) (Ev.mapSigWith (f := (𝔘).embedIdx) i (EvenProg.outPC TL X' ws)) leafL
      (routeWordClasses X M hML hcol hrow).classes carries (coreAtMapSigWith (𝔘).embedIdx i (EvenProg.outPC TL X' ws)
        (CoreVisit.armCR Wk (CoreVisit.ofRow Wk V) cl U, t, β))
      (w, tv, st') → w.row.node = .comp f g → coreKind localL stripL leafL (.comp f g) = .strip →
      ∀ jb, jb = jbAt (EvenProg.rootAt tv (.comp f g)) →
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
            𝔰ₘ w z col) ∧
        tabNodeLift (𝔗).σ (fun y => routeUntyped X (routeTyping X) ((routeTD X (routeTyping X)).lo y))
          (typedDecoProgram 𝔗 (𝔛).letterOf (routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X))
            (PP.run x)) (typedAddr jb.1 (stripLift 𝔗 (𝔛).letterOf (PP.run x) jb.1 jb.2 w.row.ρ)) jb.2 w.row.ρ =
          (CoreVisit.stripChild (𝕎ₘ) (CoreVisit.armCR (𝕎ₘ) w f g)).row.ρ := by
  exact routeCoreLeaf_hkey_mirrorF X M hML hcol hrow (arity := arity) (stP := stP) (cutsP := cutsP) (NTP := NTP)
    (KDP := KDP) (S := S) (st := st) (mk := mk) (letterCup := letterCup) (PP := PP) (hpos₀ := hpos₀) (Dom := Dom)
    (x := x) (Wk := Wk) (Ev := Ev) (localL := localL) (stripL := stripL) (leafL := leafL) (carries := carries)
    (hcar := hcar) (hisl := hisl) (TL := TL) (X₀ := X₀) (X' := X') (ws := ws) (hlet := hlet) (i := i) (hi := hi)
    (ho := ho) (sL := sL) (he := he) (hv := hv) (hoff₀ := hoff₀) (hn := hn) (h₀ := h₀) (hoffp := hoffp) (lo := lo)
    (hreaders₀ := hreaders₀) (Pd := Pd) (Tm := turnsToMirrors Tm) (vals := vals) (lifts := lifts)
    (trLabel := trLabel) (htr := htr)
    (hroot := WordNodesFit.mono (fun _ J off h l a b hJ hs ht => by
        obtain ⟨n, hn, hr⟩ := h l a b hJ hs ht
        exact ⟨n, (getD_lookup_turnsToMirrors_iff Tm off n).2 hn, hr⟩) v₀.ρ v₀.node v₀.off hroot)
    (hot₀ := fun off hoff => (hot₀ off hoff).trans (congrArg _ (tdOracleL_tableOracle_toMirrors (R := 𝔘) TL lo
        hreaders₀ Pd Pd.len _ Tm vals lifts off).symm))
    (XW := XW) (htab := htab) (hstrip := hstrip) (hXW := hXW)
    (hfar := WordNodesFit.mono (fun _ J off h l a b hJ hs n hlk A Y hb =>
        h l a b hJ hs n ((getD_lookup_turnsToMirrors_iff Tm off n).1 hlk) A Y hb) v₀.ρ v₀.node v₀.off hfar)
    (hV := fun w tv st' l a b w₁ Cc w₂ n hR hnode hsl hlk =>
        hV w tv st' l a b w₁ Cc w₂ n hR hnode hsl ((getD_lookup_turnsToMirrors_iff Tm _ n).1 hlk))
    (jbAt := jbAt) (hjb := hjb)

end Route

end SymPlGH.Record.Direct
