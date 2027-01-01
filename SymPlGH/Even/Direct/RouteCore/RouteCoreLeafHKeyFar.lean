module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreLeafHKeyMirror
public import SymPlGH.Even.Direct.RouteCore.RouteCoreStripFar
public import SymPlGH.Even.Direct.OracleFitsMapSig
public import SymPlGH.Even.Direct.RouteCore.Notation

/-!
# The keys of the word tables at the word subdivisions of an island core, from the far words and the oracle of the text

Lemmas 13.23, 14.36 and 14.37,
read along the embedding of the coupons of the datum into the datum with mirrors.

A map of coupon signatures keeps the kinds of the word nodes (`wordKinds_mapSig`), so the oracle of the environment
read below the word nodes of the root of the text is read below the word nodes of the mapped root. At every word
subdivision reached in the walk with mirrors the node listed at its strip table reads the far word of the target port
of the table (`wordNodesFit_mapSig`, `coreReached_tableFit`, `routeStrip_far_ports`), a word of old letters, so it is a
line node (`tabNodeLines_of_letters_old`). With these the premises of the word tables hold at the keys of the word
subdivisions of the island core (`routeCoreLeaf_hkey_mirror`): `routeCoreLeaf_hkey_mirrorF`.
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

section Kinds

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} (stripL : ℕ → Bool) (trLabel : ℕ)
  (f : Fin R₀.signature.coupons → Fin R₀.withMirrors.signature.coupons)

/-- **A map of the coupons into the datum with mirrors keeps the kinds of the word nodes.** -/
theorem wordKinds_mapSig : ∀ c : CExpr R₀.signature,
    wordKinds (R₀ := R₀.withMirrors) stripL trLabel (CExpr.mapSig f c) = wordKinds (R₀ := R₀) stripL trLabel c
  | .occ _ => rfl
  | .read _ => rfl
  | .table _ _ _ => rfl
  | .identity _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl
  | .select _ => rfl
  | .comp a b => by
      simp only [CExpr.mapSig, wordKinds, wordKinds_mapSig a, wordKinds_mapSig b]
  | .tensor a b => by
      simp only [CExpr.mapSig, wordKinds, wordKinds_mapSig a, wordKinds_mapSig b]

end Kinds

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
mirrors, from the far words and the oracle of the root of the text** (Lemmas 13.23, 14.36 and 14.37): as
`routeCoreLeaf_hkey_mirror`, with the oracle of the environment read below the word nodes of the root of the text
(`hot₀`), and the lines of the reached strip nodes from the far words: the mapped root expands over an expansion
`XW` whose table entries are entries of the table of the route (`hXW`, `htab`), the strip labels are strip labels of
the route, and at every strip table below the root of the text the node listed by `Tm` reads the far word of every
target port of the strip shape (`hfar`). -/
theorem routeCoreLeaf_hkey_mirrorF (x : Ctx) {dW : ℕ}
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
    (Tm : List (ℕ × DecoSel 𝔐 ℕ)) (vals : ℕ → (routeTDatum X).Perms)
    (lifts : List (List (Equiv.Perm (ClassVariant D DL DR C))))
    (trLabel : ℕ) (htr : ∀ l, stripL l = true → l ≠ trLabel)
    (hroot : WordNodesFit (R₀ := 𝔘) TL X₀ ws (fun _ J off => ∀ l a b, J = .table l a b → stripL l = true →
      l ≠ trLabel → ∃ n, (Tm.lookup off).getD (.lit []) = .cat (.ref n 0 true) (.ref n 0 false) ∧
        (n < (PP.run x).length ∧ TabNodeSorts 𝔗 (𝔛).letterOf (routeWordLabelStarts X st mk PP x) (PP.run x) n))
      v₀.ρ v₀.node v₀.off)
    (hot₀ : ∀ off, off < nWord v₀.node → EvenProg.otAt e.2.2.2.2.1 off =
      (tdOracleL TL lo hreaders₀ Pd (tableOracle (normTurns Pd.len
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
  have hv' := RowVisits.mapSigWith Wk (embedIdx_injective 𝔘) (𝔘).input_embedIdx (𝔘).output_embedIdx hi ho hcar
    hisl hv
  have hn' : (V.mapNode (𝔘).embedIdx).node =
      .comp (CExpr.mapSig (𝔘).embedIdx cl) (CExpr.mapSig (𝔘).embedIdx U) := by
    show CExpr.mapSig (𝔘).embedIdx V.node = _
    rw [hn]
    rfl
  have hfar' := wordNodesFit_mapSig (R₀ := 𝔘) TL (𝔘).embedIdx (𝔘).output_embedIdx X₀ X' ws hlet
    (Q := fun _ J off => ∀ l a b, J = .table l a b → stripL l = true → ∀ n,
      (Tm.lookup off).getD (.lit []) = .cat (.ref n 0 true) (.ref n 0 false) →
      ∀ A Y, portWordAt Wk.ws b = Y ++ (enlargedLegWord A ++ WordNode.dualWord Y) →
        (((PP.run x).word n).map Prod.fst).map (routeEx X).letterOf = Y.map (routeEx X).letterOf)
    (Q' := fun _ J off => ∀ l a b, J = .table l a b → stripL l = true → ∀ n,
      (Tm.lookup off).getD (.lit []) = .cat (.ref n 0 true) (.ref n 0 false) →
      ∀ A Y, portWordAt Wk.ws b = Y ++ (enlargedLegWord A ++ WordNode.dualWord Y) →
        (((PP.run x).word n).map Prod.fst).map (routeEx X).letterOf = Y.map (routeEx X).letterOf)
    (fun _ l s t off h l' a' b' he' => by
      cases he'
      exact h _ _ _ rfl)
    (fun _ _ _ _ _ _ _ he' => by cases he')
    (fun _ _ _ _ _ _ _ he' => by cases he')
    (fun _ _ _ _ _ _ _ he' => by cases he') v₀.ρ v₀.node v₀.off hfar
  have hfitP := wordNodesFit_coreRoot TL X' ws (𝕎ₘ) carries island (fun _ => rfl) hv' hfar' hn'
  have hTN : ∀ w tv st' l a b w₁ Cc w₂ n, CoreReachedAt (𝕎ₘ) (Ev.mapSigWith (f := (𝔘).embedIdx) i
      (EvenProg.outPC TL X' ws)) leafL (routeWordClasses X M hML hcol hrow).classes carries
      (CoreVisit.armCR (𝕎ₘ) (CoreVisit.ofRow (𝕎ₘ) (V.mapNode (𝔘).embedIdx)) (CExpr.mapSig (𝔘).embedIdx cl)
        (CExpr.mapSig (𝔘).embedIdx U), t, β) (w, tv, st') →
      w.row.node = .comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂))) → stripL l = true →
      (Tm.lookup w.row.off).getD (.lit []) = .cat (.ref n 0 true) (.ref n 0 false) →
      TabNodeLines 𝔗 (𝔛).letterOf (PP.run x) (M := M) n := by
    intro w tv st' l a b w₁ Cc w₂ n hR hnode hsl hlk
    have hQ := coreReached_tableFit TL X' ws (𝕎ₘ) (Ev.mapSigWith (f := (𝔘).embedIdx) i (EvenProg.outPC TL X' ws))
      leafL (routeWordClasses X M hML hcol hrow).classes carries (fun _ => rfl)
      (p₀ := (CoreVisit.armCR (𝕎ₘ) (CoreVisit.ofRow (𝕎ₘ) (V.mapNode (𝔘).embedIdx)) (CExpr.mapSig (𝔘).embedIdx cl)
        (CExpr.mapSig (𝔘).embedIdx U), t, β)) hfitP w tv st' l a b _ hR hnode
    have hfar'' := hQ l a b rfl hsl n hlk
    have hE0 : ∃ E ps, CExpr.expandVars XW (𝕎ₘ).ws (CoreVisit.armCR (𝕎ₘ) (CoreVisit.ofRow (𝕎ₘ)
        (V.mapNode (𝔘).embedIdx)) (CExpr.mapSig (𝔘).embedIdx cl) (CExpr.mapSig (𝔘).embedIdx U)).row.node =
        some (E, ps) := by
      have h1 := expands_of_rowVisits (𝕎ₘ).code (𝕎ₘ).act (𝕎ₘ).inProgram (𝕎ₘ).outP (𝕎ₘ).ws (𝕎ₘ).AL (𝕎ₘ).HoutL carries
        island XW (v₀.mapNode (𝔘).embedIdx) hXW (V.mapNode (𝔘).embedIdx) hv'
      rw [hn'] at h1
      exact (expands_comp_arms h1).2
    have hEw := expands_coreReached (𝕎ₘ) (Ev.mapSigWith (f := (𝔘).embedIdx) i (EvenProg.outPC TL X' ws)) leafL
      (routeWordClasses X M hML hcol hrow).classes carries XW hR hE0
    change ∃ E ps, CExpr.expandVars XW (𝕎ₘ).ws w.row.node = some (E, ps) at hEw
    rw [hnode] at hEw
    obtain ⟨E, ps, hE⟩ := (expands_comp_arms hEw).1
    obtain ⟨e', he', -⟩ := table_of_expandVars hE
    obtain ⟨e, he⟩ := htab l _ _ e' he'
    obtain ⟨A, Y, -, -, hY, hold⟩ := routeStrip_far_ports X (hstrip l hsl) he hfar''
    exact tabNodeLines_of_letters_old X M hML (PP.run x) hY hold
  have hot : ∀ off, off < nWord (CExpr.mapSig (𝔘).embedIdx v₀.node) → EvenProg.otAt e.2.2.2.2.1 off =
      (tdOracleL TL lo hreaders₀ Pd (tableOracle (normTurns Pd.len
        (wordKinds (R₀ := (𝔘).withMirrors) stripL trLabel (CExpr.mapSig (𝔘).embedIdx v₀.node)) Tm) vals) lifts
          off).tokens := by
    intro off hoff
    rw [wordKinds_mapSig]
    exact hot₀ off (lt_of_lt_of_eq hoff (nWord_mapSig _ v₀.node))
  exact routeCoreLeaf_hkey_mirror X M hML hcol hrow (arity := arity) (stP := stP) (cutsP := cutsP) (NTP := NTP)
    (KDP := KDP) (S := S) (st := st) (mk := mk) (letterCup := letterCup) (PP := PP) (hpos₀ := hpos₀) (Dom := Dom)
    (x := x) (Wk := Wk) (Ev := Ev) (localL := localL) (stripL := stripL) (leafL := leafL) (carries := carries)
    (hcar := hcar) (hisl := hisl) (TL := TL) (X₀ := X₀) (X' := X') (ws := ws) (hlet := hlet) (i := i) (hi := hi)
    (ho := ho) (sL := sL) (he := he) (hv := hv) (hoff₀ := hoff₀) (hn := hn) (h₀ := h₀) (hoffp := hoffp) (lo := lo)
    (hreaders₀ := hreaders₀) (Pd := Pd) (Tm := Tm) (vals := vals) (lifts := lifts) (trLabel := trLabel) (htr := htr)
    (hroot := hroot) (hot := hot) (hTN := hTN) (hV := hV) (jbAt := jbAt) (hjb := hjb)

end Route

end SymPlGH.Record.Direct
