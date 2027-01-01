module

public import SymPlGH.Even.Direct.RouteStrip.RouteStripJb
public import SymPlGH.Even.Direct.RouteStrip.RouteStripNodeLines
public import SymPlGH.Even.Direct.RouteCore.Notation

/-!
# The keys of the word tables at the word subdivisions of an island core at the route

Lemma 14.36 (at a word subdivision), Lemma 14.37 (every island strip reads the two runs of one node), at the datum
of the typed names of the route (Section 14).

At a reached word subdivision of an island core the word table is read at the key of the strip value of the oracle table
of the environment at its root token (`EvenProg.routeStripJbAt`): the node `n` of the strip value in the orientation
`false` (`EvenProg.routeStripJbAt_reached`). So the premises of the word table at that key (`hkey` of
`routeCoreLeaf_HW_Hn_fits`) hold when they hold at every reached word subdivision for the node of its strip value:
the node is a node of the program, its letters are lines, the lift of the key types it, the selected word of the copy
carries the columns as the column map does, and the class lookup of the copy is the lift of the child
(`routeCoreLeaf_hkey`).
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
/-- **The premises of the word tables at the keys of the word subdivisions of an island core at the route**
(Lemmas 14.36 and 14.37; the premise `hkey` of `routeCoreLeaf_HW_Hn_fits` at `jbAt:= EvenProg.routeStripJbAt LB e`,
the column map at the lengths `sL` of the words): when at every strip table below the root of the core the listed
value reads one node forward and then as its dual at a key of kind `3`, the oracle table of the environment holding
there the typed oracle over the split table (`hfit`), and at every reached word subdivision whose strip value reads
the node `n` the node is a node of the program (`hlt`), its letters are lines (`hTN`), and the lift of the key
`(n, false)` types the node, the selected word of the copy carries the columns as the column map does and the class
lookup of the copy is the lift of the child (`hV`), the premises hold at the key read at the root token of every
reached word subdivision. -/
theorem routeCoreLeaf_hkey (x : Ctx) {dW : ℕ}
    {mvW : (routeTDatum X).Perms → Equiv.Perm (ClassVariant D DL DR C) →
      List (Σ a : Fin (𝔐).letters, Fin ((routeReaders X) a)) → List (Σ a : Fin (𝔐).letters, Fin ((routeReaders X) a))}
    (Wk : CoreWalk (routeTDatum X) (𝔐).signature (Equiv.Perm (ClassVariant D DL DR C)) dW mvW
      (Fin (arity x) → Fin (routeTDatum X).slotWidth))
    {Λ : Type} [CommGroup Λ] {val : Λ →* (routeLetters X).K.Kˣ} {hsize : ∀ b, 0 < M.size b}
    (Ev : CoreEval Wk M hsize Λ val) (localL stripL leafL : ℕ → Bool) (carries : Fin (𝔐).signature.coupons → Bool)
    (p₀ : CoreVisit.Of Wk × ℕ × ℕ) (sL : CoreVisit.Of Wk → ℕ)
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
    (h₀ : ∃ vv, EvenProg.SubAt c 0 0 p₀.1.row.node p₀.2.1 vv)
    (hoffp : p₀.1.row.off = (EvenProg.envOffProgram Tb LB Gl 𝔐 (Equiv.Perm (ClassVariant D DL DR C)) dE).run (e, p₀.2.1))
    (TL : LiftedLetters (routeTDatum X) (𝔐).letters (Equiv.Perm (ClassVariant D DL DR C)))
    (X' : CompressedExpansion (𝔐).signature) (ws : WordProgram) (lo : Letter → Fin (𝔐).letters)
    (hreaders₀ : ∀ l a, (routeTDatum X).readerCount (TL.lo l a) = (𝔐).readerCount a) (Pd : DecoProgram)
    (Tm : List (ℕ × DecoSel 𝔐 ℕ)) (kinds : List ℕ) (vals : ℕ → (routeTDatum X).Perms)
    (lifts : List (List (Equiv.Perm (ClassVariant D DL DR C))))
    (houtP : ∀ g, Wk.outP g = EvenProg.outPC TL X' ws g)
    (hfit : WordNodesFit TL X' ws (fun _ J off => ∀ l a b, J = .table l a b → stripL l = true →
      ∃ n, (Tm.lookup off).getD (.lit []) = .cat (.ref n 0 true) (.ref n 0 false) ∧ kinds.getD off 0 = 3 ∧
        EvenProg.otAt e.2.2.2.2.1 off =
          (tdOracleL TL lo hreaders₀ Pd (tableOracle (normTurns Pd.len kinds Tm) vals) lifts off).tokens)
      p₀.1.row.ρ p₀.1.row.node p₀.1.row.off)
    (hlt : ∀ w tv st' l a b w₁ Cc w₂ n, CoreReachedAt Wk Ev leafL (routeWordClasses X M hML hcol hrow).classes carries
      p₀ (w, tv, st') →
      w.row.node = .comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂))) → stripL l = true →
      (Tm.lookup w.row.off).getD (.lit []) = .cat (.ref n 0 true) (.ref n 0 false) → n < (PP.run x).length)
    (hTN : ∀ w tv st' l a b w₁ Cc w₂ n, CoreReachedAt Wk Ev leafL (routeWordClasses X M hML hcol hrow).classes carries
      p₀ (w, tv, st') →
      w.row.node = .comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂))) → stripL l = true →
      (Tm.lookup w.row.off).getD (.lit []) = .cat (.ref n 0 true) (.ref n 0 false) →
      TabNodeLines 𝔗 (𝔛).letterOf (PP.run x) (M := M) n)
    (hTS : ∀ w tv st' l a b w₁ Cc w₂ n, CoreReachedAt Wk Ev leafL (routeWordClasses X M hML hcol hrow).classes carries
      p₀ (w, tv, st') →
      w.row.node = .comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂))) → stripL l = true →
      (Tm.lookup w.row.off).getD (.lit []) = .cat (.ref n 0 true) (.ref n 0 false) →
      TabNodeSorts 𝔗 (𝔛).letterOf (routeWordLabelStarts X st mk PP x) (PP.run x) n)
    (hV : ∀ w tv st' l a b w₁ Cc w₂ n, CoreReachedAt Wk Ev leafL (routeWordClasses X M hML hcol hrow).classes carries
      p₀ (w, tv, st') →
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
    ∀ w tv st' f g, CoreReachedAt Wk Ev leafL (routeWordClasses X M hML hcol hrow).classes carries p₀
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
  intro w tv st' f g hR hn hk jb hjb
  have hsc : isStripC stripL (.comp f g) = true :=
    EvenProg.isStripC_of_kind (localL := localL) (leafL := leafL) (by rw [hk]; rfl)
  obtain ⟨l, a, b, w₁, Cc, w₂, rfl, rfl, hsl⟩ := EvenProg.isStripC_shape hsc
  obtain ⟨n, hlk, -, hj⟩ := EvenProg.routeStripJbAt_reached LB he Wk Ev leafL _ carries TL X' ws lo hreaders₀ Pd Tm
    kinds vals lifts stripL hR h₀ hoffp houtP hfit hn hsl
  rw [hjb, hj]
  exact ⟨hlt w tv st' l a b w₁ Cc w₂ n hR hn hsl hlk, (hV w tv st' l a b w₁ Cc w₂ n hR hn hsl hlk).1,
    hTN w tv st' l a b w₁ Cc w₂ n hR hn hsl hlk, hTS w tv st' l a b w₁ Cc w₂ n hR hn hsl hlk,
    (hV w tv st' l a b w₁ Cc w₂ n hR hn hsl hlk).2⟩

end Route

end SymPlGH.Record.Direct
