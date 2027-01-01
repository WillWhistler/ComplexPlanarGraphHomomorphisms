module

public import SymPlGH.Even.Direct.Route.RouteWordTabs
public import SymPlGH.Even.Direct.RouteStrip.RouteStripKey
public import SymPlGH.Even.Direct.RouteCore.Notation

/-!
# The word table of a word subdivision at the route

Lemma 14.36 (the word tables of the typed program, keyed by the members of
the subgroup of the text), Lemma 14.32, read at the datum of the typed names of the route (Section 14).

At the key of a word subdivision (`stripNodeKey`: the typed address of the copy of the node of its port at the lift
`stripLift`, the orientation, the right lift and the member `1`), the relation of the fold at the index of the word
table of a column and a class is the domain where the column is reached at the right lift and its image under the
selected word of the copy lies in the class at the left lift of the node, when the lift of the copy types the node
(`routeCoreWt_rel_tab`).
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


/-- **The word table of a word subdivision at the route** (Lemma 14.36): at the key `stripNodeKey jb ρ` of a node
`jb` of the typed program, when the lift of the copy types the node, the letters of the node are lines, the selected
word of the copy carries every column as `cm` does at the tuples of the domain, and the left lift of the node is
`ρ'`, the relation of the fold at the word table of a column and a class is the domain where the column is reached
at `ρ` and its image lies in the class at `ρ'`. -/
theorem routeCoreWt_rel_tab (hst : ∀ x, stP.run x = st x) (hcutsP : ∀ x, cutsP.run x = routeCutsOf X (st x))
    (hb : 1 ≤ b)
    (x : Ctx)
    (hpvΓ : ∀ z h, Dom x z → 𝔭 x z h ∈ routeWordGroup X M st e₀ ps hE x) (rest : FoldDefs r) (jb : ℕ × Bool)
    (ρ ρ' : Equiv.Perm (ClassVariant D DL DR C)) (hj : jb.1 < (PP.run x).length)
    (hTN : TypesNode 𝔗 (𝔛).letterOf (routeWordLabelStarts X st mk PP x) (routeWordTwists X S st x) (PP.run x) jb.1
      (stripLift 𝔗 (𝔛).letterOf (PP.run x) jb.1 jb.2 ρ))
    (hSL : TabNodeLines 𝔗 (𝔛).letterOf (PP.run x) (M := M) jb.1)
    (hSS : TabNodeSorts 𝔗 (𝔛).letterOf (routeWordLabelStarts X st mk PP x) (PP.run x) jb.1)
    (cm : (Fin (arity x) → Fin (routeTDatum X).slotWidth) → Fin M.blocks → Option (Fin M.blocks))
    (hmap : ∀ z, Dom x z → ∀ col, M.leftOf (DecoSel.den
        (typedDecoProgram 𝔗 (𝔛).letterOf (routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X))
          (PP.run x))
        (typedRd (routeTD X (routeTyping X)).lo (routeSlotTwistR X) (PP.run x) (routeUntyped X (routeTyping X))
          (routeUntyped_readerCount X (routeTyping X) _ _) (routeWordKappa X S st mk PP x) (𝔡 x) (𝔭 x) z)
        (.ref (typedAddr jb.1 (stripLift 𝔗 (𝔛).letterOf (PP.run x) jb.1 jb.2 ρ)) 1 jb.2)) col = cm z col)
    (hlift : tabNodeLift (𝔗).σ (fun y => routeUntyped X (routeTyping X) ((routeTD X (routeTyping X)).lo y))
      (typedDecoProgram 𝔗 (𝔛).letterOf (routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X))
        (PP.run x)) (typedAddr jb.1 (stripLift 𝔗 (𝔛).letterOf (PP.run x) jb.1 jb.2 ρ)) jb.2 ρ = ρ')
    (c : Fin M.blocks) (K' : Fin (routeWordClasses X M hML hcol hrow).classes)
    (z : Fin (arity x) → Fin (routeTDatum X).slotWidth) :
    FoldRel (Dom x) (fun _ _ => False) (labelsLab 𝔚 K F x) (fibreDefs id (labelsRds 𝔚 K F x) ++ 𝔇 x ++ rest)
        (tabIdx (routeWordClasses X M hML hcol hrow) (Fintype.equivFin (Equiv.Perm (ClassVariant D DL DR C)))
          (Fintype.equivFin 𝔊) ((labelsFibreLenProgram 𝔚 K F).run x)
          (typedAddr jb.1 (stripLift 𝔗 (𝔛).letterOf (PP.run x) jb.1 jb.2 ρ)) jb.2 ρ 1 c K') z ↔
      (𝔗).Reached M ρ c ∧ Dom x z ∧ (cm z c).bind ((routeWordClasses X M hML hcol hrow).classOf ρ') = some K' := by
  have hi := stripNodeKey_lt 𝔗 (𝔛).letterOf (PP.run x)
    (φ := actHom (routeSlotTwistR X).act (routeSlotTwistR X).mul)
    (routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X)) jb ρ hj
  have hok := stripNodeKey_tabOk 𝔗 (𝔛).letterOf (routeWordLabelStarts X st mk PP x) (routeWordTwists X S st x)
    (PP.run x) (routeWordGroup X M st e₀ ps hE x) ((𝔗).Reached M) jb ρ c
  unfold stripNodeKey at hi hok
  rw [routeWordTabs_rel_tab X M hML hcol hrow arity stP cutsP NTP KDP S st mk letterCup PP MKP WP hpos₀ hMK hWP hrS
    hrG dflt e₀ ps hE K F Dom hst hcutsP hb x hpvΓ rest hi jb.2 ρ 1 c K']
  show (_ = true ∧ wordTab _ _ _ _ _ _ _ _ _ _ _ _) ↔ _
  rw [hok]
  unfold wordTab
  constructor
  · rintro ⟨⟨hr, -, -, -⟩, hd, hc⟩
    refine ⟨hr, hd, ?_⟩
    have e := hmap z hd c
    rw [← hlift, ← e]
    exact hc
  · rintro ⟨hr, hd, hc⟩
    refine ⟨⟨hr, hTN, hSL, hSS⟩, hd, ?_⟩
    have e := hmap z hd c
    rw [← hlift, ← e] at hc
    exact hc

end Route

end SymPlGH.Record.Direct
