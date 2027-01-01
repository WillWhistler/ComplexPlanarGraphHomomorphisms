module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreWtTabM
public import SymPlGH.Even.Direct.RouteCore.Notation

/-!
# The union of the fibres of the top label at a twisted member, at the route

Lemma 14.36 (the decoration clause), read at the datum of the typed names of
the route (Section 14: the reference edge `E_{a,b}` is precisely where the two lifts of a
coupon can differ, and the completed twist is `α_{a⁻¹ g a} A_{t_f(ρ)}`).

At a left outer identity whose child is twisted, the copy of the node of the key is read at the left lift `ρ` of the
identity with a member whose right part is a change of lift `r`. Where the relation at `u` is the union over the members
`μ` of the tables of the copy at `μ (1, r)` on the fibre `μ = (τ z, 1)` of the top label `τ`, and the member `(τ z, r)`
lies in the subgroup, the lift of the copy moved by `r` types the node and the other facts of the tables hold, the
relation at `u` of a column and a class is the domain where the column is reached at `ρ` and its image lies in the class
(`routeCoreWt_rel_union_tw`). At `r = 1` this is `routeCoreWt_rel_union`.
-/

@[expose] public section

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


/-- The member `(a, 1)` moved by the change of lift `(1, r)` is `(a, r)`. -/
theorem routeMember_mul_twist (a : (routeTDatum X).Perms) (r : Equiv.Perm (ClassVariant D DL DR C)) :
    ((⟨a, 1⟩ : 𝔊) * ⟨1, r⟩) = ⟨a, r⟩ := by
  ext
  · simp
  · simp

set_option linter.constructorNameAsVariable false in
/-- **The union of the fibres of the top label on the tables at the twisted members at the route** (Lemma 14.36, the
decoration clause; Section 14): where the relation at `u` is the union over the members `μ` of the tables of the
copy of `jb` at `μ (1, r)` on the fibre `μ = (τ z, 1)` of the top label `τ`, and at every tuple of the domain the
member `(τ z, r)` lies in the subgroup, the lift of the copy moved by `r` types the node, the letters of the node
are lines fitting the start sorts, the selected word of the copy at the member `τ z` carries every column as `cm`
does and the left lift of the node is `ρ'`, the relation at `u` of a column and a class is the domain where the
column is reached at `ρ` and its image lies in the class at `ρ'`. -/
theorem routeCoreWt_rel_union_tw (hst : ∀ x, stP.run x = st x) (hcutsP : ∀ x, cutsP.run x = routeCutsOf X (st x))
    (hb : 1 ≤ b) (x : Ctx)
    (hpvΓ : ∀ z h, Dom x z → 𝔭 x z h ∈ routeWordGroup X M st e₀ ps hE x) (rest : FoldDefs r) (jb : ℕ × Bool)
    (ρ ρ' rt : Equiv.Perm (ClassVariant D DL DR C)) (hj : jb.1 < (PP.run x).length)
    (τ : (Fin (arity x) → Fin (routeTDatum X).slotWidth) → (routeTDatum X).Perms)
    (cm : (Fin (arity x) → Fin (routeTDatum X).slotWidth) → Fin M.blocks → Option (Fin M.blocks))
    (hlift : tabNodeLift (𝔗).σ (fun y => routeUntyped X (routeTyping X) ((routeTD X (routeTyping X)).lo y))
      (typedDecoProgram 𝔗 (𝔛).letterOf (routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X))
        (PP.run x)) (typedAddr jb.1 (stripLift 𝔗 (𝔛).letterOf (PP.run x) jb.1 jb.2 ρ)) jb.2 ρ = ρ')
    (hTN : TypesNode 𝔗 (𝔛).letterOf (routeWordLabelStarts X st mk PP x) (routeWordTwists X S st x) (PP.run x) jb.1
      (stripLift 𝔗 (𝔛).letterOf (PP.run x) jb.1 jb.2 ρ * rt))
    (hSL : TabNodeLines 𝔗 (𝔛).letterOf (PP.run x) (M := M) jb.1)
    (hSS : TabNodeSorts 𝔗 (𝔛).letterOf (routeWordLabelStarts X st mk PP x) (PP.run x) jb.1)
    (hΓ : ∀ z, Dom x z → (⟨τ z, rt⟩ : 𝔊) ∈ routeWordGroup X M st e₀ ps hE x)
    (hmap : ∀ z, Dom x z → ∀ col, M.leftOf (DecoSel.den
        (typedDecoProgram 𝔗 (𝔛).letterOf (routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X))
          (PP.run x))
        (typedRd (routeTD X (routeTyping X)).lo (routeSlotTwistR X) (PP.run x) (routeUntyped X (routeTyping X))
          (routeUntyped_readerCount X (routeTyping X) _ _) (routeWordKappa X S st mk PP x) (𝔡 x) (𝔭 x) z)
        (.ref (typedAddr jb.1 (stripLift 𝔗 (𝔛).letterOf (PP.run x) jb.1 jb.2 ρ)) (τ z) jb.2)) col = cm z col)
    (u : ℕ) (c : Fin M.blocks) (K' : Fin (routeWordClasses X M hML hcol hrow).classes)
    (hU : ∀ z, FoldRel (Dom x) (fun _ _ => False) (labelsLab 𝔚 K F x)
        (fibreDefs id (labelsRds 𝔚 K F x) ++ 𝔇 x ++ rest) u z ↔
      Dom x z ∧ ∃ μ : 𝔊, FoldRel (Dom x) (fun _ _ => False) (labelsLab 𝔚 K F x)
        (fibreDefs id (labelsRds 𝔚 K F x) ++ 𝔇 x ++ rest)
        (tabIdx (routeWordClasses X M hML hcol hrow) (Fintype.equivFin (Equiv.Perm (ClassVariant D DL DR C)))
          (Fintype.equivFin 𝔊) ((labelsFibreLenProgram 𝔚 K F).run x)
          (typedAddr jb.1 (stripLift 𝔗 (𝔛).letterOf (PP.run x) jb.1 jb.2 ρ)) jb.2 ρ (μ * ⟨1, rt⟩) c K') z ∧
        μ = ⟨τ z, 1⟩)
    (z : Fin (arity x) → Fin (routeTDatum X).slotWidth) :
    FoldRel (Dom x) (fun _ _ => False) (labelsLab 𝔚 K F x) (fibreDefs id (labelsRds 𝔚 K F x) ++ 𝔇 x ++ rest) u z ↔
      (𝔗).Reached M ρ c ∧ Dom x z ∧ (cm z c).bind ((routeWordClasses X M hML hcol hrow).classOf ρ') = some K' := by
  rw [hU z]
  constructor
  · rintro ⟨hd, μ, hμ, rfl⟩
    rw [routeMember_mul_twist X, routeCoreWt_rel_tab_m X M hML hcol hrow arity stP cutsP NTP KDP S st mk letterCup PP
      MKP WP hpos₀ hMK hWP hrS hrG dflt e₀ ps hE K F Dom hst hcutsP hb x hpvΓ rest jb ρ ρ' ⟨τ z, rt⟩ hj cm hlift c K' z
      (fun hd => hmap z hd c)] at hμ
    exact ⟨hμ.1.2.1, hμ.2⟩
  · rintro ⟨hr, hd, hc⟩
    refine ⟨hd, ⟨τ z, 1⟩, ?_, rfl⟩
    rw [routeMember_mul_twist X, routeCoreWt_rel_tab_m X M hML hcol hrow arity stP cutsP NTP KDP S st mk letterCup PP
      MKP WP hpos₀ hMK hWP hrS hrG dflt e₀ ps hE K F Dom hst hcutsP hb x hpvΓ rest jb ρ ρ' ⟨τ z, rt⟩ hj cm hlift c K' z
      (fun hd => hmap z hd c)]
    exact ⟨⟨hΓ z hd, hr, hTN, hSL, hSS⟩, hd, hc⟩

end Route

end SymPlGH.Record.Direct
