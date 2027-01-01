module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreWtTabM
public import SymPlGH.Even.Direct.RouteCore.Notation

/-!
# The word tables of the typed copies lie among the word tables of the route

Lemma 14.36 (the word tables of the typed program, keyed by the members of
the subgroup of the text), read at the datum of the typed names of the route.

The word table of a typed copy of a node of the program at any lift, orientation, right lift, member, column and class
lies before the end of the word tables of the route (`routeCoreWt_tabIdx_lt`), so before any start past them.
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


/-- **The word table of a typed copy of a node of the program lies before the end of the word tables of the
route**, at every lift of the copy, orientation, right lift, member, column and class. -/
theorem routeCoreWt_tabIdx_lt (x : Ctx) {i : ℕ} (hi : i < (PP.run x).length) (l : Equiv.Perm (ClassVariant D DL DR C))
    (o : Bool) (ρ : Equiv.Perm (ClassVariant D DL DR C)) (μ : 𝔊) (col : Fin M.blocks)
    (K' : Fin (routeWordClasses X M hML hcol hrow).classes) :
    tabIdx (routeWordClasses X M hML hcol hrow) (Fintype.equivFin (Equiv.Perm (ClassVariant D DL DR C)))
        (Fintype.equivFin 𝔊) ((labelsFibreLenProgram 𝔚 K F).run x) (typedAddr i l) o ρ μ col K' <
      (labelsFibreLenProgram 𝔚 K F).run x + (𝔇 x).length := by
  have h1 := tabIdx_lt (routeWordClasses X M hML hcol hrow) (Fintype.equivFin (Equiv.Perm (ClassVariant D DL DR C)))
    (Fintype.equivFin 𝔊) ((labelsFibreLenProgram 𝔚 K F).run x) (typedAddr i l) o ρ μ col K'
  have h2 := typedAddr_lt_length_deco 𝔗 (𝔛).letterOf
    (routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X)) hi l
  have h3 : (𝔇 x).length = (typedDecoProgram 𝔗 (𝔛).letterOf
      (routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X)) (PP.run x)).length *
      tabWidth (routeWordClasses X M hML hcol hrow) (Fintype.card (Equiv.Perm (ClassVariant D DL DR C)))
        (Fintype.card 𝔊) := by
    simp only [routeWordTabsDefs, wordTabsDefs, length_tabDefs]
  have h4 : (typedAddr i l + 1) *
      tabWidth (routeWordClasses X M hML hcol hrow) (Fintype.card (Equiv.Perm (ClassVariant D DL DR C)))
        (Fintype.card 𝔊) ≤ (typedDecoProgram 𝔗 (𝔛).letterOf
      (routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X)) (PP.run x)).length *
      tabWidth (routeWordClasses X M hML hcol hrow) (Fintype.card (Equiv.Perm (ClassVariant D DL DR C)))
        (Fintype.card 𝔊) := Nat.mul_le_mul_right _ h2
  omega

end Route

end SymPlGH.Record.Direct
