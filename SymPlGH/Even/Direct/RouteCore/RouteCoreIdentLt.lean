module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreIdentO
public import SymPlGH.Even.Direct.RouteCore.RouteCoreWtPlace
public import SymPlGH.Even.Direct.RouteCore.Notation

/-!
# The word tables of the outer identities below the word tables of the route

Lemma 14.36 (the word tables of the typed program), Lemma 14.32.

The index of the word table at an outer identity (`routeCoreIdIdx`) names a word table of the route only when the node
read at its word offset is a node of the program. Read at such nodes and `0` at the others (`routeCoreIdIdxIn`),
every index of a right outer identity lies before the end of the word tables of the route, so every index lies below
any bound past them and the unions of the left outer identities (`routeCoreIdIdxIn_lt`, the field `identLt` of the
word tables of a core); at the identities whose node read is a node of the program it is the index `routeCoreIdIdx`
(`routeCoreIdIdxIn_eq`).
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

/-- **The index of the output classes at an outer identity at a node of the program** (Lemma 14.36): the word table
`routeCoreIdIdx` at an identity whose node read at its word offset is a node of the program, `0` at every other node.
-/
def routeCoreIdIdxIn (x : Ctx) (jbOf : ℕ → ℕ × Bool)
    (uI : ℕ → Fin M.blocks → Fin (routeWordClasses X M hML hcol hrow).classes → ℕ) : CExpr (𝔘).signature → ℕ →
    Equiv.Perm (ClassVariant D DL DR C) → Equiv.Perm (ClassVariant D DL DR C) → Fin M.blocks →
    Fin (routeWordClasses X M hML hcol hrow).classes → ℕ
  | .identity jb, off, ρ, s, col, K' => if (jbOf off).1 < (PP.run x).length then
      routeCoreIdIdx X M hML hcol hrow arity stP cutsP NTP KDP S st mk letterCup PP MKP WP hpos₀ hMK hWP hrS hrG dflt
        K F x jbOf uI (.identity jb) off ρ s col K' else 0
  | _, _, _, _, _, _ => 0

/-- **At an identity whose node read is a node of the program the index is the word table.** -/
theorem routeCoreIdIdxIn_eq (x : Ctx) (jbOf : ℕ → ℕ × Bool)
    (uI : ℕ → Fin M.blocks → Fin (routeWordClasses X M hML hcol hrow).classes → ℕ) (jb : ℕ × Bool) (off : ℕ)
    (hj : (jbOf off).1 < (PP.run x).length)
    (ρ s : Equiv.Perm (ClassVariant D DL DR C)) (col : Fin M.blocks)
    (K' : Fin (routeWordClasses X M hML hcol hrow).classes) :
    routeCoreIdIdxIn X M hML hcol hrow arity stP cutsP NTP KDP S st mk letterCup PP MKP WP hpos₀ hMK hWP hrS hrG dflt K
        F x jbOf uI (.identity jb) off ρ s col K' =
      routeCoreIdIdx X M hML hcol hrow arity stP cutsP NTP KDP S st mk letterCup PP MKP WP hpos₀ hMK hWP hrS hrG dflt K
        F x jbOf uI (.identity jb) off ρ s col K' := by
  simp only [routeCoreIdIdxIn, hj, ite_true]

/-- **The indices at the outer identities lie below any bound past the word tables of the route and the unions**
(the field `identLt` of the word tables of a core). -/
theorem routeCoreIdIdxIn_lt (x : Ctx) (jbOf : ℕ → ℕ × Bool)
    (uI : ℕ → Fin M.blocks → Fin (routeWordClasses X M hML hcol hrow).classes → ℕ) (Lb : ℕ)
    (hLb : (labelsFibreLenProgram 𝔚 K F).run x + (𝔇 x).length ≤ Lb) (huLt : ∀ off col K', uI off col K' < Lb)
    (localL stripL leafL : ℕ → Bool) :
    ∀ (c : CExpr (𝔘).signature) (off : ℕ) (ρ s : Equiv.Perm (ClassVariant D DL DR C)) (col : Fin M.blocks)
      (K' : Fin (routeWordClasses X M hML hcol hrow).classes), coreKind localL stripL leafL c = .ident →
      routeCoreIdIdxIn X M hML hcol hrow arity stP cutsP NTP KDP S st mk letterCup PP MKP WP hpos₀ hMK hWP hrS hrG
        dflt K F x jbOf uI c off ρ s col K' < Lb := by
  intro c off ρ s col K' hk
  obtain ⟨jb, rfl⟩ := coreKind_eq_ident localL stripL leafL hk
  have hL := length_fibreDefs_labels 𝔚 K F x
  have h2 : 2 ≤ (fibreDefs id (labelsRds 𝔚 K F x)).length := by
    rw [length_fibreDefs]; omega
  by_cases hj : (jbOf off).1 < (PP.run x).length
  · rw [routeCoreIdIdxIn_eq X M hML hcol hrow arity stP cutsP NTP KDP S st mk letterCup PP MKP WP hpos₀ hMK hWP hrS hrG
      dflt K F x jbOf uI jb off hj]
    dsimp only [routeCoreIdIdx]
    by_cases hL : (jbOf off).2 = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hL)]
      exact huLt off col K'
    rw [ite_eq_right_of_eq_false _ _ (eq_false hL)]
    have := routeCoreWt_tab_lt X M hML hcol hrow arity stP cutsP NTP KDP S st mk letterCup PP MKP WP hpos₀ hMK hWP hrS
      hrG dflt e₀ ps hE K F x (0, ρ, jbOf off, 0) hj col K'
    exact lt_of_lt_of_le this hLb
  · simp only [routeCoreIdIdxIn, hj, ite_false]
    omega

end Route

end SymPlGH.Record.Direct
