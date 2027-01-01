module

public import SymPlGH.Paper.Section14RulesPrinted
public import SymPlGH.Paper.Section14MovingNamesExpansion

/-!
# Lemma 14.50 (Rule 1) at the expansion `D⁺`, at the fronts of the family

The front of a disc of the family of `D⁺` meets auxiliary wires only: its letters are numbered letters, the typed
letters of the old letters of the route (the rails and the host, read as no lines, are colour wires). Such a letter is
a line of `D⁺` at every lift (`plusLifted_isLine_old`), so Rule 1 holds at every construction (C1) whose front is a
string of numbered letters.

* `lemma_14_50_full`: **Lemma 14.50 (Rule 1)** at `D⁺`, at every front of numbered letters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.StepsDiscs

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
/-- The readers of the untyped letters. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
/-- The coupon signature of the expansion with mirrors. -/
local notation "𝐒" => routeSignatureM (plusCore X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
/-- The coupon matrices of the expansion with mirrors. -/
local notation "𝐦" => routeMatM (plusCore X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)

/-- **A numbered letter of `D⁺` is a line at every lift**: the typed letters of an old letter of the route. -/
theorem plus_isLine_of_numbered (a : Fin (plusRD X R ex).letters)
    (ha : (untypedLetter a).1 ∈ (routeTable X R).oldLetters) (l : Equiv.Perm (ClassVariant D DL DR C)) :
    (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l a) :=
  SymPlGH.Paper.MovingNames.plusLifted_isLine_old X R ex l a ha

/-- **Lemma 14.50 (Rule 1: a local tensor) at the expansion `D⁺`.** Let the disc `Δ` of the family of `D⁺` be
obtained by (C1) from the local tensor `Λ'` in its port and the discs of the arrangement `F`; its front `v` meets
auxiliary wires only, a string of numbered letters (old letters of the route). Then the value of `Δ` at every station
is `Λ_𝐥(val_{Δ₁}, …, val_{Δₘ})` at the stations of the smaller discs, `Λ_𝐥` is zero where the lists or the summands
do not agree at a place where two maps are composed, and the maps `Λ_𝐥` come from a finite list (`Rule1Clauses`). -/
theorem lemma_14_50_full {u w v : List (Fin (plusRD X R ex).letters)} (Λ' : Expr (𝐒) u w) (F : C1Front (𝐒) w v)
    (hfront : ∀ a ∈ v, (untypedLetter a).1 ∈ (routeTable X R).oldLetters) :
    Rule1Clauses (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) (plusAct X R ex) Λ' F :=
  lemma_14_50_printed_core X R ex Λ' F fun a ha l => plus_isLine_of_numbered X R ex a (hfront a ha) l

/-- **Lemma 14.50 (Rule 1: a local tensor).** The printed statement: `lemma_14_50_full`. -/
alias lemma_14_50_printed := lemma_14_50_full

end SymPlGH.Paper.Section14Record
