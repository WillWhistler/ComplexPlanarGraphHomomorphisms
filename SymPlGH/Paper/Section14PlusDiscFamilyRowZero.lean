module

public import SymPlGH.Paper.Section14PlusDiscPrograms
public import SymPlGH.Paper.Section14PlusFoldEnvDiscSet
public import SymPlGH.Core.MalTsevQuotientLabels

/-!
# Lemma 14.36 on inputs without a closed text

The domain contains the empty tuple. Its labels are absent, so the support of each
disc is empty. Give each disc a fixed entry with an empty list of pieces.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Core SymPlGH.Evaluation.Summation

namespace FoldDiscEntry

variable {c : ℕ}

/-- An empty union of given pieces, with no references. -/
def zero (s₀ : Fin c) : FoldDiscEntry c := (s₀, 0, [], some [])

theorem get_zero {s₀ : Fin c} {n : ℕ} {es : List (FoldDiscEntry c)}
    (he : es = List.replicate n (zero s₀)) {t : ℕ} (ht : t < es.length) :
    es[t] = zero s₀ := by
  subst es
  exact List.getElem_replicate ht

theorem zero_hrow {s₀ : Fin c} {e : FoldDiscEntry c} (he : e = zero s₀)
    {t : ℕ} (v : ℕ) : ∀ p ∈ e.row v, p < t := by
  simp [he, zero, row, List.getD]

/-- The premise of each of the four Rule 1 fields is impossible. -/
theorem zero_no_rule1 {s₀ : Fin c} {e : FoldDiscEntry c} (he : e = zero s₀) :
    e.2.2.2 ≠ none := by
  rw [he]
  exact Option.some_ne_none _

/-- The given-pieces field for arbitrary domain, layout and bound. -/
theorem zero_hgiven {s₀ : Fin c} {e : FoldDiscEntry c} (he : e = zero s₀)
    {pcs : List FramePiece} (hp : e.2.2.2 = some pcs)
    {Z V : Type} [Zero V] {dom : Z → Prop} {val : Z → V} {R : ℕ → Z → Prop} {B : ℕ}
    (hv : ∀ z, val z = 0) :
    (∀ pc ∈ pcs, pc.1 = [] ∧ ∀ j ∈ pc.2, j < B) ∧
      ∀ z, (dom z ∧ val z ≠ 0) ↔ dom z ∧ ∃ pc ∈ pcs, ∀ j ∈ pc.2, R j z := by
  rw [he] at hp
  have : [] = pcs := Option.some.inj hp
  subst pcs
  simp [hv]

theorem zero_hcodeD {K V Z : Type} [Field K] [AddCommGroup V] [Module K V]
    {r : ℕ} {dom : Z → Prop} {val : Z → V} {dir : Fin r → V} {code : Z → Fin r}
    (hv : ∀ z, val z = 0) :
    ∀ z, dom z → val z ≠ 0 → ∃ a : K, a ≠ 0 ∧ val z = a • dir (code z) :=
  fun z _ h => (h (hv z)).elim

theorem entryPieces_zero {K V : Type} [Field K] [AddCommGroup V] [Module K V] {r : ℕ}
    (Sh : DiscShapes K V r) (dir : Fin r → V) (B : ℕ) (s₀ : Fin Sh.count) :
    entryPieces Sh dir B (zero s₀) = [] := rfl

end FoldDiscEntry

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames
open SymPlGH.Problem.CaiChen SymPlGH.Complexity.Structured SymPlGH.Paper.Decorations

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} (S : Section14Concrete X Cp)

set_option quotPrecheck false
set_option hygiene false

local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth

theorem plusFoldText_none {x : Input D} (h : (S.pieces.run x).outcome = none) :
    plusFoldText X S x = none := by
  unfold plusFoldText
  rw [h]

theorem plusFoldNames_none {x : Input D} (h : plusFoldText X S x = none) :
    ∀ z, plusFoldNames X S x z = none := by
  change ∀ z, plusTextNames X (plusFoldText X S x) z = none
  rw [h]
  intro z
  rfl

theorem plusFoldTable_none {x : Input D} (h : plusFoldText X S x = none) :
    ∀ z, plusFoldTable X S x z = 0 := by
  change ∀ z, plusTextTable X (plusFoldText X S x) z = 0
  rw [h]
  intro z
  rfl

/-- Applies to every key including the final gate, with any top test. -/
theorem plusFoldValue_none {x : Input D} (h : plusFoldText X S x = none) {V : Type} [Zero V]
    (v : PlusTextLabels X (plusFoldText X S x) → V) (z : Fin (plusFoldArity X S x) → Fin 𝐝) :
    (match plusFoldNames X S x z with | some ℓ => v ℓ | none => 0) = 0 := by
  rw [plusFoldNames_none X S h z]

variable (words : List GroupWordNode) {Key V : Type} [Zero V]
  (discVal : (x : Input D) → Key → PlusTextLabels X (plusFoldText X S x) → V)

theorem plusDiscSet_none {x : Input D} (h : plusFoldText X S x = none) (key : Key) (z) :
    ¬ plusDiscSet X S words discVal x key z := by
  rintro ⟨_, ℓ, hn, _⟩
  rw [plusFoldNames_none X S h z] at hn
  contradiction

theorem plusDiscSet_none_preserved {x : Input D} (h : plusFoldText X S x = none) (key : Key)
    (op : Fin 𝐝 → Fin 𝐝 → Fin 𝐝 → Fin 𝐝) :
    PreservesRelation op (plusDiscSet X S words discVal x key) :=
  fun a _ _ ha => (plusDiscSet_none X S words discVal h key a ha).elim

theorem plusDiscSet_none_congr {x : Input D} (h : plusFoldText X S x = none) (key : Key)
    (op : Fin 𝐝 → Fin 𝐝 → Fin 𝐝 → Fin 𝐝) {Q : Type} (lab : (Fin (plusFoldArity X S x) → Fin 𝐝) → Q) :
    LabelCongruence op (plusDiscSet X S words discVal x key) lab :=
  fun a _ _ _ _ _ ha => (plusDiscSet_none X S words discVal h key a ha).elim


end SymPlGH.Paper.Section14Record
