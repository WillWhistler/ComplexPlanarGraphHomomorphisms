module

public import SymPlGH.Paper.Section14PlusNamedVarStarts

/-!
# The equality tests of the named tuples of the table of `D⁺` (proof of Lemma 14.36)

The fold of Lemma 14.36 at the table of `D⁺` checks, after the frame of the relaxed support, that a tuple carries the
names forced by the run (`FoldChecks`, `FoldChecks.restrict`). Two instances:

* `trivialFoldChecks`: **no equality**, for the condition that always holds;
* `plusNamedFoldChecks`: the equalities of a list of pairs of sides with contexts printed by a program, with the
  positions given as indices of variables of the text and read at the starts of their blocks (`pairsAtStartsP`,
  `plusVarStartsP`), at the domain `Inv` of the fold and the slot operation of the expansion.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record
  SymPlGH.Evaluation.Summation

section Trivial

variable {C : Type} (bits : BitEncoding C) {d : ℕ} (op : Fin d → Fin d → Fin d → Fin d) {arity : C → ℕ}
  (dom : (x : C) → (Fin (arity x) → Fin d) → Prop) (ν : ℕ) [NeZero ν]

/-- **The empty list of equality tests**: the tuples of the domain all pass, so the named tuples are all tuples. -/
def trivialFoldChecks : FoldChecks bits op dom (fun _ _ => True) ν where
  marks := constant bits (listBitEncoding unitBitEncoding) []
  lab := fun _ _ _ => 0
  query := constant _ (finBitEncoding ν) 0
  read := fun x l hl => by simp at hl
  cong := fun x l hl => by simp at hl
  pair := fun x k hk => by simp at hk
  iff_named := fun x z _ => by simp

end Trivial

section Plus

open SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
  SymPlGH.Problem.CaiChen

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

/-- The slot width of the expansion. -/
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth

/-- The slot width of the expansion is positive. -/
local instance plusNamed_slotWidth_neZero : NeZero 𝐝 :=
  ⟨Nat.pos_iff_ne_zero.mp (plusTD_slotWidth_pos X (routeTyping X) (concExtra X))⟩

variable (words : List GroupWordNode) (φ : Fin 𝐝 → Fin 𝐝 → Fin 𝐝 → Fin 𝐝) {u : ℕ}
  (named : (x : Input D) → (Fin (plusFoldArity X S x) → Fin 𝐝) → Prop)

/-- The pairs of sides at the starts of the variables of the text of `D⁺`. -/
local notation "𝐏" => fun (varPairsP : Program (Input D) (List (CtxSide 𝐝 × CtxSide 𝐝)) (InputBits D)
  (listBitEncoding (ctxPairBits 𝐝))) => pairsAtStartsP (InputBits D) (plusVarStartsP X S) varPairsP

/-- **The equality tests of the named tuples of the table of `D⁺`** (the proof of Lemma 14.36): the tests of the pairs
of sides with contexts printed by `varPairsP`, the positions of the sides indices of variables of the text read at the
starts of their blocks, at the domain `Inv` of the fold and an operation `φ`; every start lies inside the tuple, the
tables of every side are permutation lists, one for every value of its context, every equality is preserved on `Inv`,
and on `Inv` the named tuples are those at which the two sides of every pair agree. -/
def plusNamedFoldChecks (U : CtxLabels (InputBits D) φ (plusFoldDom X S words) u)
    (varPairsP : Program (Input D) (List (CtxSide 𝐝 × CtxSide 𝐝)) (InputBits D) (listBitEncoding (ctxPairBits 𝐝)))
    (hpos : ∀ x, ∀ e ∈ varPairsP.run x, ((plusVarStartsP X S).run x).getD e.1.2.1 0 < plusFoldArity X S x ∧
      ((plusVarStartsP X S).run x).getD e.2.2.1 0 < plusFoldArity X S x)
    (htab : ∀ x, ∀ e ∈ varPairsP.run x, CtxTabs u e.1.2.2 ∧ CtxTabs u e.2.2.2)
    (hpair : ∀ x, ∀ e ∈ varPairsP.run x, PreservesRelation φ (fun z => plusFoldDom X S words x z ∧
      ctxSideVal U x (sideAtStarts ((plusVarStartsP X S).run x) e.1) z =
        ctxSideVal U x (sideAtStarts ((plusVarStartsP X S).run x) e.2) z))
    (hnamed : ∀ x z, plusFoldDom X S words x z → (named x z ↔ ∀ e ∈ varPairsP.run x,
      ctxSideVal U x (sideAtStarts ((plusVarStartsP X S).run x) e.1) z =
        ctxSideVal U x (sideAtStarts ((plusVarStartsP X S).run x) e.2) z)) :
    FoldChecks (InputBits D) φ (plusFoldDom X S words) named (u * 𝐝) :=
  ctxFoldChecks U ((𝐏) varPairsP)
    (fun x e he => by
      rw [pairsAtStartsP_run] at he
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      exact hpos x e' he')
    (fun x e he => by
      rw [pairsAtStartsP_run] at he
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      exact htab x e' he')
    (fun x e he => by
      rw [pairsAtStartsP_run] at he
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      exact hpair x e' he')
    (fun x z hz => by
      rw [hnamed x z hz, pairsAtStartsP_run]
      simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂])

end Plus

end SymPlGH.Paper.Section14Record
