module

public import SymPlGH.Even.Direct.Seed.SeedTyped
public import SymPlGH.Even.Direct.Even.EvenReplayTable

/-!
# The entrance coupons of the replay table with the vertex states of the datum

Lemma 14.20, Section 14 and Lemma 14.13, with Theorem 42.2 (the construction at
FRT): the strings, junctions, vertex states and edge coupon of the entrance on the replay table of an even datum
(`EntranceCoupons`), their recipes typed on the words of their ports (`EntranceTyped`), and the vertex states of the
datum (`EntranceCoupons.VertexStates`): every legal product of marked fields is a nonzero multiple of a normalized
vertex state of the grade of its half-degree. `EntranceInput` states that such entrance coupons with `N` grades exist on
the replay table of the inputs of an even datum, for given lists of fields and legal placements.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Record.Direct SymPlGH.TwoSorted

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

variable {E : EvenTableLetters D DL DR C} {St : Bool → Type} {Cat : Type} [∀ s, Fintype (St s)] [Fintype Cat]

/-- **The entrance of the replay table with the vertex states of the datum** (Lemmas 14.13 and 14.20, Section 14 and
Theorem 42.2): on the replay table of the inputs `I` there are entrance coupons with `N` grades for a block and
normalized fields of the datum, whose strings have at most `2N + 1` letters and whose decoder words at most `N + 1`,
typed on the words of their ports, such that every legal product of marked fields of `fieldsOf` is a nonzero multiple
of a normalized vertex state of the grade of its half-degree. -/
def EntranceInput (I : EvenTableInputs E St Cat) (FD : I.FieldDecoderSquares) (typing : RouteTyping)
    (fieldsOf : Bool → List (ℕ → D.presentation.field.K)) (legal : Bool → List ℕ → ℕ → Prop) (N : ℕ) : Prop :=
  ∃ (block : ℕ → ℕ → D.presentation.field.K) (field : Bool → ℕ → ℕ → D.presentation.field.K)
    (ent : EntranceCoupons (I.replayTable FD typing) E.ι block field),
    ent.N = N ∧ (∀ s j, 1 ≤ j → j ≤ N → (ent.str s j).length ≤ 2 * N + 1) ∧
      (∀ s n, (ent.zword s n).length ≤ N + 1) ∧
      EntranceTyped (I.replayTable FD typing) ent ∧ ent.VertexStates fieldsOf legal

end SymPlGH.Decision.Even.Exist
