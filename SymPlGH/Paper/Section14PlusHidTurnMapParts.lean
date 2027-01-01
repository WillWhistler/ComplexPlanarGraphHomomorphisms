module

public import SymPlGH.Paper.Section14PlusHidTurnMap

/-!
# The names at the turns of the disc of the root, class by class (Lemma 14.36, Lemma 14.55 (b))

`PlusTurnMap` is assembled from its classes of queried coordinates, and the names of the disc of the root at a queried
coordinate are determined by the names of the expansion at its pair index.

* `plusPairName_turn`, `plusPairName_var`: the name at an even and at an odd pair index;
* `PlusTurnMap.mono`, `PlusTurnMap.or`, `PlusTurnMap.orElse`: fewer queried coordinates; two classes with one map of
  pair indices; two classes with their own maps, the second used where the first has no index;
* `PlusTurnMap.name_turn`, `PlusTurnMap.name_var`: the name at a queried coordinate whose pair index is a turn index or
  a variable;
* `PlusTurnMap.names_eq_of_pair`, `PlusTurnMap.names_eq_of_turns`: **two tuples of the support of the table of `T`
  with the same name of `T` at the pair index of a queried coordinate have the same name of `D` there**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {R : RouteTyping} {ex : List PlusKey}

section Names

variable {ws : WordProgram} {c : CExpr (plusRD X R ex).signature} {E : Expr (plusRD X R ex).signature [] []}
  {ps : List ℕ} (hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps)) (z : plusTextTupleOf hE)

/-- The name at the even pair index `2 m` is the turn of the chains at the turn index `m`. -/
theorem plusPairName_turn (m : ℕ) :
    plusPairName ws hE z (2 * m) = ((plusDiscTurns ws hE z)[m]?).getD (textLabelCode (plusTDatum X R ex) 1) := by
  unfold plusPairName
  rw [ite_eq_left (by omega), show 2 * m / 2 = m by omega]

/-- The name at the odd pair index `2 j + 1` is the code of the variable `j`. -/
theorem plusPairName_var (j : ℕ) :
    plusPairName ws hE z (2 * j + 1) = (List.ofFn (plusCodes ws hE z)).getD j (textLabelCode (plusTDatum X R ex) 1) := by
  unfold plusPairName
  rw [ite_eq_right (by omega), show (2 * j + 1) / 2 = j by omega]

end Names

variable {wsT wsD : WordProgram} {cT cD : CExpr (plusRD X R ex).signature}
  {ET ED : Expr (plusRD X R ex).signature [] []} {psT psD : List ℕ}
  {hT : CExpr.expandVars (plusX X R ex) wsT cT = some (⟨[], [], ET⟩, psT)}
  {hD : CExpr.expandVars (plusX X R ex) wsD cD = some (⟨[], [], ED⟩, psD)}
  {B : PlusTextBridge hT hD}

namespace PlusTurnMap

/-- **Fewer queried coordinates.** -/
theorem mono {τ : ℕ → Option ℕ} {Q Q' : ℕ → Prop} (h : PlusTurnMap B τ Q) (hQ : ∀ j, Q' j → Q j) :
    PlusTurnMap B τ Q' :=
  ⟨fun j hj => h.total j (hQ j hj), fun z hz j i hj hi => h.name z hz j i (hQ j hj) hi⟩

/-- **Two classes of queried coordinates with one map of pair indices.** -/
theorem or {τ : ℕ → Option ℕ} {Q₁ Q₂ : ℕ → Prop} (h₁ : PlusTurnMap B τ Q₁) (h₂ : PlusTurnMap B τ Q₂) :
    PlusTurnMap B τ (fun j => Q₁ j ∨ Q₂ j) :=
  ⟨fun j hj => hj.elim (h₁.total j) (h₂.total j),
    fun z hz j i hj hi => hj.elim (fun h => h₁.name z hz j i h hi) (fun h => h₂.name z hz j i h hi)⟩

/-- **Two classes of queried coordinates with their own maps of pair indices**, the map of the second used where the
first has no index, when the first has no index at the coordinates of the second. -/
theorem orElse {τ₁ τ₂ : ℕ → Option ℕ} {Q₁ Q₂ : ℕ → Prop} (h₁ : PlusTurnMap B τ₁ Q₁) (h₂ : PlusTurnMap B τ₂ Q₂)
    (h12 : ∀ j, Q₂ j → τ₁ j = none) :
    PlusTurnMap B (fun j => (τ₁ j).or (τ₂ j)) (fun j => Q₁ j ∨ Q₂ j) := by
  refine ⟨fun j hj => ?_, fun z hz j i hj hi => ?_⟩
  · rcases hj with hj | hj
    · obtain ⟨i₁, hi₁⟩ := Option.isSome_iff_exists.mp (h₁.total j hj)
      simp [hi₁]
    · simp [h12 j hj, h₂.total j hj]
  · rcases hj with hj | hj
    · obtain ⟨i', hi'⟩ := Option.isSome_iff_exists.mp (h₁.total j hj)
      simp only [hi', Option.some_or, Option.some.injEq] at hi
      rw [← hi]
      exact h₁.name z hz j i' hj hi'
    · simp only [h12 j hj, Option.none_or] at hi
      exact h₂.name z hz j i hj hi

variable {τ : ℕ → Option ℕ} {Q : ℕ → Prop}

/-- **The name at a queried coordinate whose pair index is the turn index `m`.** -/
theorem name_turn (h : PlusTurnMap B τ Q) {z : plusTextTupleOf hT} (hz : plusLiftedTable wsT hT z ≠ 0) {j m : ℕ}
    (hj : Q j) (hi : τ j = some (2 * m)) :
    plusTextHidOf wsD hD (B.tuple z) j =
      ((plusDiscTurns wsT hT z)[m]?).getD (textLabelCode (plusTDatum X R ex) 1) := by
  rw [h.name z hz j _ hj hi, plusPairName_turn]

/-- **The name at a queried coordinate whose pair index is the variable `v`.** -/
theorem name_var (h : PlusTurnMap B τ Q) {z : plusTextTupleOf hT} (hz : plusLiftedTable wsT hT z ≠ 0) {j v : ℕ}
    (hj : Q j) (hi : τ j = some (2 * v + 1)) :
    plusTextHidOf wsD hD (B.tuple z) j =
      (List.ofFn (plusCodes wsT hT z)).getD v (textLabelCode (plusTDatum X R ex) 1) := by
  rw [h.name z hz j _ hj hi, plusPairName_var]

/-- **Two tuples of the support of the table of `T` with the same name of `T` at the pair index of a queried coordinate
have the same name of `D` there.** -/
theorem names_eq_of_pair (h : PlusTurnMap B τ Q) {z z' : plusTextTupleOf hT} (hz : plusLiftedTable wsT hT z ≠ 0)
    (hz' : plusLiftedTable wsT hT z' ≠ 0) {j i : ℕ} (hj : Q j) (hi : τ j = some i)
    (he : plusPairName wsT hT z i = plusPairName wsT hT z' i) :
    plusTextHidOf wsD hD (B.tuple z) j = plusTextHidOf wsD hD (B.tuple z') j := by
  rw [h.name z hz j i hj hi, h.name z' hz' j i hj hi, he]

/-- **Two tuples of the support of the table of `T` with the same turn of the chains of `T` at the turn index of a
queried coordinate have the same name of `D` there** (the form of the names read off atoms at the turns carried by the
letter of a labelled leaf, `c1LeafName_eq_of_atoms`). -/
theorem names_eq_of_turns (h : PlusTurnMap B τ Q) {z z' : plusTextTupleOf hT} (hz : plusLiftedTable wsT hT z ≠ 0)
    (hz' : plusLiftedTable wsT hT z' ≠ 0) {j m : ℕ} (hj : Q j) (hi : τ j = some (2 * m))
    (he : ((plusDiscTurns wsT hT z)[m]?).getD (textLabelCode (plusTDatum X R ex) 1) =
      ((plusDiscTurns wsT hT z')[m]?).getD (textLabelCode (plusTDatum X R ex) 1)) :
    plusTextHidOf wsD hD (B.tuple z) j = plusTextHidOf wsD hD (B.tuple z') j := by
  rw [h.name_turn hz hj hi, h.name_turn hz' hj hi, he]

end PlusTurnMap

end SymPlGH.Paper.Section14Record
