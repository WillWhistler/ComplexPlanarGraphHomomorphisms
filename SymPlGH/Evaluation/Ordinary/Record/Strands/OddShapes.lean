module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.SupportFrames
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CopyEnds
public import SymPlGH.Evaluation.Ordinary.Record.Strands.UnitEnds

/-!
# The transitions of the odd roles on supports of index tuples

See Lemma 17.27. A nonzero kernel entry of the split, the cup, the cap
and the edge on transition coordinates comes from letters all of whose strands carry the transition of the input port
and goes to letters all of whose strands carry the transitions of the output ports (`splitT_shape`, `cupT_shape`,
`capT_shape`, `edgeT_shape`, from the tracked transitions of `TransitionTrack`). On supports of index tuples, the
transition conditions of `gradedAtomFramesOn` then reduce to conditions on index tuples, for an atom from one letter
to two (`twoTrOut_on`, `twoTrIn_on`), from two letters to none (`capTrOut_on`, `capTrIn_on`) and from one letter to one
at the same labels (`oneTrOut_on`, `oneTrIn_on`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp
open Matrix
open scoped Matrix BigOperators

section Shapes

variable {G : Type} [CommGroup G] [DecidableEq G] {n sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  {K : Type} [Field K] (par : Fin sd → ZMod 2)

/-- The strands of a list whose transitions are all `g` are real coordinates at `g`. -/
theorem forall_crd_of_trList {l : List (Fin sd)} {g : G} (h : ∀ t ∈ trList crd l, t = some g) :
    ∀ z ∈ l, ∃ j, z = crd (g, j) := fun _ hz =>
  exists_of_trOf crd (h _ (List.mem_map_of_mem hz))

/-- **The shape of a nonzero entry of the split**: from an `X` at `g` to an `X` at `g₁` and an `A` at `g₂`. -/
theorem splitT_shape (g g₁ g₂ : G) (Mr Mm Mu Mc E : Matrix (Fin n) (Fin n) K) (xs ys : List (Fin sd))
    (hx : xs.length = 4) (hk : kern par ((splitT crd g g₁ g₂ Mr Mm Mu Mc E).map TMove.toMove) ys xs ≠ 0) :
    (∀ z ∈ xs, ∃ j, z = crd (g, j)) ∧
      ∃ yA yB, ys = yA ++ yB ∧ yA.length = 4 ∧ (∀ z ∈ yA, ∃ j, z = crd (g₁, j)) ∧
        ∀ z ∈ yB, ∃ j, z = crd (g₂, j) := by
  obtain ⟨hn, hy⟩ := track_kern crd par _ (splitT_good crd g g₁ g₂ Mr Mm Mu Mc E) xs ys hk
  rcases xs with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | ⟨x₄, rest⟩⟩⟩⟩⟩ <;> simp at hx
  have hy' : trList crd ys = [some g₁, some g₁, some g₁, some g₁, some g₂, some g₂] := by
    rw [hy]; simp [splitT, afterAll, TMove.after, trList, insertTwo]
  have hn' : trOf crd x₀ = some g ∧ trOf crd x₁ = some g ∧ trOf crd x₂ = some g ∧ trOf crd x₃ = some g := by
    simpa [splitT, needsAll, TMove.needs, TMove.after, trList] using hn
  refine ⟨?_, ys.take 4, ys.drop 4, (List.take_append_drop 4 ys).symm, ?_, ?_, ?_⟩
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact exists_of_trOf crd hn'.1
    · exact exists_of_trOf crd hn'.2.1
    · exact exists_of_trOf crd hn'.2.2.1
    · exact exists_of_trOf crd hn'.2.2.2
  · have := congrArg List.length hy'
    simp only [trList, List.length_map] at this
    simp [this]
  · refine forall_crd_of_trList crd fun t ht => ?_
    rw [trList, List.map_take, ← trList, hy'] at ht
    simp at ht
    exact ht
  · refine forall_crd_of_trList crd fun t ht => ?_
    rw [trList, List.map_drop, ← trList, hy'] at ht
    simp at ht
    exact ht

/-- **The shape of a nonzero entry of the cup**: from an `A` at `g` to an `X` at `g₁` and an `Xᵛ` at `g₂`. -/
theorem cupT_shape (g g₁ g₂ : G) (Mr Mc Em Eu Ec : Matrix (Fin n) (Fin n) K) (xs ys : List (Fin sd))
    (hx : xs.length = 2) (hk : kern par ((cupT crd g g₁ g₂ Mr Mc Em Eu Ec).map TMove.toMove) ys xs ≠ 0) :
    (∀ z ∈ xs, ∃ j, z = crd (g, j)) ∧
      ∃ yA yB, ys = yA ++ yB ∧ yA.length = 4 ∧ (∀ z ∈ yA, ∃ j, z = crd (g₁, j)) ∧
        ∀ z ∈ yB, ∃ j, z = crd (g₂, j) := by
  obtain ⟨hn, hy⟩ := track_kern crd par _ (cupT_good crd g g₁ g₂ Mr Mc Em Eu Ec) xs ys hk
  rcases xs with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, rest⟩⟩⟩ <;> simp at hx
  have hy' : trList crd ys =
      [some g₁, some g₁, some g₁, some g₁, some g₂, some g₂, some g₂, some g₂] := by
    rw [hy]; simp [cupT, afterAll, TMove.after, trList, insertTwo]
  have hn' : trOf crd x₀ = some g ∧ trOf crd x₁ = some g := by
    simpa [cupT, needsAll, TMove.needs, TMove.after, trList] using hn
  refine ⟨?_, ys.take 4, ys.drop 4, (List.take_append_drop 4 ys).symm, ?_, ?_, ?_⟩
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact exists_of_trOf crd hn'.1
    · exact exists_of_trOf crd hn'.2
  · have := congrArg List.length hy'
    simp only [trList, List.length_map] at this
    simp [this]
  · refine forall_crd_of_trList crd fun t ht => ?_
    rw [trList, List.map_take, ← trList, hy'] at ht
    simp at ht
    exact ht
  · refine forall_crd_of_trList crd fun t ht => ?_
    rw [trList, List.map_drop, ← trList, hy'] at ht
    simp at ht
    exact ht

/-- **The shape of a nonzero entry of the cap**: from an `X` at `g₁` and an `Xᵛ` at `g₂` to the empty word. -/
theorem capT_shape (g₁ g₂ : G) (Ec Eu Em Er : Matrix (Fin n) (Fin n) K) (xs ys : List (Fin sd))
    (hx : xs.length = 8) (hk : kern par ((capT crd g₁ g₂ Ec Eu Em Er).map TMove.toMove) ys xs ≠ 0) :
    ys = [] ∧
      ∃ xA xB, xs = xA ++ xB ∧ xA.length = 4 ∧ (∀ z ∈ xA, ∃ j, z = crd (g₁, j)) ∧
        ∀ z ∈ xB, ∃ j, z = crd (g₂, j) := by
  obtain ⟨hn, hy⟩ := track_kern crd par _ (capT_good crd g₁ g₂ Ec Eu Em Er) xs ys hk
  rcases xs with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | ⟨x₄, _ | ⟨x₅, _ | ⟨x₆, _ | ⟨x₇, _ | ⟨x₈, rest⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at hx
  have hy' : trList crd ys = [] := by
    rw [hy]; simp [capT, afterAll, TMove.after, trList, eraseTwo]
  have hn' : trOf crd x₀ = some g₁ ∧ trOf crd x₁ = some g₁ ∧ trOf crd x₂ = some g₁ ∧ trOf crd x₃ = some g₁ ∧
      trOf crd x₄ = some g₂ ∧ trOf crd x₅ = some g₂ ∧ trOf crd x₆ = some g₂ ∧ trOf crd x₇ = some g₂ := by
    simp [capT, needsAll, TMove.needs, TMove.after, trList, eraseTwo] at hn
    tauto
  refine ⟨by simpa [trList] using hy', [x₀, x₁, x₂, x₃], [x₄, x₅, x₆, x₇], rfl, rfl, ?_, ?_⟩
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact exists_of_trOf crd hn'.1
    · exact exists_of_trOf crd hn'.2.1
    · exact exists_of_trOf crd hn'.2.2.1
    · exact exists_of_trOf crd hn'.2.2.2.1
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact exists_of_trOf crd hn'.2.2.2.2.1
    · exact exists_of_trOf crd hn'.2.2.2.2.2.1
    · exact exists_of_trOf crd hn'.2.2.2.2.2.2.1
    · exact exists_of_trOf crd hn'.2.2.2.2.2.2.2

/-- **The shape of a nonzero entry of the edge**: from an `X` at `g` to an `X` at `g'`. -/
theorem edgeT_shape (g g' : G) (Mr Mm Mu Mc : Matrix (Fin n) (Fin n) K) (xs ys : List (Fin sd))
    (hx : xs.length = 4) (hk : kern par ((edgeT crd g g' Mr Mm Mu Mc).map TMove.toMove) ys xs ≠ 0) :
    (∀ z ∈ xs, ∃ j, z = crd (g, j)) ∧ ys.length = 4 ∧ ∀ z ∈ ys, ∃ j, z = crd (g', j) := by
  obtain ⟨hn, hy⟩ := track_kern crd par _ (edgeT_good crd g g' Mr Mm Mu Mc) xs ys hk
  rcases xs with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | ⟨x₄, rest⟩⟩⟩⟩⟩ <;> simp at hx
  have hy' : trList crd ys = [some g', some g', some g', some g'] := by
    rw [hy]; simp [edgeT, afterAll, TMove.after, trList, swapAt]
  have hn' : trOf crd x₀ = some g ∧ trOf crd x₁ = some g ∧ trOf crd x₂ = some g ∧ trOf crd x₃ = some g := by
    simp [edgeT, needsAll, TMove.needs, TMove.after, trList, swapAt] at hn
    tauto
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact exists_of_trOf crd hn'.1
    · exact exists_of_trOf crd hn'.2.1
    · exact exists_of_trOf crd hn'.2.2.1
    · exact exists_of_trOf crd hn'.2.2.2
  · have := congrArg List.length hy'
    simpa [trList] using this
  · refine forall_crd_of_trList crd fun t ht => ?_
    rw [hy'] at ht
    simp at ht
    exact ht

end Shapes

section Supports

variable {G : Type} [CommGroup G] [DecidableEq G] {k sd : ℕ} [NeZero sd] (crd : G × Fin k ↪ Fin sd)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {n : ℕ} (s : Fin n → ℕ)
  (sp : ∀ x (_ _ : J₀), G → (Fin (s x) → Fin k) → Prop)

/-- The strand list of a two-letter index. -/
theorem toListS_two (a b : Fin n) (y : WordIdx (strandDim (d := sd) s) [a, b]) :
    toListS s [a, b] y = digits s a y.1 ++ digits s b y.2.1 := by
  simp [toListS]

end Supports

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
