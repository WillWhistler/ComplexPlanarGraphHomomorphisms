module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.OddShapes
public import SymPlGH.Evaluation.Ordinary.Record.Strands.RolesLine

/-!
# The transitions of the field and leaf roles on supports of index tuples

A field line is left untagged: the line permutation specifies the other incident label from either one, and its
homogeneous coordinate is unique at that pair of labels; at a line endpoint the two slots are connected by the
endpoint matrix, and a field `g` is the state `g` at an incoming end and the costate `conj(g)^*` at an outgoing end
(Lemmas 17.19, 17.20 and 17.27). A nonzero kernel entry of an even field, an odd field and
an odd leaf on transition coordinates comes from a line all of whose strands carry its translation and an `A` or an `X`
all of whose strands carry the transition of the input tag, and goes to letters all of whose strands carry the
transition of the output tag (`evenFieldT_shape`, `oddFieldT_shape`, `oddLeafT_shape`, from the tracked transitions of
`TransitionTrack`); a line exchange goes from the line and an `X` at the transition of its first tag to an `X` at the
transition of its second tag and the line (`exchT_shape`). On supports of index tuples, the transition conditions of
`gradedAtomFramesOn` for an atom from two letters to one reduce to conditions on index tuples (`twoOneTrOut_on`,
`twoOneTrIn_on`); the leaf, from two letters to none, uses `capTrOut_on` and `capTrIn_on`.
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

/-- **The shape of a nonzero entry of an even field**: from a line at its translation `t` and an `A` at `g` to an `A`
at `g'`. -/
theorem evenFieldT_shape (t g g' : G) (Ml Mr Mc : Matrix (Fin n) (Fin n) K) (xs ys : List (Fin sd))
    (hx : xs.length = 4) (hk : kern par ((evenFieldT crd t g g' Ml Mr Mc).map TMove.toMove) ys xs ≠ 0) :
    (∃ xA xB, xs = xA ++ xB ∧ xA.length = 2 ∧ (∀ z ∈ xA, ∃ j, z = crd (t, j)) ∧ ∀ z ∈ xB, ∃ j, z = crd (g, j)) ∧
      ∀ z ∈ ys, ∃ j, z = crd (g', j) := by
  obtain ⟨hn, hy⟩ := track_kern crd par _ (evenFieldT_good crd t g g' Ml Mr Mc) xs ys hk
  rcases xs with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | ⟨x₄, rest⟩⟩⟩⟩⟩ <;> simp at hx
  have hy' : trList crd ys = [some g', some g'] := by
    rw [hy]; simp [evenFieldT, afterAll, TMove.after, trList, eraseTwo]
  have hn' : trOf crd x₀ = some t ∧ trOf crd x₁ = some t ∧ trOf crd x₂ = some g ∧ trOf crd x₃ = some g := by
    simp [evenFieldT, needsAll, TMove.needs, TMove.after, trList, eraseTwo] at hn
    tauto
  refine ⟨⟨[x₀, x₁], [x₂, x₃], rfl, rfl, ?_, ?_⟩, ?_⟩
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact exists_of_trOf crd hn'.1
    · exact exists_of_trOf crd hn'.2.1
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact exists_of_trOf crd hn'.2.2.1
    · exact exists_of_trOf crd hn'.2.2.2
  · refine forall_crd_of_trList crd fun u hu => ?_
    rw [hy'] at hu
    simp at hu
    exact hu

/-- **The shape of a nonzero entry of an odd field**: from a line at its translation `t` and an `A` at `g` to an `X`
at `g'`. -/
theorem oddFieldT_shape (t g g' : G) (Ml Mr Mc E : Matrix (Fin n) (Fin n) K) (xs ys : List (Fin sd))
    (hx : xs.length = 4) (hk : kern par ((oddFieldT crd t g g' Ml Mr Mc E).map TMove.toMove) ys xs ≠ 0) :
    (∃ xA xB, xs = xA ++ xB ∧ xA.length = 2 ∧ (∀ z ∈ xA, ∃ j, z = crd (t, j)) ∧ ∀ z ∈ xB, ∃ j, z = crd (g, j)) ∧
      ∀ z ∈ ys, ∃ j, z = crd (g', j) := by
  obtain ⟨hn, hy⟩ := track_kern crd par _ (oddFieldT_good crd t g g' Ml Mr Mc E) xs ys hk
  rcases xs with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | ⟨x₄, rest⟩⟩⟩⟩⟩ <;> simp at hx
  have hy' : trList crd ys = [some g', some g', some g', some g'] := by
    rw [hy]; simp [oddFieldT, afterAll, TMove.after, trList, eraseTwo, insertTwo]
  have hn' : trOf crd x₀ = some t ∧ trOf crd x₁ = some t ∧ trOf crd x₂ = some g ∧ trOf crd x₃ = some g := by
    simp [oddFieldT, needsAll, TMove.needs, TMove.after, trList, eraseTwo] at hn
    tauto
  refine ⟨⟨[x₀, x₁], [x₂, x₃], rfl, rfl, ?_, ?_⟩, ?_⟩
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact exists_of_trOf crd hn'.1
    · exact exists_of_trOf crd hn'.2.1
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact exists_of_trOf crd hn'.2.2.1
    · exact exists_of_trOf crd hn'.2.2.2
  · refine forall_crd_of_trList crd fun u hu => ?_
    rw [hy'] at hu
    simp at hu
    exact hu

/-- **The shape of a nonzero entry of an odd leaf**: from a line at its translation `t` and an `X` at `g` to the empty
word. -/
theorem oddLeafT_shape (t g : G) (Ml Emu Erc : Matrix (Fin n) (Fin n) K) (xs ys : List (Fin sd))
    (hx : xs.length = 6) (hk : kern par ((oddLeafT crd t g Ml Emu Erc).map TMove.toMove) ys xs ≠ 0) :
    ys = [] ∧ ∃ xA xB, xs = xA ++ xB ∧ xA.length = 2 ∧ (∀ z ∈ xA, ∃ j, z = crd (t, j)) ∧
      ∀ z ∈ xB, ∃ j, z = crd (g, j) := by
  obtain ⟨hn, hy⟩ := track_kern crd par _ (oddLeafT_good crd t g Ml Emu Erc) xs ys hk
  rcases xs with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | ⟨x₄, _ | ⟨x₅, _ | ⟨x₆, rest⟩⟩⟩⟩⟩⟩⟩ <;> simp at hx
  have hy' : trList crd ys = [] := by
    rw [hy]; simp [oddLeafT, afterAll, TMove.after, trList, eraseTwo]
  have hn' : trOf crd x₀ = some t ∧ trOf crd x₁ = some t ∧ trOf crd x₂ = some g ∧ trOf crd x₃ = some g ∧
      trOf crd x₄ = some g ∧ trOf crd x₅ = some g := by
    simp [oddLeafT, needsAll, TMove.needs, TMove.after, trList, eraseTwo] at hn
    tauto
  refine ⟨by simpa [trList] using hy', [x₀, x₁], [x₂, x₃, x₄, x₅], rfl, rfl, ?_, ?_⟩
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact exists_of_trOf crd hn'.1
    · exact exists_of_trOf crd hn'.2.1
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact exists_of_trOf crd hn'.2.2.1
    · exact exists_of_trOf crd hn'.2.2.2.1
    · exact exists_of_trOf crd hn'.2.2.2.2.1
    · exact exists_of_trOf crd hn'.2.2.2.2.2

/-- **The shape of a nonzero entry of a line exchange**: from a line at its translation `t` and an `X` at `g` to an `X`
at `g'` and the line at `t`. -/
theorem exchT_shape (t g g' : G) (M : Fin 6 → Matrix (Fin n) (Fin n) K) (xs ys : List (Fin sd))
    (hx : xs.length = 6) (hk : kern par ((exchT crd t g g' M).map TMove.toMove) ys xs ≠ 0) :
    (∃ xA xB, xs = xA ++ xB ∧ xA.length = 2 ∧ (∀ z ∈ xA, ∃ j, z = crd (t, j)) ∧ ∀ z ∈ xB, ∃ j, z = crd (g, j)) ∧
      ∃ yA yB, ys = yA ++ yB ∧ yA.length = 4 ∧ (∀ z ∈ yA, ∃ j, z = crd (g', j)) ∧ ∀ z ∈ yB, ∃ j, z = crd (t, j) := by
  obtain ⟨hn, hy⟩ := track_kern crd par _ (exchT_good crd t g g' M) xs ys hk
  rcases xs with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | ⟨x₄, _ | ⟨x₅, _ | ⟨x₆, rest⟩⟩⟩⟩⟩⟩⟩ <;> simp at hx
  have hy' : trList crd ys = [some g', some g', some g', some g', some t, some t] := by
    rw [hy]; simp [exchT, exchCrosses, afterAll, TMove.after, trList, swapAt]
  have hn' : trOf crd x₀ = some t ∧ trOf crd x₁ = some t ∧ trOf crd x₂ = some g ∧ trOf crd x₃ = some g ∧
      trOf crd x₄ = some g ∧ trOf crd x₅ = some g := by
    simp [exchT, exchCrosses, needsAll, TMove.needs, TMove.after, trList, swapAt] at hn
    tauto
  have hlen : ys.length = 6 := by simpa [trList] using congrArg List.length hy'
  rcases ys with _ | ⟨y₀, _ | ⟨y₁, _ | ⟨y₂, _ | ⟨y₃, _ | ⟨y₄, _ | ⟨y₅, _ | ⟨y₆, rest'⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [trList, List.map_cons, List.map_nil, List.cons.injEq] at hy'
  refine ⟨⟨[x₀, x₁], [x₂, x₃, x₄, x₅], rfl, rfl, ?_, ?_⟩, [y₀, y₁, y₂, y₃], [y₄, y₅], rfl, rfl, ?_, ?_⟩
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact exists_of_trOf crd hn'.1
    · exact exists_of_trOf crd hn'.2.1
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact exists_of_trOf crd hn'.2.2.1
    · exact exists_of_trOf crd hn'.2.2.2.1
    · exact exists_of_trOf crd hn'.2.2.2.2.1
    · exact exists_of_trOf crd hn'.2.2.2.2.2
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact exists_of_trOf crd hy'.1
    · exact exists_of_trOf crd hy'.2.1
    · exact exists_of_trOf crd hy'.2.2.1
    · exact exists_of_trOf crd hy'.2.2.2.1
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact exists_of_trOf crd hy'.2.2.2.2.1
    · exact exists_of_trOf crd hy'.2.2.2.2.2.1

end Shapes

section Supports

variable {G : Type} [CommGroup G] [DecidableEq G] {k sd : ℕ} [NeZero sd] (crd : G × Fin k ↪ Fin sd)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {n : ℕ} (s : Fin n → ℕ)
  (sp : ∀ x (_ _ : J₀), G → (Fin (s x) → Fin k) → Prop)

end Supports

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
