module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.CopyEnds
public import SymPlGH.Evaluation.Ordinary.Record.Strands.GradedAtomFrames
public import SymPlGH.Evaluation.Ordinary.Record.Strands.TransitionTrack

/-!
# The ranges of the unit and the counit in the graded frames

See Lemma 17.27. The root is a cup and the counit a cap of a
letter at the identity transition on the two strands of `A` (`TrLetter … 1 1`). A nonzero entry of the cup reaches an
`A` all of whose strands carry the identity, at the labels `(l, l)` (`unitTrOut_one`, `unitTrIn_one`); dually for the
cap (`counitTrOut_one`, `counitTrIn_one`). These are the transition conditions of `gradedAtomFrames`, when `A` carries
the identity grade at every label. They are stated for any atom whose words are `[]` and `[a]` (or `[a]` and `[]`)
and whose kernel is a cup (or cap) of such a letter, so that every configuration-free cup and cap of the record
(the root, the counit, the line cups of the blocks) uses them.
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

variable {G : Type} [CommGroup G] [DecidableEq G] {k sd : ℕ} [NeZero sd] (crd : G × Fin k ↪ Fin sd)

/-- A coordinate with transition `g` is a coordinate of `g`. -/
theorem exists_of_trOf {c : Fin sd} {g : G} (h : trOf crd c = some g) : ∃ j, c = crd (g, j) := by
  unfold trOf at h
  rcases hc : dec crd c with _ | ⟨g', j⟩
  · rw [hc] at h; cases h
  · rw [hc] at h
    cases h
    exact ⟨j, ((dec_eq_some crd).1 hc).symm⟩

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {n : ℕ} (σ : Fin n → L) (s : Fin n → ℕ)
  (gr : ∀ x (l l' : J₀), Φ.Idx (.letter (σ x)) l l' → G)

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {K : Type} [Field K] (par : Fin sd → ZMod 2)

/-- **The shape of a nonzero entry of a cup of a letter at the identity.** -/
theorem cup_shape_one (C : Matrix (Fin sd) (Fin sd) K) (hC : TrLetter crd C 1 1) (ys xs : List (Fin sd))
    (hx : xs.length = 0) (hk : kern par [.cup 0 C] ys xs ≠ 0) : ∀ z ∈ ys, ∃ j, z = crd (1, j) := by
  obtain ⟨y₀, y₁, rfl, h⟩ := kern_cupShape par C xs ys hx hk
  obtain ⟨h1, h0⟩ := hC _ _ h
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact exists_of_trOf crd h0
  · exact exists_of_trOf crd h1

/-- **The shape of a nonzero entry of a cap of a letter at the identity.** -/
theorem cap_shape_one (C : Matrix (Fin sd) (Fin sd) K) (hC : TrLetter crd C 1 1) (ys xs : List (Fin sd))
    (hy : ys.length = 0) (hk : kern par [.cap 0 C] ys xs ≠ 0) : ∀ z ∈ xs, ∃ j, z = crd (1, j) := by
  obtain ⟨x₀, x₁, rfl, h⟩ := kern_capShape par C xs ys hy hk
  obtain ⟨h1, h0⟩ := hC _ _ h
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact exists_of_trOf crd h0
  · exact exists_of_trOf crd h1

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
