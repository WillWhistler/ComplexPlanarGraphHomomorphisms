module

public import SymPlGH.Paper.Section14Names

/-!
# (NR1) on the left of a local tensor (Section 14.10, Lemma 14.45)

Clause (NR1) of Lemma 14.45 says that the name of the number of a letter does not change along a band, at a
crossing with a colour wire, at a bend, where the letter passes a local tensor on the right of that tensor, or on
its left, at the tensors named in the paragraph after Step 5 (the maps `⊛*` and `Q⁻¹` of a juxtaposition form and
the base vector `υ_N` at the second emitted vector), whose lists fix its number.

On the left of such a tensor `f` the source and the target of `f` are strings of displacement wires, whose shift
is the identity, so that the gap on the left of the letter has the same lift below and above `f`; and the number
of the letter goes to its image under the renumbering of the leaf, which fixes it. In the terms of
`Section14Names` (a group `H` of lifts, the letters acting by `σ`):

* `leftLift_of_trivial`: a word all of whose letters have the identity shift does not change a lift;
* `names_N1_left`: the name of a number on the left of a tensor from `u` to `v` (both strings of letters of shift
  one), whose renumbering `g` fixes the number, is the same below and above the tensor;
* `names_N1_full`: (NR1) in full, the string clause `names_N1` together with the clause on the left of a tensor.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Names

open SymPlGH.Evaluation.Odd.Record

section LeftTensor

variable {n : ℕ} {H : Type} [Group H] (σ : Fin n → H) {X : Type} [MulAction H X]

/-- **A string of letters of shift one has shift one**: the shift of a word all of whose letters have the
identity shift is the identity. -/
theorem wordPerm_of_trivial : ∀ (w : List (Fin n)), (∀ a ∈ w, σ a = 1) → wordPerm σ w = 1
  | [], _ => rfl
  | a :: w, h => by
      rw [wordPerm_cons, wordPerm_of_trivial w fun b hb => h b (List.mem_cons_of_mem a hb),
        h a List.mem_cons_self, one_mul]

/-- **A string of letters of shift one does not change a lift**: the lift to the left of such a word is the lift
at its right end. -/
theorem leftLift_of_trivial (w : List (Fin n)) (hw : ∀ a ∈ w, σ a = 1) (ς : H) : leftLift σ w ς = ς := by
  rw [leftLift, wordPerm_of_trivial σ w hw, inv_one, one_mul]

/-- **(NR1) on the left of a local tensor**: let a local tensor run from the string `u` to the string `v`, both
strings of displacement wires (every letter of shift one), the two ending on their right at one gap of lift `ς`,
and let a letter stand on its left, its number `ν` going to `g • ν` under the renumbering `g` of the leaf, which
fixes it. Then the gap on the left of the letter has the same lift below and above the tensor, and the name of the
number is the same below and above the tensor. -/
theorem names_N1_left (u v : List (Fin n)) (hu : ∀ a ∈ u, σ a = 1) (hv : ∀ a ∈ v, σ a = 1) (ς g : H) (ν : X)
    (hg : g • ν = ν) :
    leftLift σ u ς = leftLift σ v ς ∧ name (leftLift σ u ς) ν = name (leftLift σ v ς) (g • ν) := by
  rw [leftLift_of_trivial σ u hu, leftLift_of_trivial σ v hv, hg]
  exact ⟨rfl, rfl⟩

/-- **(NR1) in full**: the name of the number of a letter does not change along a string (a band, a crossing
with a colour wire, a bend: the number `ν` at the left of a word `w` ending at a gap of lift `ς` is the number
`wordPerm σ w • ν` at that gap, with the same name), and it does not change where the letter passes, on its left,
a local tensor from `u` to `v` whose source and target are strings of displacement wires and whose renumbering `g`
fixes the number. -/
theorem names_N1_full :
    (∀ (w : List (Fin n)) (ς : H) (ν : X), name (leftLift σ w ς) ν = name ς (wordPerm σ w • ν)) ∧
    (∀ (u v : List (Fin n)), (∀ a ∈ u, σ a = 1) → (∀ a ∈ v, σ a = 1) → ∀ (ς g : H) (ν : X), g • ν = ν →
      name (leftLift σ u ς) ν = name (leftLift σ v ς) (g • ν)) :=
  ⟨fun w ς ν => names_N1 σ w ς ν, fun u v hu hv ς g ν hg => (names_N1_left σ u v hu hv ς g ν hg).2⟩

end LeftTensor

end SymPlGH.Paper.Names
