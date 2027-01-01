module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.ReaderEnds
public import SymPlGH.Evaluation.Ordinary.Record.Strands.RolesUnit

/-!
# The input range of the copy in the graded frames

See Lemma 17.27. A nonzero entry of the copy program at the transitions `(g; g₁, g₂)` comes from an `A` all of
whose strands carry `g` and goes to two `A`s at `g₁` and `g₂`, with `g = g₂ g₁` (`copyMoves_shape`). Along an output
path whose letters carry fibre coordinates of the grades `g₁`, `g₂`, the labels are `l, g₁ • l, g₂ g₁ • l`; so when
every grade is carried at every left label (`hpres`) the adjoint of the copy sends the frame of an output path into
the span of the frame of the input path with its end labels (`copyHin_one`).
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

section Kernel

variable {G : Type} [_root_.Group G] [DecidableEq G] {k sd : ℕ} [NeZero sd] (crd : G × Fin k ↪ Fin sd)
  {K : Type} [Field K] (par : Fin sd → ZMod 2)

/-- The translated coordinate of a strand index, digit by digit. -/
theorem trCoord_of_digits {n : ℕ} (s : Fin n → ℕ) (x : Fin n) (g : G) (c : Fin (strandDim (d := sd) s x))
    (h : ∀ z ∈ digits s x c, ∃ j, z = crd (g, j)) : ∃ ι, trCoord crd g ι = c := by
  refine exists_trCoord_of_forall crd g c fun t => ?_
  obtain ⟨j, hj⟩ := h _ (List.mem_ofFn.mpr ⟨t, rfl⟩)
  exact ⟨j, hj.symm⟩

/-- **The shape of a nonzero entry of the copy program.** -/
theorem copyMoves_shape (g g₁ g₂ : G) (Mr Mc E : Matrix (Fin k) (Fin k) K) (xs ys : List (Fin sd))
    (hx2 : xs.length = 2) (hk : kern par (copyMoves crd g g₁ g₂ Mr Mc E) ys xs ≠ 0) :
    g = g₂ * g₁ ∧ (∀ z ∈ xs, ∃ j, z = crd (g, j)) ∧
      ∃ yA yB, ys = yA ++ yB ∧ yA.length = 2 ∧ (∀ z ∈ yA, ∃ j, z = crd (g₁, j)) ∧
        ∀ z ∈ yB, ∃ j, z = crd (g₂, j) := by
  unfold copyMoves at hk
  split_ifs at hk with hok
  · obtain ⟨y₀, y₁, y₂, y₃, x₀, x₁, rfl, rfl, hA, hB, hC⟩ := kern_copyShape par _ _ _ xs ys hx2 hk
    obtain ⟨a', ia', a, ia, hy0, hx0, hA'⟩ := gradedL_ne_zero crd hA
    obtain ⟨rfl, rfl⟩ := moveL_ne_zero hA'
    obtain ⟨b', ib', b, ib, hy3, hx1, hB'⟩ := gradedL_ne_zero crd hB
    obtain ⟨rfl, rfl⟩ := moveL_ne_zero hB'
    obtain ⟨c', ic', c, ic, hy2, hy1, hC'⟩ := gradedL_ne_zero crd hC
    obtain ⟨rfl, rfl⟩ := moveL_ne_zero hC'
    refine ⟨hok, ?_, [y₀, y₁], [y₂, y₃], rfl, rfl, ?_, ?_⟩
    · intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact ⟨ia, hx0⟩
      · exact ⟨ib, hx1⟩
    · intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact ⟨ia', hy0⟩
      · exact ⟨ic, hy1⟩
    · intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact ⟨ic', hy2⟩
      · exact ⟨ib', hy3⟩
  · obtain ⟨_, _, _, _, _, _, _, _, hA, _, _⟩ := kern_copyShape par _ _ _ xs ys hx2 hk
    exact absurd rfl hA

end Kernel

variable {G : Type} [CommGroup G] [DecidableEq G] {k sd : ℕ} [NeZero sd] (crd : G × Fin k ↪ Fin sd)
  {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {n : ℕ} (σ : Fin n → L) (s : Fin n → ℕ)
  (gr : ∀ x (l l' : J₀), Φ.Idx (.letter (σ x)) l l' → G)
  (B : ∀ x (l l' : J₀), Matrix (Fin (s x) → Fin k) (Φ.Idx (.letter (σ x)) l l') ℂ)

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
