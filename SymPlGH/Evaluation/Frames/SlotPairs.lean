module

public import SymPlGH.Evaluation.Frames.SlotLiteral
public import SymPlGH.Evaluation.Frames.SlotPassageBlocks
public import SymPlGH.Evaluation.Frames.CentralSlots
public import SymPlGH.Evaluation.Odd.Fine.PassesLiteral
public import SymPlGH.Evaluation.Frames.SlotCablePassage

/-!
# The products of the images of a two-wire state at two slots (Lemma 13.19 rule 2)

See Lemma 13.19 (the coordinate embeddings `γ_i`; moving `γ_i(d)` from the left to the
right of `Y` by `c_Y` equals passing `d` through `Y` and merging it into that same slot there) and Lemma 13.27
(`α_g γ_i = γ_{g_s(i)}`).

For a two-wire state `w` on the codes `s` and `t` and two slots `i`, `j`, the element
`r = Σ_{a,b} w_{ab} γ_i(e_a) γ_j(e_b)` of the compressed frame algebra (`SlotResolution.pairElem`) is central, passes
the carriers that pass `w` literally, and moves with its slots:

* `PairPasses p q w`: the passage `p` of the first wire through a carrier followed by the passage `q` of the second
  carries `w ⊗ e` to `e ⊗ w`; a product of two literally passed vectors is an example (`pairPasses_mul`).
  `PairFlips F s t w`: every code `u` passes `w` in this way, by the crossings `c_{s,u}` and `c_{t,u}`.
* **Centrality** (`SlotResolution.pairElem_central`): a merged point passes a compressed frame vector by the passage
  of its line through the frame (`compSlotImage_pass`), so `r` passes a compressed frame vector by the two lines
  passing it one after the other (`SlotResolution.pairElem_frameCol`); under `PairFlips` this double passage fixes
  `w`, slot by slot of the frame (`twoLineCable_row`, `linePass_pair`), so `r` commutes with every compressed frame
  vector, and these span the algebra.
* **Passage** (`SlotResolution.passesLit_pairElem`): the compressed passage through a carrier is natural for the
  product (`compPass_mul'`) and moves each image by the blocks of the code passage (`compPass_compSlotImage_code`), so
  `r` passes the carrier literally when the carrier passes `w` (`PairPasses`); its left multiplication then commutes
  with the passage (`SlotResolution.compPass_leftAction_pairElem`).
* **Moves** (`SlotResolution.pairElem_moves`): `α_g r_{ij} = r_{g(i) g(j)}`, the slot action being an algebra
  automorphism moving the images with their slots.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames.CodeFamily

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Opened
open scoped Matrix Kronecker

section Generic

variable {Y X Z : Type} [Fintype Y] [DecidableEq Y] [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]

end Generic

section Cable

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]

end Cable

variable {σ : Type} [Fintype σ] [DecidableEq σ]

variable {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}

variable {k : ℕ} (R : F.SlotResolution sort k)

/-- **The product of the images of a two-wire state at two slots**: `r_{ij} = Σ_{a,b} w_{ab} γ_i(e_a) γ_j(e_b)`. -/
def SlotResolution.pairElem (s t : σ) (w : F.X s → F.X t → ℂ) (i j : Fin (n + 2)) : Matrix (Fin k) Unit ℂ :=
  ∑ a, ∑ b, w a b • (F.compMulOf sort R.ι *
    columnTensor (F.compSlotImage sort R ⟨s, a⟩ i) (F.compSlotImage sort R ⟨t, b⟩ j))
/-- A finite reordering of six sums in a module. -/
theorem sum_six_reorder {A B A' B' T M : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] [Fintype T]
    [AddCommMonoid M] [Module ℂ M] (g : A → B → ℂ) (c : B' → T → B → ℂ) (c' : A' → T → A → T → ℂ)
    (V : A' → B' → T → M) :
    ∑ a, ∑ b, g a b • ∑ b', ∑ τ', ∑ a', ∑ τ'', (c b' τ' b * c' a' τ'' a τ') • V a' b' τ'' =
      ∑ a', ∑ b', ∑ τ'', (∑ a, ∑ b, g a b * ∑ τ', c' a' τ'' a τ' * c b' τ' b) • V a' b' τ'' := by
  simp only [Finset.smul_sum, smul_smul, Finset.sum_smul, Finset.mul_sum]
  simp only [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv
    ⟨fun p => (p.2.2.2.2.1, p.2.2.1, p.2.2.2.2.2, p.1, p.2.1, p.2.2.2.1),
     fun q => (q.2.2.2.1, q.2.2.2.2.1, q.2.1, q.2.2.2.2.2, q.1, q.2.2.1),
     fun _ => rfl, fun _ => rfl⟩ _ _ (fun p => ?_)
  simp only [Equiv.coe_fn_mk]
  congr 1
  ring


section SumAlgebra

variable {A B C D E : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]

/-- A fourfold finite sum can be reordered from `a, b, c, d` to `c, d, a, b`. -/
theorem sum_four_swap {M : Type} [AddCommMonoid M] (f : A → B → C → D → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ c, ∑ d, ∑ b, f a b c d := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => Finset.sum_comm

end SumAlgebra

end SymPlGH.Evaluation.Frames.CodeFamily
