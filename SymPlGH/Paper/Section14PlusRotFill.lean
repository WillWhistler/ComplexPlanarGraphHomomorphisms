module

public import SymPlGH.Paper.Section14PlusTextDiscLiftsE2
public import SymPlGH.Paper.Section14PlusTextDiscPrime

/-!
# The slots of the disc at the variables with no key of the expansion (Lemma 14.36, with Lemma 14.43)

The bridge from the closed text of the expansion to the closed text of the disc of the root reads every variable of the
disc with a key of the expansion off the expansion; the other variables of the disc get their slots from a tuple of
chosen blocks (`chosenTuple`): at each variable the block of a prescribed code where that code has a block (the list
`1` at the local tensors of the inclusions, of their adjoints and of the seams, natural at every lift; the name of its
run at the reader at the source of an inclusion of a rotation past no port), and some block of the kind otherwise.

* `kindBlocks_perm_one`: at the kind of a slot permutation the code of the list `1` has a block;
* `chosenBlock_mem`: the chosen block is a block of its kind wherever the kind has one (the clause `hfill` of
  `plusRunBridgeL_e2_of_pairs`);
* `chosenBlock_of_some`: at a prescribed code with a block the chosen block is that block.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation

attribute [local instance] Classical.propDecidable

section Generic

variable {L : PlanarCounting.Statement.ExactFieldPresentation} (R : RecordDatum L) {q : ℕ} (hq : R.slotWidth ≤ q)
  (laws : R.Laws) {d : ℕ} (code : R.Perms ↪ Fin d)

/-- **At the kind of a slot permutation the code of the list `1` has a block.** -/
theorem kindBlocks_perm_one {κ : Fin (R.letters + 1)} (hκ : Expr.kindShape κ = .perm) :
    ((RecordCodeLegs.ofSlots R hq laws).kindBlocks code κ (code 1)).isSome := by
  show ((RecordCodeLegs.ofSlots R hq laws).atomBlock code (Expr.kindShape κ) (code 1)).isSome
  generalize Expr.kindShape κ = σ at hκ ⊢
  subst hκ
  change ((Expr.decodePerm code (code 1)).map (RecordCodeLegs.ofSlots R hq laws).resBlock).isSome
  rw [Expr.decodePerm_code]
  rfl

end Generic

section Fill

variable {m : ℕ} {w : Fin m → ℕ} {q : ℕ} {D : ℕ} (β : ∀ j, Fin D → Option (Fin (w j) → Fin q))

/-- **The block chosen at a variable**: the block of the code `c₀ j` where it has one, a block of the kind otherwise,
and the constant block `z` where the kind has none. -/
def chosenBlock (c₀ : Fin m → Option (Fin D)) (z : Fin q) (j : Fin m) : Fin (w j) → Fin q :=
  match c₀ j with
  | some c =>
      match β j c with
      | some b => b
      | none => if h : ∃ c' b, β j c' = some b then Classical.choose (Classical.choose_spec h) else fun _ => z
  | none => if h : ∃ c' b, β j c' = some b then Classical.choose (Classical.choose_spec h) else fun _ => z

/-- The tuple of the chosen blocks. -/
def chosenTuple (c₀ : Fin m → Option (Fin D)) (z : Fin q) : Fin (∑ j, w j) → Fin q :=
  fun k => chosenBlock β c₀ z (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2

theorem blocksOf_chosenTuple (c₀ : Fin m → Option (Fin D)) (z : Fin q) (j : Fin m) :
    SymPlGH.Evaluation.Summation.blocksOf w (chosenTuple β c₀ z) j = chosenBlock β c₀ z j := by
  funext i
  unfold SymPlGH.Evaluation.Summation.blocksOf chosenTuple
  rw [Equiv.symm_apply_apply]

/-- **The chosen block is a block of the kind** wherever the kind has a block. -/
theorem chosenBlock_mem (c₀ : Fin m → Option (Fin D)) (z : Fin q) (j : Fin m) (hj : ∃ c b, β j c = some b) :
    ∃ c, β j c = some (chosenBlock β c₀ z j) := by
  unfold chosenBlock
  split
  · rename_i c hc
    split
    · rename_i b hb
      exact ⟨c, hb⟩
    · rw [dif_pos hj]
      exact ⟨Classical.choose hj, Classical.choose_spec (Classical.choose_spec hj)⟩
  · rw [dif_pos hj]
    exact ⟨Classical.choose hj, Classical.choose_spec (Classical.choose_spec hj)⟩

/-- **The chosen block at a prescribed code with a block is the block of that code.** -/
theorem chosenBlock_of_some (c₀ : Fin m → Option (Fin D)) (z : Fin q) {j : Fin m} {c : Fin D}
    {b : Fin (w j) → Fin q} (hc : c₀ j = some c) (hb : β j c = some b) : chosenBlock β c₀ z j = b := by
  unfold chosenBlock
  rw [hc]
  simp only [hb]

end Fill

end SymPlGH.Paper.Section14Record
