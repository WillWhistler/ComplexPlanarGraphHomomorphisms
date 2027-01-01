module

public import SymPlGH.Paper.Section14PlusDiscC1KeyLayout
public import SymPlGH.Paper.Section14PlusHidTurnMap

/-!
# The key with names of a disc of Rule 1 from pair indices (proof of Lemma 14.36)

The name component of the key with names of a disc of Rule 1 (`c1KeyOf`) lists the legs at hidden readers by their turn
indices and the legs at variables by their variables, then further variables. Given the pair index of the coordinate of
every leg (`plusPairIdx`: `2 m` at the turn index `m`, `2 j + 1` at the variable `j`), the name component is the list of
the even pair indices of the legs, then the odd ones, then the further variables as pair indices (`c1KeyT`,
`c1KeyOf_eq_c1KeyT`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Decorations

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The key with names of a disc of Rule 1 from the pair indices of its legs**: the label key `atoms`, and in the
name component the even pair indices of the legs, the odd ones, then the further variables `js₀` as pair indices. -/
def c1KeyT (atoms : PlusLabKey X) (ti js₀ : List ℕ) : PlusPairKey X :=
  (atoms, ti.filter (fun i => i % 2 == 0) ++ (ti.filter (fun i => i % 2 == 1) ++ js₀.map fun j => 2 * j + 1))

/-- **The key with names of a disc of Rule 1 is the key from the pair indices of its legs**, when the pair index of the
coordinate of every leg is `τ` of its position and there are no further turn indices. -/
theorem c1KeyOf_eq_c1KeyT (atoms : PlusLabKey X) (ps wc fv legPos js₀ : List ℕ) (τ : ℕ → ℕ)
    (hτ : ∀ m ∈ legPos, plusPairIdx ps wc (fv.getD m 0) = some (τ m)) :
    c1KeyOf X atoms ps wc fv legPos [] js₀ = c1KeyT X atoms (legPos.map τ) js₀ := by
  have hkind : ∀ m ∈ legPos, (c1LegKindV ps fv m == false) = (τ m % 2 == 0) ∧
      (c1LegKindV ps fv m == true) = (τ m % 2 == 1) := by
    intro m hm
    have h := hτ m hm
    unfold plusPairIdx at h
    by_cases hp : fv.getD m 0 ∈ ps
    · simp only [hp, if_true, Option.some.injEq] at h
      simp only [c1LegKindV, hp, decide_true, ← h]
      constructor <;> simp <;> omega
    · simp only [hp, if_false] at h
      split_ifs at h with hw
      simp only [Option.some.injEq] at h
      simp only [c1LegKindV, hp, decide_false, ← h]
      constructor <;> simp <;> omega
  have hval : ∀ m ∈ legPos, (c1LegKindV ps fv m == false) = true → 2 * wc.idxOf (fv.getD m 0) = τ m := by
    intro m hm hk
    have h := hτ m hm
    unfold plusPairIdx at h
    have hp : fv.getD m 0 ∉ ps := by simpa [c1LegKindV] using hk
    rw [if_neg hp] at h
    split_ifs at h with hw
    exact Option.some.inj h
  have hval' : ∀ m ∈ legPos, (c1LegKindV ps fv m == true) = true → 2 * ps.idxOf (fv.getD m 0) + 1 = τ m := by
    intro m hm hk
    have h := hτ m hm
    unfold plusPairIdx at h
    have hp : fv.getD m 0 ∈ ps := by simpa [c1LegKindV] using hk
    rw [if_pos hp] at h
    exact Option.some.inj h
  simp only [c1KeyOf, c1KeyT, rootAtomIds, c1LegTurnIds, c1LegVarIds, List.append_nil, List.map_append,
    List.map_map, List.filter_map, Prod.mk.injEq, true_and]
  congr 1
  · rw [List.filter_congr (fun m hm => (hkind m hm).1)]
    refine List.map_congr_left fun m hm => ?_
    have hm' := List.mem_filter.mp hm
    exact hval m hm'.1 (by rw [(hkind m hm'.1).1]; exact hm'.2)
  · congr 1
    rw [List.filter_congr (fun m hm => (hkind m hm).2)]
    refine List.map_congr_left fun m hm => ?_
    have hm' := List.mem_filter.mp hm
    exact hval' m hm'.1 (by rw [(hkind m hm'.1).2]; exact hm'.2)

end SymPlGH.Paper.Section14Record
