module

public import SymPlGH.Evaluation.Odd.Fine.CentreRealization
public import SymPlGH.Evaluation.Odd.Fine.ChainReference
public import SymPlGH.Evaluation.Odd.Fine.RefChainRealize
public import SymPlGH.Evaluation.Odd.Fine.RegularStandard
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCut
public import SymPlGH.Evaluation.Frames.SlotResolutionExists
public import SymPlGH.Evaluation.Frames.SlotResolutionPositive

@[expose] public section

attribute [local simp] Function.swap

/-!
# The reference of a fine cut refined by a realized centre code (Lemma 15.17, step 15.p.4)

Let `c` be a component of the fine opening of a fine datum `d` and `Z` a realization of the code of the centre over the
fine codes. The fine codes and the centre code are one family `refinedFamily Z` on the sorts `Bool ⊕ Unit`. Its frame on
the slots of `c` with as many further slots of the centre sort as the centre has points, placed first
(`refinedSort`), is full, so it has a slot resolution (`refinedRes`). The old reference sits in the refined one:

* `refinedSort_full`: every sort of the refined family has as many slots as its code has points;
* `refinedRes`, `refinedDim_pos`: a slot resolution of the refined frame, of positive dimension;
* `refinedChain`: the column chain of the reference of `c` into the refined reference, the elements of the old frame
  read as the elements constant in the centre slots; it is multiplicative, unital, compatible with the point adjoints,
  and `Kᴴ K` is the number of injective labellings of the centre slots by the points (`refinedChain_c`, nonzero);
* `refinedChain_pass`: the compressed passage of a carrier of the refined family, after the chain, is the chain after
  the compressed passage of the same carrier restricted to the fine codes.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Fine.FineCodeData
open scoped Kronecker

/-- The slots of each sort of a frame with new slots placed first: the old slots and the new slots of that sort. -/
theorem slotCount_extSort {σ : Type} [Fintype σ] [DecidableEq σ] {n : ℕ} (w : Fin (n + 2) → σ) :
    ∀ (M : ℕ) (new : Fin M → σ) (a : σ),
      Frames.slotCount (extSort w M new) a = Frames.slotCount w a + Frames.slotCount new a
  | 0, new, a => by
    have h : Frames.slotCount new a = 0 := by simp [Frames.slotCount]
    rw [h]
    rfl
  | M + 1, new, a => by
    have h : Frames.slotCount new a = (if new 0 = a then 1 else 0) + Frames.slotCount (Fin.tail new) a := by
      conv_lhs => rw [← Fin.cons_self_tail new]
      exact CodeFamily.slotCount_cons _ _ a
    rw [extSort_succ, CodeFamily.slotCount_cons, slotCount_extSort w M (Fin.tail new) a, h]
    omega

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T} {d : FineCodeData X CR CL}

/-- **The fine codes and the centre code as one family**, on the sorts `Bool ⊕ Unit`. -/
abbrev refinedFamily (Z : CentreRealization d) : CodeFamily (Bool ⊕ Unit) :=
  d.codeFamily.sum Z.Gz Z.Mz

variable (c : FineCut d) (Z : CentreRealization d)

/-- **The sorts of the refined frame**: one slot of the centre sort for every point of the centre, placed first,
followed by the slots of the fine cut. -/
abbrev refinedSort : Fin ((c.n + Fintype.card Z.I) + 2) → Bool ⊕ Unit :=
  extSort (Sum.inl ∘ c.sort) (Fintype.card Z.I) (fun _ => Sum.inr ())

/-- **The refined frame is full**: each sort has as many slots as its code has points. -/
theorem refinedSort_full :
    ∀ a, (refinedFamily Z).slotCount (refinedSort c Z) a = Fintype.card ((refinedFamily Z).X a)
  | Sum.inl s => by
    have h1 : Frames.slotCount (Sum.inl ∘ c.sort) (Sum.inl s : Bool ⊕ Unit) = Frames.slotCount c.sort s := by
      simp [Frames.slotCount]
    have h2 : Frames.slotCount (fun _ : Fin (Fintype.card Z.I) => (Sum.inr () : Bool ⊕ Unit)) (Sum.inl s) = 0 := by
      simp [Frames.slotCount]
    rw [show (refinedFamily Z).slotCount (refinedSort c Z) (Sum.inl s) =
        Frames.slotCount (refinedSort c Z) (Sum.inl s) from rfl, slotCount_extSort, h1, h2, Nat.add_zero]
    exact (c.full s).trans (Fintype.card_congr' rfl)
  | Sum.inr u => by
    have h1 : Frames.slotCount (Sum.inl ∘ c.sort) (Sum.inr u : Bool ⊕ Unit) = 0 := by
      simp [Frames.slotCount]
    have h2 : Frames.slotCount (fun _ : Fin (Fintype.card Z.I) => (Sum.inr () : Bool ⊕ Unit)) (Sum.inr u) =
        Fintype.card Z.I := by
      simp [Frames.slotCount]
    rw [show (refinedFamily Z).slotCount (refinedSort c Z) (Sum.inr u) =
        Frames.slotCount (refinedSort c Z) (Sum.inr u) from rfl, slotCount_extSort, h1, h2, Nat.zero_add]
    exact Fintype.card_congr' rfl

theorem exists_refinedRes : ∃ k', Nonempty ((refinedFamily Z).SlotResolution (refinedSort c Z) k') :=
  (refinedFamily Z).slotResolution_exists (refinedSort c Z) (refinedSort_full c Z)

/-- The dimension of the refined reference. -/
def refinedDim : ℕ := (exists_refinedRes c Z).choose

/-- **A slot resolution of the refined frame**: the refined reference. -/
def refinedRes : (refinedFamily Z).SlotResolution (refinedSort c Z) (refinedDim c Z) :=
  (exists_refinedRes c Z).choose_spec.some

theorem refinedDim_pos : 0 < refinedDim c Z :=
  SlotResolution.pos _ (refinedRes c Z) (refinedSort_full c Z)

/-- The reference of the fine cut, as a slot resolution of the codes of the fine sorts of the refined family. -/
abbrev oldRes : ((refinedFamily Z).restrictSorts Sum.inl).SlotResolution c.sort c.k := c.R

/-- **The column chain of the old reference into the refined one**: `R'.ιᴴ H R.ι`, `H` the elements of the old frame
read as the elements of the refined frame constant in the centre slots. -/
def refinedChainMat : Matrix (Fin (refinedDim c Z)) (Fin c.k) ℂ :=
  chainMat (refinedRes c Z) (oldRes c Z)

/-- **The old reference in the refined reference** (Lemma 15.17): a column chain from the reference of the fine cut into
the refined reference. -/
def refinedChain :
    RefChain c.R ((refinedFamily Z).compMulOf (refinedSort c Z) (refinedRes c Z).ι) (refinedRes c Z).unitCol where
  laws := (refinedRes c Z).specialDaggerFrobenius
  std := (refinedRes c Z).unitValue_eq_leftTrace
  K := refinedChainMat c Z
  mul := chainMat_mul (refinedRes c Z) (oldRes c Z) Sum.inl_injective
  unit := chainMat_unit (refinedRes c Z) (oldRes c Z) Sum.inl_injective
  star := chainMat_star (refinedRes c Z) (oldRes c Z) Sum.inl_injective
  c := (refinedFamily Z).chainCount (Sum.inl ∘ c.sort) (Fintype.card Z.I) (fun _ => Sum.inr ())
  c_ne := (refinedFamily Z).chainCount_ne_zero (Sum.inl ∘ c.sort) (Fintype.card Z.I) (fun _ => Sum.inr ())
    fun a => (refinedSort_full c Z a).le
  iso := chainMat_iso (refinedRes c Z) (oldRes c Z) Sum.inl_injective

theorem refinedChain_K : (refinedChain c Z).K = refinedChainMat c Z := rfl

/-- `Kᴴ K` of the chain is the count of the free labels of the centre slots. -/
theorem refinedChain_c :
    (refinedChain c Z).c = (refinedFamily Z).chainCount (Sum.inl ∘ c.sort) (Fintype.card Z.I) (fun _ => Sum.inr ()) :=
  rfl

/-- **The chain is compatible with the passages**: for a carrier `P` of the refined family, the compressed passage of
the refined reference after the chain is the chain after the compressed passage of the reference of the fine cut,
through the carrier restricted to the fine codes. -/
theorem refinedChain_pass {Y : Type} [Fintype Y] [DecidableEq Y] (P : (refinedFamily Z).Carrier Y) :
    (refinedFamily Z).compPass P (refinedSort c Z) (refinedRes c Z).ι *
        ((refinedChain c Z).K ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ (refinedChain c Z).K) *
        d.codeFamily.compPass (Carrier.restrictSorts (refinedFamily Z) Sum.inl P) c.sort c.R.ι :=
  compPass_chainMat (refinedRes c Z) (oldRes c Z) P

end SymPlGH.Paper.Section15
