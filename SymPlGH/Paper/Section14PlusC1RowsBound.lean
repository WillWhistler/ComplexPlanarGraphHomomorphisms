module

public import SymPlGH.Paper.Section14PlusC1Entry
public import SymPlGH.Paper.Section14PlusDiscSeamRows
public import SymPlGH.Paper.Section14CompositeRotationDiscSeamCands

/-!
# The length of the rows of an entry of Rule 1 (proof of Lemma 14.36)

Every row printed by `c1RowsInP` has one slot for every hole of the cut arrangement and every block, so its length is
at most the bound `Dn` of the number of items times the number of blocks: `c1RowsInP_length_le`. At the inputs of the
conversion of the keys of the list of the discs of the root with seams this is the bound of the lengths of the rows of
the entries of Rule 1: `c1RowsInP_length_bound`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit
  SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Paper.Section14Composite
open SymPlGH.Paper.StepsDiscs
open SymPlGH.Record.Direct.CompileProg (NB)

theorem childArmPaths_length_le {n : ℕ} : ∀ l : List (ArrItem n), (childArmPaths l).length ≤ l.length
  | [] => le_refl _
  | .hole _ _ _ _ :: l => by
    simp only [childArmPaths, List.length_cons, List.length_map]
    exact Nat.succ_le_succ (childArmPaths_length_le l)
  | .leg _ _ :: l => by
    simp only [childArmPaths, List.length_cons, List.length_map]
    exact Nat.le_succ_of_le (childArmPaths_length_le l)

/-- The arms of a cut arrangement are at most its bound of items. -/
theorem rawC1Arms_length_le {n N Dn : ℕ} (s : Bool × ArrBItems n N Dn) : (rawC1Arms s).length ≤ Dn := by
  rcases s with ⟨b, _ | l⟩
  · exact Nat.zero_le _
  · simp only [rawC1Arms, List.length_map]
    refine (childArmPaths_length_le _).trans ?_
    rw [List.length_map]
    exact l.2

theorem getD_nil_length_le {l : List (List ℕ)} {M : ℕ} (h : ∀ a ∈ l, a.length ≤ M) (v : ℕ) :
    (l.getD v []).length ≤ M := by
  rw [List.getD_eq_getElem?_getD]
  cases hv : l[v]? with
  | none => exact Nat.zero_le _
  | some a => exact h a (List.mem_of_getElem? hv)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false
set_option hygiene false

local notation "𝐏" => plusDataAt X (routeTyping X) (concExtra X)
local notation "𝐎" => Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks
local notation "𝐈𝐧" => C1CandIn 𝐏 (𝐎) (Input D)

variable (ep : Program (Input D) (List (DiscEntry 𝐏 × (𝐎))) (InputBits D)
      (listBitEncoding (prodBitEncoding (discEntryBits _) (finTypeBits _))))
  {N Dn : ℕ} (arrP : Program (Input D × ℕ) (ArrBItems (𝐏).R.letters N Dn) (prodBitEncoding (InputBits D) NB)
    (arrItemsBits (𝐏).R.letters N Dn))

/-- **The rows of an entry of Rule 1 are short**: every row printed by `c1RowsInP` has at most `Dn` times the number
of blocks slots, one for every hole of the cut arrangement and every block. -/
theorem c1RowsInP_length_le {r : ℕ} (y : 𝐈𝐧) (v : ℕ) :
    (((c1RowsInP X arrP (r := r) ep).run y).getD v []).length ≤
      Dn * (plusML X (routeTyping X) (concExtra X)).blocks := by
  have hc : ((c1CandRowP ep (c1ArrInP X arrP)).run y).length ≤
      Dn * (plusML X (routeTyping X) (concExtra X)).blocks := by
    rw [rawC1RowP_run, rawC1Row_length, rawC1PathsP_run, List.length_map]
    exact Nat.mul_le_mul_right _ (rawC1Arms_length_le _)
  rw [c1RowsInP, safeC1RowsP_run, c1CandRowsP_run]
  refine getD_nil_length_le (fun a ha => ?_) v
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  rw [List.eq_of_mem_replicate hb]
  exact (safeC1Row_length_le _ _).trans hc

variable {period' : ℕ} {Cp : FramedCyclicPresentation D period'} {W : RouteWireSystem X}
  (H : Section14ConcreteParts X Cp W)

/-- The input of the conversion of the entry at `t`. -/
local notation "𝐈" x:max t:max ht:max => (((t, plusRunEntry' X H.concrete (plusSeamCands X) x
  ((plusRunList' X H.concrete (plusSeamCands X) x)[t]'ht)), x) : (ℕ × (DiscEntry 𝐏 × 𝐎)) × Input D)

/-- **The rows of the entries of Rule 1 are short (Lemma 14.36)**: one bound of the lengths of the rows printed by
`c1RowsInP` at the inputs of the conversion of every entry of Rule 1 of the list of the discs of the root with seams
at every input with an outcome. -/
theorem c1RowsInP_length_bound {r' : ℕ}
    (isA : Program ((ℕ × (DiscEntry 𝐏 × 𝐎)) × Input D) Bool
      (prodBitEncoding (prodBitEncoding NB (prodBitEncoding (discEntryBits _) (finTypeBits _))) (InputBits D))
      SymPlGH.Record.Direct.CompileProg.BB) :
    ∃ HbA : ℕ, ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ t (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length), isA.run (𝐈 x t ht) = true →
        ∀ v, (((c1RowsInP X arrP (r := r') ep).run (𝐈 x t ht)).getD v []).length ≤ HbA :=
  ⟨Dn * (plusML X (routeTyping X) (concExtra X)).blocks,
    fun x _ _ _ t ht _ v => c1RowsInP_length_le X ep arrP (𝐈 x t ht) v⟩

end SymPlGH.Paper.Section14Record
