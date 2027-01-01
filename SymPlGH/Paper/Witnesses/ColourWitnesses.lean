module

public import SymPlGH.Paper.Witnesses.ColourBlocks

/-!
# The native witnesses of a coordinate, colour convention

A native witness of the coordinate `j` (Section 48) is a colouring,
given by its colours in vertex order, with a rank below the absolute value of
its colour weight; its sign is the sign of the weight. The imbalance of the
witnesses is `D₀ D^|E|` times the coordinate `j` of the value.

From polynomial-time prefix sums in a reading order, the prefix lemma pairs
the block words of the colourings, and decoding and encoding the blocks carry
the pairing to the native witnesses.
-/

@[expose] public section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.GHStatement.CountingEvaluation
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured

/-! ### Signed families from integer weights -/

/-- The witnesses `(i, r)` of sign `pos` of an integer weight on a finite type:
`r` below `|f i|` and `f i` of that sign. -/
def weightWitnesses {ι : Type} [Fintype ι] (f : ι → ℤ) (pos : Bool) : Finset ((_ : ι) × ℕ) :=
  (Finset.univ.filter (fun i => if pos then 0 < f i else f i < 0)).sigma
      (fun i => Finset.range (f i).natAbs)

theorem card_weightWitnesses_sub {ι : Type} [Fintype ι] (f : ι → ℤ) :
    ((weightWitnesses f true).card : ℤ) - (weightWitnesses f false).card = ∑ i, f i := by
  simp only [weightWitnesses, Finset.card_sigma, Finset.card_range, ite_true, Bool.false_eq_true,
      ite_false]
  push_cast
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => 0 < f i) f,
    ← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun i => ¬ 0 < f i)
        (fun i => f i < 0) f]
  have e1 : ∑ i ∈ Finset.univ.filter (fun i => 0 < f i), |f i| =
      ∑ i ∈ Finset.univ.filter (fun i => 0 < f i), f i := by
    apply Finset.sum_congr rfl; intro i hi; simp at hi; exact abs_of_pos hi
  have e2 : ∑ i ∈ Finset.univ.filter (fun i => f i < 0), |f i| =
      - ∑ i ∈ (Finset.univ.filter fun i => ¬ 0 < f i).filter (fun i => f i < 0), f i := by
    rw [Finset.filter_filter, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr
    · ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro i hi; simp at hi; exact abs_of_neg hi.2
  have e3 : ∑ i ∈ (Finset.univ.filter fun i => ¬ 0 < f i).filter (fun i => ¬ f i < 0), f i = 0 := by
    apply Finset.sum_eq_zero; intro i hi; simp at hi; omega
  rw [e1, e2, e3]
  ring

/-! ### The colour witnesses -/

variable {q : ℕ} (P : Presentation q) (j : Fin P.field.dimension)

/-- A colouring as its list of colours in vertex order. -/
def colourList {n : ℕ} (σ : Fin n → Fin q) : List ℕ := List.ofFn fun v => (σ v : ℕ)

theorem colourList_injective {n : ℕ} : Function.Injective (colourList (q := q) (n := n)) := by
  intro σ τ h
  funext v
  have := congrArg (fun l => l[v.val]?) h
  simp [colourList] at this
  exact Fin.ext this

/-- **The native witnesses** of sign `pos` of the coordinate `j` at a plane
graph, colour convention: the colours in vertex order and a rank below the
absolute colour weight. -/
noncomputable def colourWitnesses (pos : Bool) (G : PlaneGraphInput) : Finset (List ℕ × ℕ) :=
  (weightWitnesses (colourWeight P j G) pos).map
    ⟨fun w => (colourList w.1, w.2), by
      rintro ⟨σ, r⟩ ⟨τ, s⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, rfl⟩ := h
      rw [colourList_injective h1]⟩

theorem mem_colourWitnesses (pos : Bool) (G : PlaneGraphInput) (w : List ℕ × ℕ) :
    w ∈ colourWitnesses P j pos G ↔ ∃ σ : Fin G.val.vertices → Fin q, w = (colourList σ, w.2) ∧
      (if pos then 0 < colourWeight P j G σ else colourWeight P j G σ < 0) ∧
      w.2 < (colourWeight P j G σ).natAbs := by
  constructor
  · intro h
    simp only [colourWitnesses, weightWitnesses, Finset.mem_map, Finset.mem_sigma,
        Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_range] at h
    obtain ⟨⟨σ, r⟩, ⟨hs, hr⟩, rfl⟩ := h
    exact ⟨σ, rfl, hs, hr⟩
  · rintro ⟨σ, hw, hs, hr⟩
    simp only [colourWitnesses, weightWitnesses, Finset.mem_map, Finset.mem_sigma,
        Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨⟨σ, w.2⟩, ⟨hs, hr⟩, hw.symm⟩

/-- **The imbalance of the native witnesses** is `D₀ D^|E|` times the
coordinate `j` of the value. -/
theorem imbalance_colourWitnesses (G : PlaneGraphInput) :
    ((imbalance (colourWitnesses P j true G) (colourWitnesses P j false G) : ℤ) : ℚ) =
      (unitScale P : ℚ) * (tableScale P : ℚ) ^ G.val.edges.length * P.field.coordinates
          (value P G) j := by
  unfold imbalance colourWitnesses
  rw [Finset.card_map, Finset.card_map, card_weightWitnesses_sub, value_eq_graphValue,
    scaled_coordinate_graphValue]
  rfl

/-- The encoding of colour witnesses. -/
abbrev colourWitnessBits : BitEncoding (List ℕ × ℕ) :=
  prodBitEncoding (listBitEncoding natBitEncoding) natBitEncoding

end SymPlGH.Paper.Witnesses
