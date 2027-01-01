module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import SymPlGH.Decision.Arithmetic.CycField
public import SymPlGH.Problem.Cyclic.CyclicFramedPresentation
public import SymPlGH.Problem.Native.NativeAnchoredProjections

/-!
# The tables of a cyclic presentation lie in a cyclotomic field

Section 42 (these matrices have entries in `K₀ = ℚ(ζ_h)`: the Choi matrix is a scalar times a cyclic diagram,
and normalizing its trace gives the actual matrix over `K₀`) with Section 41 (the unnormalized tensors of the
cyclic datum belong to `K`).

* `cycField N`: the field `ℚ(ζ_N)` inside `ℂ` of `Decision.Arithmetic.CycField`, of degree `φ(N)` over `ℚ`
  (`finrank_cycField`), containing every `N`-th root of unity (`mem_cycField`).
* `table_mem`: if the block and the fields of a presentation embed into a subring `S` of `ℂ`, so
  does every entry of the table of every marked operator of a palette of the presentation (the
  table is a sum of products of block entries and field values).
* `cyclic_table_mem`: the blocks of a cyclic presentation are roots of unity of its entry period and
  its fields are zero or roots of unity of its tag period `N`, so every table embeds into
  `ℚ(ζ_N)`, with no normalizing scalar.
* `nativeAnchoredChannel_mem`: an anchored channel placed by a marked operator whose tables lie in a
  subfield has its entries in that subfield: the normalizing multiplier is fixed by the unitality of
  the channel.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Bound

open SymPlGH.TwoSorted SymPlGH.ChannelProjection
open scoped Matrix

/-! ### The cyclotomic field -/

export SymPlGH.Decision.Arithmetic (zetaC cycField zetaC_primitive zetaC_integral finiteDimensional_cycField
  finrank_cycField mem_cycField)

/-! ### Tables with entries in a subring -/

section Tables

variable {l r : ℕ} {P : Presentation l r}

/-- The weighted edge table value lies in a subsemiring containing all edge and vertex weights. -/
theorem weightedEdgeTableValue_mem {L R K : Type*} [Fintype L] [Fintype R] [CommSemiring K]
    (S : Subsemiring K) (g : GraphCode) (h : g.Valid) (A : Fin g.edges.length → L → R → K)
    (lw : Fin g.leftVertices → L → K) (rw : Fin g.rightVertices → R → K)
    (hA : ∀ e x y, A e x y ∈ S) (hl : ∀ v x, lw v x ∈ S) (hr : ∀ v y, rw v y ∈ S) :
    weightedEdgeTableValue g h A lw rw ∈ S := by
  unfold weightedEdgeTableValue
  exact S.sum_mem fun _ _ => S.sum_mem fun _ _ =>
    S.mul_mem (S.mul_mem (S.prod_mem fun _ _ => hA _ _ _) (S.prod_mem fun _ _ => hl _ _))
      (S.prod_mem fun _ _ => hr _ _)

/-- The pinned mark weight lies in a subsemiring containing the read values at the colour. -/
theorem pinnedMarkWeight_mem {V F K : Type*} [DecidableEq V] [CommSemiring K] (S : Subsemiring K)
    (read : F → V → K) (marks : List F) (pin : Option V) (colour : V) (hread : ∀ f, read f colour ∈ S) :
    pinnedMarkWeight read marks pin colour ∈ S := by
  unfold pinnedMarkWeight
  split_ifs
  · exact S.list_prod_mem fun x hx => by
      obtain ⟨f, -, rfl⟩ := List.mem_map.1 hx
      exact hread f
  · exact S.zero_mem

variable (S : Subsemiring P.field.K) (hb : ∀ x y, P.block x y ∈ S)
  (hl : ∀ μ x, P.leftFields.get μ x ∈ S) (hr : ∀ μ y, P.rightFields.get μ y ∈ S)
include hb hl hr

/-- The pinned value of a fielded input lies in the field of its entries. -/
theorem pinnedValue_mem (input : FieldedInput P) (lp : Fin input.graph.val.leftVertices → Option (Fin l))
    (rp : Fin input.graph.val.rightVertices → Option (Fin r)) : input.pinnedValue lp rp ∈ S := by
  classical
  unfold FieldedInput.pinnedValue
  exact weightedEdgeTableValue_mem S _ _ _ _ _ (fun _ x y => hb x y)
    (fun v x => pinnedMarkWeight_mem S _ _ _ x fun μ => hl μ x)
    (fun v y => pinnedMarkWeight_mem S _ _ _ y fun μ => hr μ y)

/-- The tensor of every residue boundary gadget at a colouring lies in `S`. -/
theorem tensor_mem {R : ResiduePalette P} {n : ℕ} {word : Fin n → Bool} (G : ResidueBoundaryGadget R word)
    (colour : Fin n → Fin l ⊕ Fin r) : G.tensor colour ∈ S := by
  classical
  unfold ResidueBoundaryGadget.tensor
  split_ifs
  · exact pinnedValue_mem S hb hl hr _ _ _
  · exact S.zero_mem

/-- **The table of a marked operator lies in every subring containing the block and the fields.** -/
theorem table_mem {R : ResiduePalette P} {a b : ℕ} {u : Fin a → Bool} {v : Fin b → Bool}
    {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent} (G : MarkedRectangularOperator R u v p q)
    (y : Fin b → Fin l ⊕ Fin r) (x : Fin a → Fin l ⊕ Fin r) : G.table y x ∈ S :=
  tensor_mem S hb hl hr G.gadget _

end Tables

/-! ### Cyclic presentations -/

section Cyclic

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R} {period : ℕ}

/-- **The tables of a cyclic presentation embed into `ℚ(ζ_N)`**, `N` the tag period: the blocks are
roots of unity of the entry period, which divides `N`, and the fields are zero or `N`-th roots of
unity. -/
theorem cyclic_table_mem (Cy : FramedCyclicPresentation D period) (embed : D.presentation.field.K →+* ℂ)
    {a b : ℕ} {u : Fin a → Bool} {v : Fin b → Bool} {p : Fin a → D.residuePalette.PortCurrent}
    {p' : Fin b → D.residuePalette.PortCurrent} (G : MarkedRectangularOperator D.residuePalette u v p p')
    (y : Fin b → Fin q ⊕ Fin q) (x : Fin a → Fin q ⊕ Fin q) :
    embed (G.table y x) ∈ cycField Cy.tagPeriod := by
  have hN := Cy.tag_period_positive
  let S : Subsemiring D.presentation.field.K :=
    (cycField Cy.tagPeriod).toSubalgebra.toSubsemiring.comap embed
  have root : ∀ z : D.presentation.field.K, z = 0 ∨ z ^ Cy.tagPeriod = 1 → z ∈ S := by
    rintro z (h | h)
    · rw [h]; exact S.zero_mem
    · show embed z ∈ cycField Cy.tagPeriod
      exact mem_cycField hN (by rw [← map_pow, h, map_one])
  have hb : ∀ i j, D.presentation.block i j ∈ S := fun i j => by
    obtain ⟨k, hk⟩ := Cy.entryDivides
    exact root _ (Or.inr (by rw [hk, pow_mul, Cy.entryPeriodic, one_pow]))
  exact table_mem S hb (fun μ x => root _ (Cy.leftRoots μ x)) (fun μ y => root _ (Cy.rightRoots μ y)) G y x

end Cyclic

/-! ### Anchored channels -/

section Channel

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {I : Type} [Fintype I] [DecidableEq I]
  [Nonempty I] {word : Fin n → Bool} {pins : (I × I) ↪ (Fin n → Fin l ⊕ Fin r)}
  {embed : P.field.K →+* ℂ} {A : Matrix (I × I) (I × I) ℂ}

omit [Fintype I] [Nonempty I] in
/-- The entries of the identity matrix lie in every subfield. -/
theorem entries_one_mem (T : IntermediateField ℚ ℂ) (z : I × I) : entries (1 : Matrix I I ℂ) z ∈ T := by
  unfold entries
  by_cases h : z.1 = z.2
  · rw [h, Matrix.one_apply_eq]; exact T.one_mem
  · rw [Matrix.one_apply_ne h]; exact T.zero_mem

/-- **The entries of a placed anchored channel lie in a subfield containing the tables**: the channel is the
read of a marked operator up to a nonzero multiplier, and unitality fixes the multiplier in the subfield
(Theorem 42.2: the trace is `q` by trace preservation, and normalizing to that trace gives the actual matrix
over `K₀`). -/
theorem nativeAnchoredChannel_mem (T : IntermediateField ℚ ℂ)
    (htab : ∀ G : MarkedRectangularOperator R word word (fun _ => 0) (fun _ => 0), ∀ y x,
      embed (G.table y x) ∈ T)
    (h : NativeAnchoredChannel R word pins embed A) (z w : I × I) : A z w ∈ T := by
  obtain ⟨G, s, hs, hG⟩ := h.placement
  have key : ∀ z w, embed s * A z w ∈ T := by
    intro z w
    have e := congrFun (congrFun hG z) w
    simp only [Matrix.map_apply, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul] at e
    rw [← e]
    exact htab G _ _
  obtain ⟨i₀⟩ := (inferInstance : Nonempty I)
  have unit := congrFun h.identity (i₀, i₀)
  have hone : entries (1 : Matrix I I ℂ) (i₀, i₀) = 1 := by simp [entries]
  rw [hone] at unit
  have hsT : embed s ∈ T := by
    have e : embed s = ∑ z', (embed s * A (i₀, i₀) z') * entries (1 : Matrix I I ℂ) z' := by
      calc embed s = embed s * (A *ᵥ entries (1 : Matrix I I ℂ)) (i₀, i₀) := by rw [unit, mul_one]
        _ = _ := by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z' _ => ?_
          ring
    rw [e]
    exact T.sum_mem fun z' _ => T.mul_mem (key _ _) (entries_one_mem T z')
  have hs' : embed s ≠ 0 := (map_ne_zero embed).mpr hs
  have e : A z w = (embed s)⁻¹ * (embed s * A z w) := by
    rw [← mul_assoc, inv_mul_cancel₀ hs', one_mul]
  rw [e]
  exact T.mul_mem (T.inv_mem hsT) (key z w)

end Channel

end SymPlGH.Decision.Even.Bound
