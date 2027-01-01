module

public import SymPlGH.Paper.Section14C8RawType
public import SymPlGH.Paper.Section14EvenInFP
public import SymPlGH.Paper.Section14SmallestGadgetDrawing

/-!
# The evaluation of `C₈` on two parallel edges returns `32`

Section 14, the worked instance "The matrix `C₈` on two parallel edges": the instance is two vertices `x`, `y` joined
by two edges, with the value `Z_W(G, w) = Σ_{x,y} C₈(x,y)² = 32`, and Theorem 12.10 returns `32`. Here the instance is
run through the library's evaluation theorem at the framed datum of `C₈`:

* `twoEdges`: the plane graph of two vertices on the two shores joined by two edges;
* `instanceInput`: the instance, with no fields, a legal input of the residue language of the local palette (the
  vertices have the even degree `2`);
* `localValueInFP`: the value of the residue language of the local palette of a two-power cyclic datum of finite type
  is computable in polynomial time (the evaluators of Theorems 14.1 and 15.1 behind `valueInFP_of_twoPower`);
* `residueValue_instance`: the value of the instance at the datum of `C₈` is `32`;
* `c8_evaluation_returns`: **at the framed datum of `C₈`, the polynomial-time evaluation of the library exists and its
  value at the instance is `32`**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.RouteC8

open SymPlGH.TwoSorted PlanarCounting.Statement SymPlGH.Paper.ExamplesC8 SymPlGH.Paper.Examples14
open PlanarHom.Complexity (FP BitEncoding)
open SymPlGH.TwoSorted.ResidueBoundaryGadget

local notation "toC" => GaussianInt.toComplex

/-! ## The instance -/

/-- One edge between a left and a right vertex. -/
def codeOne : SymPlGH.TwoSorted.GraphCode where
  leftVertices := 1
  rightVertices := 1
  edges := [(0, 0)]

theorem codeOne_valid : codeOne.Valid := by
  intro e
  fin_cases e
  decide

/-- The positions on the axis: the left vertex at `0`, the right vertex at `1`. -/
def posOne : ShoreVertices codeOne → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)

theorem posOne_injective : Function.Injective posOne := by decide

theorem posOne_ends : ∀ e, arcStart codeOne codeOne_valid posOne e ≠ arcEnd codeOne codeOne_valid posOne e := by
  decide

theorem posOne_laminar : ArcsLaminar codeOne codeOne_valid posOne := by
  intro e f hef
  have h1 := e.isLt
  have h2 := f.isLt
  change e.val < 1 at h1
  change f.val < 1 at h2
  exact absurd (Fin.ext (by omega)) hef

/-- The plane graph of one edge. -/
def planeOne : PlaneInput := arcPlane posOne_injective posOne_ends posOne_laminar

/-- **The instance graph**: two vertices on the two shores joined by two edges. -/
def twoEdges : PlaneInput := planeOne.replicateEdgeOccurrences fun _ => 2

theorem twoEdges_leftDegree (v : Fin twoEdges.val.leftVertices) : twoEdges.val.leftDegree v = 2 := by
  revert v
  show ∀ v : Fin 1, _
  decide +kernel

theorem twoEdges_rightDegree (v : Fin twoEdges.val.rightVertices) : twoEdges.val.rightDegree v = 2 := by
  revert v
  show ∀ v : Fin 1, _
  decide +kernel

variable {q : ℕ} {P : Presentation 8 8} {R : ResiduePalette P}

/-- The instance has the law of every palette of even orders: no fields, and both vertices of degree `2`. -/
theorem instance_law (hl : R.leftOrder ∣ 2) (hr : R.rightOrder ∣ 2) : R.Law (noFieldsInput P twoEdges) := by
  refine ⟨fun v => ?_, fun v => ?_⟩
  · have d := twoEdges_leftDegree v
    change (([] : List (Fin P.leftFields.length)).map R.left_grade).sum % R.leftOrder =
      twoEdges.val.leftDegree v % R.leftOrder
    rw [d, List.map_nil, List.sum_nil, Nat.zero_mod]
    exact (Nat.mod_eq_zero_of_dvd hl).symm
  · have d := twoEdges_rightDegree v
    change (([] : List (Fin P.rightFields.length)).map R.right_grade).sum % R.rightOrder =
      twoEdges.val.rightDegree v % R.rightOrder
    rw [d, List.map_nil, List.sum_nil, Nat.zero_mod]
    exact (Nat.mod_eq_zero_of_dvd hr).symm

/-- **The value of the instance**: `Σ_{x,y} C(x,y)²`. -/
theorem fieldedValue_twoEdges : fieldedValue P (noFieldsInput P twoEdges) = ∑ x, ∑ y, P.block x y ^ 2 := by
  rw [fieldedValue_noFields_eq_bareValue, twoEdges, bareValue_replicateEdgeOccurrences]
  unfold edgeTableValue weightedEdgeTableValue
  simp only [Finset.prod_const_one, mul_one]
  haveI uL : Unique (Fin planeOne.val.leftVertices) := (inferInstance : Unique (Fin 1))
  haveI uR : Unique (Fin planeOne.val.rightVertices) := (inferInstance : Unique (Fin 1))
  haveI uE : Unique (Fin planeOne.val.edges.length) := (inferInstance : Unique (Fin 1))
  refine Fintype.sum_equiv (Equiv.funUnique (Fin planeOne.val.leftVertices) (Fin 8)) _ _ fun la => ?_
  refine Fintype.sum_equiv (Equiv.funUnique (Fin planeOne.val.rightVertices) (Fin 8)) _ _ fun ra => ?_
  rw [Fintype.prod_unique]
  simp only [Equiv.funUnique_apply]
  congr 3 <;> exact Subsingleton.elim _ _

/-! ## The evaluation theorem at the datum -/

/-- **The residue language of the local palette of a two-power cyclic datum of finite type is in FP** (Theorems 14.1
and 15.1, through `valueInFP_of_twoPower`): its value is computed by a polynomial-time machine. -/
theorem localValueInFP {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {frame : FramedProductData P R} {s : ℕ}
    (C : FramedCyclicPresentation frame (2 ^ s)) (raw : C.HasFiniteRawType) :
    FP (BitEncoding.ofLocal (residueInputBits (FramedCyclicPresentation.localPalette frame (2 ^ s))))
      (BitEncoding.ofLocal (SymPlGH.Bridge.valueBitEncoding frame.presentation.field.toValueCodecPresentation))
      (residueValue (FramedCyclicPresentation.localPalette frame (2 ^ s))) := by
  have positive : 0 < q := EvenInFP.FramedCyclicPresentation.colours_pos C
  let roots : ProductRootResources frame.presentation :=
    ⟨C.tagPeriod, C.tag_period_positive, C.leftRoots, C.tagPeriod, C.tag_period_positive, C.rightRoots⟩
  have finite (n : ℕ) (word : Fin n → Bool) :
      (unmarkedRays (FramedCyclicPresentation.localPalette frame (2 ^ s)) word).Finite :=
    (unmarkedRays_finite_iff_all_charges _ word).mpr (C.finiteRawType_iff_local.mp raw n word)
  obtain ⟨L, embed, _, conj, sqrts, frame', s', cyclic, orders, raw', ⟨query⟩, branch⟩ :=
    exists_paidDyadicProductCyclicFrame_atRoots (R := FramedCyclicPresentation.localPalette frame (2 ^ s))
      roots positive (C.local_isHadamard positive) finite s
      (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _) C.entryPeriodic
  have atRoots : frame'.ConjugationRoots := ⟨conj, sqrts⟩
  have solve : cyclic.ValueInFP := by
    rcases branch with ⟨word, outlet⟩ | evenDatum
    · exact SymPlGH.Paper.FiniteType.oddCyclicEvaluatorsAtRoots cyclic raw' word outlet atRoots orders
    · exact SymPlGH.Paper.FiniteType.evenCyclicEvaluatorsAtRoots cyclic evenDatum raw' atRoots
  exact query.fp_of_targetFP solve

/-- The instance as an input of the residue language of a palette of even orders. -/
def instanceInput (R : ResiduePalette P) (hl : R.leftOrder ∣ 2) (hr : R.rightOrder ∣ 2) : ResidueInput R :=
  ⟨noFieldsInput P twoEdges, instance_law hl hr⟩

/-- **The value of the instance at a presentation whose block reads `C₈` is `32`.** -/
theorem residueValue_instance (hblock : ∀ x y : Fin 8, P.field.complexEmbedding (P.block x y) = toC (c8 x y))
    (hl : R.leftOrder ∣ 2) (hr : R.rightOrder ∣ 2) : residueValue R (instanceInput R hl hr) = 32 := by
  change fieldedValue P (noFieldsInput P twoEdges) = 32
  rw [fieldedValue_twoEdges]
  apply P.field.complexEmbedding_injective
  have e : (∑ x : Fin 8, ∑ y : Fin 8, toC (c8 x y) ^ 2) = toC (∑ x : Fin 8, ∑ y : Fin 8, c8 x y ^ 2) := by
    simp only [map_sum, map_pow]
  simp only [map_sum, map_pow, hblock]
  rw [e, c8_value, map_ofNat, map_ofNat]

/-- **At the framed datum of `C₈` the evaluation of the library returns `32`** (Section 14, "The matrix `C₈` on two
parallel edges", the five hypotheses: Theorem 12.10 returns `n^q c₊ F(z₀) S = 32`). There is a framed datum `D` of
`C₈` (block `C₈` read in `ℂ`, the weight `1` at the even degree classes, an even datum of finite raw type at the entry
period `4`) whose residue language of the local palette, the value of the weighted planar instances, is computed by a
polynomial-time machine (`localValueInFP`), and whose value at the instance, two vertices joined by two edges, is
`Z_W(G, w) = Σ_{x,y} C₈(x,y)² = 32`. -/
theorem c8_evaluation_returns :
    ∃ (P₀ : Presentation 8 8) (R₀ : ResiduePalette P₀) (D : FramedProductData P₀ R₀)
      (Cy : FramedCyclicPresentation D (2 ^ 2)),
      FramedCyclicPresentation.IsEvenDatum D (2 ^ 2) ∧ Cy.HasFiniteRawType ∧
      (∀ x y : Fin 8, D.presentation.field.complexEmbedding (D.presentation.block x y) = toC (c8 x y)) ∧
      FP (BitEncoding.ofLocal (residueInputBits (FramedCyclicPresentation.localPalette D (2 ^ 2))))
        (BitEncoding.ofLocal (SymPlGH.Bridge.valueBitEncoding D.presentation.field.toValueCodecPresentation))
        (residueValue (FramedCyclicPresentation.localPalette D (2 ^ 2))) ∧
      ∃ (hl : (FramedCyclicPresentation.localPalette D (2 ^ 2)).leftOrder ∣ 2)
        (hr : (FramedCyclicPresentation.localPalette D (2 ^ 2)).rightOrder ∣ 2),
        residueValue (FramedCyclicPresentation.localPalette D (2 ^ 2)) (instanceInput _ hl hr) = 32 := by
  obtain ⟨F, z, hz, -, -⟩ := exists_c8_field
  obtain ⟨Cy, -, raw⟩ := exists_cyclic hz
  have hl : (FramedCyclicPresentation.localPalette (frameOf F z) (2 ^ 2)).leftOrder ∣ 2 := by
    rw [show (2 : ℕ) ^ 2 = 4 from rfl, localPalette_leftOrder]
  have hr : (FramedCyclicPresentation.localPalette (frameOf F z) (2 ^ 2)).rightOrder ∣ 2 := by
    rw [show (2 : ℕ) ^ 2 = 4 from rfl, localPalette_rightOrder]
  exact ⟨presentationOf F z, paletteOf F z, frameOf F z, Cy, frameOf_isEvenDatum F z, raw, embed_frameOf_block hz,
    localValueInFP Cy raw, hl, hr, residueValue_instance (embed_frameOf_block hz) hl hr⟩

end SymPlGH.Paper.RouteC8
