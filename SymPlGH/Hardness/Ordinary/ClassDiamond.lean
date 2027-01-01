module

public import SymPlGH.Hardness.Ordinary.ClassAdjoinableReal
public import SymPlGH.Hardness.Ordinary.DiamondGadget

/-!
# The diamond of an adjoinable class matrix

Lemmas 31.2 and 31.3 (the diamond `Δ(X)`) and
Section 34: the alternating square
`H, H̄, H, H̄` with an adjoinable class matrix `X` on the chord is
adjoinable, and its class matrix is `t² c^{2h} Σ X(c, d) v_{cd} v_{cd}^*`
(`classDiamond_image`). For a real symmetric adjoinable `X` this is the
real diamond `realDiam L.core X` up to a positive scale
(`RealAdjoinable.diam`).

The physical diamond is a physical network over the edge and the pullback
of `X` (`expandedOppositeDiamond`, the chord carrying `X`), so it is a step
of `ClassAdjoinable` once its value is shown to be constant on twins
(`arm_image`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open PlanarHom PlanarHom.TwoTerminal SymPlGH.TwoSorted
open scoped BigOperators ComplexConjugate Classical

variable {q : ℕ} {P : Presentation q} {L : OrdLift P}

/-- The arm product of the diamond in `Qbar`. -/
def armQbar (L : OrdLift P) (x y a b : Fin q) : Qbar :=
  edgeQbar P a x * edgeQbar P b x ^ (L.period - 1) * edgeQbar P a y ^ (L.period - 1) *
    edgeQbar P b y

/-- The diamond arm in `Qbar` is the product of four edge entries. -/
theorem armQbar_eq (x y a b : Fin q) :
    armQbar L x y a b = P.field.intoQbar (edge P a x * edge P b x ^ (L.period - 1) *
      edge P a y ^ (L.period - 1) * edge P b y) := by
  simp only [armQbar, edgeQbar, map_mul, map_pow]
  rfl

/-- The complex image of the diamond arm is the scale power times a product of diamond phases. -/
theorem armQbar_image (x y a b : Fin q) :
    SymPlGH.Bridge.qbarComplexEmbedding (armQbar L x y a b) =
      L.scale ^ (2 * L.period) *
        (diamW L.core (L.rowClass x) (L.rowClass y) (L.rowClass a) *
          conj (diamW L.core (L.rowClass x) (L.rowClass y) (L.rowClass b))) := by
  rw [armQbar_eq]
  change P.field.complexEmbedding _ = _
  rw [arm_image]
  simp only [diamW, map_mul, Complex.conj_conj]
  ring

/-- The physical diamond of a class matrix, on physical colours. -/
def physDiamondQbar (L : OrdLift P) (R : Matrix (Fin L.order) (Fin L.order) Qbar) (x y : Fin q) :
    Qbar :=
  ∑ a, ∑ b, R (L.rowClass a) (L.rowClass b) * armQbar L x y a b

/-- The complex image of the physical diamond is the diamond sum of the class matrix against the
    diamond phases. -/
theorem physDiamondQbar_image (R : Matrix (Fin L.order) (Fin L.order) Qbar) (x y : Fin q) :
    SymPlGH.Bridge.qbarComplexEmbedding (physDiamondQbar L R x y) =
      ∑ a, ∑ b, SymPlGH.Bridge.qbarComplexEmbedding (R (L.rowClass a) (L.rowClass b)) *
        (L.scale ^ (2 * L.period) *
          (diamW L.core (L.rowClass x) (L.rowClass y) (L.rowClass a) *
            conj (diamW L.core (L.rowClass x) (L.rowClass y) (L.rowClass b)))) := by
  simp only [physDiamondQbar, map_sum, map_mul, armQbar_image]

/-- **The class diamond**: the class matrix of the physical diamond. -/
def classDiamond (L : OrdLift P) (R : Matrix (Fin L.order) (Fin L.order) Qbar) :
    Matrix (Fin L.order) (Fin L.order) Qbar :=
  fun i j => physDiamondQbar L R (classRep P L i) (classRep P L j)

/-- The pullback of the class diamond is the physical diamond. -/
theorem classPullback_classDiamond (R : Matrix (Fin L.order) (Fin L.order) Qbar) :
    classPullback L (classDiamond L R) = fun x y => physDiamondQbar L R x y := by
  ext x y
  apply SymPlGH.Bridge.qbarComplexEmbedding.injective
  simp only [classPullback, classDiamond]
  rw [physDiamondQbar_image, physDiamondQbar_image, classRep_spec, classRep_spec]

/-- **The diamond of an adjoinable class matrix is adjoinable.** -/
theorem ClassAdjoinable.diamond {R : Matrix (Fin L.order) (Fin L.order) Qbar}
    (hR : ClassAdjoinable L R) : ClassAdjoinable L (classDiamond L R) := by
  refine .physicalNetwork ![R] (fun i => by fin_cases i; exact hR) ?_
  rw [classPullback_classDiamond]
  refine ⟨Bool ⊕ Empty, OppositeDiamondEdges L.period PUnit, inferInstance, inferInstance,
    expandedOppositeDiamond L.period TwoTerminal.singleEdge,
    expandedOppositeDiamond_planarEdgeGadget L.period _
      TwoTerminal.StripDrawing.singleEdge_planarEdgeGadget,
    Sum.elim (fun _ => edgeQbar P) (fun _ => classPullback L R), ?_, 1, ?_⟩
  · rintro (e | e)
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨0, rfl⟩
  · ext i j
    rw [Units.val_one, one_smul, coloredSignature_expandedOppositeDiamond, coloredSignature_const,
      signature_singleEdge]
    rfl

/-- Summing a function of the class over physical colours. -/
theorem sum_rowClass {M : Type} [AddCommMonoid M] (g : Fin L.order → M) :
    ∑ a : Fin q, g (L.rowClass a) = L.rowSize • ∑ c, g c := by
  calc ∑ a : Fin q, g (L.rowClass a)
      = ∑ c, ∑ a ∈ Finset.univ.filter (fun a => L.rowClass a = c), g (L.rowClass a) :=
        (Finset.sum_fiberwise Finset.univ L.rowClass _).symm
    _ = ∑ c, L.rowSize • g c := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_congr rfl (fun a ha => by rw [(Finset.mem_filter.mp ha).2]),
          Finset.sum_const]
        congr 1
        rw [← L.row_card c]
        convert (Fintype.card_subtype (fun a => L.rowClass a = c)).symm
    _ = L.rowSize • ∑ c, g c := (Finset.smul_sum ..).symm

/-- Summing a function of two classes over physical colours. -/
theorem sum_rowClass₂ {M : Type} [AddCommMonoid M] (F : Fin L.order → Fin L.order → M) :
    ∑ a : Fin q, ∑ b : Fin q, F (L.rowClass a) (L.rowClass b) =
      (L.rowSize * L.rowSize) • ∑ c, ∑ d, F c d := by
  rw [sum_rowClass (L := L) (fun c => ∑ b : Fin q, F c (L.rowClass b))]
  simp only [sum_rowClass (L := L) (F _), Finset.smul_sum, mul_smul]

/-- **The class diamond on the core**. -/
theorem classDiamond_image (R : Matrix (Fin L.order) (Fin L.order) Qbar) (i j : Fin L.order) :
    SymPlGH.Bridge.qbarComplexEmbedding (classDiamond L R i j) =
      (L.rowSize : ℂ) ^ 2 * L.scale ^ (2 * L.period) *
        ∑ c, ∑ d, SymPlGH.Bridge.qbarComplexEmbedding (R c d) *
          (diamW L.core i j c * conj (diamW L.core i j d)) := by
  simp only [classDiamond]
  rw [physDiamondQbar_image, classRep_spec, classRep_spec]
  rw [sum_rowClass₂ (L := L) (fun c d => SymPlGH.Bridge.qbarComplexEmbedding (R c d) *
      (L.scale ^ (2 * L.period) * (diamW L.core i j c * conj (diamW L.core i j d))))]
  simp only [nsmul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  push_cast
  ring

/-- A real symmetric kernel gives a real Hermitian form. -/
theorem diamond_sum_real (M : Matrix (Fin L.order) (Fin L.order) ℝ) (hsym : ∀ a b, M a b = M b a)
    (i j : Fin L.order) :
    (∑ c, ∑ d, (M c d : ℂ) * (diamW L.core i j c * conj (diamW L.core i j d))) =
      (realDiam L.core M i j : ℂ) := by
  set S := ∑ c, ∑ d, (M c d : ℂ) * (diamW L.core i j c * conj (diamW L.core i j d))
  have hconj : conj S = S := by
    simp only [S, map_sum, map_mul, Complex.conj_ofReal, Complex.conj_conj]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    rw [hsym]
    ring
  rw [← Complex.conj_eq_iff_re.mp hconj]
  congr 1
  simp only [S, realDiam, Complex.re_sum, Complex.re_ofReal_mul]

/-- The diamond of a scaled reading, with the same scale. -/
theorem diam_scaled {M : Matrix (Fin L.order) (Fin L.order) ℝ}
    {R : Matrix (Fin L.order) (Fin L.order) Qbar} {s : ℝ} (hR : ClassAdjoinable L R)
    (read : ∀ a b, SymPlGH.Bridge.qbarComplexEmbedding (R a b) = ((s * M a b : ℝ) : ℂ))
    (hsym : ∀ a b, M a b = M b a) :
    ∃ R' : Matrix (Fin L.order) (Fin L.order) Qbar, ClassAdjoinable L R' ∧
      ∀ i j, SymPlGH.Bridge.qbarComplexEmbedding (R' i j) =
        ((s * realDiam L.core M i j : ℝ) : ℂ) := by
  let x₀ := classRep P L ⟨0, L.order_pos⟩
  let A := armQbar L x₀ x₀ x₀ x₀
  have hA : SymPlGH.Bridge.qbarComplexEmbedding A = L.scale ^ (2 * L.period) := by
    rw [armQbar_image]
    have hu := star_mul_self_of_torsion L.period_pos
      (OrdinaryLift.core_torsion' (M := edge P) L (L.rowClass x₀) (L.rowClass x₀))
    simp only [diamW, map_mul, Complex.conj_conj]
    rw [Complex.star_def] at hu
    linear_combination L.scale ^ (2 * L.period) *
      (conj (L.core (L.rowClass x₀) (L.rowClass x₀)) * L.core (L.rowClass x₀) (L.rowClass x₀) + 1)
        * hu
  have hscale : L.scale ^ (2 * L.period) ≠ 0 := pow_ne_zero _ L.scale_ne_zero
  have ht : (L.rowSize : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr L.rowSize_pos.ne'
  refine ⟨(A * (L.rowSize : Qbar) ^ 2)⁻¹ • classDiamond L R,
    (ClassAdjoinable.diamond hR).smul _, fun i j => ?_⟩
  rw [Matrix.smul_apply, smul_eq_mul, map_mul, classDiamond_image, map_inv₀, map_mul, hA,
    map_pow, map_natCast]
  simp only [read]
  have e : (∑ c, ∑ d, ((s * M c d : ℝ) : ℂ) * (diamW L.core i j c * conj (diamW L.core i j d))) =
      (s : ℂ) * (realDiam L.core M i j : ℂ) := by
    rw [← diamond_sum_real M hsym, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    push_cast
    ring
  rw [e]
  push_cast
  field_simp

/-- **The diamond of a real symmetric adjoinable matrix is adjoinable.** -/
theorem RealAdjoinable.diam {M : Matrix (Fin L.order) (Fin L.order) ℝ} (hM : RealAdjoinable L M)
    (hsym : ∀ a b, M a b = M b a) : RealAdjoinable L (realDiam L.core M) := by
  obtain ⟨R, s, hs, hR, read⟩ := hM
  obtain ⟨R', hR', read'⟩ := diam_scaled hR read hsym
  exact ⟨R', s, hs, hR', read'⟩

end SymPlGH.Hardness.Ordinary
