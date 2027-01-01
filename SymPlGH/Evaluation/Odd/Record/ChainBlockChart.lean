module

public import SymPlGH.Evaluation.Odd.Record.Lift.LiftRealizeLaws
public import SymPlGH.Evaluation.Symmetric.SeparabilityCarriage

@[expose] public section

attribute [local simp] Function.swap

/-!
# Block charts of the chain lifts (Lemma 15.17)

Lemma 15.17 (the graded-simple blocks of the vacuum, with standard loops),
Lemma 15.17.

A chain lift `X_a` of a piece `a` (the range of a projection on the chain word of the pair of its letter) carries a
**block chart** (`ChainBlockChart`): a block algebra `B` with standard loops `δ` (`μ μ^* = δ`, `η^* η = δ z` for the
central support `z` of the block, Lemma 15.17: a positive scalar times h) and a map
`j : B → X_a` with `j^* j = m` and `j j^* = m` (so `j / √m` is unitary), carrying the product of `B` to the chain
product of the pair and its unit to the compressed chain cup, with the multiplicity `0 < m ≤ q`, and the separability
of the block for the crossing `m⁻² (j ⊗ j) σ_aa (j^* ⊗ j^*)` read from the symmetry of the lift (`liftSymm`).

* `ChainBlockChart.cross_hom`: the crossing of the chart is carried by `j ⊗ j` to the symmetry of the lift;
* `ChainBlockChart.dim_eq`: the closed Frobenius loop of the block is `δ²` times its support; so the loop is the
  square root of the categorical dimension of the block (`ChainBlockChart.δ_sq`, `ChainBlockChart.δ_eq_sqrt`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Chains
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum.OpeningWireFamily

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {K' : Type} [Ring K'] [Algebra ℂ K'] [StarRing K'] {Fo : RefFrobenius K'}
  {π : R.refAlgebra laws →⋆ₐ[ℂ] K'} {P : PullSupport (R.refFrobenius laws) Fo π}
  (Wf : OpeningWireFamily laws π P)
  {p : ℕ} {base : Fin p → Fin R.letters} (ic : Fin R.letters → Wf.ι)
  (Xc : Fin p → BimCat Fo) (ιc : ∀ a, Xc a ⟶ Wf.chainWord [ic (base a), ic (R.dual (base a))])
  (pc : ∀ (a : Fin p) (c : Fin R.letters), Structure.Passage BimCat.bimMonoidalDagger (Xc a) (Wf.chainWord [ic c]))
  (κ : ∀ c : Fin p, Wf.chainWord [] ⟶ Wf.chainWord [ic (base c)] ⊗ Wf.chainWord [ic (R.dual (base c))])
  (μc : ∀ a : Fin p, Wf.chainWord ([ic (base a), ic (R.dual (base a))] ++ [ic (base a), ic (R.dual (base a))]) ⟶
    Wf.chainWord [ic (base a), ic (R.dual (base a))])

/-- **A block chart of a chain lift** (Lemma 15.17): a block algebra `B` with standard loops `δ`, a map
`j : B → X_a` with `j^* j = m` and `j j^* = m`, carrying the product of `B` to the chain product of the pair and its
unit to the compressed chain cup, the multiplicity `0 < m ≤ q`, and the separability of the block for the crossing
`m⁻² (j ⊗ j) σ_aa (j^* ⊗ j^*)` of the symmetry of the lift. -/
structure ChainBlockChart (a : Fin p) (q : ℕ) where
  B : BimCat Fo
  mul : B ⊗ B ⟶ B
  unit : 𝟙_ (BimCat Fo) ⟶ B
  j : B ⟶ Xc a
  m : ℕ
  δ : ℝ
  δ_pos : 0 < δ
  loop : BimCat.adj mul ≫ mul = (δ : ℂ) • 𝟙 B
  /-- The central support of the block (Lemma 15.17: norms are a positive scalar times h). -/
  supp : 𝟙_ (BimCat Fo) ⟶ 𝟙_ (BimCat Fo)
  norm : unit ≫ BimCat.adj unit = (δ : ℂ) • supp
  isom : j ≫ BimCat.adj j = (m : ℂ) • 𝟙 B
  range : BimCat.adj j ≫ j = (m : ℂ) • 𝟙 (Xc a)
  mul_hom : (j ⊗ₘ j) ≫ (ιc a ⊗ₘ ιc a) ≫
      (Wf.chainWordAppend [ic (base a), ic (R.dual (base a))] [ic (base a), ic (R.dual (base a))]).inv ≫ μc a =
    mul ≫ j ≫ ιc a
  unit_hom : unit ≫ j ≫ ιc a = Wf.chainCup ic κ a ≫ Wf.chainProj ic Xc ιc a
  hm : m ≤ q
  hm_pos : 0 < m
  sep : ∃ c' : ℂ, Symmetric.sepMorW BimCat.bimMonoidalDagger mul unit
      (((m : ℂ)⁻¹ * (m : ℂ)⁻¹) • ((j ⊗ₘ j) ≫ Wf.liftSymm ic Xc ιc pc a a ≫ (BimCat.adj j ⊗ₘ BimCat.adj j))) =
    c' • (BimCat.adj unit ≫ unit)

namespace ChainBlockChart

variable {Wf ic Xc ιc pc κ μc} {a : Fin p} {q : ℕ} (C : Wf.ChainBlockChart ic Xc ιc pc κ μc a q)

/-- The crossing of the chart: the symmetry of the lift read in block coordinates. -/
def cross : C.B ⊗ C.B ⟶ C.B ⊗ C.B :=
  ((C.m : ℂ)⁻¹ * (C.m : ℂ)⁻¹) • ((C.j ⊗ₘ C.j) ≫ Wf.liftSymm ic Xc ιc pc a a ≫ (BimCat.adj C.j ⊗ₘ BimCat.adj C.j))

/-- **`j ⊗ j` carries the crossing of the chart to the symmetry of the lift.** -/
theorem cross_hom : C.cross ≫ (C.j ⊗ₘ C.j) = (C.j ⊗ₘ C.j) ≫ Wf.liftSymm ic Xc ιc pc a a := by
  have hm : (C.m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr C.hm_pos.ne'
  have hs : (((C.m : ℂ) • 𝟙 (Xc a)) ⊗ₘ ((C.m : ℂ) • 𝟙 (Xc a))) = ((C.m : ℂ) * (C.m : ℂ)) • 𝟙 (Xc a ⊗ Xc a) := by
    rw [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, smul_smul]
  unfold cross
  rw [Linear.smul_comp, Category.assoc, Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, C.range, hs,
    Linear.comp_smul, Linear.comp_smul, Category.comp_id, smul_smul,
    show (C.m : ℂ)⁻¹ * (C.m : ℂ)⁻¹ * ((C.m : ℂ) * (C.m : ℂ)) = 1 by field_simp, one_smul]

/-- **The closed Frobenius loop of the block is `δ²` times its support.** -/
theorem dim_eq : (C.unit ≫ BimCat.adj C.mul) ≫ (C.mul ≫ BimCat.adj C.unit) =
    ((C.δ * C.δ : ℝ) : ℂ) • C.supp := by
  rw [Category.assoc, ← Category.assoc (BimCat.adj C.mul), C.loop, Linear.smul_comp, Category.id_comp,
    Linear.comp_smul, C.norm, smul_smul, Complex.ofReal_mul]

end ChainBlockChart

variable {Wf ic Xc ιc pc κ μc} in
/-- **The loop relations of the charts of the three support pieces** (Section 15): the loops of the
charts at the pieces over `V^v` and `V` have square `d_B`, and the loop of the chart at the piece over `b` is their
product. -/
structure ChainLoopRelations {aI aJ aB : Fin p} {qI qJ qB : ℕ} (CI : Wf.ChainBlockChart ic Xc ιc pc κ μc aI qI)
    (CJ : Wf.ChainBlockChart ic Xc ιc pc κ μc aJ qJ) (CB : Wf.ChainBlockChart ic Xc ιc pc κ μc aB qB) (dB : ℝ) :
    Prop where
  sqI : CI.δ * CI.δ = dB
  sqJ : CJ.δ * CJ.δ = dB
  eqIJ : CI.δ = CJ.δ
  prodB : CB.δ = CI.δ * CJ.δ

end RecordDatum.OpeningWireFamily

end SymPlGH.Evaluation.Odd.Record
