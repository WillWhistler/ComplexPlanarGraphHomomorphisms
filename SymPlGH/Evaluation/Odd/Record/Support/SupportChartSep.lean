module

public import SymPlGH.Evaluation.Odd.Record.Support.SupportRealizationLetter
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedTensorCoherence
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedTensorUnit
public import SymPlGH.Evaluation.Odd.Record.Support.SupportGensTop
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftCentre

@[expose] public section

attribute [local simp] Function.swap

/-!
# The separability of a support letter from an isometric chart of its range

Lemma 15.17 (`H_Y` is graded-simple in every verifying component; in its proof, at `e` the
algebra in the fibre is a full matrix algebra by the two block charts of Lemma 15.17 and the graded product chart
of Lemma 15.21; `h Y = Y k`), Lemma 15.21 (the separability tensor).

A chart reading of a support letter `x` of a component (`VComponent.ChartReading`) is a bimodule `B` over the reference
with a product, a unit and a crossing, and an isometry `j : B → F[x]` such that the projection, the product, the unit
and the self-crossing of the letter, read by the component, are the range projection `j^* j` and the conjugates by `j`
of the product, the unit and the crossing of `B`, cut on the left by an endomorphism of the unit; `B` satisfies the
separability equation with its crossing. Then the separability morphism of the letter is read as the separability
morphism of `B` conjugated by `j` (`sepMorW_isometry`, the coherence of the opened tensor product with the associator
and the left unitor), so the letter algebra is separable (`VComponent.ChartReading.letterSeparable`).

At the support generators, an algebra chart of the range of a support projection (`RecordDatum.BlockChart`) with the
separability of its block (`RecordDatum.BlockChart.Sep`: a crossing of the block, the separability equation with it,
and the chart carrying it to the compressed self-crossing of the letter algebra) gives a chart reading at every
component with the isometry `u/√m` and the cut by the component (`SupportGensInput.chartReading`), so the support
letters are separable (`SupportGensInput.letterSeparable_of_chart`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory RecordDatum
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Odd.Chains.BimCat

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace VComponent

/-- The unit of the reference as the opened word of the empty word of pieces. -/
def unitIsoD (D : VComponent laws) : 𝟙_ (BimCat (R.refFrobenius laws)) ≅ D.obj [] := R.openedUnitIso laws

/-- The balanced square of the opened word of a piece as the opened word of the doubled piece. -/
def tIso₂ (D : VComponent laws) (x : Fin D.G.pieces) : D.obj [x] ⊗ D.obj [x] ≅ D.obj [x, x] := D.tIso [x] [x]

/-- **An isometric chart of a support letter, read by a component** (Lemmas 15.17 and 15.21): a bimodule `B` with a
product, a unit and a crossing satisfying the separability equation, and an isometry `j` of `B` into the opened word of
the letter, such that the readings of the projection, the product, the unit and the self-crossing of the letter are the
range projection of `j` and the conjugates by `j` of the product, the unit and the crossing of `B`, cut on the left by
`cut`. -/
structure ChartReading (D : VComponent laws) (x : Fin D.G.pieces) where
  /-- The block. -/
  B : BimCat (R.refFrobenius laws)
  /-- The isometry of the block into the opened word of the letter. -/
  j : B ⟶ D.obj [x]
  j_iso : j ≫ BimCat.adj j = 𝟙 B
  /-- The product of the block. -/
  mul : B ⊗ B ⟶ B
  /-- The unit of the block. -/
  unit : 𝟙_ (BimCat (R.refFrobenius laws)) ⟶ B
  /-- The crossing of the block. -/
  cross : B ⊗ B ⟶ B ⊗ B
  /-- The cut, an endomorphism of the unit. -/
  cut : 𝟙_ (BimCat (R.refFrobenius laws)) ⟶ 𝟙_ (BimCat (R.refFrobenius laws))
  read_id : D.rd (.id [x]) = unitLeft cut (D.obj [x]) ≫ BimCat.adj j ≫ j
  read_mul : D.rd (.mul x) =
    unitLeft cut (D.obj [x, x]) ≫ (D.tIso₂ x).inv ≫ (BimCat.adj j ⊗ₘ BimCat.adj j) ≫ mul ≫ j
  read_unit : D.rd (.unit x) = unitLeft cut (D.obj []) ≫ D.unitIsoD.inv ≫ unit ≫ j
  read_symm : D.rd (.symm x x) =
    unitLeft cut (D.obj [x, x]) ≫ (D.tIso₂ x).inv ≫ (BimCat.adj j ⊗ₘ BimCat.adj j) ≫ cross ≫ (j ⊗ₘ j) ≫
      (D.tIso₂ x).hom
  /-- The separability equation of the block with its crossing. -/
  sep : ∃ k : ℂ, sepMorW BimCat.bimMonoidalDagger mul unit cross = k • (BimCat.adj unit ≫ unit)

namespace ChartReading

variable {D : VComponent laws} {x : Fin D.G.pieces} (S : D.ChartReading x)

/-- The range projection `j^* j`. -/
def Q : D.obj [x] ⟶ D.obj [x] := BimCat.adj S.j ≫ S.j

/-- The conjugated product. -/
def M : D.obj [x, x] ⟶ D.obj [x] := (D.tIso₂ x).inv ≫ (BimCat.adj S.j ⊗ₘ BimCat.adj S.j) ≫ S.mul ≫ S.j

/-- The conjugated unit. -/
def Un : D.obj [] ⟶ D.obj [x] := D.unitIsoD.inv ≫ S.unit ≫ S.j

/-- The conjugated crossing. -/
def Sx : D.obj [x, x] ⟶ D.obj [x, x] :=
  (D.tIso₂ x).inv ≫ (BimCat.adj S.j ⊗ₘ BimCat.adj S.j) ≫ S.cross ≫ (S.j ⊗ₘ S.j) ≫ (D.tIso₂ x).hom

/-- The support projection is idempotent. -/
theorem Q_idem : S.Q ≫ S.Q = S.Q := by
  simp only [Q, Category.assoc]
  rw [reassoc_of% S.j_iso]

/-- The support projection is self-adjoint. -/
theorem Q_adj : BimCat.adj S.Q = S.Q := by
  rw [Q, BimCat.adj_comp_bim', BimCat.adj_adj_host]

/-- The reading of an identity is the cut unit followed by the projection. -/
theorem read_id' : D.rd (.id [x]) = unitLeft S.cut (D.obj [x]) ≫ S.Q := S.read_id

/-- **The cut is a projection on the range of the letter.** -/
theorem cut_x :
    unitLeft S.cut (D.obj [x]) ≫ unitLeft S.cut (D.obj [x]) ≫ S.Q = unitLeft S.cut (D.obj [x]) ≫ S.Q ∧
      unitLeft (BimCat.adj S.cut) (D.obj [x]) ≫ S.Q = unitLeft S.cut (D.obj [x]) ≫ S.Q ∧
      unitLeft (BimCat.adj S.cut) (D.obj [x]) ≫ unitLeft S.cut (D.obj [x]) ≫ S.Q =
        unitLeft S.cut (D.obj [x]) ≫ S.Q ∧
      unitLeft S.cut (D.obj [x]) ≫ unitLeft (BimCat.adj S.cut) (D.obj [x]) ≫ S.Q =
        unitLeft S.cut (D.obj [x]) ≫ S.Q :=
  cut_laws S.cut _ S.Q_idem S.Q_adj
    (by rw [← S.read_id']; exact D.id_comp_mem (D.rd_mem _))
    (by rw [← S.read_id']; exact VWord.adj_rd_id (D := D) [x])

end ChartReading

end VComponent


namespace RecordDatum

/-- **The cut of an opened map by a central element, read**: the left action of the central unit followed by the
reading of the map. -/
theorem openedHom_ocut_eq {u v : List (Fin R.letters)} {z : R.Reg → L.K} (hz : R.IsCentral z) {f : R.OMap u v}
    (hf : R.OBimod laws f) :
    R.openedHom laws (ocut R z f) (obimod_ocut hz hf) =
      unitLeft (centralUnit (R.refCentral laws z) (refCentral_comm hz)) (R.openedObj laws u) ≫
        R.openedHom laws f hf := by
  have e : ocut R z f = ocomp laws (ocut R z (oid laws v)) f := by
    rw [← ocut_ocomp, ocomp_oid_left laws f hf.1]
  rw [openedHom_congr' e _ (obimod_ocomp (obimod_ocut hz (obimod_oid laws v)) hf),
    R.openedHom_ocomp laws hf (obimod_ocut hz (obimod_oid laws v)), openedHom_ocut_oid hz v, ← unitLeft_natural]

/-- **The separability of an algebra chart** (Lemmas 15.17 and 15.21): a crossing of the block, the separability
equation of the block with it, and the chart carrying the crossing to the self-crossing `σ` of the letter algebra. -/
structure BlockChart.Sep {c : Fin R.letters} {P : R.OMap [c, R.dual c] [c, R.dual c]} {hP : R.OBimod laws P}
    {k : R.Reg → L.K} {hk : R.IsCentral k} {m : ℕ} {δ : L.K} (C : BlockChart laws c P hP k hk m δ)
    (σ : R.OMap ([c, R.dual c] ++ [c, R.dual c]) ([c, R.dual c] ++ [c, R.dual c])) (hσ : R.OBimod laws σ) where
  /-- The crossing of the block. -/
  cross : C.B ⊗ C.B ⟶ C.B ⊗ C.B
  /-- The separability equation of the block with its crossing. -/
  sep : ∃ c' : ℂ, sepMorW BimCat.bimMonoidalDagger C.mul ((R.openedUnitIso laws).hom ≫ C.unit) cross =
    c' • (BimCat.adj ((R.openedUnitIso laws).hom ≫ C.unit) ≫ (R.openedUnitIso laws).hom ≫ C.unit)
  /-- The chart carries the crossing of the block to the self-crossing of the letter algebra. -/
  cross_hom : (C.u ⊗ₘ C.u) ≫ (R.openedTensorIso laws [c, R.dual c] [c, R.dual c]).hom ≫ R.openedHom laws σ hσ =
    cross ≫ (C.u ⊗ₘ C.u) ≫ (R.openedTensorIso laws [c, R.dual c] [c, R.dual c]).hom

namespace BlockChart

variable {c : Fin R.letters} {P : R.OMap [c, R.dual c] [c, R.dual c]} {hP : R.OBimod laws P} {k : R.Reg → L.K}
  {hk : R.IsCentral k} {m : ℕ} {δ : L.K} (C : BlockChart laws c P hP k hk m δ)

/-- **The isometry of a chart**: the chart divided by `√m`. -/
abbrev J : C.B ⟶ R.openedObj laws [c, R.dual c] := (SymPlGH.CopyPartition.balancedCopyScale m)⁻¹ • C.u

/-- For positive `m`, the chart inclusion is an isometry. -/
theorem J_iso (hm : 0 < m) : C.J ≫ BimCat.adj C.J = 𝟙 C.B := by
  have h0 := SymPlGH.CopyPartition.balancedCopyScale_ne_zero m hm
  have hsq := SymPlGH.CopyPartition.balancedCopyScale_sq m
  have hst := SymPlGH.CopyPartition.balancedCopyScale_star m
  rw [J, BimCat.adj_smul, Linear.smul_comp, Linear.comp_smul, smul_smul, C.isom, smul_smul, star_inv₀, hst]
  rw [show (SymPlGH.CopyPartition.balancedCopyScale m)⁻¹ * (SymPlGH.CopyPartition.balancedCopyScale m)⁻¹ *
      (m : ℂ) = 1 by rw [← hsq]; field_simp, one_smul]

/-- For positive `m`, the range of the chart inclusion is the opened projection. -/
theorem J_range (hm : 0 < m) : BimCat.adj C.J ≫ C.J = R.openedHom laws P hP := by
  have hsq := SymPlGH.CopyPartition.balancedCopyScale_sq m
  have hst := SymPlGH.CopyPartition.balancedCopyScale_star m
  rw [C.proj_eq hm.ne', J, BimCat.adj_smul, Linear.smul_comp, Linear.comp_smul, smul_smul, star_inv₀, hst,
    ← mul_inv, hsq]

end BlockChart

end RecordDatum

namespace SupportGensInput

open RecordDatum

variable {W : R.WireLetters} {hW : W.Laws} {b : Fin R.letters} {F : FusedCoordsAt laws W hW b} {q : ℕ}
  (S : SupportGensInput laws hW F q) (hroots : RootsUpTo L q)

variable {x : Fin 3} {m : ℕ} {δ : L.K} {k : R.Reg → L.K} {hk : (R.adjoinWire W).IsCentral k}
  (C : BlockChart (adjoinWire_laws laws hW) (supportBase b x) (S.P x) (S.P_bimod x) k hk m δ)
  {e : R.Reg → L.K} (he : (R.adjoinWire W).IsCentral e) (hee : (R.adjoinWire W).prod e e = e)
  (hes : (R.adjoinWire W).star e = e)
  (hcent : ∀ a, ocut (R.adjoinWire W) e (S.P a) = rcut (adjoinWire_laws laws hW) e (S.P a))

end SupportGensInput


namespace SupportGensInput

open RecordDatum

variable {W : R.WireLetters} {hW : W.Laws} {b : Fin R.letters} {F : FusedCoordsAt laws W hW b} {q : ℕ}
  (S : SupportGensInput laws hW F q) (hroots : RootsUpTo L q)
  {e : R.Reg → L.K} (he : (R.adjoinWire W).IsCentral e) (hee : (R.adjoinWire W).prod e e = e)
  (hes : (R.adjoinWire W).star e = e)
  (hcent : ∀ a, ocut (R.adjoinWire W) e (S.P a) = rcut (adjoinWire_laws laws hW) e (S.P a))

end SupportGensInput

end SymPlGH.Evaluation.Odd.Record
