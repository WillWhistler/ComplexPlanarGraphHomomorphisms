module

public import SymPlGH.Evaluation.Odd.Record.Cut.CutJEndCutOf
public import SymPlGH.Evaluation.Odd.Record.Cut.CutJEndCutCentreProducts

/-!
# The two unit cuts and the two centre products on the carriers of a fine cut (Lemma 15.17)

See Lemma 15.17.

The identities of `CutJEndCutCentreProducts` opened along `c.Op` to the carriers of a fine cut, with the total-zero
cable in the carrier product: `first_unit_cut_open`, `second_unit_cut_open`, `first_cut_product_open`,
`second_cut_product_open`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Fine.FineCut

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record SymPlGH.Evaluation.Symmetric
attribute [local instance] StrandComponent.positionGroup
variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T} {d : FineCodeData X CR CL}
  (c : FineCut d) {Dw : c.strands.hostObj ⟶ c.strands.hostObj} {Dc : c.cHost ⟶ c.cHost}

local notation "Jc" => c.cJCutRangeW Dc
local notation "Pz" => (c.cVacE ≫ c.cLoop)
local notation "d₁" => firstLegIn c.cHost c.cHostUnit
local notation "d₂" => secondLegIn c.cHost c.cHostUnit
local notation "pμ" => (Jc ⊗ₘ Jc) ≫ c.cPairMulRawT ≫ Jc
local notation "zμ" => (Pz ⊗ₘ Pz) ≫ c.cHostMul ≫ Pz

/-- The first unit leg is open for the fine cut. -/
theorem first_leg_open : c.Op (firstLegIn c.strands.hostObj c.strands.hostUnitPt) d₁ :=
  (Opens.rightUnitor_inv _).comp (c.opens_hostUnit.whiskerLeft _)

/-- The second unit leg is open for the fine cut. -/
theorem second_leg_open : c.Op (secondLegIn c.strands.hostObj c.strands.hostUnitPt) d₂ :=
  (Opens.leftUnitor_inv _).comp (c.opens_hostUnit.whiskerRight _)

variable (hm : c.vacuum.EndCutMaps Dw)
include hm

/-- The cut centre is open for the fine cut. -/
theorem cut_centre_open : c.Op (c.vacuum.loopCutW Dw 0) Pz := by
  rw [hm.loopCut_zero, c.vacuum.piece_loopProjH_eq, ← c.vacuum.e_proj_zero]
  exact c.opens_vacE.comp c.opens_loop

variable (hg : c.Op Dw Dc)
include hg

/-- The first unit cut on the carriers of the fine cut: `d₁ ≫ Jc = Pz ≫ d₁`. -/
theorem first_unit_cut_open : d₁ ≫ Jc = Pz ≫ d₁ :=
  Opens.eq c.r_pos (c.first_leg_open.comp (c.opens_jCutRangeW hg))
    ((c.cut_centre_open hm).comp c.first_leg_open) hm.first_unit_cut

/-- The second unit cut on the carriers of the fine cut: `d₂ ≫ Jc = Pz ≫ d₂`. -/
theorem second_unit_cut_open : d₂ ≫ Jc = Pz ≫ d₂ :=
  Opens.eq c.r_pos (c.second_leg_open.comp (c.opens_jCutRangeW hg))
    ((c.cut_centre_open hm).comp c.second_leg_open) hm.second_unit_cut

/-- The product of two copies of `Pz ≫ d₁` is the centre product followed by `Pz ≫ d₁`. -/
theorem first_cut_product_open :
    ((Pz ≫ d₁) ⊗ₘ (Pz ≫ d₁)) ≫ pμ = zμ ≫ Pz ≫ d₁ := by
  have j := c.opens_jCutRangeW hg
  have z := c.cut_centre_open hm
  have f := z.comp c.first_leg_open
  rw [← Category.assoc (Jc ⊗ₘ Jc), c.cJCutRangeW_pairMulRawT, Category.assoc (Jc ⊗ₘ Jc)]
  exact Opens.eq c.r_pos ((f.tensor f).comp ((j.tensor j).comp (c.opens_pairMulRaw.comp j)))
    (((z.tensor z).comp (c.opens_hostMul.comp z)).comp f) hm.first_cut_product

/-- The product of two copies of `Pz ≫ d₂` is the centre product followed by `Pz ≫ d₂`. -/
theorem second_cut_product_open :
    ((Pz ≫ d₂) ⊗ₘ (Pz ≫ d₂)) ≫ pμ = zμ ≫ Pz ≫ d₂ := by
  have j := c.opens_jCutRangeW hg
  have z := c.cut_centre_open hm
  have f := z.comp c.second_leg_open
  rw [← Category.assoc (Jc ⊗ₘ Jc), c.cJCutRangeW_pairMulRawT, Category.assoc (Jc ⊗ₘ Jc)]
  exact Opens.eq c.r_pos ((f.tensor f).comp ((j.tensor j).comp (c.opens_pairMulRaw.comp j)))
    (((z.tensor z).comp (c.opens_hostMul.comp z)).comp f) hm.second_cut_product

end SymPlGH.Evaluation.Odd.Fine.FineCut
