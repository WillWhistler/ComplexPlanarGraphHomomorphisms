module

public import SymPlGH.Evaluation.Odd.Structure.WholeLiftRanges
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftSupportLaws

@[expose] public section

attribute [local simp] Function.swap

/-!
# Range vacua with their crossings and the whole lifts of their blocks (Lemmas 15.16 and 15.17)

Lemma 15.16 (the symmetric family, with the symmetry restricted to each vacuum; lifts and the checking rule),
Lemma 15.17 (the blocks of the vacuum; the lifted vacuum cut by its own lifted block unit; the lifted opposite
and the product chart).

`RangeVacua`: range vacua on objects `H v`, each with block cuts, and a crossing of each vacuum through each, supported
and unitary on the ranges, the crossing of a vacuum with itself its self-passage, involutive, natural for the product
and the unit of the crossing vacuum, satisfying the braid relations and passing the block cuts on both slots. Among the
self-adjoint ranges:

* `RangeVacua.vacPass`: the crossings as passages of ranges, natural for the products and the units and braided
  (`vacPass_mulNatural`, `vacPass_unitFlip`, `vacPass_braid`);
* `RangeVacua.incl`: the isometric inclusion of a block in its vacuum; `RangeVacua.vacBlockPass`: the crossing of a
  vacuum through a block, the carrier restricted along the inclusion; `RangeVacua.blockPass`: the crossing of two
  blocks, intertwined by the inclusion with the crossing of the vacuum through the block (`blockPass_intertwines`);
* `RangeVacua.toBlockFamily`: **the blocks of the vacua with their crossings are a family of vacuum blocks with
  crossings**, the laws restricted from those of the vacua;
* `RangeVacua.Letter T`: passages of the vacua through an object `T`, with the laws of the crossings; their
  restrictions to the blocks (`Letter.blockLetter`) are passages of the family (`Letter.passes`), natural for the maps
  natural for those of the vacua (`Letter.blockLetter_passNatural`);
* on the underlying objects: `RangeVacua.wholeBlock a b`, the whole lift of two blocks as a range vacuum block on
  the range of `Q_a ⊗ Q_b` of dimension `d_a d_b`, its unit supported on the composite of the supports of the blocks;
  `RangeVacua.wholeCrossMap`, the crossings of the whole
  lifts, the cables of the four crossings of the blocks (`wholeCrossMap_eq`), supported, with the opposite crossing as
  adjoint and inverse, natural for the products and the units and braided; `Letter.wholeMap`, the passages of the
  whole lifts through `T`, the cables of the cut passages of the two blocks (`Letter.wholeMap_eq`), supported, unitary,
  natural for the products and the units, with the mixed braid relation (`Letter.wholeCrossMap_passes`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.ComplexDagger SymPlGH.CompactOpening
open SymPlGH.Evaluation.Symmetric (sepMorW)
open SymPlGH.Evaluation.Odd.Detectors
open RangeMaps RangeUnd

attribute [local instance] karoubiLinear
attribute [local instance] SymPlGH.IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C}

/-- **Range vacua with their crossings** (Lemma 15.16): range vacua with block cuts and a crossing of each
vacuum through each, supported and unitary on the ranges, the crossing of a vacuum with itself its self-passage,
involutive, natural for the product and the unit of the crossing vacuum, satisfying the braid relations and passing
the block cuts on both slots. -/
structure RangeVacua (D : MonoidalDagger C) (V : Type) where
  H : V → C
  vac : ∀ v, RangeCentre D (H v)
  ι : V → Type
  cuts : ∀ v, (vac v).BlockCuts (ι v)
  cross : ∀ v w, H v ⊗ H w ⟶ H w ⊗ H v
  cross_supp : ∀ v w, ((vac v).e ⊗ₘ (vac w).e) ≫ cross v w ≫ ((vac w).e ⊗ₘ (vac v).e) = cross v w
  cross_unitary : ∀ v w, cross v w ≫ D.adjoint (cross v w) = (vac v).e ⊗ₘ (vac w).e
  cross_self : ∀ v, cross v v = (vac v).self
  cross_inv : ∀ v w, cross v w ≫ cross w v = (vac v).e ⊗ₘ (vac w).e
  cross_mul : ∀ v w, ((vac v).mul ▷ H w) ≫ cross v w = (α_ (H v) (H v) (H w)).hom ≫ (H v ◁ cross v w) ≫
    (α_ (H v) (H w) (H v)).inv ≫ (cross v w ▷ H v) ≫ (α_ (H w) (H v) (H v)).hom ≫ (H w ◁ (vac v).mul)
  cross_unit : ∀ v w, ((vac v).unit ▷ H w) ≫ cross v w =
    (λ_ (H w)).hom ≫ (vac w).e ≫ (ρ_ (H w)).inv ≫ (H w ◁ (vac v).unit)
  cross_braid : ∀ x y z, (cross x y ▷ H z) ≫ ((α_ (H y) (H x) (H z)).hom ≫ (H y ◁ cross x z) ≫
      (α_ (H y) (H z) (H x)).inv ≫ (cross y z ▷ H x) ≫ (α_ (H z) (H y) (H x)).hom) =
    ((α_ (H x) (H y) (H z)).hom ≫ (H x ◁ cross y z) ≫ (α_ (H x) (H z) (H y)).inv ≫ (cross x z ▷ H y) ≫
      (α_ (H z) (H x) (H y)).hom) ≫ (H z ◁ cross x y)
  cross_cut_left : ∀ v w i, ((cuts v).Q i ▷ H w) ≫ cross v w = cross v w ≫ (H w ◁ (cuts v).Q i)
  cross_cut_right : ∀ v w j, (H v ◁ (cuts w).Q j) ≫ cross v w = cross v w ≫ ((cuts w).Q j ▷ H v)

namespace RangeVacua

variable {V : Type} (R : RangeVacua D V)

/-- The underlying map. -/
local notation "und" => DaggerKaroubi.underlying D.toComplexDagger

/-- The block projection of a block. -/
abbrev bQ (k : Σ v, R.ι v) : R.H k.1 ⟶ R.H k.1 := (R.cuts k.1).Q k.2

/-- The crossing of two range vacua is supported on the output side by their unit projections. -/
theorem cross_supp_right (v w : V) : R.cross v w ≫ ((R.vac w).e ⊗ₘ (R.vac v).e) = R.cross v w := by
  conv_lhs => rw [← R.cross_supp v w]
  simp only [Category.assoc]
  rw [MonoidalCategory.tensorHom_comp_tensorHom, (R.vac w).e_idem, (R.vac v).e_idem, R.cross_supp]

/-- **The adjoint of a crossing is the opposite crossing.** -/
theorem cross_adjoint (v w : V) : D.adjoint (R.cross v w) = R.cross w v := by
  have h2 : ((R.vac w).e ⊗ₘ (R.vac v).e) ≫ D.adjoint (R.cross v w) = D.adjoint (R.cross v w) := by
    have h := congrArg D.adjoint (R.cross_supp_right v w)
    rw [D.adjoint_comp, Fine.adjoint_tensorHom', (R.vac w).e_adj, (R.vac v).e_adj] at h
    exact h
  calc D.adjoint (R.cross v w) = ((R.vac w).e ⊗ₘ (R.vac v).e) ≫ D.adjoint (R.cross v w) := h2.symm
    _ = (R.cross w v ≫ R.cross v w) ≫ D.adjoint (R.cross v w) := by rw [R.cross_inv w v]
    _ = R.cross w v := by rw [Category.assoc, R.cross_unitary v w, R.cross_supp_right]

/-- The crossing of two range vacua is a coisometry onto the tensor of their projections. -/
theorem cross_unitary' (v w : V) : D.adjoint (R.cross v w) ≫ R.cross v w = (R.vac w).e ⊗ₘ (R.vac v).e := by
  rw [R.cross_adjoint, R.cross_inv]

/-- A block projection passes the crossing on both slots. -/
theorem cut_cross (k l : Σ v, R.ι v) :
    (R.bQ k ⊗ₘ R.bQ l) ≫ R.cross k.1 l.1 = R.cross k.1 l.1 ≫ (R.bQ l ⊗ₘ R.bQ k) := by
  rw [MonoidalCategory.tensorHom_def, Category.assoc, R.cross_cut_right, ← Category.assoc, R.cross_cut_left,
    Category.assoc, whisker_exchange, ← MonoidalCategory.tensorHom_def]

/-- **The crossing of two blocks**: the crossing of their vacua cut by the two block projections. -/
abbrev bCross (k l : Σ v, R.ι v) : R.H k.1 ⊗ R.H l.1 ⟶ R.H l.1 ⊗ R.H k.1 := (R.bQ k ⊗ₘ R.bQ l) ≫ R.cross k.1 l.1

/-- The block cut `bQ k` is fixed by the unit projection of its vacuum on the right. -/
theorem bQ_e (k : Σ v, R.ι v) : R.bQ k ≫ (R.vac k.1).e = R.bQ k := (R.cuts k.1).supp k.2

/-- The block cut `bQ k` is fixed by the unit projection of its vacuum on the left. -/
theorem e_bQ (k : Σ v, R.ι v) : (R.vac k.1).e ≫ R.bQ k = R.bQ k := (R.cuts k.1).e_Q k.2

/-- The block cut `bQ k` is idempotent. -/
theorem bQ_idem (k : Σ v, R.ι v) : R.bQ k ≫ R.bQ k = R.bQ k := (R.cuts k.1).idem k.2

/-- The block cut `bQ k` is self-adjoint. -/
theorem bQ_adj (k : Σ v, R.ι v) : D.adjoint (R.bQ k) = R.bQ k := (R.cuts k.1).adj k.2

/-- The block crossing is the vacuum crossing followed by the block cuts. -/
theorem bCross_eq (k l : Σ v, R.ι v) : R.bCross k l = R.cross k.1 l.1 ≫ (R.bQ l ⊗ₘ R.bQ k) := R.cut_cross k l

/-- The block crossing is supported by the block cuts on both sides. -/
theorem bCross_supp (k l : Σ v, R.ι v) :
    (R.bQ k ⊗ₘ R.bQ l) ≫ R.bCross k l ≫ (R.bQ l ⊗ₘ R.bQ k) = R.bCross k l := by
  rw [R.bCross_eq, Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, R.bQ_idem, R.bQ_idem, ← R.bCross_eq,
    ← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, R.bQ_idem, R.bQ_idem]

/-- The block crossing is a partial isometry with initial projection `bQ k ⊗ bQ l`. -/
theorem bCross_unitary (k l : Σ v, R.ι v) : R.bCross k l ≫ D.adjoint (R.bCross k l) = R.bQ k ⊗ₘ R.bQ l := by
  rw [D.adjoint_comp, Fine.adjoint_tensorHom', R.bQ_adj, R.bQ_adj, Category.assoc,
    ← Category.assoc (R.cross k.1 l.1), R.cross_unitary, MonoidalCategory.tensorHom_comp_tensorHom, R.e_bQ, R.e_bQ,
    MonoidalCategory.tensorHom_comp_tensorHom, R.bQ_idem, R.bQ_idem]

/-- The block crossing is a partial isometry with final projection `bQ l ⊗ bQ k`. -/
theorem bCross_unitary' (k l : Σ v, R.ι v) : D.adjoint (R.bCross k l) ≫ R.bCross k l = R.bQ l ⊗ₘ R.bQ k := by
  rw [D.adjoint_comp, Fine.adjoint_tensorHom', R.bQ_adj, R.bQ_adj, Category.assoc,
    ← Category.assoc (R.bQ k ⊗ₘ R.bQ l), MonoidalCategory.tensorHom_comp_tensorHom, R.bQ_idem, R.bQ_idem,
    R.cut_cross, ← Category.assoc, R.cross_unitary', MonoidalCategory.tensorHom_comp_tensorHom,
    (R.cuts l.1).e_Q, (R.cuts k.1).e_Q]

/-- The block crossing from `k` to `l` followed by the crossing back is `bQ k ⊗ bQ l`. -/
theorem bCross_inv (k l : Σ v, R.ι v) : R.bCross k l ≫ R.bCross l k = R.bQ k ⊗ₘ R.bQ l := by
  calc R.bCross k l ≫ R.bCross l k =
        R.cross k.1 l.1 ≫ ((R.bQ l ⊗ₘ R.bQ k) ≫ (R.bQ l ⊗ₘ R.bQ k)) ≫ R.cross l.1 k.1 := by
        rw [R.bCross_eq k l]
        simp only [bCross, Category.assoc]
    _ = (R.cross k.1 l.1 ≫ R.cross l.1 k.1) ≫ (R.bQ k ⊗ₘ R.bQ l) := by
        rw [MonoidalCategory.tensorHom_comp_tensorHom, R.bQ_idem, R.bQ_idem, R.cut_cross l k, Category.assoc]
    _ = R.bQ k ⊗ₘ R.bQ l := by
        rw [R.cross_inv, MonoidalCategory.tensorHom_comp_tensorHom, R.e_bQ, R.e_bQ]

/-! ### Among the self-adjoint ranges -/

/-- The vacuum among the ranges. -/
abbrev vacObj (v : V) : DaggerKaroubi D.toComplexDagger := (R.vac v).rObj

/-- A block among the ranges. -/
abbrev blkObj (k : Σ v, R.ι v) : DaggerKaroubi D.toComplexDagger := ((R.cuts k.1).block k.2).rObj

/-- **The crossing of two vacua as a passage of ranges.** -/
def vacPass (v w : V) : Passage (DaggerKaroubi.monoidalDagger D) (R.vacObj v) (R.vacObj w) :=
  rangePassage (R.cross v w) (R.cross_supp v w) (R.cross_unitary v w) (R.cross_unitary' v w)

/-- **The inclusion of a block in its vacuum.** -/
def incl (k : Σ v, R.ι v) : R.blkObj k ⟶ R.vacObj k.1 :=
  rangeHom (R.bQ k) (by
    change R.bQ k ≫ R.bQ k ≫ (R.vac k.1).e = R.bQ k
    rw [R.bQ_e, R.bQ_idem])

/-- The inclusion of each block is an isometry. -/
theorem incl_iso (k : Σ v, R.ι v) :
    R.incl k ≫ (DaggerKaroubi.monoidalDagger D).adjoint (R.incl k) = 𝟙 (R.blkObj k) := by
  apply DaggerKaroubi.underlying_injective D.toComplexDagger
  change R.bQ k ≫ D.adjoint (R.bQ k) = R.bQ k
  rw [R.bQ_adj, R.bQ_idem]

/-- The underlying map of the range projection of the block inclusion is the block cut `bQ k`. -/
theorem und_incl_range (k : Σ v, R.ι v) :
    und ((DaggerKaroubi.monoidalDagger D).adjoint (R.incl k) ≫ R.incl k) = R.bQ k := by
  change D.adjoint (R.bQ k) ≫ R.bQ k = R.bQ k
  rw [R.bQ_adj, R.bQ_idem]

/-- The block projection passes the crossing of a vacuum through the vacuum of the block. -/
theorem vacPass_rule (v : V) (l : Σ v, R.ι v) :
    (R.vacObj v ◁ ((DaggerKaroubi.monoidalDagger D).adjoint (R.incl l) ≫ R.incl l)) ≫ (R.vacPass v l.1).map =
      (R.vacPass v l.1).map ≫ (((DaggerKaroubi.monoidalDagger D).adjoint (R.incl l) ≫ R.incl l) ▷ R.vacObj v) := by
  have h := (passNatural_iff_und (R.vacPass v l.1) (R.vacPass v l.1)
    ((DaggerKaroubi.monoidalDagger D).adjoint (R.incl l) ≫ R.incl l)).2 (by
      rw [R.und_incl_range]
      exact R.cross_cut_right v l.1 l.2)
  exact h

/-- **The crossing of a vacuum through a block**: the crossing through its vacuum, the carrier restricted along the
inclusion. -/
def vacBlockPass (v : V) (l : Σ v, R.ι v) : Passage (DaggerKaroubi.monoidalDagger D) (R.vacObj v) (R.blkObj l) :=
  (R.vacPass v l.1).restrictCarrier (R.incl l) (R.incl_iso l) (R.vacPass_rule v l)

/-- **The crossing of two blocks as a passage of ranges.** -/
def blockPass (k l : Σ v, R.ι v) : Passage (DaggerKaroubi.monoidalDagger D) (R.blkObj k) (R.blkObj l) :=
  rangePassage (R.bCross k l) (R.bCross_supp k l) (R.bCross_unitary k l) (R.bCross_unitary' k l)

/-- **The inclusion of a block intertwines the crossing of the block with that of its vacuum.** -/
theorem blockPass_intertwines (k l : Σ v, R.ι v) :
    ObjNatural (R.blockPass k l) (R.vacBlockPass k.1 l) (R.incl k) := by
  rw [objNatural_iff_und]
  change (R.bQ k ▷ R.H l.1) ≫ ((R.vac k.1).e ⊗ₘ R.bQ l) ≫ R.cross k.1 l.1 ≫ (D.adjoint (R.bQ l) ⊗ₘ (R.vac k.1).e) =
    R.bCross k l ≫ (R.H l.1 ◁ R.bQ k)
  rw [R.bQ_adj, ← Category.assoc, ← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom,
    R.bQ_e, Category.id_comp, ← Category.assoc, R.cut_cross, Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom,
    R.bQ_idem, R.bQ_e, R.bCross_eq, Category.assoc, ← MonoidalCategory.id_tensorHom,
    MonoidalCategory.tensorHom_comp_tensorHom, R.bQ_idem, Category.comp_id]

/-! ### The laws of the crossings among the ranges -/

/-- The passage between two range vacua is natural for the product of the first. -/
theorem vacPass_mulNatural (v w : V) : (R.vacPass v w).MulNatural (R.vac v).rFrob :=
  (mulNatural_iff_und (R.vac v).rFrob (R.vacPass v w)).2 (R.cross_mul v w)

/-- The passage between two range vacua flips the unit of the first. -/
theorem vacPass_unitFlip (v w : V) : (R.vacPass v w).UnitFlip (R.vac v).rFrob :=
  (unitFlip_iff_und (R.vac v).rFrob (R.vacPass v w)).2 (R.cross_unit v w)

/-- The passages between range vacua satisfy the braid relation. -/
theorem vacPass_braid (x y z : V) :
    ObjNatural ((R.vacPass x z).tensorLeft (R.vacPass y z)) ((R.vacPass y z).tensorLeft (R.vacPass x z))
      (R.vacPass x y).map := by
  rw [objNatural_iff_und, und_tensorLeft_map, und_tensorLeft_map]
  exact R.cross_braid x y z

/-- The passage of the unit through a range, with its carrier restricted along an isometry. -/
theorem ofUnit_restrictCarrier_map {T L : C} {d : MonoidalDagger C} (u : L ⟶ T) (iso : u ≫ d.adjoint u = 𝟙 L)
    (rule : (𝟙_ C ◁ (d.adjoint u ≫ u)) ≫ (Passage.ofUnit (d := d) T).map =
      (Passage.ofUnit (d := d) T).map ≫ ((d.adjoint u ≫ u) ▷ 𝟙_ C)) :
    ((Passage.ofUnit (d := d) T).restrictCarrier u iso rule).map = (Passage.ofUnit (d := d) L).map := by
  simp only [Passage.restrictCarrier, Passage.ofUnit, Category.assoc]
  rw [leftUnitor_naturality_assoc, ← rightUnitor_inv_naturality, reassoc_of% iso]

/-- The passage of the unit object is natural for an endomorphism `g`. -/
theorem ofUnit_rule {T : C} {d : MonoidalDagger C} (g : T ⟶ T) :
    (𝟙_ C ◁ g) ≫ (Passage.ofUnit (d := d) T).map = (Passage.ofUnit (d := d) T).map ≫ (g ▷ 𝟙_ C) := by
  simp only [Passage.ofUnit, Category.assoc]
  rw [leftUnitor_naturality_assoc, rightUnitor_inv_naturality]

/-- The passage of a range vacuum past a block is natural for the product of the vacuum. -/
theorem vacBlockPass_mulNatural (v : V) (l : Σ v, R.ι v) : (R.vacBlockPass v l).MulNatural (R.vac v).rFrob := by
  have rpq := BlockFamily.passNatural_tensorLeft (R.vacPass_rule v l) (R.vacPass_rule v l)
  have h := ObjNatural.restrictCarrier (R.incl l) (R.incl_iso l) rpq (R.vacPass_rule v l)
    ((mulNatural_iff _ _).1 (R.vacPass_mulNatural v l.1))
  refine (mulNatural_iff _ _).2 ?_
  exact ObjNatural.congr (restrictCarrier_tensorLeft_map _ _ _ _ _ _ rpq) rfl h

/-- The passage of a range vacuum past a block flips the unit of the vacuum. -/
theorem vacBlockPass_unitFlip (v : V) (l : Σ v, R.ι v) : (R.vacBlockPass v l).UnitFlip (R.vac v).rFrob := by
  have h := ObjNatural.restrictCarrier (R.incl l) (R.incl_iso l) (ofUnit_rule _) (R.vacPass_rule v l)
    ((unitFlip_iff _ _).1 (R.vacPass_unitFlip v l.1))
  refine (unitFlip_iff _ _).2 ?_
  exact ObjNatural.congr (ofUnit_restrictCarrier_map _ _ _) rfl h

/-- The passages of range vacua past a block satisfy the braid relation with the vacuum passage. -/
theorem vacBlockPass_braid (x y : V) (n : Σ v, R.ι v) :
    ObjNatural ((R.vacBlockPass x n).tensorLeft (R.vacBlockPass y n))
      ((R.vacBlockPass y n).tensorLeft (R.vacBlockPass x n)) (R.vacPass x y).map := by
  have r1 := BlockFamily.passNatural_tensorLeft (R.vacPass_rule x n) (R.vacPass_rule y n)
  have r2 := BlockFamily.passNatural_tensorLeft (R.vacPass_rule y n) (R.vacPass_rule x n)
  have h := ObjNatural.restrictCarrier (R.incl n) (R.incl_iso n) r1 r2 (R.vacPass_braid x y n.1)
  exact ObjNatural.congr (restrictCarrier_tensorLeft_map _ _ _ _ _ _ r1)
    (restrictCarrier_tensorLeft_map _ _ _ _ _ _ r2) h

/-- The block among the ranges, as a vacuum block supported on the support of the block. -/
abbrev blk (k : Σ v, R.ι v) :
    VacuumBlockAt (DaggerKaroubi.monoidalDagger D) (unitRangeHom ((R.cuts k.1).sB k.2)) :=
  ((R.cuts k.1).block k.2).toVacuumBlockAt

/-- The multiplication of a block is the compressed range multiplication. -/
theorem blk_mul (k : Σ v, R.ι v) :
    (R.blk k).mul =
      (R.incl k ⊗ₘ R.incl k) ≫ (R.vac k.1).rMul ≫ (DaggerKaroubi.monoidalDagger D).adjoint (R.incl k) := by
  apply DaggerKaroubi.underlying_injective D.toComplexDagger
  change (R.vac k.1).mul ≫ R.bQ k = (R.bQ k ⊗ₘ R.bQ k) ≫ (R.vac k.1).mul ≫ D.adjoint (R.bQ k)
  rw [R.bQ_adj, reassoc_of% ((R.cuts k.1).tensor_mul k.2), R.bQ_idem]

/-- The unit of the block `k` is the unit of its vacuum followed by the adjoint of the block
    inclusion. -/
theorem blk_unit (k : Σ v, R.ι v) :
    (R.blk k).unit = (R.vac k.1).rUnit ≫ (DaggerKaroubi.monoidalDagger D).adjoint (R.incl k) := by
  apply DaggerKaroubi.underlying_injective D.toComplexDagger
  change (R.vac k.1).unit ≫ R.bQ k = (R.vac k.1).unit ≫ D.adjoint (R.bQ k)
  rw [R.bQ_adj]

/-- The passage between two blocks is the vacuum passage conjugated by the block inclusions. -/
theorem blockPass_map (k l : Σ v, R.ι v) :
    (R.blockPass k l).map = (R.incl k ⊗ₘ R.incl l) ≫ (R.vacPass k.1 l.1).map ≫
      ((DaggerKaroubi.monoidalDagger D).adjoint (R.incl l) ⊗ₘ (DaggerKaroubi.monoidalDagger D).adjoint (R.incl k)) := by
  apply DaggerKaroubi.underlying_injective D.toComplexDagger
  change R.bCross k l = (R.bQ k ⊗ₘ R.bQ l) ≫ R.cross k.1 l.1 ≫ (D.adjoint (R.bQ l) ⊗ₘ D.adjoint (R.bQ k))
  rw [R.bQ_adj, R.bQ_adj, ← Category.assoc (R.bQ k ⊗ₘ R.bQ l), R.cut_cross, Category.assoc,
    MonoidalCategory.tensorHom_comp_tensorHom, R.bQ_idem, R.bQ_idem]
  exact R.bCross_eq k l

/-- The passage between two blocks is natural for the product of the first block. -/
theorem blockPass_mulNatural (k l : Σ v, R.ι v) : (R.blockPass k l).MulNatural (R.blk k).toFrobeniusAlgebra := by
  refine (mulNatural_iff _ _).2 ?_
  have hι := R.blockPass_intertwines k l
  have h := (ObjNatural.tensor hι hι).comp (((mulNatural_iff _ _).1 (R.vacBlockPass_mulNatural k.1 l)).comp
    hι.adjoint)
  rw [R.blk_mul]
  exact h

/-- The passage between two blocks flips the unit of the first block. -/
theorem blockPass_unitFlip (k l : Σ v, R.ι v) : (R.blockPass k l).UnitFlip (R.blk k).toFrobeniusAlgebra := by
  refine (unitFlip_iff _ _).2 ?_
  have h := ((unitFlip_iff _ _).1 (R.vacBlockPass_unitFlip k.1 l)).comp (R.blockPass_intertwines k l).adjoint
  rw [R.blk_unit]
  exact h

/-- The passages between blocks satisfy the braid relation. -/
theorem blockPass_braid (k l n : Σ v, R.ι v) :
    ObjNatural ((R.blockPass k n).tensorLeft (R.blockPass l n)) ((R.blockPass l n).tensorLeft (R.blockPass k n))
      (R.blockPass k l).map := by
  have h1 := ObjNatural.tensor (R.blockPass_intertwines k n) (R.blockPass_intertwines l n)
  have h3 := (ObjNatural.tensor (R.blockPass_intertwines l n) (R.blockPass_intertwines k n)).adjoint
  rw [Fine.adjoint_tensorHom'] at h3
  have h := h1.comp ((R.vacBlockPass_braid k.1 l.1 n).comp h3)
  rw [R.blockPass_map]
  simpa only [Category.assoc] using h

/-- **The blocks of range vacua with their crossings are a family of vacuum blocks with crossings.** -/
def toBlockFamily : BlockFamily (DaggerKaroubi.monoidalDagger D) (Σ v, R.ι v) where
  supp k := unitRangeHom ((R.cuts k.1).sB k.2)
  blk := R.blk
  cross := R.blockPass
  cross_self k := by
    apply DaggerKaroubi.underlying_injective D.toComplexDagger
    change R.bCross k k = (R.bQ k ⊗ₘ R.bQ k) ≫ (R.vac k.1).self
    rw [bCross, R.cross_self]
  cross_inv k l := by
    apply DaggerKaroubi.underlying_injective D.toComplexDagger
    exact R.bCross_inv k l
  cross_mul := R.blockPass_mulNatural
  cross_unit := R.blockPass_unitFlip
  cross_braid := R.blockPass_braid

/-! ### Passages of the vacua through an object -/

/-- **Passages of the range vacua through an object** (Lemmas 15.16 and 15.17): a passage of each vacuum through
`T`, supported and unitary on the range, natural for the product and the unit, the crossings of the vacua passing `T`
and the block cuts passing the passages. -/
structure Letter (T : C) where
  pass : ∀ v, R.H v ⊗ T ⟶ T ⊗ R.H v
  supp : ∀ v, ((R.vac v).e ▷ T) ≫ pass v ≫ (T ◁ (R.vac v).e) = pass v
  unitary : ∀ v, pass v ≫ D.adjoint (pass v) = (R.vac v).e ▷ T
  unitary' : ∀ v, D.adjoint (pass v) ≫ pass v = T ◁ (R.vac v).e
  mul : ∀ v, ((R.vac v).mul ▷ T) ≫ pass v = (α_ (R.H v) (R.H v) T).hom ≫ (R.H v ◁ pass v) ≫
    (α_ (R.H v) T (R.H v)).inv ≫ (pass v ▷ R.H v) ≫ (α_ T (R.H v) (R.H v)).hom ≫ (T ◁ (R.vac v).mul)
  unit : ∀ v, ((R.vac v).unit ▷ T) ≫ pass v = (λ_ T).hom ≫ (ρ_ T).inv ≫ (T ◁ (R.vac v).unit)
  braid : ∀ v w, (R.cross v w ▷ T) ≫ ((α_ (R.H w) (R.H v) T).hom ≫ (R.H w ◁ pass v) ≫
      (α_ (R.H w) T (R.H v)).inv ≫ (pass w ▷ R.H v) ≫ (α_ T (R.H w) (R.H v)).hom) =
    ((α_ (R.H v) (R.H w) T).hom ≫ (R.H v ◁ pass w) ≫ (α_ (R.H v) T (R.H w)).inv ≫ (pass v ▷ R.H w) ≫
      (α_ T (R.H v) (R.H w)).hom) ≫ (T ◁ R.cross v w)
  cut : ∀ v i, ((R.cuts v).Q i ▷ T) ≫ pass v = pass v ≫ (T ◁ (R.cuts v).Q i)

/-- An object as a range of its identity. -/
abbrev letterObj (T : C) : DaggerKaroubi D.toComplexDagger :=
  Decision.Spaces.Pair.rangeObj (𝟙 T) (Category.id_comp _) (D.adjoint_id T)

namespace Letter

variable {R} {T : C} (Lt : R.Letter T)

/-- **The passage of a vacuum through the object, as a passage of ranges.** -/
def vacLetter (v : V) : Passage (DaggerKaroubi.monoidalDagger D) (R.vacObj v) (letterObj T) :=
  rangePassage (Lt.pass v)
    (by change ((R.vac v).e ⊗ₘ 𝟙 T) ≫ Lt.pass v ≫ (𝟙 T ⊗ₘ (R.vac v).e) = Lt.pass v
        rw [MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom, Lt.supp])
    (by change Lt.pass v ≫ D.adjoint (Lt.pass v) = (R.vac v).e ⊗ₘ 𝟙 T
        rw [MonoidalCategory.tensorHom_id, Lt.unitary])
    (by change D.adjoint (Lt.pass v) ≫ Lt.pass v = 𝟙 T ⊗ₘ (R.vac v).e
        rw [MonoidalCategory.id_tensorHom, Lt.unitary'])

/-- The passage of a range vacuum past the letter is natural for the product of the vacuum. -/
theorem vacLetter_mulNatural (v : V) : (Lt.vacLetter v).MulNatural (R.vac v).rFrob :=
  (mulNatural_iff_und (R.vac v).rFrob (Lt.vacLetter v)).2 (Lt.mul v)

/-- The passage of a range vacuum past the letter flips the unit of the vacuum. -/
theorem vacLetter_unitFlip (v : V) : (Lt.vacLetter v).UnitFlip (R.vac v).rFrob := by
  refine (unitFlip_iff_und (R.vac v).rFrob (Lt.vacLetter v)).2 ?_
  change ((R.vac v).unit ▷ T) ≫ Lt.pass v = (λ_ T).hom ≫ 𝟙 T ≫ (ρ_ T).inv ≫ (T ◁ (R.vac v).unit)
  rw [Category.id_comp]
  exact Lt.unit v

/-- The letter passages of two range vacua satisfy the braid relation with the vacuum passage. -/
theorem vacLetter_braid (v w : V) :
    ObjNatural ((Lt.vacLetter v).tensorLeft (Lt.vacLetter w)) ((Lt.vacLetter w).tensorLeft (Lt.vacLetter v))
      (R.vacPass v w).map := by
  rw [objNatural_iff_und, und_tensorLeft_map, und_tensorLeft_map]
  exact Lt.braid v w

/-- The letter passage of a vacuum commutes with the block projection on either side. -/
theorem vacLetter_comm (k : Σ v, R.ι v) :
    (((DaggerKaroubi.monoidalDagger D).adjoint (R.incl k) ≫ R.incl k) ▷ letterObj T) ≫ (Lt.vacLetter k.1).map =
      (Lt.vacLetter k.1).map ≫ (letterObj T ◁ ((DaggerKaroubi.monoidalDagger D).adjoint (R.incl k) ≫ R.incl k)) := by
  have h := (objNatural_iff_und (Lt.vacLetter k.1) (Lt.vacLetter k.1)
    ((DaggerKaroubi.monoidalDagger D).adjoint (R.incl k) ≫ R.incl k)).2 (by
      rw [R.und_incl_range]
      exact Lt.cut k.1 k.2)
  exact h

/-- **The passage of a block through the object**: the passage of its vacuum, restricted along the inclusion. -/
def blockLetter (k : Σ v, R.ι v) : Passage (DaggerKaroubi.monoidalDagger D) (R.blkObj k) (letterObj T) :=
  (Lt.vacLetter k.1).restrict (R.incl k) (R.incl_iso k) (Lt.vacLetter_comm k)

/-- The block inclusion intertwines the letter passage of the block with that of its vacuum. -/
theorem blockLetter_intertwines (k : Σ v, R.ι v) : ObjNatural (Lt.blockLetter k) (Lt.vacLetter k.1) (R.incl k) :=
  objNatural_restrict _ _ _ _

/-- The letter passage of a block is natural for the product of the block. -/
theorem blockLetter_mulNatural (k : Σ v, R.ι v) : (Lt.blockLetter k).MulNatural (R.blk k).toFrobeniusAlgebra := by
  refine (mulNatural_iff _ _).2 ?_
  have hι := Lt.blockLetter_intertwines k
  have h := (ObjNatural.tensor hι hι).comp (((mulNatural_iff _ _).1 (Lt.vacLetter_mulNatural k.1)).comp
    hι.adjoint)
  rw [R.blk_mul]
  exact h

/-- The letter passage of a block flips the unit of the block. -/
theorem blockLetter_unitFlip (k : Σ v, R.ι v) : (Lt.blockLetter k).UnitFlip (R.blk k).toFrobeniusAlgebra := by
  refine (unitFlip_iff _ _).2 ?_
  have h := ((unitFlip_iff _ _).1 (Lt.vacLetter_unitFlip k.1)).comp (Lt.blockLetter_intertwines k).adjoint
  rw [R.blk_unit]
  exact h

/-- The letter passages of two blocks satisfy the braid relation with the block passage. -/
theorem blockLetter_braid (k l : Σ v, R.ι v) :
    ObjNatural ((Lt.blockLetter k).tensorLeft (Lt.blockLetter l)) ((Lt.blockLetter l).tensorLeft (Lt.blockLetter k))
      (R.blockPass k l).map := by
  have h1 := ObjNatural.tensor (Lt.blockLetter_intertwines k) (Lt.blockLetter_intertwines l)
  have h3 := (ObjNatural.tensor (Lt.blockLetter_intertwines l) (Lt.blockLetter_intertwines k)).adjoint
  rw [Fine.adjoint_tensorHom'] at h3
  have h := h1.comp ((Lt.vacLetter_braid k.1 l.1).comp h3)
  rw [R.blockPass_map]
  simpa only [Category.assoc] using h

/-- **The passages of the blocks through the object**, for the family of the blocks. -/
def passes : R.toBlockFamily.Passes (letterObj T) where
  pass := Lt.blockLetter
  mul := Lt.blockLetter_mulNatural
  unit := Lt.blockLetter_unitFlip
  braid := Lt.blockLetter_braid

end Letter

/-! ### The whole lifts read on the underlying objects -/

/-- **The whole lift of two blocks on the underlying objects** (Section 15): the twisted product of the
braided opposite of the block `a` with the block `b`, a vacuum block on the range of `Q_a ⊗ Q_b` in `H_a ⊗ H_b`, of
dimension `d_a d_b`, its unit supported on the composite of the supports of the two blocks, with the four crossings of
the blocks as its self-passage. -/
def wholeBlock (a b : Σ v, R.ι v) :
    RangeBlockAt D (R.H a.1 ⊗ R.H b.1) ((R.cuts a.1).sB a.2 ≫ (R.cuts b.1).sB b.2) :=
  (R.toBlockFamily.whole a b).collapse

/-- **The crossing of two whole lifts on the underlying objects.** -/
def wholeCrossMap (a b a' b' : Σ v, R.ι v) :
    (R.H a.1 ⊗ R.H b.1) ⊗ (R.H a'.1 ⊗ R.H b'.1) ⟶ (R.H a'.1 ⊗ R.H b'.1) ⊗ (R.H a.1 ⊗ R.H b.1) :=
  und (R.toBlockFamily.wholeCross a b a' b').map

/-- The whole crossing of a block pair with itself is its self-crossing. -/
theorem wholeCrossMap_self (a b : Σ v, R.ι v) : R.wholeCrossMap a b a b = (R.wholeBlock a b).self := rfl

/-- **The crossing of whole lifts is the cable of the four crossings of the blocks.** -/
theorem wholeCrossMap_eq (a b a' b' : Σ v, R.ι v) :
    R.wholeCrossMap a b a' b' = (α_ (R.H a.1) (R.H b.1) (R.H a'.1 ⊗ R.H b'.1)).hom ≫
      (R.H a.1 ◁ ((α_ (R.H b.1) (R.H a'.1) (R.H b'.1)).inv ≫ (R.bCross b a' ▷ R.H b'.1) ≫
        (α_ (R.H a'.1) (R.H b.1) (R.H b'.1)).hom ≫ (R.H a'.1 ◁ R.bCross b b') ≫
          (α_ (R.H a'.1) (R.H b'.1) (R.H b.1)).inv)) ≫
      (α_ (R.H a.1) (R.H a'.1 ⊗ R.H b'.1) (R.H b.1)).inv ≫
      (((α_ (R.H a.1) (R.H a'.1) (R.H b'.1)).inv ≫ (R.bCross a a' ▷ R.H b'.1) ≫
        (α_ (R.H a'.1) (R.H a.1) (R.H b'.1)).hom ≫ (R.H a'.1 ◁ R.bCross a b') ≫
          (α_ (R.H a'.1) (R.H b'.1) (R.H a.1)).inv) ▷ R.H b.1) ≫
      (α_ (R.H a'.1 ⊗ R.H b'.1) (R.H a.1) (R.H b.1)).hom := by
  unfold wholeCrossMap BlockFamily.wholeCross
  rw [und_tensorLeft_map, und_cable_map, und_cable_map]
  rfl

/-- Whole crossings in both directions compose to the projection. -/
theorem wholeCrossMap_inv (a b a' b' : Σ v, R.ι v) :
    R.wholeCrossMap a b a' b' ≫ R.wholeCrossMap a' b' a b = (R.bQ a ⊗ₘ R.bQ b) ⊗ₘ (R.bQ a' ⊗ₘ R.bQ b') :=
  congrArg (DaggerKaroubi.underlying D.toComplexDagger) (R.toBlockFamily.wholeCross_inv a b a' b')

/-- The adjoint of a whole crossing is the reversed whole crossing. -/
theorem wholeCrossMap_adjoint (a b a' b' : Σ v, R.ι v) :
    D.adjoint (R.wholeCrossMap a b a' b') = R.wholeCrossMap a' b' a b :=
  congrArg (DaggerKaroubi.underlying D.toComplexDagger) (R.toBlockFamily.wholeCross_adjoint a b a' b')

/-- Whole crossings are supported on the block projections. -/
theorem wholeCrossMap_supp (a b a' b' : Σ v, R.ι v) :
    ((R.bQ a ⊗ₘ R.bQ b) ⊗ₘ (R.bQ a' ⊗ₘ R.bQ b')) ≫ R.wholeCrossMap a b a' b' ≫
      ((R.bQ a' ⊗ₘ R.bQ b') ⊗ₘ (R.bQ a ⊗ₘ R.bQ b)) = R.wholeCrossMap a b a' b' :=
  und_comm (R.toBlockFamily.wholeCross a b a' b').map

namespace Letter

variable {R} {T : C} (Lt : R.Letter T)

/-- **The passage of a whole lift through the object, on the underlying objects.** -/
def wholeMap (a b : Σ v, R.ι v) : (R.H a.1 ⊗ R.H b.1) ⊗ T ⟶ T ⊗ (R.H a.1 ⊗ R.H b.1) :=
  und (Lt.passes.whole a b).map

/-- The passage of a block through the object, on the underlying objects: the passage of its vacuum cut by the block
projection. -/
theorem und_blockLetter (k : Σ v, R.ι v) :
    und (Lt.blockLetter k).map = (R.bQ k ▷ T) ≫ Lt.pass k.1 ≫ (T ◁ R.bQ k) := by
  change (R.bQ k ⊗ₘ 𝟙 T) ≫ Lt.pass k.1 ≫ (𝟙 T ⊗ₘ D.adjoint (R.bQ k)) = _
  rw [MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom, R.bQ_adj]

/-- **The passage of a whole lift is the cable of the cut passages of its two blocks.** -/
theorem wholeMap_eq (a b : Σ v, R.ι v) :
    Lt.wholeMap a b = (α_ (R.H a.1) (R.H b.1) T).hom ≫ (R.H a.1 ◁ ((R.bQ b ▷ T) ≫ Lt.pass b.1 ≫ (T ◁ R.bQ b))) ≫
      (α_ (R.H a.1) T (R.H b.1)).inv ≫ (((R.bQ a ▷ T) ≫ Lt.pass a.1 ≫ (T ◁ R.bQ a)) ▷ R.H b.1) ≫
        (α_ T (R.H a.1) (R.H b.1)).hom := by
  unfold wholeMap BlockFamily.Passes.whole
  rw [und_tensorLeft_map]
  change (α_ (R.H a.1) (R.H b.1) T).hom ≫ (R.H a.1 ◁ und (Lt.blockLetter b).map) ≫ (α_ (R.H a.1) T (R.H b.1)).inv ≫
    (und (Lt.blockLetter a).map ▷ R.H b.1) ≫ (α_ T (R.H a.1) (R.H b.1)).hom = _
  rw [Lt.und_blockLetter, Lt.und_blockLetter]
  rfl

/-- The whole passage map is a partial isometry with source the block projections. -/
theorem wholeMap_unitary (a b : Σ v, R.ι v) :
    Lt.wholeMap a b ≫ D.adjoint (Lt.wholeMap a b) = (R.bQ a ⊗ₘ R.bQ b) ⊗ₘ 𝟙 T :=
  congrArg (DaggerKaroubi.underlying D.toComplexDagger) (Lt.passes.whole a b).unitary_left

/-- The whole passage map is a partial isometry with range the block projections. -/
theorem wholeMap_unitary' (a b : Σ v, R.ι v) :
    D.adjoint (Lt.wholeMap a b) ≫ Lt.wholeMap a b = 𝟙 T ⊗ₘ (R.bQ a ⊗ₘ R.bQ b) :=
  congrArg (DaggerKaroubi.underlying D.toComplexDagger) (Lt.passes.whole a b).unitary_right

/-- **The passage of a whole lift is natural for its product**, on the underlying objects. -/
theorem wholeMap_mul (a b : Σ v, R.ι v) :
    ((R.wholeBlock a b).mul ▷ T) ≫ Lt.wholeMap a b = (α_ _ _ _).hom ≫ ((R.H a.1 ⊗ R.H b.1) ◁ Lt.wholeMap a b) ≫
      (α_ _ _ _).inv ≫ (Lt.wholeMap a b ▷ (R.H a.1 ⊗ R.H b.1)) ≫ (α_ _ _ _).hom ≫ (T ◁ (R.wholeBlock a b).mul) :=
  (mulNatural_iff_und _ _).1 (Lt.passes.whole_mulNatural a b)

/-- **The passage of a whole lift flips its unit**, on the underlying objects. -/
theorem wholeMap_unit (a b : Σ v, R.ι v) :
    ((R.wholeBlock a b).unit ▷ T) ≫ Lt.wholeMap a b = (λ_ T).hom ≫ (ρ_ T).inv ≫ (T ◁ (R.wholeBlock a b).unit) := by
  have h := (unitFlip_iff_und _ _).1 (Lt.passes.whole_unitFlip a b)
  change _ = (λ_ T).hom ≫ 𝟙 T ≫ (ρ_ T).inv ≫ (T ◁ (R.wholeBlock a b).unit) at h
  rw [Category.id_comp] at h
  exact h

/-- **The mixed braid relation**: the crossing of two whole lifts passes the object along their passages, on the
underlying objects. -/
theorem wholeCrossMap_passes (a b a' b' : Σ v, R.ι v) :
    (R.wholeCrossMap a b a' b' ▷ T) ≫ ((α_ _ _ _).hom ≫ ((R.H a'.1 ⊗ R.H b'.1) ◁ Lt.wholeMap a b) ≫
      (α_ _ _ _).inv ≫ (Lt.wholeMap a' b' ▷ (R.H a.1 ⊗ R.H b.1)) ≫ (α_ _ _ _).hom) =
      ((α_ _ _ _).hom ≫ ((R.H a.1 ⊗ R.H b.1) ◁ Lt.wholeMap a' b') ≫ (α_ _ _ _).inv ≫
        (Lt.wholeMap a b ▷ (R.H a'.1 ⊗ R.H b'.1)) ≫ (α_ _ _ _).hom) ≫ (T ◁ R.wholeCrossMap a b a' b') := by
  have h := (objNatural_iff_und _ _ _).1 (Lt.passes.wholeCross_passes a b a' b')
  rw [und_tensorLeft_map, und_tensorLeft_map] at h
  exact h

end Letter

end RangeVacua

end SymPlGH.Evaluation.Odd.Structure
