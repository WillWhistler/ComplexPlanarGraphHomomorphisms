module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostChartStar
public import SymPlGH.Evaluation.Odd.Structure.CellPadRange
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The chart of the twisted vacuum of the cell is isometric on the cut by the position of the cell (Lemma 15.16,
# Section 15)

Section 15 (`S := eF_A(V)`, `C := S Sᵛ = e F_A(V) F_A(V)ᵛ e`),
Lemma 15.16.

* `bim_chart_comp_adj`: for maps of bimodules `i`, `b`, `c` with `b` an isometry and `c c^* = p` the action of a
  central projection, `(i^* b c)(i^* b c)^* = p i^* i`;
* `RNatCell.jHostChart_comp_adj`: **the chart of the host letters is a partial isometry with initial projection the
  action of the position of the cell** on the probes;
* `RNatCell.cellVacChart_comp_adj`, `RNatCell.cellVacChart_fixed`: **the chart of the twisted vacuum into the wire
  algebra has initial projection the action of the position of the cell on the vacuum letters**, and that action fixes
  the chart;
* `RNatCell.cellVacPos_mul_left`, `RNatCell.cellVacPos_mul_right`: the action of the position of the cell on either
  factor passes the product of the twisted vacuum (it acts equally on both sides of the vacuum letters,
  `bim_unitCommutes_of_iso`, `bim_unitCommutes_tensor`): the central cut of `elementActR_star_of_chartCut`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair

section Generic

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- **A chart through an isometry and a partial isometry with central initial projection**: for maps of bimodules
`i : A → X`, an isometry `b : A → B` and `c : B → T` with `c c^* = p` the action of a central projection,
`(i^* b c)(i^* b c)^* = p i^* i`. -/
theorem bim_chart_comp_adj {X A B T : BimCat F} (i : A ⟶ X) (b : A ⟶ B) (c : B ⟶ T) (p : 𝟙_ (BimCat F) ⟶ 𝟙_ _)
    (hc : c ≫ BimCat.adj c = unitLeft p B) (hb : b ≫ BimCat.adj b = 𝟙 A) :
    (BimCat.adj i ≫ b ≫ c) ≫ BimCat.adj (BimCat.adj i ≫ b ≫ c) = unitLeft p X ≫ BimCat.adj i ≫ i := by
  rw [BimCat.adj_comp_bim', BimCat.adj_comp_bim', BimCat.adj_adj_host]
  calc (BimCat.adj i ≫ b ≫ c) ≫ (BimCat.adj c ≫ BimCat.adj b) ≫ i
      = BimCat.adj i ≫ b ≫ (c ≫ BimCat.adj c) ≫ BimCat.adj b ≫ i := by simp only [Category.assoc]
    _ = BimCat.adj i ≫ (b ≫ unitLeft p B) ≫ BimCat.adj b ≫ i := by rw [hc]; simp only [Category.assoc]
    _ = BimCat.adj i ≫ unitLeft p A ≫ (b ≫ BimCat.adj b) ≫ i := by
        rw [← unitLeft_natural]; simp only [Category.assoc]
    _ = unitLeft p X ≫ BimCat.adj i ≫ i := by
        rw [hb, Category.id_comp, ← Category.assoc, ← unitLeft_natural, Category.assoc]

/-- **The tensor of the actions of a central projection on two bimodules is its action on the tensor**, when it acts
equally on both sides of the first. -/
theorem unitLeft_tensorHom_of_commutes {X Y : BimCat F} {p : 𝟙_ (BimCat F) ⟶ 𝟙_ _} (hp : p ≫ p = p)
    (hX : UnitCommutes p X) : unitLeft p X ⊗ₘ unitLeft p Y = unitLeft p (X ⊗ Y) := by
  have hX' : unitLeft p X = unitRight p X := hX
  rw [MonoidalCategory.tensorHom_def, ← MoritaWire.unitRight_whisker, ← hX', ← MonoidalCategory.comp_whiskerRight,
    unitLeft_idem' hp, MoritaWire.unitLeft_tensor]

/-- The action of an endomorphism of the unit on the left factor passes any product. -/
theorem unitLeft_whiskerRight_mul {X : BimCat F} (p : 𝟙_ (BimCat F) ⟶ 𝟙_ _) (m : X ⊗ X ⟶ X) :
    (unitLeft p X ▷ X) ≫ m = m ≫ unitLeft p X := by
  rw [← MoritaWire.unitLeft_tensor, unitLeft_natural]

/-- The action on the right factor passes any product when it acts equally on both sides of `X`. -/
theorem whiskerLeft_unitLeft_mul {X : BimCat F} {p : 𝟙_ (BimCat F) ⟶ 𝟙_ _} (hX : UnitCommutes p X)
    (m : X ⊗ X ⟶ X) : (X ◁ unitLeft p X) ≫ m = m ≫ unitLeft p X := by
  have hX' : unitLeft p X = unitRight p X := hX
  rw [← MoritaWire.unitRight_whisker, ← hX', unitLeft_whiskerRight_mul]

/-- An isometry into a bimodule on which a central projection acts equally on both sides carries that property. -/
theorem bim_unitCommutes_of_iso {X Y : BimCat F} {p : 𝟙_ (BimCat F) ⟶ 𝟙_ _} (i : X ⟶ Y) (hi : i ≫ BimCat.adj i = 𝟙 X)
    (hY : UnitCommutes p Y) : UnitCommutes p X := by
  have hY' : unitLeft p Y = unitRight p Y := hY
  change unitLeft p X = unitRight p X
  calc unitLeft p X = unitLeft p X ≫ i ≫ BimCat.adj i := by rw [hi, Category.comp_id]
    _ = i ≫ unitLeft p Y ≫ BimCat.adj i := by rw [← Category.assoc, unitLeft_natural, Category.assoc]
    _ = i ≫ unitRight p Y ≫ BimCat.adj i := by rw [hY']
    _ = unitRight p X ≫ i ≫ BimCat.adj i := by rw [← Category.assoc, ← unitRight_natural, Category.assoc]
    _ = unitRight p X := by rw [hi, Category.comp_id]

/-- A central projection acting equally on both sides of two bimodules acts equally on both sides of their tensor. -/
theorem bim_unitCommutes_tensor {X Y : BimCat F} {p : 𝟙_ (BimCat F) ⟶ 𝟙_ _} (hX : UnitCommutes p X)
    (hY : UnitCommutes p Y) : UnitCommutes p (X ⊗ Y) := by
  have hX' : unitLeft p X = unitRight p X := hX
  have hY' : unitLeft p Y = unitRight p Y := hY
  change unitLeft p (X ⊗ Y) = unitRight p (X ⊗ Y)
  rw [MoritaWire.unitLeft_tensor, MoritaWire.unitRight_tensor, hX', MoritaWire.unitRight_whisker, hY']

/-- Equal endomorphisms of the unit act equally on both sides together. -/
theorem unitCommutes_congr {X : BimCat F} {p p' : 𝟙_ (BimCat F) ⟶ 𝟙_ _} (h : p = p') (hX : UnitCommutes p X) :
    UnitCommutes p' X := h ▸ hX

end Generic

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.CrossEY Notation.MuCY Notation.VIY Notation.WY Notation.padIncl_2 Notation.padιY
  Notation.JCY Notation.SplRY_SplLY Notation.posY Notation.chiY

/-- The corner position of the cell is the central unit of its position. -/
theorem jCorner_e_hom : (JCY).e.hom = (posY) :=
  (cellPosE_hom Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw).trans
    (Y.M.leftPosS_comp_rightPosS Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))

/-- The position of the cell is idempotent. -/
theorem posY_idem : (posY) ≫ (posY) = (posY) :=
  BimCat.centralUnit_idem _ _ (Y.M.cellPos_mul_self Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))

/-- The two splittings of the corners at the cell are isometries. -/
theorem cellSplits_iso : ((SplRY).j ⊗ₘ (SplLY).j) ≫ BimCat.adj ((SplRY).j ⊗ₘ (SplLY).j) = 𝟙 _ := by
  have h1 := (SplRY).iso
  have h2 := (SplLY).iso
  exact (congrArg (fun t => ((SplRY).j ⊗ₘ (SplLY).j) ≫ t) (BimCat.adj_tensorHom_bim _ _)).trans
    ((MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).trans
      ((congrArg₂ (fun a b => a ⊗ₘ b) h1 h2).trans (MonoidalCategory.id_tensorHom_id _ _)))

/-- The range of the corners of the two probes at the cell is the action of the position of the cell. -/
theorem cellCorners_range : BimCat.adj ((JCY).iB ⊗ₘ (JCY).iA) ≫ ((JCY).iB ⊗ₘ (JCY).iA) =
    unitLeft (JCY).e.hom _ ⊗ₘ unitLeft (JCY).e.hom _ := by
  have h1 := (JCY).iB_range
  have h2 := (JCY).iA_range
  exact (congrArg (fun t => t ≫ ((JCY).iB ⊗ₘ (JCY).iA)) (BimCat.adj_tensorHom_bim _ _)).trans
    ((MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).trans (congrArg₂ (fun a b => a ⊗ₘ b) h1 h2))

/-- **The chart of the host letters is a partial isometry with initial projection the position of the cell.** -/
theorem jHostChart_comp_adj : Y.jHostChart ≫ BimCat.adj Y.jHostChart = unitLeft (posY) _ := by
  have hc := Y.M.cellPadChart_iso Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.DR) (cpass_whole Y.O.res Y.M.AL)
    (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.AR)
    (cpass_whole Y.O.res Y.M.L1) (Y.lastSlotL, Y.lastSlotR) (cpass_whole Y.O.res Y.M.Lv)
  have hg := bim_chart_comp_adj ((JCY).iB ⊗ₘ (JCY).iA) ((SplRY).j ⊗ₘ (SplLY).j) (chiY) (posY) hc Y.cellSplits_iso
  have hQ := congrArg InducedCategory.Hom.hom (JCY).e_Q
  have he := congrArg InducedCategory.Hom.hom (JCY).e_idem
  have hr := Y.cellCorners_range.trans (unitLeft_tensorHom_of_commutes he hQ)
  exact hg.trans ((congrArg (fun t => unitLeft (posY) _ ≫ t)
    (hr.trans (congrArg (fun z => unitLeft z _) Y.jCorner_e_hom))).trans (unitLeft_idem' Y.posY_idem _))

/-- **The action of the position of the cell on the probes fixes the chart of the host letters.** -/
theorem jHostChart_fixed : unitLeft (posY) _ ≫ Y.jHostChart = Y.jHostChart := by
  have hf := Y.M.cellPadChart_fixed Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.DR) (cpass_whole Y.O.res Y.M.AL)
    (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.AR)
    (cpass_whole Y.O.res Y.M.L1) (Y.lastSlotL, Y.lastSlotR) (cpass_whole Y.O.res Y.M.Lv)
  have n1 := unitLeft_natural (posY) (BimCat.adj ((JCY).iB ⊗ₘ (JCY).iA))
  have n2 := unitLeft_natural (posY) ((SplRY).j ⊗ₘ (SplLY).j)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (fun t => t ≫ ((SplRY).j ⊗ₘ (SplLY).j) ≫ (chiY)) n1).trans
    ((Category.assoc _ _ _).trans (congrArg (fun t => BimCat.adj ((JCY).iB ⊗ₘ (JCY).iA) ≫ t)
      ((Category.assoc _ _ _).symm.trans ((congrArg (fun t => t ≫ (chiY)) n2).trans
        ((Category.assoc _ _ _).trans (congrArg (fun t => ((SplRY).j ⊗ₘ (SplLY).j) ≫ t) hf)))))))

/-- **The chart of the twisted vacuum into the wire algebra has initial projection the position of the cell** on the
vacuum letters (Section 15: `C = e F_A(V) F_A(V)ᵛ e`). -/
theorem cellVacChart_comp_adj : Y.cellVacChart ≫ BimCat.adj Y.cellVacChart = unitLeft (posY) _ := by
  have hpad := BimCat.cutPairIncl_iso (Y.M.cellPos Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))
    (Y.M.cellPos_central Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR)) (WY)
    (Y.M.cellPos_mul_self Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))
    (Y.M.cellPos_star Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))
  have hj := Y.jHostChart_comp_adj
  have hvi := congrArg InducedCategory.Hom.hom (cellVacIncl_iso Y.M Y.xfer Y.O (corner_one Y.O.res)
    (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw)
  have n := unitLeft_natural (posY) (VIY).hom
  have a1 := BimCat.adj_comp_bim' (VIY).hom (Y.jHostChart ≫ (padIncl))
  have a2 := BimCat.adj_comp_bim' Y.jHostChart (padIncl)
  have t1 := congrArg (fun t => Y.cellVacChart ≫ t) (a1.trans (congrArg (fun t => t ≫ BimCat.adj (VIY).hom) a2))
  have t2 : Y.cellVacChart ≫ (BimCat.adj (padIncl) ≫ BimCat.adj Y.jHostChart) ≫ BimCat.adj (VIY).hom =
      (VIY).hom ≫ (Y.jHostChart ≫ ((padIncl) ≫ BimCat.adj (padIncl)) ≫ BimCat.adj Y.jHostChart) ≫
        BimCat.adj (VIY).hom := by
    simp only [cellVacChart, Category.assoc]
  have t3 := congrArg (fun t => (VIY).hom ≫ (Y.jHostChart ≫ t ≫ BimCat.adj Y.jHostChart) ≫ BimCat.adj (VIY).hom)
    hpad
  have t4 := congrArg (fun t => (VIY).hom ≫ t ≫ BimCat.adj (VIY).hom)
    ((congrArg (fun t => Y.jHostChart ≫ t) (Category.id_comp (BimCat.adj Y.jHostChart))).trans hj)
  have t5 := (Category.assoc _ _ _).symm.trans ((congrArg (fun t => t ≫ BimCat.adj (VIY).hom) n.symm).trans
    ((Category.assoc _ _ _).trans ((congrArg (fun t => unitLeft (posY) _ ≫ t) hvi).trans (Category.comp_id _))))
  exact t1.trans (t2.trans (t3.trans (t4.trans t5)))

/-- **The action of the position of the cell on the vacuum letters fixes the chart of the twisted vacuum.** -/
theorem cellVacChart_fixed : unitLeft (posY) _ ≫ Y.cellVacChart = Y.cellVacChart := by
  have n := unitLeft_natural (posY) (VIY).hom
  exact (Category.assoc _ _ _).symm.trans ((congrArg (fun t => t ≫ Y.jHostChart ≫ (padIncl)) n).trans
    ((Category.assoc _ _ _).trans (congrArg (fun t => (VIY).hom ≫ t)
      ((Category.assoc _ _ _).symm.trans (congrArg (fun t => t ≫ (padIncl)) Y.jHostChart_fixed)))))

open scoped Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.VacY Notation.Mul₀Y_2
  Notation.IncCY

/-- The inclusion of a vacuum letter into its probe is an isometry of bimodules. -/
theorem cellLastι_iso_hom (x : Bool) : ((IncCY) x).hom ≫ BimCat.adj ((IncCY) x).hom = 𝟙 _ :=
  congrArg InducedCategory.Hom.hom (cellLastι_iso Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw x)

/-- **The position of the cell on the left factor passes the product of the twisted vacuum.** -/
theorem cellVacPos_mul_left :
    (unitLeft (posY) _ ▷ _) ≫ (Mul₀Y).hom.hom = (Mul₀Y).hom.hom ≫ unitLeft (posY) _ :=
  unitLeft_whiskerRight_mul _ _

/-- **The position of the cell on the right factor passes the product of the twisted vacuum.** -/
theorem cellVacPos_mul_right :
    (_ ◁ unitLeft (posY) _) ≫ (Mul₀Y).hom.hom = (Mul₀Y).hom.hom ≫ unitLeft (posY) _ := by
  have hQ := congrArg InducedCategory.Hom.hom (JCY).e_Q
  have hP := congrArg InducedCategory.Hom.hom (JCY).e_P
  have ht := bim_unitCommutes_of_iso ((IncCY) true).hom (Y.cellLastι_iso_hom true)
    (unitCommutes_congr Y.jCorner_e_hom hQ)
  have hf := bim_unitCommutes_of_iso ((IncCY) false).hom (Y.cellLastι_iso_hom false)
    (unitCommutes_congr Y.jCorner_e_hom hP)
  exact whiskerLeft_unitLeft_mul (bim_unitCommutes_tensor ht hf) _

end RNatCell

end SymPlGH.Evaluation.Odd.Record
