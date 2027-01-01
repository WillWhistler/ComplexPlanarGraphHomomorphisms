module

public import SymPlGH.Hardness.Ordinary.CableChartSetting
public import SymPlGH.Hardness.Ordinary.CableCrossing

@[expose] public section

attribute [local simp] Function.swap

/-!
# The zero binary and the identity of a cable

Section 37 and Theorem 27.1
(the palette carries the zero binary on the left and the identity on the
right). On the width-two setting of a cable (`cableSetting`):

* the zero binary is the path `b₀ – o₀ – b₁ – o₁` of zero labels
  (`liftedZero`);
* the identity on the right is the crossing of Lemma 32.4 on the ports
  `o₀, b₀, o₁, b₁`, the base corners joined to `b₀`, `b₁` by the code `E`
  (one of them scaled by `(N h)⁻¹`), the outer corners to `o₀`, `o₁` by `O`:
  it is `[b₀ ~E b₁][o₀ ~O o₁]` (`crossGadget_read`, `crossForm_eq`), which on
  the coloured pairs of the cable is `[x₀ = x₁]` (`liftedIdentity`).
-/

noncomputable section
set_option linter.unusedSimpArgs false

namespace SymPlGH.Hardness.Ordinary.Moments

open SymPlGH.Hardness.Ordinary PlanarCounting.Statement SymPlGH.Drawn SymPlGH.Cable
open scoped ComplexConjugate

variable {q : ℕ} {P : SymPlGH.GHStatement.Presentation q} {L : OrdLift P}
  {X : Matrix (Fin L.order) (Fin L.order) ℝ} (C : SeparatedChart P L X)
variable {m : ℕ} {R : Fin m → Matrix (Fin L.order) (Fin L.order) Qbar}

/-- The labels of the zero binary and the identity among the family. -/
structure BasicIndex (C : SeparatedChart P L X) (R : Fin m → Matrix (Fin L.order) (Fin L.order) Qbar)
    extends CodeIndex C R where
  iE : Fin m
  iEs : Fin m
  iZero : Fin m
  readE : ∀ u v, SymPlGH.Bridge.qbarComplexEmbedding (R iE u v) = if SameE C u v then 1 else 0
  readEs : ∀ u v, SymPlGH.Bridge.qbarComplexEmbedding (R iEs u v) =
    if SameE C u v then (crossConst C * C.h)⁻¹ else 0
  readZero : ∀ u v, SymPlGH.Bridge.qbarComplexEmbedding (R iZero u v) = 0

/-- The code `E` as a binary. -/
def eCode (u v : Fin L.order) : ℂ := if SameE C u v then 1 else 0

/-- Every scalar multiple of the E-code binary is blind to the hidden coordinate. -/
theorem eCode_blind (c : ℂ) : HiddenBlind C fun u v => c * eCode C u v := by
  intro u i p y a a'
  simp [eCode, SameE, SameF, label_colour]

/-- Summing the product of two E-code entries over all colours with the hidden coordinate zero
    gives the E-code entry itself. -/
theorem sum_eCode (u u' : Fin L.order) :
    (∑ i, ∑ p, ∑ y, eCode C u (colour C i p y (hidden0 C)) * eCode C u' (colour C i p y (hidden0 C))) =
      eCode C u u' := by
  obtain ⟨⟨i₀, p₀, y₀, a₀⟩, rfl⟩ : ∃ l, C.label.symm l = u := ⟨C.label u, by simp⟩
  rw [Finset.sum_eq_single i₀, Finset.sum_eq_single p₀, Finset.sum_eq_single y₀]
  · simp only [eCode, SameE, SameF, label_colour, Equiv.apply_symm_apply, true_and, ite_true, one_mul]
    split_ifs <;> simp_all
  · intro y _ hy; simp [eCode, SameE, SameF, label_colour, Ne.symm hy]
  · simp
  · intro p _ hp
    refine Finset.sum_eq_zero fun y _ => ?_
    simp [eCode, SameE, SameF, label_colour, Ne.symm hp]
  · simp
  · intro i _ hi
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun y _ => ?_
    simp [eCode, SameE, SameF, label_colour, Ne.symm hi]
  · simp

/-- The crossing gadget with spoke labels `s`. -/
abbrev crossGadget (Lb : ChartLabels L R) (s : Fin 4 → Fin Lb.nb) : Gadget Lb.nb 4 :=
  squareGadget Lb.hp Lb.hm Lb.hp Lb.hm s

/-- **The reading of the crossing gadget.** -/
theorem crossGadget_read (Lb : ChartLabels L R) (jA jO jA' : Fin m) (A A' : Fin L.order → Fin L.order → ℂ)
    (hA : ∀ u v, SymPlGH.Bridge.qbarComplexEmbedding (R jA u v) = A u v)
    (hA' : ∀ u v, SymPlGH.Bridge.qbarComplexEmbedding (R jA' u v) = A' u v)
    (hO : ∀ u v, SymPlGH.Bridge.qbarComplexEmbedding (R jO u v) = oCode C u v) (x : Fin 4 → Fin L.order) :
    Lb.F.complexEmbedding ((crossGadget Lb ![Lb.lab jA, Lb.lab jO, Lb.lab jA', Lb.lab jO]).value Lb.M x) =
      crossForm C A A' x := by
  rw [squareGadget_value]
  simp only [map_sum, map_mul, Lb.labRead, Lb.hpRead, Lb.hmRead, hA, hA', hO, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rfl

/-- The cross gadget is linked. -/
theorem crossGadget_linked (Lb : ChartLabels L R) (s : Fin 4 → Fin Lb.nb) : Linked (crossGadget Lb s) :=
  squareGadget_linked _ _ _ _ _

/-- A cross gadget whose four labels have charge zero has zero tally at every vertex. -/
theorem crossGadget_tallied (Lb : ChartLabels L R) (s : Fin 4 → Fin Lb.nb) (hs : ∀ j, Lb.charge (s j) = 0) :
    Tallied (crossGadget Lb s) Lb.charge fun _ => 0 := by
  refine (squareGadget_tallied Lb.charge _ _ _ _ s ?_ ?_ ?_ ?_).congr Lb.charge (funext fun p => hs p) <;>
    simp [Lb.hpCharge, Lb.hmCharge, hs]

/-! ### The table of a gadget on a cable -/

/-- The table of a gadget with `n * 2` ports read on the coloured pairs. -/
def gadgetTable (Lb : ChartLabels L R) (ci : CodeIndex C R) (b : Cable C) (side : Bool) {n : ℕ}
    (g : Gadget Lb.nb (n * 2)) : (Fin n → Fin (cableSetting C Lb ci b).D) → Lb.F.K :=
  fun x => g.value Lb.M (strandPins (cableColour L) side x)

/-- The drawing of a gadget on a cable. -/
def gadgetDrawing (Lb : ChartLabels L R) (ci : CodeIndex C R) (b : Cable C) (side : Bool) {n : ℕ}
    (g : Gadget Lb.nb (n * 2)) :
    CableDrawing 2 (RingHom.id Lb.F.K) (cableSetting C Lb ci b).M (cableSetting C Lb ci b).colour side
      ⟨n, gadgetTable C Lb ci b side g⟩ :=
  g.toCable side _ rfl fun _ => rfl

/-- The cable drawing of a connected gadget is connected. -/
theorem gadgetDrawing_conn (Lb : ChartLabels L R) (ci : CodeIndex C R) (b : Cable C) (side : Bool) {n : ℕ}
    (g : Gadget Lb.nb (n * 2)) (h : DrawingConn g.graph) : DrawingConn (gadgetDrawing C Lb ci b side g).graph :=
  toCable_conn g side _ rfl (fun _ => rfl) h

/-- The cable drawing of a gadget with zero tally is balanced for the cable charge. -/
theorem gadgetDrawing_balanced (Lb : ChartLabels L R) (ci : CodeIndex C R) (b : Cable C) (side : Bool) {n : ℕ}
    (g : Gadget Lb.nb (n * 2)) (h : Tallied g Lb.charge fun _ => 0) :
    (gadgetDrawing C Lb ci b side g).Balanced (cableSetting C Lb ci b).charge
      ((cableSetting C Lb ci b).charge (cableSetting C Lb ci b).tie) := by
  refine toCable_balanced g side _ rfl (fun _ => rfl) _ _ ?_
  show Tallied g Lb.charge fun _ => -Lb.charge Lb.one
  rw [Lb.oneCharge, neg_zero]
  exact h

/-! ### The pins of two arguments -/

/-- The left strand pins of a pair of cable colours list the two wires of each colour in order. -/
theorem pins_left {F : ExactFieldPresentation} {e : ℕ} (S : CableSetting P F e) (x : Fin 2 → Fin S.D) :
    strandPins S.colour false x = ![S.colour (x 0) 0, S.colour (x 0) 1, S.colour (x 1) 0, S.colour (x 1) 1] := by
  funext t; fin_cases t <;> rfl

/-- The right strand pins of a pair of cable colours list the two wires of each colour in reverse
    order. -/
theorem pins_right {F : ExactFieldPresentation} {e : ℕ} (S : CableSetting P F e) (x : Fin 2 → Fin S.D) :
    strandPins S.colour true x = ![S.colour (x 0) 1, S.colour (x 0) 0, S.colour (x 1) 1, S.colour (x 1) 0] := by
  funext t; fin_cases t <;> rfl

/-- If a function on `Fin 2` takes two different values, its values at `0` and `1` differ. -/
theorem fin2_ne {α : Type} {f : Fin 2 → α} (h : ∃ p p', f p ≠ f p') : f 0 ≠ f 1 := by
  obtain ⟨p, p', hp⟩ := h
  intro h01
  apply hp
  fin_cases p <;> fin_cases p' <;> simp_all

/-- The block of a cable colour is the first component of its block pair. -/
theorem κ_eq (Lb : ChartLabels L R) (ci : CodeIndex C R) (b : Cable C) (y : Fin (cableSetting C Lb ci b).d') :
    (cableSetting C Lb ci b).κ y = ((Fintype.equivFin (BlockPair C)).symm y).1 := rfl

/-- The E-code of two block-pair colours on the E-wire is one when their blocks agree and zero
    otherwise. -/
theorem eCode_blockPair (b : Cable C) (β β' : BlockPair C) :
    eCode C (blockPairColour C b β 0) (blockPairColour C b β' 0) = if β.1 = β'.1 then 1 else 0 := by
  simp only [eCode, SameE, SameF, blockPairColour, Matrix.cons_val_zero, label_colour, true_and]
  by_cases h : β.1 = β'.1
  · simp [h]
  · have : toZ β.1 ≠ toZ β'.1 := fun e => h (by rw [← ofZ_toZ β.1, e, ofZ_toZ])
    simp [h, this]

/-- The O-code of two block-pair colours on the O-wire is one. -/
theorem oCode_blockPair (b : Cable C) (β β' : BlockPair C) :
    oCode C (blockPairColour C b β 1) (blockPairColour C b β' 1) = 1 := by
  simp [oCode, blockPairColour, label_colour]

/-- An element of an exact field presentation whose complex embedding is zero is zero. -/
theorem eq_zero_of_embedding {F : ExactFieldPresentation} {t : F.K} (h : F.complexEmbedding t = 0) : t = 0 :=
  (map_eq_zero F.complexEmbedding).mp h

/-! ### The zero binary -/

/-- The path `b₀ – o₀ – b₁ – o₁` with one label. -/
abbrev pathGadget {nb : ℕ} (z : Fin nb) : Gadget nb 4 :=
  adj (bare (adj (bare (SymPlGH.Drawn.edge z)) ⟨0, by omega⟩ z)) ⟨0, by omega⟩ z

/-- The path gadget is linked. -/
theorem pathGadget_linked {nb : ℕ} (z : Fin nb) : Linked (pathGadget z) :=
  bare_adj_linked _ z (bare_adj_linked _ z (edge_linked z))

/-- The path gadget of a zero label has value zero. -/
theorem pathGadget_value_zero {C' K : Type} [Fintype C'] [Field K] {nb : ℕ} (M : Fin nb → Matrix C' C' K)
    (z : Fin nb) (hz : ∀ u v, M z u v = 0) (x : Fin 4 → C') : (pathGadget z).value M x = 0 := by
  rw [adj_value, hz, mul_zero]

/-- A gadget whose labels all have charge zero has zero tallies. -/
theorem tallied_of_neutral {nb n : ℕ} (charge : Fin nb → ℤ) (g : Gadget nb n) (h : ∀ e, charge (g.kind e) = 0) :
    Tallied g charge fun _ => 0 := by
  refine ⟨fun v => ?_, fun p => ?_⟩ <;>
  · unfold SymPlGH.HolantNetwork.graphTally
    simp [h]

/-- The path gadget of a charge-zero label has zero tally. -/
theorem pathGadget_tallied {nb : ℕ} (charge : Fin nb → ℤ) (z : Fin nb) (hz : charge z = 0) :
    Tallied (pathGadget z) charge fun _ => 0 :=
  tallied_of_neutral charge _ (by rintro ((_ | _) | _) <;> exact hz)

/-- **The zero binary of a cable.** -/
def liftedZero (Lb : ChartLabels L R) (bi : BasicIndex C R) (b : Cable C) :
    LiftedAtom (cableSetting C Lb bi.toCodeIndex b) 2 (fun _ => 0) where
  table := gadgetTable C Lb bi.toCodeIndex b false (n := 2) (pathGadget (Lb.lab bi.iZero))
  draw := gadgetDrawing C Lb bi.toCodeIndex b false (n := 2) (pathGadget (Lb.lab bi.iZero))
  conn := gadgetDrawing_conn C Lb bi.toCodeIndex b false (n := 2) _
    (drawingConn_of_linked _ (pathGadget_linked _))
  bal := gadgetDrawing_balanced C Lb bi.toCodeIndex b false (n := 2) _
    (pathGadget_tallied _ _ (Lb.labCharge _))
  local₀ x _ := by
    have hz : ∀ u v, Lb.M (Lb.lab bi.iZero) u v = 0 := fun u v =>
      eq_zero_of_embedding (by rw [Lb.labRead, bi.readZero])
    simp only [gadgetTable]
    erw [pathGadget_value_zero _ _ hz]
  local₁ x _ := by
    have hz : ∀ u v, Lb.M (Lb.lab bi.iZero) u v = 0 := fun u v =>
      eq_zero_of_embedding (by rw [Lb.labRead, bi.readZero])
    simp only [gadgetTable]
    erw [pathGadget_value_zero _ _ hz]
  restrict y := by
    have hz : ∀ u v, Lb.M (Lb.lab bi.iZero) u v = 0 := fun u v =>
      eq_zero_of_embedding (by rw [Lb.labRead, bi.readZero])
    simp only [gadgetTable]
    erw [pathGadget_value_zero _ _ hz]
    simp

/-! ### The identity -/

/-- The identity gadget: the crossing turned to the ports `o₀, b₀, o₁, b₁`. -/
abbrev identityGadget (Lb : ChartLabels L R) (bi : BasicIndex C R) : Gadget Lb.nb 4 :=
  rot (crossGadget Lb ![Lb.lab bi.iEs, Lb.lab bi.iO, Lb.lab bi.iE, Lb.lab bi.iO])

/-- The right strand pins of a pair of cable colours list the two wires of each colour in reverse
    order. -/
theorem pins_right' (x : Fin 2 → Fin (Fintype.card (Fin 2 → Fin L.order))) :
    strandPins (cableColour L) true x =
      ![cableColour L (x 0) 1, cableColour L (x 0) 0, cableColour L (x 1) 1, cableColour L (x 1) 0] := by
  funext t; fin_cases t <;> rfl

/-- The left strand pins of a pair of cable colours list the two wires of each colour in order. -/
theorem pins_left' (x : Fin 2 → Fin (Fintype.card (Fin 2 → Fin L.order))) :
    strandPins (cableColour L) false x =
      ![cableColour L (x 0) 0, cableColour L (x 0) 1, cableColour L (x 1) 0, cableColour L (x 1) 1] := by
  funext t; fin_cases t <;> rfl

/-- The complex embedding of the identity gadget's table at two cable colours is the E-code of
    their E-wire colours times the O-code of their O-wire colours. -/
theorem identity_read (Lb : ChartLabels L R) (bi : BasicIndex C R) (b : Cable C)
    (x : Fin 2 → Fin (Fintype.card (Fin 2 → Fin L.order))) :
    Lb.F.complexEmbedding (gadgetTable C Lb bi.toCodeIndex b true (n := 2) (identityGadget C Lb bi) x) =
      eCode C (cableColour L (x 0) 0) (cableColour L (x 1) 0) *
        oCode C (cableColour L (x 0) 1) (cableColour L (x 1) 1) := by
  unfold gadgetTable
  rw [rot_value, pins_right']
  rw [crossGadget_read C Lb bi.iEs bi.iO bi.iE (fun u v => (crossConst C * C.h)⁻¹ * eCode C u v)
    (fun u v => 1 * eCode C u v) (fun u v => by rw [bi.readEs]; simp [eCode])
    (fun u v => by rw [bi.readE]; simp [eCode]) bi.readO]
  rw [crossForm_eq C _ _ (eCode_blind C _) (eCode_blind C _)]
  have hN : crossConst C * C.h ≠ 0 := by
    have hs : (C.s : ℂ) ≠ 0 := by exact_mod_cast C.s_pos.ne'
    have : (L.order : ℂ) ≠ 0 := by exact_mod_cast L.order_pos.ne'
    unfold crossConst
    exact mul_ne_zero (mul_ne_zero this (mul_ne_zero (mul_ne_zero (h_ne_zero C) hs)
      (pow_ne_zero _ two_ne_zero))) (h_ne_zero C)
  have f0 : finRotate 4 0 = 1 := rfl
  have f1 : finRotate 4 1 = 2 := rfl
  have f2 : finRotate 4 2 = 3 := rfl
  have f3 : finRotate 4 3 = 0 := rfl
  simp only [Function.comp_apply, f0, f1, f2, f3, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, one_mul, mul_assoc,
    ← Finset.mul_sum]
  rw [sum_eCode]
  have hO : oCode C (cableColour L (x 1) 1) (cableColour L (x 0) 1) = oCode C (cableColour L (x 0) 1) (cableColour L (x 1) 1) := by
    unfold oCode; simp only [eq_comm]
  rw [hO]
  field_simp
  rw [div_eq_iff hN]
  ring

/-- The cable colour of an embedded cable value is the block-pair colour it indexes. -/
theorem colour_emb' (Lb : ChartLabels L R) (ci : CodeIndex C R) (b : Cable C)
    (y : Fin (cableSetting C Lb ci b).d') :
    cableColour L ((cableSetting C Lb ci b).emb y).val =
      blockPairColour C b ((Fintype.equivFin (BlockPair C)).symm y) :=
  (cableColour L).apply_symm_apply _

/-- The E-code of two colours with different base blocks is zero. -/
theorem eCode_eq_zero {u v : Fin L.order} (h : baseBlock C u ≠ baseBlock C v) : eCode C u v = 0 := by
  unfold eCode
  rw [ite_eq_right_iff]
  rintro ⟨⟨h1, h2⟩, -⟩
  exact absurd (show baseBlock C u = baseBlock C v by simp [baseBlock, h1, h2]) h

/-- The O-code of two colours with different tag blocks is zero. -/
theorem oCode_eq_zero {u v : Fin L.order} (h : tagBlock C u ≠ tagBlock C v) : oCode C u v = 0 := by
  unfold oCode
  exact ite_eq_right_iff.mpr fun e => absurd e h

/-- **The identity of a cable.** -/
def liftedIdentity (Lb : ChartLabels L R) (bi : BasicIndex C R) (b : Cable C) :
    LiftedIdentity (cableSetting C Lb bi.toCodeIndex b) where
  table := gadgetTable C Lb bi.toCodeIndex b true (n := 2) (identityGadget C Lb bi)
  draw := gadgetDrawing C Lb bi.toCodeIndex b true (n := 2) (identityGadget C Lb bi)
  conn := gadgetDrawing_conn C Lb bi.toCodeIndex b true (n := 2) _
    (drawingConn_of_linked _ (rot_linked _ (crossGadget_linked Lb _)))
  bal := gadgetDrawing_balanced C Lb bi.toCodeIndex b true (n := 2) _
    ((rot_tallied Lb.charge _ (crossGadget_tallied Lb _ (by
      intro j; fin_cases j <;> simp [Lb.labCharge]))).congr Lb.charge rfl)
  local₀ x hx := by
    refine eq_zero_of_embedding ((identity_read C Lb bi b x).trans ?_)
    rw [mul_eq_zero]; exact Or.inl (eCode_eq_zero C (fin2_ne hx))
  local₁ x hx := by
    refine eq_zero_of_embedding ((identity_read C Lb bi b x).trans ?_)
    rw [mul_eq_zero]; exact Or.inr (oCode_eq_zero C (fin2_ne hx))
  restrict y := by
    apply Lb.F.complexEmbedding.injective
    refine (identity_read C Lb bi b _).trans ?_
    rw [colour_emb', colour_emb', eCode_blockPair, oCode_blockPair, κ_eq, κ_eq, mul_one]
    split_ifs <;> simp

end SymPlGH.Hardness.Ordinary.Moments
