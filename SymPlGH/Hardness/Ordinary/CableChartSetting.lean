module

public import SymPlGH.Hardness.Ordinary.CableChartLabels
public import SymPlGH.Hardness.Ordinary.CableLiftAccess
public import SymPlGH.Hardness.Ordinary.MomentNetworks
public import SymPlGH.Hardness.Ordinary.ClassCodeProjectionGO

/-!
# The width-two setting of a cable of the chart

See Section 37.
On the class alphabet of a separated chart, a cable `b = (i, p, k)` is drawn
with width two: the base strand carries a colour of the `F`-block `(i, p)`,
the tag strand a colour of outer label `k`. The block ties are the `0/1`
indicators of the codes `F` and `O`, the bridge is the identity, and the
coloured pairs of the cable are read by the active label of the base strand,
each active label having `w = h · s 2^e h` pairs (`cableSetting`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Moments

open SymPlGH.Hardness.Ordinary PlanarCounting.Statement
open scoped ComplexConjugate

variable {q : ℕ} {P : SymPlGH.GHStatement.Presentation q} {L : OrdLift P}
  {X : Matrix (Fin L.order) (Fin L.order) ℝ} (C : SeparatedChart P L X)

/-- Converting a cube point to its integer form and back gives the point. -/
theorem ofZ_toZ {e : ℕ} (y : PlanarHom.Boolean.Cube e) : ofZ (toZ y) = y := by
  funext c
  simp only [ofZ, toZ]
  by_cases h : y c = true <;> simp [h]

/-- The colours of a pair of strands. -/
abbrev cableColour (L : OrdLift P) : Fin (Fintype.card (Fin 2 → Fin L.order)) ≃ (Fin 2 → Fin L.order) :=
  (Fintype.equivFin _).symm

/-- The `F`-block of a base colour. -/
def baseBlock (u : Fin L.order) : Fin C.h × Fin C.s := ((C.label u).1, (C.label u).2.1)

/-- The outer label of a tag colour. -/
def tagBlock (v : Fin L.order) : Fin C.h := (C.label v).1

/-- The coloured pairs of a cable, by the active label and hidden label of
the base and the residual, active and hidden labels of the tag. -/
abbrev BlockPair := PlanarHom.Boolean.Cube C.e × Fin C.h × (Fin C.s × Cube C.e × Fin C.h)

/-- The coloured pair of the cable `b` at block pair labels. -/
def blockPairColour (b : Cable C) (β : BlockPair C) : Fin 2 → Fin L.order :=
  ![colour C b.1 b.2.1 (toZ β.1) β.2.1, colour C b.2.2 β.2.2.1 β.2.2.2.1 β.2.2.2.2]

/-- The condition of the pairs of the cable `b`. -/
def InCable (b : Cable C) (x : Fin (Fintype.card (Fin 2 → Fin L.order))) : Prop :=
  (fun y : (Fin C.h × Fin C.s) × Fin C.h => y)
      ((fun x => (baseBlock C (cableColour L x 0), tagBlock C (cableColour L x 1))) x) =
    (baseBlock C (colour C b.1 b.2.1 0 b.1), tagBlock C (colour C b.2.2 ⟨0, C.s_pos⟩ 0 b.2.2))

/-- **The pairs of a cable** are the block pairs. -/
def blockPairEquiv (b : Cable C) : BlockPair C ≃ {x // InCable C b x} where
  toFun β := ⟨(cableColour L).symm (blockPairColour C b β), by
    simp only [InCable, Equiv.apply_symm_apply, blockPairColour, baseBlock, tagBlock, label_colour,
      Matrix.cons_val_zero, Matrix.cons_val_one]⟩
  invFun x := (ofZ (C.label (cableColour L x.1 0)).2.2.1, (C.label (cableColour L x.1 0)).2.2.2,
    ((C.label (cableColour L x.1 1)).2.1, (C.label (cableColour L x.1 1)).2.2.1, (C.label (cableColour L x.1 1)).2.2.2))
  left_inv β := by
    obtain ⟨z, a, p', y, a'⟩ := β
    simp [blockPairColour, label_colour, ofZ_toZ]
  right_inv x := by
    obtain ⟨x, hx⟩ := x
    simp only [InCable, baseBlock, tagBlock, label_colour, Prod.mk.injEq] at hx
    obtain ⟨⟨h1, h2⟩, h3⟩ := hx
    apply Subtype.ext
    apply (cableColour L).injective
    simp only [Equiv.apply_symm_apply]
    funext t
    fin_cases t
    · simp only [blockPairColour, toZ_ofZ, Matrix.cons_val_zero, Fin.zero_eta, Fin.isValue]
      rw [← h1, ← h2]
      simp [colour]
    · simp only [blockPairColour, Matrix.cons_val_one, Fin.mk_one, Fin.isValue]
      rw [← h3]
      simp [colour]

/-- The number of pairs of a cable over one active label. -/
def fibreSize (C : SeparatedChart P L X) : ℕ := C.h * (C.s * 2 ^ C.e * C.h)

/-- Each cube label has the fibre size number of block pairs. -/
theorem card_blockFibre (z : PlanarHom.Boolean.Cube C.e) :
    Fintype.card {β : BlockPair C // β.1 = z} = fibreSize C := by
  have e : {β : BlockPair C // β.1 = z} ≃ Fin C.h × (Fin C.s × Cube C.e × Fin C.h) :=
    { toFun := fun β => β.1.2
      invFun := fun r => ⟨(z, r), rfl⟩
      left_inv := fun β => by obtain ⟨⟨z', r⟩, rfl⟩ := β; rfl
      right_inv := fun r => rfl }
  rw [Fintype.card_congr e]
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, ZMod.card, Finset.prod_const,
    Finset.card_univ, fibreSize, Cube]
  ring

variable {m : ℕ} {R : Fin m → Matrix (Fin L.order) (Fin L.order) Qbar}

/-- The readings of the codes `F` and `O` among the family. -/
structure CodeIndex (C : SeparatedChart P L X) (R : Fin m → Matrix (Fin L.order) (Fin L.order) Qbar) where
  iF : Fin m
  iO : Fin m
  readF : ∀ u v, SymPlGH.Bridge.qbarComplexEmbedding (R iF u v) = if SameF C u v then 1 else 0
  readO : ∀ u v, SymPlGH.Bridge.qbarComplexEmbedding (R iO u v) = if SameO C u v then 1 else 0

/-- A label read as the indicator of a relation is that indicator. -/
theorem lab_eq_of_read (Lb : ChartLabels L R) (j : Fin m) (S : Fin L.order → Fin L.order → Prop)
    [∀ u v, Decidable (S u v)]
    (h : ∀ u v, SymPlGH.Bridge.qbarComplexEmbedding (R j u v) = if S u v then 1 else 0) (u v : Fin L.order) :
    Lb.M (Lb.lab j) u v = if S u v then 1 else 0 := by
  apply Lb.F.complexEmbedding.injective
  rw [Lb.labRead, h]
  split_ifs <;> simp

/-- **The width-two setting of the cable `b`.** -/
def cableSetting (Lb : ChartLabels L R) (ci : CodeIndex C R) (b : Cable C) : CableSetting P Lb.F C.e where
  C := Fin L.order
  B₀ := Fin C.h × Fin C.s
  B₁ := Fin C.h
  nb := Lb.nb
  M := Lb.M
  charge := Lb.charge
  access := Lb.access
  tie := Lb.one
  bt₀ := Lb.lab ci.iF
  bt₁ := Lb.lab ci.iO
  bridge := Lb.one
  blockOf₀ := baseBlock C
  blockOf₁ := tagBlock C
  tieId := by ext x y; simp [Lb.oneRead, Matrix.one_apply]
  hbt₀ x y := by
    rw [lab_eq_of_read Lb ci.iF (SameF C) ci.readF]
    simp [baseBlock, SameF, Prod.ext_iff]
  hbt₁ x y := by
    rw [lab_eq_of_read Lb ci.iO (SameO C) ci.readO]
    simp only [tagBlock, SameO]
    split_ifs <;> simp_all
  bridgeRead x y := by rw [Lb.oneRead]; split_ifs <;> simp_all
  zero₀ := Lb.labCharge _
  zero₁ := Lb.labCharge _
  bridgeZero := Lb.oneCharge
  c₀ := colour C b.1 b.2.1 0 b.1
  c₁ := colour C b.2.2 ⟨0, C.s_pos⟩ 0 b.2.2
  D := Fintype.card (Fin 2 → Fin L.order)
  colour := cableColour L
  d' := Fintype.card (BlockPair C)
  emb := (Fintype.equivFin (BlockPair C)).symm.trans (blockPairEquiv C b)
  κ i := ((Fintype.equivFin (BlockPair C)).symm i).1
  w := fibreSize C
  fib z := by
    rw [← card_blockFibre C z]
    exact Fintype.card_congr (Equiv.subtypeEquiv (Fintype.equivFin (BlockPair C)).symm fun i => Iff.rfl)
  hw := by
    have : fibreSize C ≠ 0 := by
      unfold fibreSize
      have := C.two_le_h
      have := C.s_pos
      positivity
    rw [show ((fibreSize C : ℕ) : Lb.F.K) = algebraMap ℚ Lb.F.K (fibreSize C) by simp]
    exact (map_ne_zero _).mpr (by exact_mod_cast this)

end SymPlGH.Hardness.Ordinary.Moments
