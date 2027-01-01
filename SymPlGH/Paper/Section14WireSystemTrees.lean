module

public import SymPlGH.Paper.Section14WireSystemBaseVectors
public import SymPlGH.Paper.Section14LabelWiresFiveWires

/-!
# The values of trees are realisable (Section 14.4, law (B6))

Let the colour of a side pass every string of the system by a realisable passage whose blocks are hermitian, and let
the listed readouts of the side be realisable maps from the colour wire of the side to the duals of their strings (a
readout is a linear form on its string). Then for
every tree of that side the map `x ↦ value(x)`, from the colour wire to the contour, is realisable
(`tree_realisable`): a readout leaf by assumption; an equality node is the copying tensor of the colour followed by the
two trees; a crossing by a string `𝕐` is the cup of `𝕐`, the passage of the colour through `𝕐^∨` inverted, and the
tree beyond. Hence the value of a closed tree, the map applied to the vector `𝟙` of the colour wire, is a box
(`closedTree_isBox`): law (B6).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsSystemBV

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Paper.StepsFiveWire
  SymPlGH.Paper.StepsWireSystem SymPlGH.Paper.LabelWiresFiveWires
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}

local notation "emb" => D.presentation.field.complexEmbedding

/-- The passage of a colour through a wire with the blocks `L z x`. -/
def passMat {X : Type} (L : Fin q → Fin q → Matrix X X ℂ) : Matrix (X × Fin q) (Fin q × X) ℂ :=
  fun p r => L p.2 r.1 p.1 r.2

theorem passageBlock_passMat {X : Type} (L : Fin q → Fin q → Matrix X X ℂ) (z x : Fin q) :
    passageBlock (passMat L) z x = L z x := rfl

variable {S : WireSystem (blockMatrix D)}

/-- The matrix of a tree: the map from the colour wire to the contour, `x ↦ value(x)`. -/
def treeMat (Sd : SideData S) (t : Tree Sd.K S.T) : Matrix (t.contour Sd).wt.X (Fin q) ℂ :=
  Matrix.of fun p x => t.value Sd x p

/-- The matrix of a listed readout. -/
def readMat (Sd : SideData S) (k : Sd.K) : Matrix (S.wire (Sd.str k)).X (Fin q) ℂ :=
  Matrix.of fun p x => Sd.read k x p

theorem controlCWire_dual_word {side : Bool} {colour : Fin q ↪ Fin q ⊕ Fin q}
    (c : CheckerboardEncoderControl D.residuePalette side colour emb) :
    (controlCWire D c).dual.word = (controlCWire D c).word := by
  funext i; fin_cases i; rfl

theorem controlCWire_dual_cur {side : Bool} {colour : Fin q ↪ Fin q ⊕ Fin q}
    (c : CheckerboardEncoderControl D.residuePalette side colour emb) :
    (controlCWire D c).dual.cur = (controlCWire D c).cur := by
  funext i; simp [ChargedWire.dual, ChargedWire.dualCur, controlCWire]; rfl

theorem controlCWire_dual_chart {side : Bool} {colour : Fin q ↪ Fin q ⊕ Fin q}
    (c : CheckerboardEncoderControl D.residuePalette side colour emb) :
    (controlCWire D c).dual.chart = (controlCWire D c).chart :=
  controlWire_dualChart D c

/-- The copying tensor of the colour wire, realisable at the currents of its legs. -/
theorem colour_copy [Nonempty (Fin q)] {side : Bool} {colour : Fin q ↪ Fin q ⊕ Fin q}
    (c : CheckerboardEncoderControl D.residuePalette side colour emb) :
    coordinateCopy (C := Fin q) ∈ D.residuePalette.currentCodeMapBank (controlCWire D c).word
    (Fin.append (controlCWire D c).word (controlCWire D c).word) (controlCWire D c).cur
    (Fin.append (controlCWire D c).cur (controlCWire D c).cur) (controlCWire D c).chart
    (orderedProductChart (controlCWire D c).chart (controlCWire D c).chart) := by
  have h := controlWire_copy_current D c
  rw [copyingTensor_eq] at h
  have ew : neutralChannelWord side = Fin.append (controlCWire D c).word (controlCWire D c).word := by
    funext i; fin_cases i <;> rfl
  have ec : Fin.append (controlCWire D c).cur (controlCWire D c).cur = 0 := by
    funext i; fin_cases i <;> rfl
  rw [ec, ← ew]
  exact h

/-- Dropping an input factor `Unit` on the empty string. -/
theorem ScaledBank.dropUnitInput {a b : ℕ} {I J : Type} [Fintype I] [Fintype J] {u : Fin a → Bool}
    {v : Fin b → Bool} {p : Fin a → D.residuePalette.PortCurrent} {p' : Fin b → D.residuePalette.PortCurrent}
    {A : Matrix (Fin a → Fin q ⊕ Fin q) I ℂ} {B : Matrix (Fin b → Fin q ⊕ Fin q) J ℂ} {M : Matrix J (Unit × I) ℂ}
    (h : M ∈ ScaledBank D.residuePalette (Fin.append (Fin.elim0 : Fin 0 → Bool) u) v
      (Fin.append (Fin.elim0 : Fin 0 → D.residuePalette.PortCurrent) p) p'
      (orderedProductChart (emptyPacketChart : Matrix (Fin 0 → Fin q ⊕ Fin q) Unit ℂ) A) B) :
    M.submatrix id (Equiv.uniqueProd I Unit).symm ∈ ScaledBank D.residuePalette u v p p' A B := by
  have hc : (fun i : Fin (0 + a) => i) = fun i => i := rfl
  refine ScaledBank.recastCuts h (Nat.zero_add a).symm rfl ?_ rfl ?_ rfl (Equiv.uniqueProd I Unit).symm (Equiv.refl J)
    ?_ ?_
  · rw [Fin.elim0_append]; funext i; simp
  · rw [Fin.elim0_append]; funext i; simp
  · ext pins i
    simp only [Matrix.submatrix_apply, Equiv.uniqueProd_symm_apply]
    have e : pins ∘ Fin.cast (Nat.zero_add a).symm.symm = Fin.append (Fin.elim0 : Fin 0 → Fin q ⊕ Fin q) pins := by
      rw [Fin.elim0_append]
    rw [e]
    simp [orderedProductChart, emptyPacketChart, Matrix.kroneckerMap_apply]
  · ext pins j
    simp

/-- **The value of a tree is realisable**: the map from the colour wire of the side to the contour, up to a
scalar. -/
theorem tree_realisable (Fr : S.Framing D) [Nonempty (Fin q)]
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    {side : Bool} {colour : Fin q ↪ Fin q ⊕ Fin q}
    (c : CheckerboardEncoderControl D.residuePalette side colour emb) (Sd : SideData S)
    (hne : ∀ s : Str S.T, Nonempty s.wt.X)
    (hpass : ∀ s : Str S.T, RealisablePassageC (controlCWire D c) (Str.frame Fr lc s) (passMat (Sd.pass s)))
    (herm : ∀ (s : Str S.T) z x, (Sd.pass s z x)ᴴ = Sd.pass s z x)
    (hread : ∀ k, readMat Sd k ∈ ScaledBank D.residuePalette (controlCWire D c).word
      (Str.frame Fr lc (.dual (.lst (Sd.str k)))).word (controlCWire D c).cur (Str.frame Fr lc (.dual (.lst (Sd.str k)))).cur
      (controlCWire D c).chart (Str.frame Fr lc (.dual (.lst (Sd.str k)))).chart) :
    ∀ t : Tree Sd.K S.T, treeMat Sd t ∈ ScaledBank D.residuePalette (controlCWire D c).word
      (Str.frame Fr lc (t.contour Sd)).word (controlCWire D c).cur (Str.frame Fr lc (t.contour Sd)).cur
      (controlCWire D c).chart (Str.frame Fr lc (t.contour Sd)).chart
  | .read k => hread k
  | .node a b => by
    have ha := tree_realisable Fr lc c Sd hne hpass herm hread a
    have hb := tree_realisable Fr lc c Sd hne hpass herm hread b
    have p := ScaledBank.parallel ha hb
    have s := ScaledBank.series (StepsSquareClassWire.cIso
      (orderedProductChart_isometry _ _ (controlCWire D c).iso (controlCWire D c).iso) _)
      (ScaledBank.of_current (colour_copy c)) p
    have e : treeMat Sd (.node a b) = (treeMat Sd a ⊗ₖ treeMat Sd b) * coordinateCopy (C := Fin q) := by
      ext ⟨μ, ν⟩ x
      simp only [treeMat, Tree.value, Matrix.mul_apply, coordinateCopy, Matrix.kroneckerMap_apply, Matrix.of_apply,
        Prod.ext_iff, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single (x, x) (fun p _ hp => by
        rw [if_neg]; rintro ⟨h1, h2⟩; exact hp (Prod.ext h1 h2)) (by simp)]
      simp only [and_self, ite_true]
      rfl
    rw [e]
    exact s
  | .cross s t => by
    have ht := tree_realisable Fr lc c Sd hne hpass herm hread t
    have : Nonempty s.wt.X := hne s
    set V := controlCWire D c with hV
    set fs := Str.frame Fr lc s with hfs
    set f := passMat (Sd.pass s) with hf
    have g := realisablePassageC_mate (hpass s)
    unfold RealisablePassageC at g
    rw [controlCWire_dual_word c, controlCWire_dual_cur c, controlCWire_dual_chart c] at g
    have ga := D.residuePalette.currentCodeMapBank_adjoint c.mirror c.edge c.left c.right c.conjugate c.compatible g
    have cup : coordinateCupColumn ∈ D.residuePalette.currentCodeMapBank (Fin.elim0 : Fin 0 → Bool)
        (Fin.append fs.word fs.dual.word) Fin.elim0 (Fin.append fs.cur fs.dual.cur) emptyPacketChart
        (orderedProductChart fs.chart fs.dual.chart) := fs.cupS_holds
    have c1 := ScaledBank.parallel (ScaledBank.of_current cup) (ScaledBank.of_current V.unit)
    have c2 := ScaledBank.assocOutputRight c1
    have c3 := ScaledBank.parallel (ScaledBank.of_current fs.unit) (ScaledBank.of_current ga)
    have c4 := ScaledBank.series (StepsSquareClassWire.cIso
      (orderedProductChart_isometry _ _ fs.iso (orderedProductChart_isometry _ _ fs.dual.iso V.iso)) _) c2 c3
    have c5 := ScaledBank.dropUnitInput c4
    have c6 := ScaledBank.parallel (ScaledBank.of_current fs.unit)
      (ScaledBank.parallel ht (ScaledBank.of_current fs.dual.unit))
    have c7 := ScaledBank.series (StepsSquareClassWire.cIso
      (orderedProductChart_isometry _ _ fs.iso (orderedProductChart_isometry _ _ V.iso fs.dual.iso)) _) c5 c6
    have hentry : ∀ x z (α ν : s.wt.X), star (Sd.pass s x z ν α) = Sd.pass s x z α ν := fun x z α ν => by
      have := congrFun (congrFun (herm s x z) α) ν
      rwa [Matrix.conjTranspose_apply] at this
    refine Eq.subst (motive := fun M => M ∈ _) ?_ c7
    ext ⟨α, τ, ν⟩ z
    simp only [treeMat, Tree.value, Matrix.of_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type, Matrix.submatrix_apply, Equiv.uniqueProd_symm_apply, Matrix.conjTranspose_apply,
      mateMat, passMat, Matrix.transpose_apply, Equiv.prodComm_apply, Prod.swap, coordinateCupColumn,
      Equiv.prodAssoc_symm_apply, id, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero,
      hentry]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _


/-- **(B6) The value of a closed tree is a box**, when the colour passes every string realisably and the listed
readouts of the side are realisable: the value of the tree applied to the vector `𝟙` of the colour wire. -/
theorem closedTree_isBox (Fr : S.Framing D) [Nonempty (Fin q)]
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    {side : Bool} {colour : Fin q ↪ Fin q ⊕ Fin q}
    (c : CheckerboardEncoderControl D.residuePalette side colour emb) (Sd : SideData S)
    (hne : ∀ s : Str S.T, Nonempty s.wt.X)
    (hpass : ∀ s : Str S.T, RealisablePassageC (controlCWire D c) (Str.frame Fr lc s) (passMat (Sd.pass s)))
    (herm : ∀ (s : Str S.T) z x, (Sd.pass s z x)ᴴ = Sd.pass s z x)
    (hread : ∀ k, readMat Sd k ∈ ScaledBank D.residuePalette (controlCWire D c).word
      (Str.frame Fr lc (.dual (.lst (Sd.str k)))).word (controlCWire D c).cur (Str.frame Fr lc (.dual (.lst (Sd.str k)))).cur
      (controlCWire D c).chart (Str.frame Fr lc (.dual (.lst (Sd.str k)))).chart) (t : Tree Sd.K S.T) :
    IsBox Fr lc (t.contour Sd) (t.closedValue Sd) := by
  have hT := tree_realisable Fr lc c Sd hne hpass herm hread t
  have ones := controlWire_ones_current D c
  have s := ScaledBank.series (StepsSquareClassWire.cIso (controlCWire D c).iso _) (ScaledBank.of_current ones) hT
  obtain ⟨e, he, h⟩ := s
  have e0 : (0 : Fin 0 → D.residuePalette.PortCurrent) = Fin.elim0 := funext fun i => i.elim0
  rw [e0] at h
  refine Or.inr ⟨e, he, ?_⟩
  convert h using 1
  ext μ u
  simp [Tree.closedValue, treeMat, Matrix.mul_apply, Matrix.smul_apply]

end SymPlGH.Paper.StepsSystemBV
