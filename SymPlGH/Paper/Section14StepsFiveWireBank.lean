module

public import SymPlGH.Paper.Section14StepsFiveWireInduced
public import SymPlGH.Problem.Native.NativeCopyPassageHalfBraid
public import SymPlGH.Problem.Marked.MarkedSelfDualProbe
public import SymPlGH.Problem.Marked.MarkedCheckerboardPacketEnds
public import SymPlGH.Problem.Marked.MarkedOperatorCup
public import SymPlGH.Problem.Marked.MarkedCofacialCoefficientCut
public import SymPlGH.Problem.Native.NativeMatrixHostProduct
public import SymPlGH.Evaluation.Odd.Record.PaletteMates
public import SymPlGH.Problem.Marked.MarkedSerialPowerRays
public import SymPlGH.Problem.SupportedCodePair
public import SymPlGH.Problem.Binary.BinaryFrameCoefficientEmbedding

@[expose] public section

attribute [local simp] Function.swap

/-!
# Wires, their duals and cups, and realisable maps, at a framed product datum

The objects of Section 13.1 at a datum `D` (a `FramedProductData`), in the form of the native placed
operators of the library (`neutralCodeMapBank`: a matrix read in two isometric charts by a placed operator
with neutral cuts, up to a nonzero scalar).

* `FramedWire D X`: a wire (Section 13.1): a string of kinds (`word`, the sides of its legs; neutral
  currents) with an isometric chart `chart` of the space `X` into the tensors at that string whose
  projection `chart chartᴴ` is realisable. A colour wire (`colourWire`) is the one-leg string of a side
  with the coordinate chart.
* `FramedWire.dualWord`, `FramedWire.dualChart`: the dual string (the legs in reverse order) and the dual
  chart `p ↦ conj chart(p ∘ rev)`, the range of the transposed projection (Section 13.1).
* `FramedWire.cupR`, `FramedWire.cupS`: the realisability of the cups `r` of `X^∨ ⊗ X` and `s` of
  `X ⊗ X^∨`, the coordinate vectors `∑_ξ e_ξ ⊗ e_ξ` (`SymPlGH.Paper.StepsDualYB.mateCup`) in the product charts.
* `FramedWire.matricesWord`, `FramedWire.matricesChart`: the wire of the matrices `X ⊗ X^∨`, a matrix
  `Z` being the vector `vec Z` (`StepsFiveWire.vec`).
* `Realisable D X Y T`: a realisable map from the wire `X` to the wire `Y`.
* `RealisablePassage D A X f`: a realisable map `A ⊗ X → X ⊗ A` (a passage of `A` through `X`).
* `FiniteAt D w`: finitely many lines of the gadgets at the boundary `w` in and out (`operatorContour w w`);
  at the five wires `A, B, X, B, A` this is `FiniteAt D (fiveRailWord …)`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsFiveWire

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator
open scoped Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

local notation "Colour" => Fin l ⊕ Fin r

/-- The coordinate cup `∑_ξ e_ξ ⊗ e_ξ`, as a column. -/
def coordCup {X : Type} [DecidableEq X] : Matrix (X × X) Unit ℂ := Matrix.of fun p _ => if p.1 = p.2 then 1 else 0

/-- **A wire** at the datum `D` (Section 13.1): a string `word` of `len` legs, with an isometric chart of
the space `X` into the tensors at the string whose projection is realisable. -/
structure FramedWire (D : FramedProductData P R) (X : Type) [Fintype X] [DecidableEq X] where
  len : ℕ
  word : Fin len → Bool
  chart : Matrix (Fin len → Colour) X ℂ
  iso : chartᴴ * chart = 1
  unit : (1 : Matrix X X ℂ) ∈ D.neutralCodeMapBank word word chart chart

variable {D : FramedProductData P R}

namespace FramedWire

variable {X : Type} [Fintype X] [DecidableEq X] (W : FramedWire D X)

/-- **The dual string**: the legs of the string in the reverse order. -/
def dualWord : Fin W.len → Bool := W.word ∘ Fin.rev

/-- **The dual chart** `p ↦ conj chart(p ∘ rev)`: the range of the transposed projection, in the dual
basis. -/
def dualChart : Matrix (Fin W.len → Colour) X ℂ := reverseDualProbeChart W.chart

/-- **The cup `r` of `X^∨ ⊗ X`** is realisable. -/
def cupR : Prop :=
  (coordCup : Matrix (X × X) Unit ℂ) ∈ D.neutralCodeMapBank (Fin.elim0 : Fin 0 → Bool)
    (Fin.append W.dualWord W.word) emptyPacketChart (orderedProductChart W.dualChart W.chart)

/-- **The cup `s` of `X ⊗ X^∨`** is realisable. -/
def cupS : Prop :=
  (coordCup : Matrix (X × X) Unit ℂ) ∈ D.neutralCodeMapBank (Fin.elim0 : Fin 0 → Bool)
    (Fin.append W.word W.dualWord) emptyPacketChart (orderedProductChart W.chart W.dualChart)

/-- The string of the wire of the matrices `X ⊗ X^∨`. -/
def matricesWord : Fin (W.len + W.len) → Bool := Fin.append W.word W.dualWord

/-- The chart of the wire of the matrices `X ⊗ X^∨`. -/
def matricesChart : Matrix (Fin (W.len + W.len) → Colour) (X × X) ℂ :=
  orderedProductChart W.chart W.dualChart

end FramedWire

/-- **A realisable map** from the wire `X` to the wire `Y`. -/
def Realisable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (V : FramedWire D X) (W : FramedWire D Y) (T : Matrix Y X ℂ) : Prop :=
  T ∈ D.neutralCodeMapBank V.word W.word V.chart W.chart

/-- **A realisable passage** of the wire `A` through the wire `X`: a realisable map
`A ⊗ X → X ⊗ A`. -/
def RealisablePassage {A X : Type} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
    (V : FramedWire D A) (W : FramedWire D X) (f : Matrix (X × A) (A × X) ℂ) : Prop :=
  f ∈ D.neutralCodeMapBank (Fin.append V.word W.word) (Fin.append W.word V.word)
    (orderedProductChart V.chart W.chart) (orderedProductChart W.chart V.chart)

/-- **A realisable map on the matrices of a wire**: realisable on the wire `X ⊗ X^∨` in and out. -/
def RealisableOnMatrices {X : Type} [Fintype X] [DecidableEq X] (W : FramedWire D X)
    (T : Matrix (X × X) (X × X) ℂ) : Prop :=
  T ∈ D.neutralCodeMapBank W.matricesWord W.matricesWord W.matricesChart W.matricesChart

/-- **Finitely many lines at a boundary `w`**, in and out. -/
def FiniteAt (D : FramedProductData P R) {n : ℕ} (w : Fin n → Bool) : Prop :=
  (ResidueBoundaryGadget.rays D.residuePalette (operatorContour w w)).Finite

/-- **The colour wire of a side**: the one-leg string of that side with the coordinate chart of the
colours `colour`, given its realisable identity (the wire of an encoder control). -/
def colourWire {I : Type} [Fintype I] [DecidableEq I] (side : Bool) (colour : I ↪ Colour)
    (unit : (1 : Matrix I I ℂ) ∈ D.neutralCodeMapBank (fun _ : Fin 1 => side) (fun _ : Fin 1 => side)
      (physicalPinChart (singleHostNumbering colour)) (physicalPinChart (singleHostNumbering colour))) :
    FramedWire D I where
  len := 1
  word := fun _ => side
  chart := physicalPinChart (singleHostNumbering colour)
  iso := physicalPinChart_isometry _
  unit := unit

section Operations

local notation "read" => D.presentation.field.complexEmbedding

/-- Recasting the cuts and the index types of a realisable map. -/
theorem bank_recast {a b c d : ℕ} {I I' J J' : Type} [Fintype I] [Fintype I'] [Fintype J]
    [Fintype J'] {u : Fin a → Bool} {v : Fin b → Bool} {u' : Fin c → Bool} {v' : Fin d → Bool}
    {A : Matrix (Fin a → Colour) I ℂ} {B : Matrix (Fin b → Colour) J ℂ}
    {A' : Matrix (Fin c → Colour) I' ℂ} {B' : Matrix (Fin d → Colour) J' ℂ}
    {T : Matrix J I ℂ} (actual : T ∈ D.neutralCodeMapBank u v A B)
    (input : c = a) (output : d = b) (uEq : u ∘ Fin.cast input = u') (vEq : v ∘ Fin.cast output = v')
    (source : I' ≃ I) (target : J' ≃ J)
    (sourceChart : A.submatrix (fun pins => pins ∘ Fin.cast input.symm) source = A')
    (targetChart : B.submatrix (fun pins => pins ∘ Fin.cast output.symm) target = B') :
    T.submatrix target source ∈ D.neutralCodeMapBank u' v' A' B' := by
  subst c d
  simp only [Fin.cast_refl, Function.comp_id] at uEq vEq sourceChart targetChart
  subst u' v'
  obtain ⟨G, g, live, table⟩ := actual
  refine ⟨G, g, live, ?_⟩
  rw [table, ← sourceChart, ← targetChart, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv _ _ _ target _, Matrix.submatrix_mul_equiv _ _ _ source _]
  rfl

/-- **Rotating a realisable map by a half turn** (Section 13.1, rotation): the transpose, between the
dual strings, in the dual charts. -/
theorem bank_dualTranspose {a b : ℕ} {I J : Type} [Fintype I] [Fintype J] {u : Fin a → Bool}
    {v : Fin b → Bool} {A : Matrix (Fin a → Colour) I ℂ} {B : Matrix (Fin b → Colour) J ℂ}
    {T : Matrix J I ℂ} (actual : T ∈ D.neutralCodeMapBank u v A B) :
    Tᵀ ∈ D.neutralCodeMapBank (v ∘ Fin.rev) (u ∘ Fin.rev) (reverseDualProbeChart B)
      (reverseDualProbeChart A) := by
  obtain ⟨G, s, live, table⟩ := actual
  refine ⟨G.dualTranspose.castWordsAndCurrents rfl rfl (by funext i; simp) (by funext i; simp), s, live, ?_⟩
  rw [table_castWordsAndCurrents]
  ext x y
  have e := G.table_dualTranspose (x ∘ Fin.rev) (y ∘ Fin.rev)
  have rr : ∀ {n : ℕ} (z : Fin n → Colour), (z ∘ Fin.rev) ∘ Fin.rev = z := fun z => by funext i; simp
  rw [rr, rr] at e
  have t := congrFun (congrFun table (y ∘ Fin.rev)) (x ∘ Fin.rev)
  simp only [Matrix.map_apply] at t ⊢
  rw [e, t]
  simp only [Matrix.smul_apply, Matrix.mul_apply, conjTranspose_apply, transpose_apply, reverseDualProbeChart,
    Matrix.of_apply, smul_eq_mul, star_star, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **Finitely many lines of the realisable operators of a wire**: finite type at the boundary of the
string, in and out, gives finitely many lines of the realisable operators on any chart of it. -/
theorem finite_bank_rays {n : ℕ} {w : Fin n → Bool} {X : Type} [Fintype X] [DecidableEq X]
    (H : Matrix (Fin n → Colour) X ℂ) (iso : Hᴴ * H = 1) (finite : FiniteAt D w) :
    (projectiveRay ℂ '' D.neutralCodeMapBank w w H H).Finite := by
  let entries : ((Fin (n + n) → Colour) → D.presentation.field.K) →ₗ[D.presentation.field.K]
      ((Fin n → Colour) × (Fin n → Colour) → D.presentation.field.K) :=
    { toFun := fun f p => f (operatorContour p.2 p.1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have reads := ResidueBoundaryGadget.finite_linearRead_rays
    (fun G : MarkedRectangularOperator D.residuePalette w w (fun _ => 0) (fun _ => 0) => G.gadget) entries finite
  have embedded := SymPlGH.finite_projectiveRays_coefficientMap D.presentation.field.complexEmbedding _ reads
  let L := (supportCongruence Hᴴ).comp (SymPlGH.matrixFromEntries : ((Fin n → Colour) × (Fin n → Colour) → ℂ) ≃ₗ[ℂ]
    Matrix (Fin n → Colour) (Fin n → Colour) ℂ).toLinearMap
  apply (SymPlGH.finite_projectiveRay_image ℂ L _ embedded).subset
  rintro _ ⟨T, ⟨G, s, live, tab⟩, rfl⟩
  refine ⟨L (D.presentation.field.complexEmbedding ∘ entries G.gadget.tensor),
    ⟨_, ⟨_, ⟨G, rfl⟩, rfl⟩, rfl⟩, ?_⟩
  have e : L (D.presentation.field.complexEmbedding ∘ entries G.gadget.tensor) = s • T := by
    have m : (SymPlGH.matrixFromEntries : ((Fin n → Colour) × (Fin n → Colour) → ℂ) ≃ₗ[ℂ] _)
        (D.presentation.field.complexEmbedding ∘ entries G.gadget.tensor) =
        G.table.map D.presentation.field.complexEmbedding := by
      ext y x; rfl
    simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe, m]
    simp only [supportCongruence, LinearMap.coe_mk, AddHom.coe_mk]
    rw [tab, conjTranspose_conjTranspose, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    simp only [Matrix.mul_one, ← Matrix.mul_assoc, iso, Matrix.one_mul]
    rw [Matrix.mul_assoc, iso, Matrix.mul_one]
  rw [e, SymPlGH.projectiveRay_smul_nonzero ℂ s live T]

/-- The dual string of two strings side by side is the two dual strings in the opposite order. -/
theorem rev_append {M : Type} {a b : ℕ} (u : Fin a → M) (v : Fin b → M) :
    (Fin.append u v ∘ Fin.rev) ∘ Fin.cast (Nat.add_comm b a) = Fin.append (v ∘ Fin.rev) (u ∘ Fin.rev) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have : (Fin.cast (Nat.add_comm b a) (Fin.castAdd a j)).rev = Fin.natAdd a j.rev := by
      apply Fin.ext; simp only [Fin.val_rev, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]; omega
    simp only [Function.comp_apply, this, Fin.append_left, Fin.append_right]
  · have : (Fin.cast (Nat.add_comm b a) (Fin.natAdd b j)).rev = Fin.castAdd b j.rev := by
      apply Fin.ext; simp only [Fin.val_rev, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]; omega
    simp only [Function.comp_apply, this, Fin.append_left, Fin.append_right]

/-- **The dual of a product chart, at the input**: a realisable map read in the dual chart of
`A ⊗ B` is read in the swapped product `B^∨ ⊗ A^∨` of the dual charts. -/
theorem bank_dual_product_input {a b c : ℕ} {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool}
    {A : Matrix (Fin a → Colour) I ℂ} {B : Matrix (Fin b → Colour) J ℂ} {E : Matrix (Fin c → Colour) K ℂ}
    {T : Matrix K (I × J) ℂ}
    (h : T ∈ D.neutralCodeMapBank (Fin.append u v ∘ Fin.rev) w (reverseDualProbeChart (orderedProductChart A B)) E) :
    T.submatrix id (Equiv.prodComm J I) ∈ D.neutralCodeMapBank (Fin.append (v ∘ Fin.rev) (u ∘ Fin.rev)) w
      (orderedProductChart (reverseDualProbeChart B) (reverseDualProbeChart A)) E :=
  bank_recast h (Nat.add_comm b a) rfl (rev_append u v) rfl (Equiv.prodComm J I) (Equiv.refl K)
    (MarkedRectangularOperator.reverseDualProbeChart_orderedProductChart A B) (by ext; rfl)

/-- **The dual of a product chart, at the output.** -/
theorem bank_dual_product_output {a b c : ℕ} {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool}
    {A : Matrix (Fin a → Colour) I ℂ} {B : Matrix (Fin b → Colour) J ℂ} {E : Matrix (Fin c → Colour) K ℂ}
    {T : Matrix (I × J) K ℂ}
    (h : T ∈ D.neutralCodeMapBank w (Fin.append u v ∘ Fin.rev) E (reverseDualProbeChart (orderedProductChart A B))) :
    T.submatrix (Equiv.prodComm J I) id ∈ D.neutralCodeMapBank w (Fin.append (v ∘ Fin.rev) (u ∘ Fin.rev))
      E (orderedProductChart (reverseDualProbeChart B) (reverseDualProbeChart A)) :=
  bank_recast h rfl (Nat.add_comm b a) rfl (rev_append u v) (Equiv.refl K) (Equiv.prodComm J I) (by ext; rfl)
    (MarkedRectangularOperator.reverseDualProbeChart_orderedProductChart A B)

end Operations

theorem oPC_entry {n m : ℕ} {A B : Type} (U : Matrix (Fin n → Colour) A ℂ) (V : Matrix (Fin m → Colour) B ℂ)
    (x : Fin n → Colour) (y : Fin m → Colour) (i : A) (j : B) :
    orderedProductChart U V (Fin.append x y) (i, j) = U x i * V y j := by
  change (U ⊗ₖ V) ((Fin.appendEquiv n m).symm (Fin.appendEquiv n m (x, y))) (i, j) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem append_zeros {M : Type} [Zero M] {a b : ℕ} (f : Fin a → M) (g : Fin b → M) (hf : ∀ i, f i = 0)
    (hg : ∀ i, g i = 0) : Fin.append f g = fun _ => 0 := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left, hf]
  · rw [Fin.append_right, hg]

namespace FramedWire

variable {X : Type} [Fintype X] [DecidableEq X] (W : FramedWire D X)

/-- **The dual wire** `X^∨`: the dual string, the dual chart; its projection is that of `X` rotated. -/
def dual : FramedWire D X where
  len := W.len
  word := W.dualWord
  chart := W.dualChart
  iso := reverseDualProbeChart_isometry W.chart W.iso
  unit := by
    have h := bank_dualTranspose W.unit
    rwa [transpose_one] at h

theorem dual_dual_word : W.dual.dualWord = W.word := by
  funext i; exact congrArg W.word (Fin.rev_rev (n := W.len) i)

theorem dual_dual_chart : W.dual.dualChart = W.chart :=
  MarkedRectangularOperator.reverseDualProbeChart_reverseDualProbeChart W.chart

/-- **The cup `s` of `X ⊗ X^∨` is realisable**: the identity of `X` with its input bent. -/
theorem cupS_holds : W.cupS := by
  obtain ⟨G, s, live, table⟩ := W.unit
  have h1 : (Fin.elim0 : Fin 0 → D.residuePalette.PortCurrent) = fun _ => 0 := funext fun i => i.elim0
  have h2 := append_zeros (fun _ : Fin W.len => (0 : D.residuePalette.PortCurrent))
    (fun i : Fin W.len => -(fun _ : Fin W.len => (0 : D.residuePalette.PortCurrent)) i.rev) (fun _ => rfl)
    (fun _ => neg_zero)
  have hw : Fin.append W.word (W.word ∘ Fin.rev) = Fin.append W.word W.dualWord := rfl
  refine ⟨G.bendInput.castWordsAndCurrents rfl hw h1 h2, s, live, ?_⟩
  rw [table_castWordsAndCurrents G.bendInput rfl hw h1 h2]
  ext z u
  have hz : z = Fin.append (fun i => z (Fin.castAdd W.len i))
      ((fun i => z (Fin.natAdd W.len i.rev)) ∘ Fin.rev) := by
    rw [show ((fun i => z (Fin.natAdd W.len i.rev)) ∘ Fin.rev) = fun i => z (Fin.natAdd W.len i) from by
      funext i; simp]
    exact (Fin.append_castAdd_natAdd).symm
  have hu : u = Fin.elim0 := funext fun i => i.elim0
  subst hu
  have t := congrFun (congrFun table (fun i => z (Fin.castAdd W.len i))) (fun i => z (Fin.natAdd W.len i.rev))
  simp only [Matrix.map_apply] at t ⊢
  rw [hz, G.table_bendInput, t]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_one, Matrix.mul_apply, conjTranspose_apply,
    Fintype.sum_prod_type, Fintype.sum_unique, coordCup, Matrix.of_apply, emptyPacketChart, star_one, mul_one,
    mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, oPC_entry, dualChart,
    reverseDualProbeChart]
  congr 1
  refine Finset.sum_congr rfl fun ξ _ => ?_
  congr 2
  congr 1
  funext i; simp


/-- **Finitely many lines of the realisable operators of a wire.** -/
theorem finite_rays (fin : FiniteAt D W.word) :
    (projectiveRay ℂ '' D.neutralCodeMapBank W.word W.word W.chart W.chart).Finite :=
  finite_bank_rays W.chart W.iso fin

/-- **The cup `r` of `X^∨ ⊗ X` is realisable**: the cup `s` of the dual wire. -/
theorem cupR_holds : W.cupR := by
  have h := W.dual.cupS_holds
  unfold cupS at h
  rw [dual_dual_word, dual_dual_chart] at h
  exact h

end FramedWire

/-- **The conjugate of a realisable map** is realisable between the dual wires (the mirror image). -/
theorem realisable_conj {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {V : FramedWire D X} {W : FramedWire D Y} {T : Matrix Y X ℂ}
    (mirror : MarkedMirrorPlacement D.residuePalette)
    (edges : ∀ x y, D.presentation.field.complexEmbedding (D.presentation.block x y ^ (mirror.period - 1)) =
      star (D.presentation.field.complexEmbedding (D.presentation.block x y)))
    (left : ∀ m x, D.presentation.field.complexEmbedding (D.presentation.leftFields.get (mirror.leftLabel m) x) =
      star (D.presentation.field.complexEmbedding (D.presentation.leftFields.get m x)))
    (right : ∀ m y, D.presentation.field.complexEmbedding (D.presentation.rightFields.get (mirror.rightLabel m) y) =
      star (D.presentation.field.complexEmbedding (D.presentation.rightFields.get m y)))
    (h : Realisable V W T) : Realisable V.dual W.dual (T.map star) := by
  have a := D.neutralCodeMapBank_adjoint mirror edges left right h
  have b := bank_dualTranspose a
  have e : (Tᴴ)ᵀ = T.map star := by ext i j; simp [conjTranspose_apply]
  rw [e] at b
  exact b



/-- **The caps of a wire are realisable**: the adjoints of the cups `s` and `r`. -/
theorem FramedWire.caps_hold {X : Type} [Fintype X] [DecidableEq X] (W : FramedWire D X)
    (mirror : MarkedMirrorPlacement D.residuePalette)
    (edges : ∀ x y, D.presentation.field.complexEmbedding (D.presentation.block x y ^ (mirror.period - 1)) =
      star (D.presentation.field.complexEmbedding (D.presentation.block x y)))
    (left : ∀ m x, D.presentation.field.complexEmbedding (D.presentation.leftFields.get (mirror.leftLabel m) x) =
      star (D.presentation.field.complexEmbedding (D.presentation.leftFields.get m x)))
    (right : ∀ m y, D.presentation.field.complexEmbedding (D.presentation.rightFields.get (mirror.rightLabel m) y) =
      star (D.presentation.field.complexEmbedding (D.presentation.rightFields.get m y))) :
    (coordCup : Matrix (X × X) Unit ℂ)ᴴ ∈ D.neutralCodeMapBank (Fin.append W.word W.dualWord)
      (Fin.elim0 : Fin 0 → Bool) (orderedProductChart W.chart W.dualChart) emptyPacketChart ∧
    (coordCup : Matrix (X × X) Unit ℂ)ᴴ ∈ D.neutralCodeMapBank (Fin.append W.dualWord W.word)
      (Fin.elim0 : Fin 0 → Bool) (orderedProductChart W.dualChart W.chart) emptyPacketChart :=
  ⟨D.neutralCodeMapBank_adjoint mirror edges left right W.cupS_holds,
    D.neutralCodeMapBank_adjoint mirror edges left right W.cupR_holds⟩

end SymPlGH.Paper.StepsFiveWire
