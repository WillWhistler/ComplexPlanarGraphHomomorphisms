module

public import SymPlGH.Paper.Section13PrintedBRigidity
public import SymPlGH.Paper.Section14StepsFiveWireBank
public import SymPlGH.Core.CofacialCoefficientDiagonals
public import SymPlGH.Core.MixedProbeProjectedPoint
public import SymPlGH.Problem.Marked.MarkedSupportedSerialPowers

@[expose] public section

attribute [local simp] Function.swap

/-!
# Rigidity for realisable passages between framed label wires (Lemma 13.12)

At a framed product datum, let `A` and `B` be framed wires whose copying tensors and vectors `𝟙` are realisable, and
suppose finitely many rays at four legs of `A`, two in and two out. Two realisable unitaries `A ⊗ B → B ⊗ A` that
carry both vectors `𝟙` across and agree at one vector `e_{α(b)} ⊗ e_b` for each label `b` of `B` are equal
(`bank_eq_of_anchors`): the residual `Y^* X` is the identity on its diagonal by the finiteness of the rays of its
cup sandwich, hence the identity.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsBankRigidity

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator
  SymPlGH.TwoSorted.LabelWireRigidity SymPlGH.Paper.StepsFiveWire
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {D : FramedProductData P R}

local notation "Colour" => Fin l ⊕ Fin r
local notation "read" => D.presentation.field.complexEmbedding

theorem bank_finite {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {word : Fin n → Bool}
    {J : Matrix (Fin n → Colour) I ℂ} (iso : Jᴴ * J = 1) {M : Matrix I I ℂ}
    (actual : M ∈ D.neutralCodeMapBank word word J J)
    (finite : (ResidueBoundaryGadget.rays D.residuePalette (operatorContour word word)).Finite) :
    (Set.range fun k : ℕ => projectiveRay ℂ (M ^ (k + 1))).Finite := by
  obtain ⟨G, s, live, rd⟩ := actual
  exact G.finite_serialPowerRays_of_supportedRead read J iso M s live rd finite

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem flip_left {X : Matrix (B × A) (A × B) ℂ} (units : ProbeExchangeUnits X) (w : B → ℂ) :
    X *ᵥ (fun p => w p.2) = fun p => w p.1 := by
  have unit (j : A) : (∑ i, passageBlock X j i) = 1 := by
    ext y x
    simpa only [Matrix.sum_apply, passageBlock, Matrix.one_apply] using units.first y j x
  simpa only [one_mul, mul_one] using probePassage_flip_uniformUnit X unit w

theorem flip_right {X : Matrix (B × A) (A × B) ℂ} (units : ProbeExchangeUnits X) (w : A → ℂ) :
    X *ᵥ (fun p => w p.1) = fun p => w p.2 := by
  have unit (j i : A) : passageBlock X j i *ᵥ (fun _ : B => (1 : ℂ)) =
      if j = i then (fun _ : B => (1 : ℂ)) else 0 := by
    funext y
    have entry := units.second y j i
    by_cases same : j = i <;> simpa [Matrix.mulVec, dotProduct, passageBlock, same] using entry
  simpa only [one_mul, mul_one] using probePassage_flip_point X (fun _ : B => (1 : ℂ)) unit w

theorem residual_units {X Y : Matrix (B × A) (A × B) ℂ} (xu : ProbeExchangeUnits X) (yu : ProbeExchangeUnits Y)
    (yIso : Yᴴ * Y = 1) :
    (∀ x y z, (∑ i : A, (Yᴴ * X) (x,y) (i,z)) = if y = z then 1 else 0) ∧
    (∀ x y z, (∑ j : B, (Yᴴ * X) (x,y) (z,j)) = if x = z then 1 else 0) := by
  have first (w : B → ℂ) : (Yᴴ * X) *ᵥ (fun p => w p.2) = fun p => w p.2 := by
    rw [← Matrix.mulVec_mulVec, flip_left xu, ← flip_left yu w, Matrix.mulVec_mulVec, yIso, Matrix.one_mulVec]
  have last (w : A → ℂ) : (Yᴴ * X) *ᵥ (fun p => w p.1) = fun p => w p.1 := by
    rw [← Matrix.mulVec_mulVec, flip_right xu, ← flip_right yu w, Matrix.mulVec_mulVec, yIso, Matrix.one_mulVec]
  constructor
  · intro x y z
    have h := congrFun (first (Pi.single z 1)) (x,y)
    simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Pi.single_apply, mul_ite] using h
  · intro x y z
    have h := congrFun (last (Pi.single z 1)) (x,y)
    change (∑ p : A × B, (Yᴴ * X) (x,y) p * (Pi.single z 1 : A → ℂ) p.1) = _ at h
    simp only [Fintype.sum_prod_type, Pi.single_apply, mul_ite, mul_one, mul_zero] at h
    rw [Finset.sum_eq_single z] at h
    · simpa only [ite_true] using h
    · intro i _ off
      simp [off]
    · simp

/-- **Lemma 13.12 for realisable passages**: two realisable unitaries of `A` through `B` that carry both
vectors `𝟙` across and agree at `e_{α(b)} ⊗ e_b` for every label `b` of `B` are equal. -/
theorem bank_eq_of_anchors [Nonempty A] [Nonempty B] (Va : FramedWire D A) (Vb : FramedWire D B)
    (mirror : MarkedMirrorPlacement D.residuePalette)
    (edges : ∀ x y, read (D.presentation.block x y ^ (mirror.period - 1)) = star (read (D.presentation.block x y)))
    (left : ∀ m x, read (D.presentation.leftFields.get (mirror.leftLabel m) x) =
      star (read (D.presentation.leftFields.get m x)))
    (right : ∀ m y, read (D.presentation.rightFields.get (mirror.rightLabel m) y) =
      star (read (D.presentation.rightFields.get m y)))
    (copyA : coordinateCopy (C := A) ∈ D.neutralCodeMapBank Va.word (Fin.append Va.word Va.word) Va.chart
      (orderedProductChart Va.chart Va.chart))
    (onesA : onesColumn A ∈ D.neutralCodeMapBank (Fin.elim0 : Fin 0 → Bool) Va.word emptyPacketChart Va.chart)
    (copyB : coordinateCopy (C := B) ∈ D.neutralCodeMapBank Vb.word (Fin.append Vb.word Vb.word) Vb.chart
      (orderedProductChart Vb.chart Vb.chart))
    (onesB : onesColumn B ∈ D.neutralCodeMapBank (Fin.elim0 : Fin 0 → Bool) Vb.word emptyPacketChart Vb.chart)
    (finite : (ResidueBoundaryGadget.rays D.residuePalette
      (operatorContour (Fin.append Va.word Va.word) (Fin.append Va.word Va.word))).Finite)
    {X Y : Matrix (B × A) (A × B) ℂ} (xMem : RealisablePassage Va Vb X) (yMem : RealisablePassage Va Vb Y)
    (xIso : Xᴴ * X = 1) (yIso : Yᴴ * Y = 1) (yCoiso : Y * Yᴴ = 1)
    (xu : ProbeExchangeUnits X) (yu : ProbeExchangeUnits Y)
    (anchor : B → A) (agree : ∀ b₀, X *ᵥ Pi.single (anchor b₀, b₀) 1 = Y *ᵥ Pi.single (anchor b₀, b₀) 1) :
    X = Y := by
  set J := Va.chart
  set K := Vb.chart
  set u := Va.word
  set v := Vb.word
  let T := Yᴴ * X
  let JK := orderedProductChart J K
  let KJ := orderedProductChart K J
  have jIso : Jᴴ * J = 1 := Va.iso
  have kIso : Kᴴ * K = 1 := Vb.iso
  have adj := fun {a b : ℕ} {I J' : Type} [Fintype I] [Fintype J'] {u' : Fin a → Bool} {v' : Fin b → Bool}
    {A' : Matrix (Fin a → Colour) I ℂ} {B' : Matrix (Fin b → Colour) J' ℂ} {M : Matrix J' I ℂ}
    (h : M ∈ D.neutralCodeMapBank u' v' A' B') => D.neutralCodeMapBank_adjoint mirror edges left right h
  have jjIso := orderedProductChart_isometry J J jIso jIso
  have kkIso := orderedProductChart_isometry K K kIso kIso
  have jkIso : JKᴴ * JK = 1 := orderedProductChart_isometry J K jIso kIso
  have kjIso : KJᴴ * KJ = 1 := orderedProductChart_isometry K J kIso jIso
  have tMem : T ∈ D.neutralCodeMapBank (Fin.append u v) (Fin.append u v) JK JK :=
    D.neutralCodeMapBank_series (by convert kjIso using 1; ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]) xMem (adj yMem)
  have cupA : (coordinateCupColumn : Matrix (A × A) Unit ℂ) ∈
      D.neutralCodeMapBank (Fin.elim0 : Fin 0 → Bool) (Fin.append u u) emptyPacketChart
        (orderedProductChart J J) := by
    have h := D.neutralCodeMapBank_series (by convert jIso using 1; ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]) onesA copyA
    rwa [copy_mul_ones] at h
  have cupB : (coordinateCupColumn : Matrix (B × B) Unit ℂ) ∈
      D.neutralCodeMapBank (Fin.elim0 : Fin 0 → Bool) (Fin.append v v) emptyPacketChart
        (orderedProductChart K K) := by
    have h := D.neutralCodeMapBank_series (by convert kIso using 1; ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]) onesB copyB
    rwa [copy_mul_ones] at h
  have wireA : (1 : Matrix A A ℂ) ∈ D.neutralCodeMapBank u u J J := by
    have h := D.neutralCodeMapBank_series (by convert jjIso using 1; ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]) copyA (adj copyA)
    rwa [copy_adjoint_mul_copy] at h
  have wireB : (1 : Matrix B B ℂ) ∈ D.neutralCodeMapBank v v K K := by
    have h := D.neutralCodeMapBank_series (by convert kkIso using 1; ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]) copyB (adj copyB)
    rwa [copy_adjoint_mul_copy] at h
  have capB := adj cupB
  have s1 := bank_recast (D.neutralCodeMapBank_parallel cupA wireB) (Nat.zero_add _).symm
    (Nat.add_assoc _ _ _).symm (append_elim0_left v) (append_assoc_cast u u v)
    (Equiv.uniqueProd B Unit).symm (Equiv.prodAssoc A A B).symm (chart_append_emptyLeft K)
    (orderedProductChart_assocRight J J K)
  have s2 := D.neutralCodeMapBank_parallel s1 wireB
  have mid := D.neutralCodeMapBank_parallel (D.neutralCodeMapBank_parallel wireA tMem) wireB
  have i3 := orderedProductChart_isometry _ K (orderedProductChart_isometry J _ jIso jkIso) kIso
  have s3 := D.neutralCodeMapBank_series (by convert i3 using 1; ext i j; by_cases h : i = j <;>
    simp [Matrix.one_apply, h]) s2 mid
  have s3' := bank_recast s3 rfl (Nat.add_assoc _ (_ + _) _).symm rfl
    (append_assoc_cast u (Fin.append u v) v) (Equiv.refl _) (Equiv.prodAssoc A (A × B) B).symm
    (by ext x i; rfl) (orderedProductChart_assocRight J JK K)
  have y1 := bank_recast (D.neutralCodeMapBank_parallel wireA capB) (Nat.add_assoc _ _ _) rfl
    (append_assoc_cast' u v v) (append_elim0_right u) (Equiv.prodAssoc A B B)
    (Equiv.prodUnique A Unit).symm (orderedProductChart_assocLeft J K K) (chart_append_emptyRight J)
  have fin := D.neutralCodeMapBank_parallel wireA y1
  have vMem : cupSandwich T ∈ D.neutralCodeMapBank (Fin.append v v) (Fin.append u u)
      (orderedProductChart K K) (orderedProductChart J J) :=
    D.neutralCodeMapBank_series (by
      convert orderedProductChart_isometry J _ jIso (orderedProductChart_isometry JK K jkIso kIso) using 1
      ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]) s3' fin
  let V := cupSandwich T
  let δ := coordinateCopy (C := A)
  have gram : V * Vᴴ ∈ D.neutralCodeMapBank (Fin.append u u) (Fin.append u u)
      (orderedProductChart J J) (orderedProductChart J J) := D.neutralCodeMapBank_series (by convert kkIso using 1; ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]) (adj vMem) vMem
  have proj : δ * δᴴ ∈ D.neutralCodeMapBank (Fin.append u u) (Fin.append u u)
      (orderedProductChart J J) (orderedProductChart J J) := D.neutralCodeMapBank_series (by convert jIso using 1; ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]) (adj copyA) copyA
  have sandwich : V * Vᴴ * (δ * δᴴ) * (V * Vᴴ) ∈ D.neutralCodeMapBank (Fin.append u u) (Fin.append u u)
      (orderedProductChart J J) (orderedProductChart J J) := by
    have h := D.neutralCodeMapBank_series (by convert jjIso using 1; ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]) (D.neutralCodeMapBank_series (by convert jjIso using 1; ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]) gram proj) gram
    rwa [← Matrix.mul_assoc] at h
  have finiteGram := bank_finite jjIso gram finite
  have finiteCopy := bank_finite jjIso sandwich finite
  have units := residual_units xu yu yIso
  have idSpan : ∃ w, V *ᵥ w = fun p => if p.1 = p.2 then 1 else 0 := by
    let b₀ := Classical.choice ‹Nonempty B›
    refine ⟨fun p => if p.2 = b₀ then 1 else 0, ?_⟩
    funext ⟨x,y⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, V,
      cupSandwich_apply]
    rw [Finset.sum_comm, Finset.sum_eq_single b₀]
    · simpa [eq_comm] using units.2 y b₀ x
    · intro j _ off
      simp [off]
    · simp
  have rows (k : B × B) (i j : A) : (∑ a, V (a,i) k) = ∑ a, V (a,j) k := by
    obtain ⟨k₁, k₂⟩ := k
    simp only [V, cupSandwich_apply]
    exact (units.1 i k₂ k₁).trans (units.1 j k₂ k₁).symm
  have diag := cofacialCoefficient_diagonal_constant V idSpan rows finiteGram finiteCopy
  have tIso : Tᴴ * T = 1 := by
    change (Yᴴ * X)ᴴ * (Yᴴ * X) = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc Xᴴ,
      ← Matrix.mul_assoc Y, yCoiso, Matrix.one_mul, xIso]
  have fixed (b₀ : B) : T (anchor b₀,b₀) (anchor b₀,b₀) = 1 := by
    have h : T *ᵥ Pi.single (anchor b₀,b₀) 1 = Pi.single (anchor b₀,b₀) 1 := by
      change (Yᴴ * X) *ᵥ _ = _
      rw [← Matrix.mulVec_mulVec, agree b₀, Matrix.mulVec_mulVec, yIso, Matrix.one_mulVec]
    rw [Matrix.mulVec_single] at h
    simpa using congrFun h (anchor b₀,b₀)
  have one : T = 1 := eq_one_of_isometry_of_diagonal_one T tIso (fun p => by
    rcases p with ⟨a₀,b₀⟩
    have h := diag (b₀,b₀) a₀ (anchor b₀)
    simp only [V, cupSandwich_apply] at h
    exact h.trans (fixed b₀))
  have h := congrArg (Y * ·) one
  change Y * (Yᴴ * X) = Y * 1 at h
  rwa [← Matrix.mul_assoc Y, yCoiso, Matrix.one_mul, Matrix.mul_one] at h

end SymPlGH.Paper.StepsBankRigidity
