module

public import SymPlGH.Problem.CurrentFiveRailReturn
public import SymPlGH.Problem.Native.NativeFiveRailBraid
public import SymPlGH.Problem.Native.NativeFiveRailControl
public import SymPlGH.Problem.Native.NativeFiveRailSwitch
public import SymPlGH.Paper.Section14StepsCarriedRealisableC
public import SymPlGH.Paper.Section14StepsCrossingSquares

/-!
# Finite type at the five wires of a carried passage (Lemma 14.24, Step D)

Step D of Lemma 14.24 forms the carried passage `S^X` of a passage `S` of a label wire `A` through a label wire
`B`, for passages `f`, `g` of `A` and `B` through a wire `X`. Its hypothesis is finite type of the datum at the five
wires `B, A, X ⊗ X^∨, A, B`: the positive powers of the five-wire return of `S^*` with the passages of `B` and `A`
through the matrices of `X` lie on finitely many lines (`CarriedPassage.CarriedFinite`). This file derives it from
finite type at that boundary when the passages are realisable (`carriedFinite_of_realisable`), for a wire `X` with
charged legs (the range of the squares) as well as for one with neutral legs.

A map is realisable *up to a scalar* at prescribed currents (`ScaledBank`) when a nonzero complex multiple of it is
realisable at these currents. These maps are closed under series, parallel and adjoint and under the recasts of the
cuts, every realisable map at the currents `0` with neutral cuts is one, and the powers of such a map on a fixed
boundary lie on finitely many lines at finite type of that boundary. The copying tensor of a label wire need not be
realisable at the currents `0` with a scalar in the field (the wire of the square classes carries the factor
`t^{-1/2}` of its basis vectors), but it is realisable up to a complex scalar, and that suffices for the return.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.LabelWiresFiveWires

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Paper.StepsFiveWire
  SymPlGH.Paper.CarriedPassage
open scoped Kronecker

section Scaled

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

local notation "read" => P.field.complexEmbedding

/-- **Realisable up to a scalar** at prescribed currents: a nonzero complex multiple is realisable. -/
def ScaledBank {a b : ℕ} {I J : Type} [Fintype I] [Fintype J] (u : Fin a → Bool) (v : Fin b → Bool)
    (p : Fin a → R.PortCurrent) (q : Fin b → R.PortCurrent) (A : Matrix (Fin a → Fin l ⊕ Fin r) I ℂ)
    (B : Matrix (Fin b → Fin l ⊕ Fin r) J ℂ) : Set (Matrix J I ℂ) :=
  {M | ∃ c : ℂ, c ≠ 0 ∧ c • M ∈ R.currentCodeMapBank u v p q A B}

variable {R}
variable {a b c d : ℕ} {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool} {x : Fin d → Bool}
  {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent} {s : Fin c → R.PortCurrent} {t : Fin d → R.PortCurrent}
  {A : Matrix (Fin a → Fin l ⊕ Fin r) I ℂ} {B : Matrix (Fin b → Fin l ⊕ Fin r) J ℂ} {C : Matrix (Fin c → Fin l ⊕ Fin r) K ℂ}
  {E : Matrix (Fin d → Fin l ⊕ Fin r) L ℂ}

theorem ScaledBank.of_current {M : Matrix J I ℂ} (h : M ∈ R.currentCodeMapBank u v p q A B) :
    M ∈ ScaledBank R u v p q A B :=
  ⟨1, one_ne_zero, by rw [one_smul]; exact h⟩

theorem ScaledBank.smul {M : Matrix J I ℂ} (h : M ∈ ScaledBank R u v p q A B) {k : ℂ} (hk : k ≠ 0) :
    k • M ∈ ScaledBank R u v p q A B := by
  obtain ⟨e, he, hm⟩ := h
  refine ⟨e * k⁻¹, mul_ne_zero he (inv_ne_zero hk), ?_⟩
  rw [smul_smul, mul_assoc, inv_mul_cancel₀ hk, mul_one]
  exact hm

theorem ScaledBank.of_smul {M : Matrix J I ℂ} {k : ℂ} (hk : k ≠ 0) (h : k • M ∈ ScaledBank R u v p q A B) :
    M ∈ ScaledBank R u v p q A B := by
  have := ScaledBank.smul h (inv_ne_zero hk)
  rwa [smul_smul, inv_mul_cancel₀ hk, one_smul] at this

theorem ScaledBank.series [DecidableEq J] (iso : Bᴴ * B = 1) {M : Matrix J I ℂ} {N : Matrix K J ℂ}
    (first : M ∈ ScaledBank R u v p q A B) (next : N ∈ ScaledBank R v w q s B C) :
    N * M ∈ ScaledBank R u w p s A C := by
  obtain ⟨e, he, hM⟩ := first
  obtain ⟨f, hf, hN⟩ := next
  refine ⟨f * e, mul_ne_zero hf he, ?_⟩
  have h := R.currentCodeMapBank_series (by convert iso) hM hN
  rwa [Matrix.smul_mul, Matrix.mul_smul, smul_smul] at h

theorem ScaledBank.parallel {M : Matrix J I ℂ} {N : Matrix L K ℂ}
    (first : M ∈ ScaledBank R u v p q A B) (second : N ∈ ScaledBank R w x s t C E) :
    M ⊗ₖ N ∈ ScaledBank R (Fin.append u w) (Fin.append v x) (Fin.append p s) (Fin.append q t)
      (orderedProductChart A C) (orderedProductChart B E) := by
  obtain ⟨e, he, hM⟩ := first
  obtain ⟨f, hf, hN⟩ := second
  refine ⟨e * f, mul_ne_zero he hf, ?_⟩
  have h := R.currentCodeMapBank_parallel hM hN
  rwa [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul] at h

theorem ScaledBank.adjoint (mirror : MarkedMirrorPlacement R)
    (edge : ∀ i j, read (P.block i j ^ (mirror.period-1)) = star (read (P.block i j)))
    (left : ∀ m i, read (P.leftFields.get (mirror.leftLabel m) i) = star (read (P.leftFields.get m i)))
    (right : ∀ m j, read (P.rightFields.get (mirror.rightLabel m) j) = star (read (P.rightFields.get m j)))
    (conj : P.field.K →+* P.field.K) (compatible : ∀ z, read (conj z) = star (read z))
    {M : Matrix J I ℂ} (h : M ∈ ScaledBank R u v p q A B) : Mᴴ ∈ ScaledBank R v u q p B A := by
  obtain ⟨e, he, hM⟩ := h
  refine ⟨star e, star_ne_zero.mpr he, ?_⟩
  have h := R.currentCodeMapBank_adjoint mirror edge left right conj compatible hM
  rwa [Matrix.conjTranspose_smul] at h

theorem ScaledBank.recastCuts {a' b' : ℕ} {I' J' : Type} [Fintype I'] [Fintype J']
    {u' : Fin a' → Bool} {v' : Fin b' → Bool} {p' : Fin a' → R.PortCurrent} {q' : Fin b' → R.PortCurrent}
    {A' : Matrix (Fin a' → Fin l ⊕ Fin r) I' ℂ} {B' : Matrix (Fin b' → Fin l ⊕ Fin r) J' ℂ}
    {T : Matrix J I ℂ} (actual : T ∈ ScaledBank R u v p q A B)
    (input : a' = a) (output : b' = b) (uEq : u ∘ Fin.cast input = u') (vEq : v ∘ Fin.cast output = v')
    (pEq : p ∘ Fin.cast input = p') (qEq : q ∘ Fin.cast output = q')
    (source : I' ≃ I) (target : J' ≃ J)
    (sourceChart : A.submatrix (fun pins => pins ∘ Fin.cast input.symm) source = A')
    (targetChart : B.submatrix (fun pins => pins ∘ Fin.cast output.symm) target = B') :
    T.submatrix target source ∈ ScaledBank R u' v' p' q' A' B' := by
  obtain ⟨e, he, hT⟩ := actual
  refine ⟨e, he, ?_⟩
  have h := R.currentCodeMapBank_recastCuts hT input output uEq vEq pEq qEq source target sourceChart targetChart
  rwa [Matrix.submatrix_smul] at h

theorem ScaledBank.assocInputRight {a' b' c' n' : ℕ} {I' J' K' E' : Type} [Fintype I'] [Fintype J'] [Fintype K']
    [Fintype E'] {u' : Fin a' → Bool} {v' : Fin b' → Bool} {w' : Fin c' → Bool} {word : Fin n' → Bool}
    {p' : Fin a' → R.PortCurrent} {q' : Fin b' → R.PortCurrent} {s' : Fin c' → R.PortCurrent}
    {t' : Fin n' → R.PortCurrent} {A' : Matrix (Fin a' → Fin l ⊕ Fin r) I' ℂ} {B' : Matrix (Fin b' → Fin l ⊕ Fin r) J' ℂ}
    {C' : Matrix (Fin c' → Fin l ⊕ Fin r) K' ℂ} {F : Matrix (Fin n' → Fin l ⊕ Fin r) E' ℂ} {T : Matrix E' ((I' × J') × K') ℂ}
    (h : T ∈ ScaledBank R (Fin.append (Fin.append u' v') w') word (Fin.append (Fin.append p' q') s') t'
      (orderedProductChart (orderedProductChart A' B') C') F) :
    T.submatrix id (Equiv.prodAssoc I' J' K').symm ∈ ScaledBank R (Fin.append u' (Fin.append v' w')) word
      (Fin.append p' (Fin.append q' s')) t' (orderedProductChart A' (orderedProductChart B' C')) F := by
  obtain ⟨e, he, hT⟩ := h
  refine ⟨e, he, ?_⟩
  have h := R.currentCodeMapBank_assocInputRight hT
  rwa [Matrix.submatrix_smul] at h

theorem ScaledBank.assocOutputRight {a' b' c' n' : ℕ} {I' J' K' E' : Type} [Fintype I'] [Fintype J'] [Fintype K']
    [Fintype E'] {u' : Fin a' → Bool} {v' : Fin b' → Bool} {w' : Fin c' → Bool} {word : Fin n' → Bool}
    {p' : Fin a' → R.PortCurrent} {q' : Fin b' → R.PortCurrent} {s' : Fin c' → R.PortCurrent}
    {t' : Fin n' → R.PortCurrent} {A' : Matrix (Fin a' → Fin l ⊕ Fin r) I' ℂ} {B' : Matrix (Fin b' → Fin l ⊕ Fin r) J' ℂ}
    {C' : Matrix (Fin c' → Fin l ⊕ Fin r) K' ℂ} {F : Matrix (Fin n' → Fin l ⊕ Fin r) E' ℂ} {T : Matrix ((I' × J') × K') E' ℂ}
    (h : T ∈ ScaledBank R word (Fin.append (Fin.append u' v') w') t' (Fin.append (Fin.append p' q') s') F
      (orderedProductChart (orderedProductChart A' B') C')) :
    T.submatrix (Equiv.prodAssoc I' J' K').symm id ∈ ScaledBank R word (Fin.append u' (Fin.append v' w')) t'
      (Fin.append p' (Fin.append q' s')) F (orderedProductChart A' (orderedProductChart B' C')) := by
  obtain ⟨e, he, hT⟩ := h
  refine ⟨e, he, ?_⟩
  have h := R.currentCodeMapBank_assocOutputRight hT
  rwa [Matrix.submatrix_smul] at h

theorem ScaledBank.assocBothLeft {a' b' c' : ℕ} {I' J' K' : Type} [Fintype I'] [Fintype J'] [Fintype K']
    {u' : Fin a' → Bool} {v' : Fin b' → Bool} {w' : Fin c' → Bool}
    {p' : Fin a' → R.PortCurrent} {q' : Fin b' → R.PortCurrent} {s' : Fin c' → R.PortCurrent}
    {A' : Matrix (Fin a' → Fin l ⊕ Fin r) I' ℂ} {B' : Matrix (Fin b' → Fin l ⊕ Fin r) J' ℂ}
    {C' : Matrix (Fin c' → Fin l ⊕ Fin r) K' ℂ} {T : Matrix (I' × (J' × K')) (I' × (J' × K')) ℂ}
    (h : T ∈ ScaledBank R (Fin.append u' (Fin.append v' w')) (Fin.append u' (Fin.append v' w'))
      (Fin.append p' (Fin.append q' s')) (Fin.append p' (Fin.append q' s'))
      (orderedProductChart A' (orderedProductChart B' C')) (orderedProductChart A' (orderedProductChart B' C'))) :
    T.submatrix (Equiv.prodAssoc I' J' K') (Equiv.prodAssoc I' J' K') ∈
      ScaledBank R (Fin.append (Fin.append u' v') w') (Fin.append (Fin.append u' v') w')
        (Fin.append (Fin.append p' q') s') (Fin.append (Fin.append p' q') s')
        (orderedProductChart (orderedProductChart A' B') C') (orderedProductChart (orderedProductChart A' B') C') := by
  obtain ⟨e, he, hT⟩ := h
  refine ⟨e, he, ?_⟩
  have h := R.currentCodeMapBank_assocBothLeft hT
  rwa [Matrix.submatrix_smul] at h

theorem ScaledBank.assocOutputLeft {a' b' c' n' : ℕ} {I' J' K' E' : Type} [Fintype I'] [Fintype J'] [Fintype K']
    [Fintype E'] {u' : Fin a' → Bool} {v' : Fin b' → Bool} {w' : Fin c' → Bool} {word : Fin n' → Bool}
    {p' : Fin a' → R.PortCurrent} {q' : Fin b' → R.PortCurrent} {s' : Fin c' → R.PortCurrent}
    {t' : Fin n' → R.PortCurrent} {A' : Matrix (Fin a' → Fin l ⊕ Fin r) I' ℂ} {B' : Matrix (Fin b' → Fin l ⊕ Fin r) J' ℂ}
    {C' : Matrix (Fin c' → Fin l ⊕ Fin r) K' ℂ} {F : Matrix (Fin n' → Fin l ⊕ Fin r) E' ℂ}
    {T : Matrix (I' × (J' × K')) E' ℂ}
    (h : T ∈ ScaledBank R word (Fin.append u' (Fin.append v' w')) t' (Fin.append p' (Fin.append q' s')) F
      (orderedProductChart A' (orderedProductChart B' C'))) :
    T.submatrix (Equiv.prodAssoc I' J' K') id ∈ ScaledBank R word (Fin.append (Fin.append u' v') w') t'
      (Fin.append (Fin.append p' q') s') F (orderedProductChart (orderedProductChart A' B') C') := by
  obtain ⟨e, he, hT⟩ := h
  refine ⟨e, he, ?_⟩
  have h := R.currentCodeMapBank_assocOutputLeft hT
  rwa [Matrix.submatrix_smul] at h

/-- **The powers of a map realisable up to a scalar lie on finitely many lines** at finite type of its boundary. -/
theorem ScaledBank.finite_powerRays [DecidableEq I] {n : ℕ} {word : Fin n → Bool} {cur : Fin n → R.PortCurrent}
    {H : Matrix (Fin n → Fin l ⊕ Fin r) I ℂ} (iso : Hᴴ * H = 1) {M : Matrix I I ℂ}
    (h : M ∈ ScaledBank R word word cur cur H H)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour word word)).Finite) :
    (Set.range fun k : ℕ => projectiveRay ℂ (M ^ (k + 1))).Finite := by
  obtain ⟨e, he, G, z, hz, tab⟩ := h
  refine G.finite_serialPowerRays_of_supportedRead read H (by convert iso) M (read z * e)
    (mul_ne_zero ((map_ne_zero read).mpr hz) he) ?_ finite
  rw [tab, Matrix.mul_smul, Matrix.smul_mul, smul_smul]

end Scaled

section Neutral

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)


/-- **A realisable map with neutral cuts is realisable up to a scalar at the currents `0`.** -/
theorem scaledBank_of_neutral {a b : ℕ} {I J : Type} [Fintype I] [Fintype J] {u : Fin a → Bool}
    {v : Fin b → Bool} {A : Matrix (Fin a → Fin l ⊕ Fin r) I ℂ} {B : Matrix (Fin b → Fin l ⊕ Fin r) J ℂ} {M : Matrix J I ℂ}
    (h : M ∈ D.neutralCodeMapBank u v A B) : M ∈ ScaledBank D.residuePalette u v 0 0 A B := by
  obtain ⟨G, e, he, tab⟩ := h
  refine ⟨e, he, G, 1, one_ne_zero, ?_⟩
  rw [map_one, one_smul, Matrix.mul_smul, Matrix.smul_mul]
  exact tab

end Neutral

section LabelDual

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {D : FramedProductData P R}

local notation "read" => D.presentation.field.complexEmbedding

variable {A X : Type} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]

theorem labelEmptyChart_iso :
    (emptyPacketChart : Matrix (Fin 0 → Fin l ⊕ Fin r) Unit ℂ)ᴴ *
      (emptyPacketChart : Matrix (Fin 0 → Fin l ⊕ Fin r) Unit ℂ) = 1 := by
  ext u v
  simp [emptyPacketChart, Matrix.mul_apply]

theorem coordCup_eq_copy_ones : (coordCup : Matrix (A × A) Unit ℂ) =
    coordinateCopy (C := A) * Matrix.of (fun (_ : A) (_ : Unit) => (1 : ℂ)) := by
  ext ⟨a, b⟩ u
  rw [Matrix.mul_apply, Finset.sum_eq_single a (fun x _ hx => by simp [coordinateCopy, Prod.ext_iff, Ne.symm hx])
    (by simp)]
  by_cases h : a = b <;> simp [coordCup, coordinateCopy, h, Ne.symm]

theorem traceFirst_cup_cupAdj : traceFirstFactor ((coordCup : Matrix (A × A) Unit ℂ) * (coordCup)ᴴ) =
    (1 : Matrix A A ℂ) := by
  ext a ξ
  simp [traceFirstFactor, coordCup, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]

/-- **The cup of a label wire** `∑_a e_a ⊗ e_a = cp 𝟙` is realisable. -/
theorem label_cup (V : FramedWire D A)
    (copy : coordinateCopy (C := A) ∈ D.neutralCodeMapBank V.word (Fin.append V.word V.word) V.chart
      (orderedProductChart V.chart V.chart))
    (ones : Matrix.of (fun (_ : A) (_ : Unit) => (1 : ℂ)) ∈ D.neutralCodeMapBank (Fin.elim0 : Fin 0 → Bool) V.word
      emptyPacketChart V.chart) :
    (coordCup : Matrix (A × A) Unit ℂ) ∈ D.neutralCodeMapBank (Fin.elim0 : Fin 0 → Bool) (Fin.append V.word V.word)
      emptyPacketChart (orderedProductChart V.chart V.chart) := by
  rw [coordCup_eq_copy_ones]
  exact D.neutralCodeMapBank_series (by convert V.iso) ones copy

/-- **A label wire is its own dual**: the identity is realisable from the dual of a label wire to the wire, and back
(the cup of the label wire bent by the coordinate cap). -/
theorem label_dualIso (V : FramedWire D A) (mirror : MarkedMirrorPlacement D.residuePalette)
    (edges : ∀ x y, read (D.presentation.block x y ^ (mirror.period - 1)) = star (read (D.presentation.block x y)))
    (left : ∀ m x, read (D.presentation.leftFields.get (mirror.leftLabel m) x) =
      star (read (D.presentation.leftFields.get m x)))
    (right : ∀ m y, read (D.presentation.rightFields.get (mirror.rightLabel m) y) =
      star (read (D.presentation.rightFields.get m y)))
    (copy : coordinateCopy (C := A) ∈ D.neutralCodeMapBank V.word (Fin.append V.word V.word) V.chart
      (orderedProductChart V.chart V.chart))
    (ones : Matrix.of (fun (_ : A) (_ : Unit) => (1 : ℂ)) ∈ D.neutralCodeMapBank (Fin.elim0 : Fin 0 → Bool) V.word
      emptyPacketChart V.chart) :
    (1 : Matrix A A ℂ) ∈ D.neutralCodeMapBank V.dualWord V.word V.dualChart V.chart ∧
      (1 : Matrix A A ℂ) ∈ D.neutralCodeMapBank V.word V.dualWord V.chart V.dualChart := by
  have u := label_cup V copy ones
  have uAdj := D.neutralCodeMapBank_adjoint mirror edges left right u
  have s := V.cupS_holds
  unfold FramedWire.cupS at s
  have sAdj := D.neutralCodeMapBank_adjoint mirror edges left right s
  have M := D.neutralCodeMapBank_series (by convert labelEmptyChart_iso) sAdj u
  have M' := D.neutralCodeMapBank_series (by convert labelEmptyChart_iso) uAdj s
  have T := StepsCarriedRealisable.neutral_traceFirst V.iso M
  have T' := StepsCarriedRealisable.neutral_traceFirst V.iso M'
  rw [traceFirst_cup_cupAdj] at T T'
  exact ⟨T, T'⟩

/-- **The induced passage through the matrices of a wire, for a label wire**: a realisable passage `f` of a label
wire `A` through `X` induces a realisable passage of `A` through the matrices `X ⊗ X^∨`, the mate of `f` read through
the duality of `A`. -/
theorem realisablePassage_induced_label (V : FramedWire D A) (W : FramedWire D X)
    (mirror : MarkedMirrorPlacement D.residuePalette)
    (edges : ∀ x y, read (D.presentation.block x y ^ (mirror.period - 1)) = star (read (D.presentation.block x y)))
    (left : ∀ m x, read (D.presentation.leftFields.get (mirror.leftLabel m) x) =
      star (read (D.presentation.leftFields.get m x)))
    (right : ∀ m y, read (D.presentation.rightFields.get (mirror.rightLabel m) y) =
      star (read (D.presentation.rightFields.get m y)))
    (copy : coordinateCopy (C := A) ∈ D.neutralCodeMapBank V.word (Fin.append V.word V.word) V.chart
      (orderedProductChart V.chart V.chart))
    (ones : Matrix.of (fun (_ : A) (_ : Unit) => (1 : ℂ)) ∈ D.neutralCodeMapBank (Fin.elim0 : Fin 0 → Bool) V.word
      emptyPacketChart V.chart)
    {f : Matrix (X × A) (A × X) ℂ} (h : RealisablePassage V W f) :
    RealisablePassage V W.matrices (inducedPass (passageBlock f)) := by
  obtain ⟨ι, ι'⟩ := label_dualIso V mirror edges left right copy ones
  have g := realisablePassage_mate h
  unfold RealisablePassage at g
  change mateMat f ∈ D.neutralCodeMapBank (Fin.append V.dualWord W.dualWord) (Fin.append W.dualWord V.dualWord)
    (orderedProductChart V.dualChart W.dualChart) (orderedProductChart W.dualChart V.dualChart) at g
  have wd : (1 : Matrix X X ℂ) ∈ D.neutralCodeMapBank W.dualWord W.dualWord W.dualChart W.dualChart := W.dual.unit
  have g1 := D.neutralCodeMapBank_parallel ι' wd
  have hVd : V.dualChartᴴ * V.dualChart = 1 := reverseDualProbeChart_isometry V.chart V.iso
  have hWd : W.dualChartᴴ * W.dualChart = 1 := reverseDualProbeChart_isometry W.chart W.iso
  have g2 := D.neutralCodeMapBank_series
    (by convert orderedProductChart_isometry _ _ hVd hWd) g1 g
  have g3 := D.neutralCodeMapBank_parallel wd ι
  have g4 := D.neutralCodeMapBank_series
    (by convert orderedProductChart_isometry _ _ hWd hVd) g2 g3
  simp only [Matrix.one_kronecker_one, Matrix.mul_one, Matrix.one_mul] at g4
  have p1 := D.neutralCodeMapBank_parallel h W.dual.unit
  have p2 := D.neutralCodeMapBank_assocOutputRight (D.neutralCodeMapBank_assocInputRight p1)
  have q1 := D.neutralCodeMapBank_parallel W.unit g4
  have s1 := D.neutralCodeMapBank_series
    (by convert orderedProductChart_isometry _ _ W.iso (orderedProductChart_isometry _ _ V.iso W.dual.iso)) p2 q1
  have s2 := bank_assocOutputLeft s1
  rw [inducedPass_eq]
  unfold RealisablePassage
  convert s2 using 2
  all_goals first | rfl | exact HEq.rfl

end LabelDual

section FiveRails

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

local notation "read" => P.field.complexEmbedding
local notation "Id[" T "]" => (1 : Matrix T T ℂ)

variable {a b n : ℕ} {A B X : Type} [Fintype A] [Fintype B] [Fintype X] [DecidableEq A] [DecidableEq B]
  [DecidableEq X] {p : Fin a → Bool} {q : Fin b → Bool} {x : Fin n → Bool}
  {J : Matrix (Fin a → Fin l ⊕ Fin r) A ℂ} {K : Matrix (Fin b → Fin l ⊕ Fin r) B ℂ} {H : Matrix (Fin n → Fin l ⊕ Fin r) X ℂ}
  {pCur : Fin a → R.PortCurrent} {qCur : Fin b → R.PortCurrent} {xCur : Fin n → R.PortCurrent}

/-- **The controlled five-rail placement, realisable up to a scalar**: the copy of the controlling label wire is
only asked to be realisable up to a scalar. -/
theorem scaled_fiveRailControl
    (ji : Jᴴ * J = 1) (ki : Kᴴ * K = 1) (hi : Hᴴ * H = 1)
    (S : Matrix (X × B) (B × X) ℂ)
    (actual : S ∈ ScaledBank R (Fin.append q x) (Fin.append x q)
      (Fin.append qCur xCur) (Fin.append xCur qCur) (orderedProductChart K H) (orderedProductChart H K))
    (copy : coordinateCopy (C := B) ∈ ScaledBank R q (Fin.append q q) qCur (Fin.append qCur qCur) K
      (orderedProductChart K K))
    (wireP : Id[A] ∈ R.currentCodeMapBank p p pCur pCur J J)
    (wireQ : Id[B] ∈ R.currentCodeMapBank q q qCur qCur K K)
    (wireX : Id[X] ∈ R.currentCodeMapBank x x xCur xCur H H)
    (mirror : MarkedMirrorPlacement R)
    (edges : ∀ i j, read (P.block i j ^ (mirror.period - 1)) = star (read (P.block i j)))
    (left : ∀ i a, read (P.leftFields.get (mirror.leftLabel i) a) = star (read (P.leftFields.get i a)))
    (right : ∀ i b, read (P.rightFields.get (mirror.rightLabel i) b) = star (read (P.rightFields.get i b)))
    (conj : P.field.K →+* P.field.K) (compatible : ∀ z, read (conj z) = star (read z)) :
    fiveRailControl (P := A) S ∈ ScaledBank R (fiveRailWord p q x) (fiveRailWord p q x)
      (fiveRailCurrents pCur qCur xCur) (fiveRailCurrents pCur qCur xCur)
      (fiveRailChart J K H) (fiveRailChart J K H) := by
  have wP := ScaledBank.of_current wireP
  have wQ := ScaledBank.of_current wireQ
  have wX := ScaledBank.of_current wireX
  have pairWire : Id[B × A] ∈ ScaledBank R (Fin.append q p) (Fin.append q p) (Fin.append qCur pCur)
      (Fin.append qCur pCur) (orderedProductChart K J) (orderedProductChart K J) := by
    simpa only [Matrix.one_kronecker_one] using ScaledBank.parallel wQ wP
  have tailWire : Id[X × (B × A)] ∈ ScaledBank R (Fin.append x (Fin.append q p)) (Fin.append x (Fin.append q p))
      (Fin.append xCur (Fin.append qCur pCur)) (Fin.append xCur (Fin.append qCur pCur))
      (orderedProductChart H (orderedProductChart K J)) (orderedProductChart H (orderedProductChart K J)) := by
    simpa only [Matrix.one_kronecker_one] using ScaledBank.parallel wX pairWire
  have copies : controlDuplicate (P := A) (Q := B) (X := X) ∈ ScaledBank R
      (Fin.append q (Fin.append x (Fin.append q p)))
      (Fin.append q (Fin.append q (Fin.append x (Fin.append q p))))
      (Fin.append qCur (Fin.append xCur (Fin.append qCur pCur)))
      (Fin.append qCur (Fin.append qCur (Fin.append xCur (Fin.append qCur pCur))))
      (orderedProductChart K (orderedProductChart H (orderedProductChart K J)))
      (orderedProductChart K (orderedProductChart K (orderedProductChart H (orderedProductChart K J)))) := by
    have h := ScaledBank.parallel copy tailWire
    exact ScaledBank.assocOutputRight h
  have pass : controlPass (P := A) S ∈ ScaledBank R
      (Fin.append q (Fin.append q (Fin.append x (Fin.append q p))))
      (Fin.append q (Fin.append x (Fin.append q (Fin.append q p))))
      (Fin.append qCur (Fin.append qCur (Fin.append xCur (Fin.append qCur pCur))))
      (Fin.append qCur (Fin.append xCur (Fin.append qCur (Fin.append qCur pCur))))
      (orderedProductChart K (orderedProductChart K (orderedProductChart H (orderedProductChart K J))))
      (orderedProductChart K (orderedProductChart H (orderedProductChart K (orderedProductChart K J)))) := by
    have crossed := ScaledBank.parallel actual pairWire
    have source := ScaledBank.assocInputRight crossed
    have target := ScaledBank.assocOutputRight source
    simpa only [controlPass, Matrix.submatrix_submatrix, Function.id_comp, Function.comp_id,
      ] using ScaledBank.parallel wQ target
  have multiply := ScaledBank.adjoint mirror edges left right conj compatible copy
  have fold : controlFold (P := A) (Q := B) (X := X) ∈ ScaledBank R
      (Fin.append q (Fin.append x (Fin.append q (Fin.append q p))))
      (Fin.append q (Fin.append x (Fin.append q p)))
      (Fin.append qCur (Fin.append xCur (Fin.append qCur (Fin.append qCur pCur))))
      (Fin.append qCur (Fin.append xCur (Fin.append qCur pCur)))
      (orderedProductChart K (orderedProductChart H (orderedProductChart K (orderedProductChart K J))))
      (orderedProductChart K (orderedProductChart H (orderedProductChart K J))) := by
    have m1 := ScaledBank.parallel multiply wP
    have m2 := ScaledBank.assocInputRight m1
    simpa only [controlFold, ] using ScaledBank.parallel wQ (ScaledBank.parallel wX m2)
  have iP : (orderedProductChart K J)ᴴ * orderedProductChart K J = 1 := orderedProductChart_isometry K J ki ji
  have iT := orderedProductChart_isometry H _ hi iP
  have iQ := orderedProductChart_isometry K _ ki iT
  have i₁ := orderedProductChart_isometry K _ ki iQ
  have i₂ := orderedProductChart_isometry K _ ki
    (orderedProductChart_isometry H _ hi (orderedProductChart_isometry K _ ki iP))
  have cabled := ScaledBank.series (by convert i₁) copies pass
  have controlled := ScaledBank.series (by convert i₂) cabled fold
  rw [fiveRailControl_eq_copy_pass_fold]
  have h := ScaledBank.parallel wP controlled
  exact ScaledBank.assocBothLeft h

/-- **The outer switch of the five rails, realisable up to a scalar.** -/
theorem scaled_fiveRailSwitch (C : Matrix (B × A) (A × B) ℂ)
    (actual : C ∈ ScaledBank R (Fin.append p q) (Fin.append q p)
      (Fin.append pCur qCur) (Fin.append qCur pCur) (orderedProductChart J K) (orderedProductChart K J))
    (wire : Id[X] ∈ R.currentCodeMapBank x x xCur xCur H H)
    (mirror : MarkedMirrorPlacement R)
    (edges : ∀ i j, read (P.block i j ^ (mirror.period - 1)) = star (read (P.block i j)))
    (left : ∀ i a, read (P.leftFields.get (mirror.leftLabel i) a) = star (read (P.leftFields.get i a)))
    (right : ∀ i b, read (P.rightFields.get (mirror.rightLabel i) b) = star (read (P.rightFields.get i b)))
    (conj : P.field.K →+* P.field.K) (compatible : ∀ z, read (conj z) = star (read z)) :
    fiveRailSwitch (X := X) C ∈ ScaledBank R (fiveRailWord p q x) (fiveRailWord q p x)
      (fiveRailCurrents pCur qCur xCur) (fiveRailCurrents qCur pCur xCur)
      (fiveRailChart J K H) (fiveRailChart K J H) :=
  ScaledBank.parallel actual
    (ScaledBank.parallel (ScaledBank.of_current wire) (ScaledBank.adjoint mirror edges left right conj compatible actual))

/-- **The five-rail return of maps realisable up to a scalar has its powers on finitely many lines** at finite type
of the five wires. -/
theorem scaled_fiveRailReturn_finite_powers
    (ji : Jᴴ * J = 1) (ki : Kᴴ * K = 1) (hi : Hᴴ * H = 1)
    (C : Matrix (B × A) (A × B) ℂ) (U : Matrix (X × A) (A × X) ℂ) (V : Matrix (X × B) (B × X) ℂ)
    (supplyA : fiveRailControl (P := A) V ∈ ScaledBank R (fiveRailWord p q x) (fiveRailWord p q x)
      (fiveRailCurrents pCur qCur xCur) (fiveRailCurrents pCur qCur xCur) (fiveRailChart J K H) (fiveRailChart J K H))
    (supplyB : fiveRailControl (P := B) U ∈ ScaledBank R (fiveRailWord q p x) (fiveRailWord q p x)
      (fiveRailCurrents qCur pCur xCur) (fiveRailCurrents qCur pCur xCur) (fiveRailChart K J H) (fiveRailChart K J H))
    (supplyT : fiveRailSwitch (X := X) C ∈ ScaledBank R (fiveRailWord p q x) (fiveRailWord q p x)
      (fiveRailCurrents pCur qCur xCur) (fiveRailCurrents qCur pCur xCur) (fiveRailChart J K H) (fiveRailChart K J H))
    (mirror : MarkedMirrorPlacement R)
    (edges : ∀ i j, read (P.block i j ^ (mirror.period - 1)) = star (read (P.block i j)))
    (left : ∀ i a, read (P.leftFields.get (mirror.leftLabel i) a) = star (read (P.leftFields.get i a)))
    (right : ∀ i b, read (P.rightFields.get (mirror.rightLabel i) b) = star (read (P.rightFields.get i b)))
    (conj : P.field.K →+* P.field.K) (compatible : ∀ z, read (conj z) = star (read z))
    (finite : (ResidueBoundaryGadget.rays R (operatorContour (fiveRailWord p q x) (fiveRailWord p q x))).Finite) :
    (Set.range fun k : ℕ => projectiveRay ℂ ((fiveRailReturn C U V) ^ (k + 1))).Finite := by
  have inputIso := fiveRailChart_isometry ji ki hi
  have outputIso := fiveRailChart_isometry ki ji hi
  have adjoint := ScaledBank.adjoint mirror edges left right conj compatible supplyT
  have crossed := ScaledBank.series outputIso supplyT supplyB
  have returned := ScaledBank.series outputIso crossed adjoint
  have actual : fiveRailReturn C U V ∈ ScaledBank R (fiveRailWord p q x) (fiveRailWord p q x)
      (fiveRailCurrents pCur qCur xCur) (fiveRailCurrents pCur qCur xCur) (fiveRailChart J K H)
      (fiveRailChart J K H) := by
    unfold fiveRailReturn
    have first := ScaledBank.series inputIso returned supplyA
    have last := ScaledBank.series inputIso supplyA first
    simpa only [Matrix.mul_assoc] using last
  exact ScaledBank.finite_powerRays inputIso actual finite

end FiveRails

section Carried

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {D : FramedProductData P R}

local notation "read" => D.presentation.field.complexEmbedding

variable {A B X : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype X] [DecidableEq X]

/-- The conjugation action of a passage on the matrices of a wire is its induced passage. -/
theorem mixedProbePassage_eq_inducedPass (f : Matrix (X × A) (A × X) ℂ) :
    mixedProbePassage f f = inducedPass (passageBlock f) := by
  ext ⟨⟨u, v⟩, j⟩ ⟨i, ⟨a, b⟩⟩
  rw [mixedProbePassage_apply]
  rfl

theorem append_zero_cur {a b : ℕ} :
    Fin.append (0 : Fin a → D.residuePalette.PortCurrent) (0 : Fin b → D.residuePalette.PortCurrent) = 0 := by
  funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

/-- **The induced passage through the matrices of a charged wire, for a label wire**, realisable up to a scalar. -/
theorem realisablePassageC_induced_label (V : FramedWire D A) (W : ChargedWire D X)
    (mirror : MarkedMirrorPlacement D.residuePalette)
    (edges : ∀ x y, read (D.presentation.block x y ^ (mirror.period - 1)) = star (read (D.presentation.block x y)))
    (left : ∀ m x, read (D.presentation.leftFields.get (mirror.leftLabel m) x) =
      star (read (D.presentation.leftFields.get m x)))
    (right : ∀ m y, read (D.presentation.rightFields.get (mirror.rightLabel m) y) =
      star (read (D.presentation.rightFields.get m y)))
    (conj : D.presentation.field.K →+* D.presentation.field.K) (compatible : ∀ z, read (conj z) = star (read z))
    (copy : coordinateCopy (C := A) ∈ D.neutralCodeMapBank V.word (Fin.append V.word V.word) V.chart
      (orderedProductChart V.chart V.chart))
    (ones : Matrix.of (fun (_ : A) (_ : Unit) => (1 : ℂ)) ∈ D.neutralCodeMapBank (Fin.elim0 : Fin 0 → Bool) V.word
      emptyPacketChart V.chart)
    {f : Matrix (X × A) (A × X) ℂ} (h : RealisablePassageC V.toCharged W f) :
    inducedPass (passageBlock f) ∈ ScaledBank D.residuePalette (Fin.append V.word W.matrices.word)
      (Fin.append W.matrices.word V.word) (Fin.append V.toCharged.cur W.matrices.cur)
      (Fin.append W.matrices.cur V.toCharged.cur) (orderedProductChart V.chart W.matrices.chart)
      (orderedProductChart W.matrices.chart V.chart) := by
  obtain ⟨ι, ι'⟩ := label_dualIso V mirror edges left right copy ones
  have dc : V.toCharged.dual.cur = 0 := by funext i; simp [ChargedWire.dual, ChargedWire.dualCur]
  have ιS : (1 : Matrix A A ℂ) ∈ ScaledBank D.residuePalette V.toCharged.dual.word V.word V.toCharged.dual.cur
      V.toCharged.cur V.toCharged.dual.chart V.chart := by
    rw [dc]; exact scaledBank_of_neutral D ι
  have ι'S : (1 : Matrix A A ℂ) ∈ ScaledBank D.residuePalette V.word V.toCharged.dual.word V.toCharged.cur
      V.toCharged.dual.cur V.chart V.toCharged.dual.chart := by
    rw [dc]; exact scaledBank_of_neutral D ι'
  have g := ScaledBank.of_current (realisablePassageC_mate h)
  have g1 := ScaledBank.parallel ι'S (ScaledBank.of_current W.dual.unit)
  have g2 := ScaledBank.series (by convert orderedProductChart_isometry _ _ V.toCharged.dual.iso W.dual.iso) g1 g
  have g3 := ScaledBank.parallel (ScaledBank.of_current W.dual.unit) ιS
  have g4 := ScaledBank.series (by convert orderedProductChart_isometry _ _ W.dual.iso V.toCharged.dual.iso) g2 g3
  simp only [Matrix.one_kronecker_one, Matrix.mul_one, Matrix.one_mul] at g4
  have p1 := ScaledBank.parallel (ScaledBank.of_current h) (ScaledBank.of_current W.dual.unit)
  have p2 := ScaledBank.assocOutputRight (ScaledBank.assocInputRight p1)
  have q1 := ScaledBank.parallel (ScaledBank.of_current W.unit) g4
  have s1 := ScaledBank.series
    (by convert orderedProductChart_isometry _ _ W.iso (orderedProductChart_isometry _ _ V.toCharged.iso W.dual.iso))
    p2 q1
  have s2 := ScaledBank.assocOutputLeft s1
  rw [inducedPass_eq]
  convert s2 using 2
  all_goals first | rfl | exact HEq.rfl

/-- **Step D, finite type at the five wires, for a wire with neutral legs**: if the label wires `A`, `B` (equal to
their duals) pass the wire `X` by realisable passages `f`, `g` and `S` is a realisable passage of `A` through `B`, then
at finite type of the datum at the five wires `B, A, X ⊗ X^∨, A, B` the hypothesis of the carried passage holds. -/
theorem carriedFinite_of_realisable (Va : FramedWire D A) (Vb : FramedWire D B) (Wx : FramedWire D X)
    (copyA : coordinateCopy (C := A) ∈ D.neutralCodeMapBank Va.word (Fin.append Va.word Va.word) Va.chart
      (orderedProductChart Va.chart Va.chart))
    (copyB : coordinateCopy (C := B) ∈ D.neutralCodeMapBank Vb.word (Fin.append Vb.word Vb.word) Vb.chart
      (orderedProductChart Vb.chart Vb.chart))
    (onesA : Matrix.of (fun (_ : A) (_ : Unit) => (1 : ℂ)) ∈ D.neutralCodeMapBank (Fin.elim0 : Fin 0 → Bool) Va.word
      emptyPacketChart Va.chart)
    (onesB : Matrix.of (fun (_ : B) (_ : Unit) => (1 : ℂ)) ∈ D.neutralCodeMapBank (Fin.elim0 : Fin 0 → Bool) Vb.word
      emptyPacketChart Vb.chart)
    (mirror : MarkedMirrorPlacement D.residuePalette)
    (edges : ∀ x y, read (D.presentation.block x y ^ (mirror.period - 1)) = star (read (D.presentation.block x y)))
    (left : ∀ m x, read (D.presentation.leftFields.get (mirror.leftLabel m) x) =
      star (read (D.presentation.leftFields.get m x)))
    (right : ∀ m y, read (D.presentation.rightFields.get (mirror.rightLabel m) y) =
      star (read (D.presentation.rightFields.get m y)))
    {f : Matrix (X × A) (A × X) ℂ} {g : Matrix (X × B) (B × X) ℂ} {S : Matrix (B × A) (A × B) ℂ}
    (hf : RealisablePassage Va Wx f) (hg : RealisablePassage Vb Wx g) (hS : RealisablePassage Va Vb S)
    (finite : (ResidueBoundaryGadget.rays D.residuePalette
      (operatorContour (fiveRailWord Vb.word Va.word Wx.matrices.word)
        (fiveRailWord Vb.word Va.word Wx.matrices.word))).Finite) :
    CarriedFinite f g S := by
  have fM := realisablePassage_induced_label Va Wx mirror edges left right copyA onesA hf
  have gM := realisablePassage_induced_label Vb Wx mirror edges left right copyB onesB hg
  rw [← mixedProbePassage_eq_inducedPass] at fM gM
  have supplyA := D.native_five_rail_control (A := B) (B := A) Vb.iso Va.iso Wx.matrices.iso (mixedProbePassage f f)
    fM copyA Vb.unit Va.unit Wx.matrices.unit mirror edges left right
  have supplyB := D.native_five_rail_control (A := A) (B := B) Va.iso Vb.iso Wx.matrices.iso (mixedProbePassage g g)
    gM copyB Va.unit Vb.unit Wx.matrices.unit mirror edges left right
  have hT := D.neutralCodeMapBank_adjoint mirror edges left right hS
  have supplyT := D.native_five_rail_switch (X := X × X) Sᴴ hT (by convert Wx.matrices.unit) mirror edges left right
  exact D.fiveRailReturn_finite_powers (fiveRailChart_isometry Vb.iso Va.iso Wx.matrices.iso)
    (fiveRailChart_isometry Va.iso Vb.iso Wx.matrices.iso) Sᴴ (mixedProbePassage g g) (mixedProbePassage f f)
    supplyA supplyB (by convert supplyT) mirror edges left right finite

/-- **Step D, finite type at the five wires, for a wire with charged legs** (the range of the squares): as
`carriedFinite_of_realisable`, with `X` a charged wire and the passages `f`, `g` realisable at the currents of `X`.
The copying tensors are used up to a scalar. -/
theorem carriedFinite_of_realisableC (Va : FramedWire D A) (Vb : FramedWire D B) (Wx : ChargedWire D X)
    (copyA : coordinateCopy (C := A) ∈ D.neutralCodeMapBank Va.word (Fin.append Va.word Va.word) Va.chart
      (orderedProductChart Va.chart Va.chart))
    (copyB : coordinateCopy (C := B) ∈ D.neutralCodeMapBank Vb.word (Fin.append Vb.word Vb.word) Vb.chart
      (orderedProductChart Vb.chart Vb.chart))
    (onesA : Matrix.of (fun (_ : A) (_ : Unit) => (1 : ℂ)) ∈ D.neutralCodeMapBank (Fin.elim0 : Fin 0 → Bool) Va.word
      emptyPacketChart Va.chart)
    (onesB : Matrix.of (fun (_ : B) (_ : Unit) => (1 : ℂ)) ∈ D.neutralCodeMapBank (Fin.elim0 : Fin 0 → Bool) Vb.word
      emptyPacketChart Vb.chart)
    (mirror : MarkedMirrorPlacement D.residuePalette)
    (edges : ∀ x y, read (D.presentation.block x y ^ (mirror.period - 1)) = star (read (D.presentation.block x y)))
    (left : ∀ m x, read (D.presentation.leftFields.get (mirror.leftLabel m) x) =
      star (read (D.presentation.leftFields.get m x)))
    (right : ∀ m y, read (D.presentation.rightFields.get (mirror.rightLabel m) y) =
      star (read (D.presentation.rightFields.get m y)))
    (conj : D.presentation.field.K →+* D.presentation.field.K) (compatible : ∀ z, read (conj z) = star (read z))
    {f : Matrix (X × A) (A × X) ℂ} {g : Matrix (X × B) (B × X) ℂ} {S : Matrix (B × A) (A × B) ℂ}
    (hf : RealisablePassageC Va.toCharged Wx f) (hg : RealisablePassageC Vb.toCharged Wx g)
    (hS : RealisablePassage Va Vb S)
    (finite : (ResidueBoundaryGadget.rays D.residuePalette
      (operatorContour (fiveRailWord Vb.word Va.word Wx.matrices.word)
        (fiveRailWord Vb.word Va.word Wx.matrices.word))).Finite) :
    CarriedFinite f g S := by
  have fM := realisablePassageC_induced_label Va Wx mirror edges left right conj compatible copyA onesA hf
  have gM := realisablePassageC_induced_label Vb Wx mirror edges left right conj compatible copyB onesB hg
  rw [← mixedProbePassage_eq_inducedPass] at fM gM
  have cA := scaledBank_of_neutral D copyA
  have cB := scaledBank_of_neutral D copyB
  rw [← append_zero_cur] at cA cB
  have supplyA := scaled_fiveRailControl (A := B) (B := A) (p := Vb.word) (pCur := Vb.toCharged.cur)
    Vb.iso Va.iso Wx.matrices.iso (mixedProbePassage f f) fM cA Vb.toCharged.unit
    Va.toCharged.unit Wx.matrices.unit mirror edges left right conj compatible
  have supplyB := scaled_fiveRailControl (A := A) (B := B) (p := Va.word) (pCur := Va.toCharged.cur)
    Va.iso Vb.iso Wx.matrices.iso (mixedProbePassage g g) gM cB Va.toCharged.unit
    Vb.toCharged.unit Wx.matrices.unit mirror edges left right conj compatible
  have hT := ScaledBank.adjoint mirror edges left right conj compatible (scaledBank_of_neutral D hS)
  rw [← append_zero_cur (a := Vb.len) (b := Va.len), ← append_zero_cur (a := Va.len) (b := Vb.len)] at hT
  have supplyT := scaled_fiveRailSwitch (X := X × X) (pCur := Vb.toCharged.cur) (qCur := Va.toCharged.cur) Sᴴ hT
    Wx.matrices.unit mirror edges left right conj compatible
  exact scaled_fiveRailReturn_finite_powers Vb.iso Va.iso Wx.matrices.iso Sᴴ (mixedProbePassage g g)
    (mixedProbePassage f f) supplyA supplyB supplyT mirror edges left right conj compatible finite

theorem toCharged_append_cur {A' B' : Type} [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
    (V₁ : FramedWire D A') (V₂ : FramedWire D B') : Fin.append V₁.toCharged.cur V₂.toCharged.cur = 0 := by
  funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [FramedWire.toCharged_cur]

/-- A map realisable up to a scalar at the currents `0` is realisable with neutral cuts. -/
theorem neutral_of_scaled {a b : ℕ} {I J : Type} [Fintype I] [Fintype J] {u : Fin a → Bool}
    {v : Fin b → Bool} {A' : Matrix (Fin a → Fin l ⊕ Fin r) I ℂ} {B' : Matrix (Fin b → Fin l ⊕ Fin r) J ℂ}
    {M : Matrix J I ℂ} (h : M ∈ ScaledBank D.residuePalette u v 0 0 A' B') : M ∈ D.neutralCodeMapBank u v A' B' := by
  obtain ⟨e, he, hM⟩ := h
  have n := D.neutralCodeMapBank_smul (StepsFiveWire.neutralBank_of_currentBank hM) e⁻¹ (inv_ne_zero he)
  rwa [smul_smul, inv_mul_cancel₀ he, one_smul] at n

/-- **Step D, the carried passage is realisable**, for a wire `X` with charged legs and a passage `S` between label
wires with neutral legs realisable with neutral cuts. -/
theorem carried_realisable_charged (Va : FramedWire D A) (Vb : FramedWire D B) (Wx : ChargedWire D X)
    (mirror : MarkedMirrorPlacement D.residuePalette)
    (edges : ∀ x y, read (D.presentation.block x y ^ (mirror.period - 1)) = star (read (D.presentation.block x y)))
    (left : ∀ m x, read (D.presentation.leftFields.get (mirror.leftLabel m) x) =
      star (read (D.presentation.leftFields.get m x)))
    (right : ∀ m y, read (D.presentation.rightFields.get (mirror.rightLabel m) y) =
      star (read (D.presentation.rightFields.get m y)))
    (conj : D.presentation.field.K →+* D.presentation.field.K) (compatible : ∀ z, read (conj z) = star (read z))
    [Nonempty X] {f : Matrix (X × A) (A × X) ℂ} {g : Matrix (X × B) (B × X) ℂ} {S : Matrix (B × A) (A × B) ℂ}
    (hf : RealisablePassageC Va.toCharged Wx f) (hg : RealisablePassageC Vb.toCharged Wx g)
    (hS : RealisablePassage Va Vb S) : RealisablePassage Va Vb (carriedPassage f g S) := by
  have succ : ∀ {A' B' : Type} [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B'] (V₁ : FramedWire D A')
      (V₂ : FramedWire D B') {f₁ : Matrix (X × A') (A' × X) ℂ} {g₁ : Matrix (X × B') (B' × X) ℂ},
      RealisablePassageC V₁.toCharged Wx f₁ → RealisablePassageC V₂.toCharged Wx g₁ →
      successiveCablePassage f₁ g₁ ∈ ScaledBank D.residuePalette
        (Fin.append (Fin.append V₁.word V₂.word) Wx.word) (Fin.append Wx.word (Fin.append V₁.word V₂.word))
        (Fin.append (Fin.append V₁.toCharged.cur V₂.toCharged.cur) Wx.cur)
        (Fin.append Wx.cur (Fin.append V₁.toCharged.cur V₂.toCharged.cur))
        (orderedProductChart (orderedProductChart V₁.chart V₂.chart) Wx.chart)
        (orderedProductChart Wx.chart (orderedProductChart V₁.chart V₂.chart)) := by
    intro A' B' _ _ _ _ V₁ V₂ f₁ g₁ h₁ h₂
    exact ScaledBank.of_current (StepsCarriedRealisableC.realisableC_successive h₁ h₂)
  have Fab := ScaledBank.adjoint mirror edges left right conj compatible (succ Va Vb hf hg)
  have Fba := succ Vb Va hg hf
  have sS : S ∈ ScaledBank D.residuePalette (Fin.append Va.word Vb.word) (Fin.append Vb.word Va.word)
      (Fin.append Va.toCharged.cur Vb.toCharged.cur) (Fin.append Vb.toCharged.cur Va.toCharged.cur)
      (orderedProductChart Va.chart Vb.chart) (orderedProductChart Vb.chart Va.chart) := by
    have h := scaledBank_of_neutral D hS
    rw [← append_zero_cur (D := D) (a := Va.len) (b := Vb.len),
      ← append_zero_cur (D := D) (a := Vb.len) (b := Va.len)] at h
    exact h
  have SX := ScaledBank.parallel sS (ScaledBank.of_current Wx.unit)
  have T1 := ScaledBank.series
    (by convert orderedProductChart_isometry _ _ (orderedProductChart_isometry _ _ Va.iso Vb.iso) Wx.iso) Fab SX
  have T2 := ScaledBank.series
    (by convert orderedProductChart_isometry _ _ (orderedProductChart_isometry _ _ Vb.iso Va.iso) Wx.iso) T1 Fba
  obtain ⟨e, he, hT⟩ := T2
  have T3 := D.residuePalette.currentCodeMapBank_traceFirstCharged Wx.iso hT
  have lin : ∀ (M : Matrix (X × (B × A)) (X × (A × B)) ℂ), traceFirstFactor (e • M) = e • traceFirstFactor M := by
    intro M; ext i j; simp [traceFirstFactor, Finset.mul_sum]
  rw [lin] at T3
  have T4 := ScaledBank.smul (⟨e, he, T3⟩ : traceFirstFactor _ ∈ ScaledBank D.residuePalette _ _ _ _ _ _)
    (inv_ne_zero (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := X))) : ((Fintype.card X : ℂ))⁻¹ ≠ 0)
  have T5 : ((Fintype.card X : ℂ))⁻¹ • traceFirstFactor (successiveCablePassage g f *
      ((S ⊗ₖ (1 : Matrix X X ℂ)) * (successiveCablePassage f g)ᴴ)) ∈ D.neutralCodeMapBank
      (Fin.append Va.word Vb.word) (Fin.append Vb.word Va.word) (orderedProductChart Va.chart Vb.chart)
      (orderedProductChart Vb.chart Va.chart) := by
    refine neutral_of_scaled ?_
    convert T4 using 2
    · exact (toCharged_append_cur Va Vb).symm
    · exact (toCharged_append_cur Vb Va).symm
  unfold RealisablePassage
  unfold CarriedPassage.carriedPassage
  rw [Matrix.mul_assoc]
  exact T5

end Carried

end SymPlGH.Paper.LabelWiresFiveWires
