module

public import SymPlGH.Evaluation.Odd.Record.PartialTraceCentral
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedReadersJointTracesW
public import SymPlGH.Evaluation.Odd.Codes.FrobLetterMates

/-!
# The supports of a product of three opened readers are multiplications by central elements (Lemmas 15.17 and 13.19)

Lemma 15.17 (the supports `E_W` of the head pieces in the frame), Section 15 (the mate of the pair
carrier), Lemma 13.19 (the right action of the reference on the opening through the inverse passage).

The support `E_W = Σ W(p, p', h) R(p) R(p') R(h)` of a product `Π = Θ¹ Θ² Θ³` of opened readers with joint
traces `W` is the left partial trace of `Π` over the letter, divided by `d` (the joint trace identity at the matrix
units). It commutes with the left multiplications by associativity (`openedSuppW₃_comm_leftMulM`). When the readers
commute with the right action through the inverse passage `cᴴ` of a unitary passage `c` whose frame swap is unitary,
it also commutes with every right multiplication (`openedSuppW₃_comm_rightMulM`), so it is the multiplication by a
central element of the frame. The frame swap of a carrier passage is unitary when the carrier is its own mate
(`frameSwap_carrierPass_unitary`): this is the second orthogonality relation of the passage blocks.

Likewise the carried support `Σ W(p, p', h) L(p) L(p') L(h)` is the right partial trace of `c Π cᴴ` divided by `d`.
It commutes with the right multiplications by associativity (`carriedSuppW₃_comm_rightMulM`), and with every left
multiplication when the carrier is its own mate (`carriedSuppW₃_comm_leftMulM`): the left multiplications pass the
carrier by the product square of the passage.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Structure
open ComplexRecordData (carriedFibre)
open scoped Kronecker

section Generic

variable {G Y X : Type} [Fintype G] [DecidableEq G] [Fintype Y] [DecidableEq Y] [Fintype X]

/-- **An action reader is left linear**: it commutes with every `L(w) ⊗ 1`. -/
theorem actionReader_comm_leftMulM (m : Matrix G (G × G) ℂ)
    (hm : ∀ i a b d, ∑ t, m i (t, d) * m t (a, b) = ∑ t, m i (a, t) * m t (b, d)) (h : X → G → ℂ)
    (ρ : X → Matrix Y Y ℂ) (w : G → ℂ) :
    (leftMulM m w ⊗ₖ (1 : Matrix Y Y ℂ)) * actionReader m h ρ =
      actionReader m h ρ * (leftMulM m w ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  simp only [actionReader, Matrix.mul_sum, Matrix.sum_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    commute_leftMulM_rightMulM m hm]

/-- A matrix whose multiple by a nonzero scalar commutes with `B` commutes with `B`. -/
theorem comm_of_smul_comm {n : Type} [Fintype n] {d : ℂ} (hd0 : d ≠ 0) {X' A B : Matrix n n ℂ} (hX : A = d • X')
    (h : A * B = B * A) : X' * B = B * X' := by
  rw [hX, Matrix.smul_mul, Matrix.mul_smul] at h
  exact smul_right_injective _ hd0 h

/-- **The left partial trace from a trace identity at every test matrix.** -/
theorem ptrOpen_eq_of_trace (P : Matrix (G × Y) (G × Y) ℂ) (X' : Matrix G G ℂ) (d : ℂ)
    (h : ∀ M : Matrix G G ℂ, ((M ⊗ₖ (1 : Matrix Y Y ℂ)) * P).trace = d * (M * X').trace) : ptrOpen P = d • X' :=
  Matrix.ext_iff_trace_mul_left.2 fun M => by
    rw [← trace_kron_one_mul_eq_ptrOpen, h, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-- **The right partial trace from a trace identity at every test matrix.** -/
theorem ptrCarried_eq_of_trace (P : Matrix (Y × G) (Y × G) ℂ) (X' : Matrix G G ℂ) (d : ℂ)
    (h : ∀ M : Matrix G G ℂ, (P * ((1 : Matrix Y Y ℂ) ⊗ₖ M)).trace = d * (X' * M).trace) : ptrCarried P = d • X' :=
  Matrix.ext_iff_trace_mul_right.2 fun M => by
    rw [← trace_mul_one_kron_eq_ptrCarried, h, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

end Generic

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {C : F.Coords} {k : ℕ}
  (R : C.FrameResolution k) {Y : Type} [Fintype Y] [DecidableEq Y]

variable {s₁ s₂ s₃ : σ} (ρ₁ : Matrix Y ((F.code s₁).H × Y) ℂ) (ρ₂ : Matrix Y ((F.code s₂).H × Y) ℂ)
  (ρ₃ : Matrix Y ((F.code s₃).H × Y) ℂ)

/-- **The second orthogonality relation of a carrier passage** (for Lemma 15.17): for a carrier that is its own mate
through an identification `e` of its letter, the passage with the two frame coordinates exchanged is unitary. -/
theorem frameSwap_carrierPass_unitary (V : F.Carrier Y) (e : Y ≃ Y) (hm : V.MateOf V e) :
    frameSwap (R.carrierPass V) * (frameSwap (R.carrierPass V))ᴴ = 1 := by
  have hu := (R.carrierPass_unitary V).2
  ext p p'
  have e1 := congrFun (congrFun hu (e p.1, p.2)) (e p'.1, p'.2)
  rw [Matrix.mul_apply] at e1
  have hmate : ∀ (y : Y) (a : Fin k) (b : Fin k) (y' : Y),
      R.carrierPass V (y, a) (b, y') = starRingEnd ℂ (R.carrierPass V (e y, b) (a, e y')) :=
    fun y a b y' => R.carrierPass_mateOf hm y a b y'
  have step : (frameSwap (R.carrierPass V) * (frameSwap (R.carrierPass V))ᴴ) p p' =
      starRingEnd ℂ (∑ q, R.carrierPass V (e p.1, p.2) q * (R.carrierPass V)ᴴ q (e p'.1, p'.2)) := by
    rw [Matrix.mul_apply, map_sum]
    refine Fintype.sum_equiv ((Equiv.refl (Fin k)).prodCongr e) _ _ fun q => ?_
    simp only [frameSwap, of_apply, conjTranspose_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id]
    rw [hmate p.1 q.1 p.2 q.2, hmate p'.1 q.1 p'.2 q.2]
    simp only [map_mul, RCLike.star_def, Complex.conj_conj]
  first | rw [step, e1] | (rw [step]; dsimp only; rw [e1])
  simp only [Matrix.one_apply, Prod.mk.injEq, e.injective.eq_iff]
  by_cases h : p = p'
  · subst h; simp
  · have h' : ¬(p.1 = p'.1 ∧ p.2 = p'.2) := fun ⟨h1, h2⟩ => h (Prod.ext h1 h2)
    simp [h, h']

/-- **The support of three opened readers commutes with the right multiplications** (Lemmas 15.17 and 13.19): when
the readers commute with the right action through the inverse passage `cᴴ` of a unitary passage whose frame swap is
unitary, and the joint slices have traces `d conj W` with `d ≠ 0`. With `openedSuppW₃_comm_leftMulM` the support is
the multiplication by a central element of the frame. -/
theorem openedSuppW₃_comm_rightMulM (c : Matrix (Y × Fin k) (Fin k × Y) ℂ) (hu : cᴴ * c = 1)
    (hsw : frameSwap c * (frameSwap c)ᴴ = 1) (W : (F.code s₁).H × (F.code s₂).H × (F.code s₃).H → ℂ)
    (i₁ : Fin (Fintype.card (C.X s₁))) (i₂ : Fin (Fintype.card (C.X s₂))) (i₃ : Fin (Fintype.card (C.X s₃)))
    (hr₁ : actionReader R.toSlotFrame.mul (R.copyImage s₁ i₁) (fun h => (placeSlice ρ₁ h)ᴴ) *
        rightActThrough R.toSlotFrame.mul cᴴ = rightActThrough R.toSlotFrame.mul cᴴ *
        (actionReader R.toSlotFrame.mul (R.copyImage s₁ i₁) (fun h => (placeSlice ρ₁ h)ᴴ) ⊗ₖ
          (1 : Matrix (Fin k) (Fin k) ℂ)))
    (hr₂ : actionReader R.toSlotFrame.mul (R.copyImage s₂ i₂) (fun h => (placeSlice ρ₂ h)ᴴ) *
        rightActThrough R.toSlotFrame.mul cᴴ = rightActThrough R.toSlotFrame.mul cᴴ *
        (actionReader R.toSlotFrame.mul (R.copyImage s₂ i₂) (fun h => (placeSlice ρ₂ h)ᴴ) ⊗ₖ
          (1 : Matrix (Fin k) (Fin k) ℂ)))
    (hr₃ : actionReader R.toSlotFrame.mul (R.copyImage s₃ i₃) (fun h => (placeSlice ρ₃ h)ᴴ) *
        rightActThrough R.toSlotFrame.mul cᴴ = rightActThrough R.toSlotFrame.mul cᴴ *
        (actionReader R.toSlotFrame.mul (R.copyImage s₃ i₃) (fun h => (placeSlice ρ₃ h)ᴴ) ⊗ₖ
          (1 : Matrix (Fin k) (Fin k) ℂ)))
    (d : ℂ) (hd : star d = d) (hd0 : d ≠ 0)
    (htr : ∀ p₁ p₂ p₃, (placeSlice ρ₃ p₃ * placeSlice ρ₂ p₂ * placeSlice ρ₁ p₁).trace =
      d * star (W (p₁, p₂, p₃))) (w : Fin k → ℂ) :
    openedSuppW₃ R W i₁ i₂ i₃ * rightMulM R.toSlotFrame.mul w =
      rightMulM R.toSlotFrame.mul w * openedSuppW₃ R W i₁ i₂ i₃ := by
  set A₁ := actionReader R.toSlotFrame.mul (R.copyImage s₁ i₁) (fun h => (placeSlice ρ₁ h)ᴴ)
  set A₂ := actionReader R.toSlotFrame.mul (R.copyImage s₂ i₂) (fun h => (placeSlice ρ₂ h)ᴴ)
  set A₃ := actionReader R.toSlotFrame.mul (R.copyImage s₃ i₃) (fun h => (placeSlice ρ₃ h)ᴴ)
  have hP : ∀ a, Commute (A₁ * A₂ * A₃) (rightActM R.toSlotFrame.mul cᴴ (Pi.single a 1)) := by
    intro a
    have c₁ : Commute A₁ (rightActM R.toSlotFrame.mul cᴴ (Pi.single a 1)) := comm_rightActM_single _ _ A₁ hr₁ a
    have c₂ : Commute A₂ (rightActM R.toSlotFrame.mul cᴴ (Pi.single a 1)) := comm_rightActM_single _ _ A₂ hr₂ a
    have c₃ : Commute A₃ (rightActM R.toSlotFrame.mul cᴴ (Pi.single a 1)) := comm_rightActM_single _ _ A₃ hr₃ a
    exact (c₁.mul_left c₂).mul_left c₃
  have hX : ptrOpen (A₁ * A₂ * A₃) = d • openedSuppW₃ R W i₁ i₂ i₃ :=
    ptrOpen_eq_of_trace _ _ d fun M => trace_kron_mul_openedReaders₃_jw R ρ₁ ρ₂ ρ₃ W i₁ i₂ i₃ M d hd htr
  exact comm_of_smul_comm hd0 hX (ptrOpen_comm_rightMulM R.toSlotFrame.mul c hu hsw _ (fun a => (hP a).eq) w)

/-- **The carried support of three opened readers commutes with the left multiplications** (Lemmas 15.17 and 13.19):
for a carrier that is its own mate through `e`, natural readers, and carried joint traces `d W` with `d ≠ 0`. With
`carriedSuppW₃_comm_rightMulM` the carried support is the multiplication by a central element of the frame. -/
theorem carriedSuppW₃_comm_leftMulM (V : F.Carrier Y) (e : Y ≃ Y) (hm : V.MateOf V e)
    (hρ₁ : (F.code s₁).PlaceAction ρ₁) (hρ₂ : (F.code s₂).PlaceAction ρ₂) (hρ₃ : (F.code s₃).PlaceAction ρ₃)
    (nat₁ : ∀ t, PassReaderNatural (V.pass t) (F.T t s₁) (placeSlice ρ₁))
    (nat₂ : ∀ t, PassReaderNatural (V.pass t) (F.T t s₂) (placeSlice ρ₂))
    (nat₃ : ∀ t, PassReaderNatural (V.pass t) (F.T t s₃) (placeSlice ρ₃))
    (W : (F.code s₁).H × (F.code s₂).H × (F.code s₃).H → ℂ)
    (i₁ : Fin (Fintype.card (C.X s₁))) (i₂ : Fin (Fintype.card (C.X s₂))) (i₃ : Fin (Fintype.card (C.X s₃)))
    (d : ℂ) (hd0 : d ≠ 0)
    (htr : ∀ p₁ p₂ p₃, (carriedFibre (V.pass s₁) (fun h => (placeSlice ρ₁ h)ᴴ) p₁ *
      carriedFibre (V.pass s₂) (fun h => (placeSlice ρ₂ h)ᴴ) p₂ *
      carriedFibre (V.pass s₃) (fun h => (placeSlice ρ₃ h)ᴴ) p₃).trace = d * W (p₁, p₂, p₃))
    (w : Fin k → ℂ) :
    carriedSuppW₃ R W i₁ i₂ i₃ * leftMulM R.toSlotFrame.mul w =
      leftMulM R.toSlotFrame.mul w * carriedSuppW₃ R W i₁ i₂ i₃ := by
  set A₁ := actionReader R.toSlotFrame.mul (R.copyImage s₁ i₁) (fun h => (placeSlice ρ₁ h)ᴴ)
  set A₂ := actionReader R.toSlotFrame.mul (R.copyImage s₂ i₂) (fun h => (placeSlice ρ₂ h)ᴴ)
  set A₃ := actionReader R.toSlotFrame.mul (R.copyImage s₃ i₃) (fun h => (placeSlice ρ₃ h)ᴴ)
  have hl : ∀ (x : Fin k) (A : Matrix (Fin k × Y) (Fin k × Y) ℂ), A = A₁ ∨ A = A₂ ∨ A = A₃ →
      Commute (leftMulM R.toSlotFrame.mul (Pi.single x 1) ⊗ₖ (1 : Matrix Y Y ℂ)) A := by
    rintro x A (rfl | rfl | rfl) <;> exact actionReader_comm_leftMulM _ R.toSlotFrame.mul_assoc _ _ _
  have hP : ∀ x, (leftMulM R.toSlotFrame.mul (Pi.single x 1) ⊗ₖ (1 : Matrix Y Y ℂ)) * (A₁ * A₂ * A₃) =
      (A₁ * A₂ * A₃) * (leftMulM R.toSlotFrame.mul (Pi.single x 1) ⊗ₖ (1 : Matrix Y Y ℂ)) := fun x =>
    (((hl x A₁ (Or.inl rfl)).mul_right (hl x A₂ (Or.inr (Or.inl rfl)))).mul_right
      (hl x A₃ (Or.inr (Or.inr rfl)))).eq
  have hX : ptrCarried (R.carrierPass V * (A₁ * A₂ * A₃) * (R.carrierPass V)ᴴ) = d • carriedSuppW₃ R W i₁ i₂ i₃ :=
    ptrCarried_eq_of_trace _ _ d fun M =>
      trace_carried_openedReaders₃_jw R ρ₁ ρ₂ ρ₃ V hρ₁ hρ₂ hρ₃ nat₁ nat₂ nat₃ W i₁ i₂ i₃ M d htr
  exact comm_of_smul_comm hd0 hX
    (ptrCarried_conj_comm_leftMulM R.toSlotFrame.mul (R.carrierPass V) (R.carrierPass_unitary V).1
      (R.carrierPass_unitary V).2 (frameSwap_carrierPass_unitary R V e hm) (R.carrierPass_natural_mul V) _ hP w)

end SymPlGH.Evaluation.Odd.Record
