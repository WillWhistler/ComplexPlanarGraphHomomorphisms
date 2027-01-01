module

public import SymPlGH.Problem.Native.NativeMatrixHostWire
public import SymPlGH.Problem.NativeRight.NativeRightEntranceCarriers
public import SymPlGH.Problem.NativeSource.NativeSourceUnitSign
public import SymPlGH.Problem.Native.NativeUniformAtomAnchor
public import SymPlGH.Problem.Native.NativeUniformAtomComponents
public import SymPlGH.Problem.Native.NativeOwnerBankChart

/-!
# Seed, shore bank and right carriers from one encoder control

: the even datum and its checkerboard expansion
, Section 14, the prescribed carries (Section 14) and the bank of saturated currents (Section 14).

* `seedFromWire`: the two-wire host and its physical chart give an identity Kraus
  channel, hence a nonempty expectation family at the neutral word.
* `bankFromControl`: the uniform atom and its components give every field of
  `NativeBankShoreData` for the given control.
* `carriersFromControl`: the power Gram at every exponent (including zero) and the
  source path through `1` and its negative give `RightEntranceCarriers`.
-/

@[expose] public section

namespace SymPlGH.TwoSorted
open SymPlGH SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.TwoSorted.FieldReaderCycle
open scoped Classical Matrix

/-- Section 14: the expectation family of the neutral channel word is nonempty,
witnessed by the identity channel on the two-wire host. -/
theorem seedFromWire {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {I : Type} [Fintype I] [DecidableEq I] {side : Bool}
    {colour : I ↪ Fin l ⊕ Fin r} {embed : P.field.K →+* ℂ}
    (ctrl : CheckerboardEncoderControl R side colour embed) :
    (NativeAnchoredChannel.expectationFamily R (neutralChannelWord side)
      (physicalChannelNumbering colour) embed).Nonempty := by
  let s : P.field.K := ctrl.wireScale
  let pins := physicalChannelNumbering colour
  let J := physicalPinChart pins
  obtain ⟨H, read⟩ := exists_nativeMatrixHostWire colour embed ctrl.complete
    ctrl.wire s ctrl.readWire
  refine ⟨1, ⟨⟨H, s^2, pow_ne_zero _ ctrl.wireScale.ne_zero, ?_⟩, ?_,
    Matrix.one_mulVec _, ?_, Matrix.one_mulVec _⟩, Matrix.isHermitian_one, IsIdempotentElem.one⟩
  · change (H.table.map embed).submatrix pins pins = _
    rw [read]
    change embed (s^2) • (J.submatrix pins id * (J.submatrix pins id)ᴴ) = _
    rw [show J.submatrix pins id = 1 from physicalPinChart_read pins,
        Matrix.conjTranspose_one, Matrix.mul_one]
  · refine ⟨Unit, inferInstance,
      Matrix.of (fun (p : I × I) (_ : Unit) => (1 : Matrix I I ℂ) p.2 p.1), 1, Nat.one_pos, ?_⟩
    ext ⟨a,b⟩ ⟨c,d⟩
    simp only [normalizedGramChannel, Matrix.smul_apply, Nat.cast_one, inv_one, one_smul,
      adjacentChoiOperator, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_unique,
      Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases ac : a = c <;> by_cases bd : b = d <;> simp_all
  · rw [Matrix.conjTranspose_one, Matrix.one_mulVec]

/-- Section 14: a typed encoder control with finite rays on every
word yields a uniform code model and shore bank data with that control. -/
theorem bankFromControl {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {side : Bool}
    {colour : I ↪ Fin l ⊕ Fin r} {embed : P.field.K →+* ℂ}
    (ctrl : CheckerboardEncoderControl R side colour embed)
    (typed : ∀ i, shoreSide (colour i) = side)
    (finite : ∀ {n : ℕ} (w : Fin n → Bool), (ResidueBoundaryGadget.rays R w).Finite) :
    ∃ C : NativeUniformCodeModel R side colour embed,
      ∃ b : NativeBankShoreData C, b.control = ctrl := by
  obtain ⟨C⟩ := exists_nativeUniformCodeModel colour embed ctrl.complete
    inferInstance (finite _) (seedFromWire ctrl)
  obtain ⟨a, line, _⟩ := C.existsUnique_uniformCodeAtom
  obtain ⟨s, k, pos, sizes, _, avg⟩ :=
    C.exists_nativeUniformAtomComponents a line typed ctrl.complete (finite _)
  exact ⟨C, ⟨ctrl, typed, finite _, finite _, a, line, s, k, pos, sizes, avg⟩, rfl⟩

/-- Section 14: the prescribed right entrance carriers for a right control of a
Hadamard frame whose blocks have order dividing `phase`. -/
theorem carriersFromControl {q period phase : ℕ} {P : Presentation q q} {R : ResiduePalette P}
    (D : FramedProductData P R)
    (c : CheckerboardEncoderControl D.residuePalette true (rightCarryColour q q)
      D.presentation.field.complexEmbedding)
    (pos : 0 < q) (big : 1 < period) (live : 0 < phase) (dvd : phase ∣ period)
    (L : D.residuePalette.leftOrder ∣ period) (R' : D.residuePalette.rightOrder ∣ period)
    (roots : ∀ i j, D.presentation.block i j ^ phase = 1)
    (had : D.presentation.complexMatrix.IsHadamard)
    (finite : ∀ {n : ℕ} (w : Fin n → Bool),
      (ResidueBoundaryGadget.rays D.residuePalette w).Finite) :
    Nonempty (D.RightEntranceCarriers c period phase) := by
  let e := D.presentation.field.complexEmbedding
  have charts := fun (k : ℕ) =>
    nonempty_rightPowerClassChart_of_frt e c.conjugate c.compatible c.mirror
      (fun i j => e.injective ((c.edge i j).trans (c.compatible _).symm))
      (fun i j => e.injective ((c.left i j).trans (c.compatible _).symm))
      (fun i j => e.injective ((c.right i j).trans (c.compatible _).symm))
      k pos pos (fun i j => CStarRing.norm_of_mem_unitary (had.apply_mem i j)) (finite _)
  let a : NativeSourceUnit period phase := nativeSourceOne big
  have path : a.val.val ≡ 2 + (a.negate dvd).val.val [MOD period] := by
    change 1 % period = (2 + (period - 1) % period) % period
    rw [Nat.add_mod_mod, show 2 + (period - 1) = 1 + period by omega, Nat.add_mod_right]
  have full (i j) : D.presentation.block i j ^ period = 1 := by
    obtain ⟨t, ht⟩ := dvd
    rw [ht, pow_mul, roots, one_pow]
  exact ⟨⟨big, pos, live, L, R', full, roots, had, a, a.negate dvd, path,
    (charts 2).some, fun k => (charts (2*k.val)).some,
    finite _, finite _, finite _, finite _, finite _⟩⟩

end SymPlGH.TwoSorted
