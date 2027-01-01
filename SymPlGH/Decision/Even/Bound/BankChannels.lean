module

public import SymPlGH.Problem.Native.NativeCurrentChannelProduct
public import SymPlGH.Problem.CurrentTransportBankChart
public import SymPlGH.Problem.Native.NativeBasedCurrentInverse
public import SymPlGH.Problem.Native.NativeBasedCurrentProduct
public import SymPlGH.Problem.Native.NativeIdentityBankLabel
public import SymPlGH.Problem.Native.NativeCarriedCurrentCharts
public import SymPlGH.Problem.NeutralLevelProjector
public import SymPlGH.Problem.Native.NativeAtomReaderCoordinates

/-!
# The channels of a bank form a finite group

Section 42 (the channels `Φ_M = Ad_W E_{Q'}` of the currents `M = WQ` form a finite group under composition
with identity `E_{Q'}`, since `W` normalizes `Q` and two representatives of `M` differ on the right by a
unitary in `Q`, so give the same channel; the Choi range recovers `M`) and Section 14.

* `carriedCurrentChannel_apply`: the channel of a current is the reshuffle of the projection `J Jᴴ`
  onto the current, `J` its atom chart, times `|α|²`; so the channel and the projection determine each
  other (`carriedCurrentChannel_eq_of_gram`, `gram_eq_of_carriedCurrentChannel`).
* `bankChannel`: the channel of a current of a bank, in the chart of its selected placement;
  `bankChannel_label` (it depends only on the current), `bankChannel_injective` (the range of the
  projection is the current).
* `exists_bankChannel_mul`, `exists_bankChannel_one`, `one_mul_bankChannel`, `bankChannel_mul_one`,
  `exists_bankChannel_inv`: products (the product placement of Lemma 14.20), the identity current `Q`
  with channel `E_{Q'}` (the channel of the representative `1`), and inverses (the inverse current,
  Section 14).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Bound

open SymPlGH.TwoSorted SymPlGH
open scoped Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)}
  {embed : P.field.K →+* ℂ} {C : NativeUniformCodeModel R side colour embed}

local notation "Atom" => Fin C.split.blockCount
local notation "A₀" => C.split.codeAtom

/-! ### The channel and the projection onto the current -/

/-- **The channel of a current through its chart** (Section 14): its entry at `(p, q)` is `|α|²` times
the entry of the projection `J Jᴴ` onto the current at `((p.1, q.1), (p.2, q.2))`. -/
theorem carriedCurrentChannel_apply (W : Matrix I I ℂ) (a₀ : Atom) (p q : I × I) :
    C.carriedCurrentChannel W p q = (C.codeAtomLength a₀ * star (C.codeAtomLength a₀)) *
      (C.carriedAtomProbeChart W a₀ * (C.carriedAtomProbeChart W a₀)ᴴ) (p.1, q.1) (p.2, q.2) := by
  have hU : ∀ (x y : I) (a : Atom),
      leftKrausFactor W (C.codeAtomMatrix.submatrix Prod.swap id) (x, y) a = (W * A₀ a) y x :=
    fun _ _ _ => rfl
  have hα := C.atomChartLength_live a₀
  have hα' : star (C.codeAtomLength a₀) ≠ 0 := star_ne_zero.2 hα
  change ((1 : ℕ) : ℂ)⁻¹ * (leftKrausFactor W (C.codeAtomMatrix.submatrix Prod.swap id) *
    (leftKrausFactor W (C.codeAtomMatrix.submatrix Prod.swap id))ᴴ) (q.1, p.1) (q.2, p.2) = _
  rw [Matrix.mul_apply, Matrix.mul_apply, Nat.cast_one, inv_one, one_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply, hU, hU,
    NativeUniformCodeModel.carriedAtomProbeChart_entry, NativeUniformCodeModel.carriedAtomProbeChart_entry,
    star_mul', star_inv₀]
  field_simp

/-- Two currents whose probe charts at an atom have equal Gram matrices give the same carried
    channel. -/
theorem carriedCurrentChannel_eq_of_gram {V W : Matrix I I ℂ} (a₀ : Atom)
    (h : C.carriedAtomProbeChart V a₀ * (C.carriedAtomProbeChart V a₀)ᴴ =
      C.carriedAtomProbeChart W a₀ * (C.carriedAtomProbeChart W a₀)ᴴ) :
    C.carriedCurrentChannel V = C.carriedCurrentChannel W := by
  ext p q
  rw [carriedCurrentChannel_apply V a₀, carriedCurrentChannel_apply W a₀, h]

/-- Two currents with the same carried channel have probe charts with equal Gram matrices at every
    atom. -/
theorem gram_eq_of_carriedCurrentChannel {V W : Matrix I I ℂ} (a₀ : Atom)
    (h : C.carriedCurrentChannel V = C.carriedCurrentChannel W) :
    C.carriedAtomProbeChart V a₀ * (C.carriedAtomProbeChart V a₀)ᴴ =
      C.carriedAtomProbeChart W a₀ * (C.carriedAtomProbeChart W a₀)ᴴ := by
  have hα := C.atomChartLength_live a₀
  ext ⟨i, k⟩ ⟨j, m⟩
  have e := congrFun (congrFun h (i, j)) (k, m)
  rw [carriedCurrentChannel_apply V a₀, carriedCurrentChannel_apply W a₀] at e
  exact mul_left_cancel₀ (mul_ne_zero hα (star_ne_zero.2 hα)) e

/-! ### The channels of a bank -/

variable [Nonempty I] (B : NativeBankShoreData C)

omit [Nonempty I] in
/-- The code atom of the root fixes the all-ones vector. -/
theorem bank_line : C.split.codeAtom B.root *ᵥ (1 : I → ℂ) = 1 := by
  simpa using B.line B.root

/-- **The channel of a current of a bank** (Theorem 42.2, `Φ_M = Ad_W E_{Q'}`), read through the selected
placement of the current. -/
def bankChannel (x : B.Label) : Matrix (I × I) (I × I) ℂ :=
  C.carriedCurrentChannel x.selected.representative

/-- **The channel depends only on the current** (Theorem 42.2: two representatives of `M` differ on the
right by a unitary in `Q`, so give the same channel): two placements of one current have one
projection onto it. -/
theorem bankChannel_label (M : NativeBasedCurrentPlacement C B.root B.classes) :
    bankChannel B (ActualCurrentBank.label M) = C.carriedCurrentChannel M.representative := by
  have same : (ActualCurrentBank.label M).selected.occupiedRange = M.occupiedRange :=
    ActualCurrentBank.selected_range _
  obtain ⟨-, -, -, proj, -⟩ :=
    NativeBasedCurrentPlacement.chartChange_sameRange _ M (bank_line B) same
  exact carriedCurrentChannel_eq_of_gram B.root proj

omit [Nonempty I] in
/-- **The channel recovers the current** (Theorem 42.2). -/
theorem bankChannel_injective : Function.Injective (bankChannel B) := by
  intro x y h
  have g := gram_eq_of_carriedCurrentChannel B.root h
  apply Subtype.ext
  rw [← ActualCurrentBank.selected_range x, ← ActualCurrentBank.selected_range y]
  change LinearMap.range (C.carriedAtomProbeChart x.selected.representative B.root).mulVecLin =
    LinearMap.range (C.carriedAtomProbeChart y.selected.representative B.root).mulVecLin
  rw [← complexRowGram_range_eq (C.carriedAtomProbeChart x.selected.representative B.root),
    ← complexRowGram_range_eq (C.carriedAtomProbeChart y.selected.representative B.root), g]

/-- Conjugating by the representative of a placement permutes the atoms. -/
theorem exists_atomPerm (M : NativeBasedCurrentPlacement C B.root B.classes) :
    ∃ p : Equiv.Perm Atom, ∀ a, M.representative * A₀ a * M.representativeᴴ = A₀ (p a) :=
  C.carriedCurrent_atomPermutation_of_channel B.control B.finiteHost B.root (bank_line B) M

/-- **Products** (Section 14): the channel of the product current is the product of the channels. -/
theorem exists_bankChannel_mul (x y : B.Label) :
    ∃ z, bankChannel B z = bankChannel B x * bankChannel B y := by
  obtain ⟨p, hp⟩ := exists_atomPerm B y.selected
  obtain ⟨M, hM⟩ := C.exists_nativeBasedCurrentProduct B.control B.finiteHost x.selected y.selected p hp
  refine ⟨ActualCurrentBank.label M, ?_⟩
  rw [bankChannel_label, hM, ← C.carriedCurrentChannel_product _ _ p y.selected.iso hp]
  rfl

/-- **The identity current** (Section 14: the bank contains `Q`): its channel is the channel of the
representative `1`, the expectation `E_{Q'}`. -/
theorem exists_bankChannel_one : ∃ z, bankChannel B z = C.carriedCurrentChannel 1 := by
  obtain ⟨M, hM⟩ := B.exists_identityBankPlacement
  exact ⟨ActualCurrentBank.label M, by rw [bankChannel_label, hM]⟩

/-- The unit carried channel is a left unit for every bank channel. -/
theorem one_mul_bankChannel (x : B.Label) :
    C.carriedCurrentChannel 1 * bankChannel B x = bankChannel B x := by
  obtain ⟨p, hp⟩ := exists_atomPerm B x.selected
  rw [bankChannel, C.carriedCurrentChannel_product 1 _ p x.selected.iso hp, Matrix.one_mul]

omit [Nonempty I] in
/-- The unit carried channel is a right unit for every bank channel. -/
theorem bankChannel_mul_one (x : B.Label) :
    bankChannel B x * C.carriedCurrentChannel 1 = bankChannel B x := by
  rw [bankChannel, C.carriedCurrentChannel_product _ 1 (Equiv.refl _) (by simp) (fun a => by simp),
    Matrix.mul_one]

/-- **Inverses** (Section 14): the inverse current `M^∨ = W^* Q` has the inverse channel. -/
theorem exists_bankChannel_inv (x : B.Label) :
    ∃ y, bankChannel B x * bankChannel B y = C.carriedCurrentChannel 1 := by
  obtain ⟨p, hp⟩ := exists_atomPerm B x.selected
  obtain ⟨M, hM⟩ := C.exists_nativeBasedCurrentInverse B.control B.finiteHost x.selected p hp
  obtain ⟨p', hp'⟩ := exists_atomPerm B M
  refine ⟨ActualCurrentBank.label M, ?_⟩
  rw [bankChannel_label, bankChannel, C.carriedCurrentChannel_product _ _ p' M.iso hp', hM,
    x.selected.coiso]

end SymPlGH.Decision.Even.Bound
