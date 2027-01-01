module

public import SymPlGH.Paper.Section14LeafF8SideAlgebra
public import SymPlGH.Paper.Section14LeafF8
public import SymPlGH.Problem.Actual.ActualCurrentBank
public import SymPlGH.Problem.Native.NativeCarriedAtomProjector
public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardReturnSquare
public import SymPlGH.Even.Direct.CarrierMaximalCodePassage

/-!
# The matrix `T` of the weight of `F₈` as a placed current of the left side

Section 14, the paragraph on `F₈`, "The weights": Step 5 of the proof of Lemma 14.13 with `a = 3`, `b = 1` gives
`V_y = T` for every `y`, the permutation matrix of `x ↦ 3x`, and `M̂_{f'} = T 𝒜_L`. This file places `T` as a current
of the left side, for a presentation whose block reads `ζ^{xy}` and a palette of order dividing `2` on each shore:

* `weightChannel_mem`: the channel `Y ↦ T Y Tᴴ` is a native anchored channel, placed by the channel gadget of the
  weight of `Section14LeafF8Gadgets` (table `512 [c = 3a] [d = 3b]`);
* `carriedCurrentChannel_matT`: the carried channel of `T` is that channel after the least expectation, so it is a
  native anchored channel (`carriedChannel_matT`);
* `exists_weightPlacement`: for every selected left shore with its bank data there is a placed based current with
  representative `T`, its component permutation the identity (the bank classes contain the parity classes,
  `classes_of_parity`), and its support projector placed natively;
* `exists_label_reaching_pieces`: the bank label of that current has an isometric chart reaching `T` and its two
  pieces `T (1 ± X⁴)/2`, the pieces of `restrictedPassage_pieces`; `exists_label_reaching_pieces_route` states it at
  the entrance of the route.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.LeafF8

open SymPlGH.TwoSorted SymPlGH SymPlGH.CopyPartition SymPlGH.Paper.Examples14
open SymPlGH.TwoSorted.MarkedRectangularOperator (neutralChannelWord)
open scoped Matrix

local notation "entries" => SymPlGH.ChannelProjection.entries

/-! ### The matrix `T` -/

theorem c0_iff (u w : Fin 8) : c0 u w ↔ zc u = 3 * zc w := by
  unfold c0
  rw [natCast_val_eq, natCast_val_eq]

theorem c4_iff (u w : Fin 8) : c4 u w ↔ zc u = 3 * zc w + 4 := by
  unfold c4
  rw [natCast_val_eq, natCast_val_eq]

theorem matT_apply (u w : Fin 8) : matT u w = if zc u = 3 * zc w then 1 else 0 :=
  if_congr (c0_iff u w) rfl rfl

theorem matT_symm (u w : Fin 8) : matT u w = matT w u := by
  rw [matT_apply, matT_apply]
  have key : ∀ x y : ZMod 8, x = 3 * y ↔ y = 3 * x := by decide
  exact if_congr (key _ _) rfl rfl

theorem matT_mul_self : matT * matT = 1 := by
  ext u w
  rw [Matrix.mul_apply]
  simp only [matT_apply, ite_mul, one_mul, zero_mul]
  rw [Matrix.one_apply]
  have key : ∀ x y : ZMod 8, x = 3 * (3 * y) ↔ x = y := by decide
  calc (∑ v : Fin 8, if zc u = 3 * zc v then (if zc v = 3 * zc w then (1 : ℂ) else 0) else 0)
      = ∑ v : Fin 8, if zc v = 3 * zc w then (if zc u = 3 * zc v then (1 : ℂ) else 0) else 0 := by
        refine Finset.sum_congr rfl fun v _ => ?_
        split_ifs <;> rfl
    _ = if zc u = 3 * (3 * zc w) then 1 else 0 := sum_zc_ite (3 * zc w) _
    _ = if u = w then 1 else 0 := if_congr (key _ _) rfl rfl

theorem matT_conjTranspose : matTᴴ = matT := by
  ext u w
  rw [Matrix.conjTranspose_apply, matT_symm, matT_apply]
  split_ifs <;> simp

theorem matT_iso : matTᴴ * matT = 1 := by rw [matT_conjTranspose, matT_mul_self]

theorem matT_coiso : matT * matTᴴ = 1 := by rw [matT_conjTranspose, matT_mul_self]

theorem matT_mulVec_one : matT *ᵥ (1 : Fin 8 → ℂ) = 1 := by
  funext u
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
  rw [Finset.sum_congr rfl fun w _ => matT_symm u w]
  simp only [matT_apply]
  exact sum_zc_ite (3 * zc u) (fun _ => 1)

/-- The two pieces of `T`: `T (1 + X⁴)/2` and `T (1 - X⁴)/2`. -/
theorem piece_eq (s : Bool) : piece s = matT * ((2 : ℂ)⁻¹ • (X2 0 + (if s then -1 else 1 : ℂ) • X2 2)) := by
  have tX : ∀ u w : Fin 8, (matT * X2 2) u w = if zc u = 3 * zc w + 4 then 1 else 0 := by
    intro u w
    rw [Matrix.mul_apply]
    simp only [matT_apply, X2, mul_ite, mul_one, mul_zero]
    have key : ∀ x y : ZMod 8, (x = 3 * (y + -tr 2)) ↔ (x = 3 * y + 4) := by decide
    calc (∑ v : Fin 8, if zc w = zc v + tr 2 then (if zc u = 3 * zc v then (1 : ℂ) else 0) else 0)
        = ∑ v : Fin 8, if zc v = zc w + -tr 2 then (if zc u = 3 * zc v then (1 : ℂ) else 0) else 0 := by
          refine Finset.sum_congr rfl fun v _ => if_congr ⟨fun h => by rw [h]; ring, fun h => by rw [h]; ring⟩
            rfl rfl
      _ = if zc u = 3 * (zc w + -tr 2) then 1 else 0 := sum_zc_ite _ _
      _ = _ := if_congr (key _ _) rfl rfl
  ext u w
  rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_smul, X2_zero, Matrix.mul_one, Matrix.smul_apply,
    Matrix.add_apply, Matrix.smul_apply, tX]
  rw [matT_apply]
  cases s
  · simp only [piece, matTkeep, c0_iff, c4_iff, Bool.false_eq_true, ite_false, smul_eq_mul]
    ring
  · simp only [piece, matTshift, c0_iff, c4_iff, ite_true, smul_eq_mul]
    ring

/-! ### The channel `Y ↦ T Y Tᴴ` -/

/-- The Kraus factor with the single Kraus matrix `T`. -/
def weightKraus : Matrix (Fin 8 × Fin 8) Unit ℂ := Matrix.of fun p _ => matT p.2 p.1

theorem adjacentKraus_weightKraus : adjacentKraus weightKraus () = matT := rfl

/-- **The channel of the weight** `Y ↦ T Y Tᴴ`. -/
def weightChannel : Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) ℂ := normalizedGramChannel weightKraus 1

theorem weightChannel_mulVec (Y : Matrix (Fin 8) (Fin 8) ℂ) :
    weightChannel *ᵥ entries Y = entries (matT * (Y * matTᴴ)) := by
  unfold weightChannel
  rw [normalizedGramChannel_kraus, Fintype.sum_unique, adjacentKraus_weightKraus, Nat.cast_one, inv_one, one_smul]

theorem weightChannel_apply (a b c d : Fin 8) :
    weightChannel (a, b) (c, d) = weightInd (zc a) (zc b) (zc c) (zc d) := by
  unfold weightChannel normalizedGramChannel adjacentChoiOperator
  simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, weightKraus,
    Fintype.sum_unique, Nat.cast_one, inv_one, one_smul]
  rw [matT_apply a c, matT_apply b d]
  unfold weightInd
  have key : ∀ x y : ZMod 8, x = 3 * y ↔ y = 3 * x := by decide
  simp only [key (zc a) (zc c), key (zc b) (zc d)]
  by_cases h1 : zc c = 3 * zc a <;> by_cases h2 : zc d = 3 * zc b <;> simp [h1, h2]

theorem weightKraus_covariance :
    (∑ z, adjacentKraus weightKraus z * (adjacentKraus weightKraus z)ᴴ) =
      ((1 : ℕ) : ℂ) • (1 : Matrix (Fin 8) (Fin 8) ℂ) := by
  rw [Fintype.sum_unique, adjacentKraus_weightKraus, matT_coiso, Nat.cast_one, one_smul]

theorem weightKraus_covariance' :
    (∑ z, (adjacentKraus weightKraus z)ᴴ * adjacentKraus weightKraus z) =
      ((1 : ℕ) : ℂ) • (1 : Matrix (Fin 8) (Fin 8) ℂ) := by
  rw [Fintype.sum_unique, adjacentKraus_weightKraus, matT_iso, Nat.cast_one, one_smul]

theorem weightChannel_uniform : weightChannel *ᵥ (fun _ => 1) = fun _ => 1 := by
  have h := normalizedGramChannel_eigenline weightKraus Nat.one_pos (fun _ => (1 : ℂ)) (fun _ => 1)
    (fun z => by rw [Subsingleton.elim z (), adjacentKraus_weightKraus, one_smul]; exact matT_mulVec_one)
    (by simp)
  have e : entries (Matrix.vecMulVec (fun _ : Fin 8 => (1 : ℂ)) (star fun _ => 1)) = fun _ => 1 := by
    funext p
    simp [SymPlGH.ChannelProjection.entries, Matrix.vecMulVec_apply]
  rw [e] at h
  exact h

variable {P : Presentation 8 8} {R : ResiduePalette P} (hL : R.leftOrder ∣ 2) (hR : R.rightOrder ∣ 2)
  (fourier : ∀ x y : Fin 8, P.field.complexEmbedding (P.block x y) = e (x.val * y.val))

include hL hR fourier in
/-- **The channel of the weight is a native anchored channel** on the left colour wire of `F₈`, placed by the channel
gadget of the weight. -/
theorem weightChannel_mem :
    NativeAnchoredChannel R (neutralChannelWord false) (physicalChannelNumbering leftColour)
      P.field.complexEmbedding weightChannel := by
  refine ⟨⟨weightOperator R hL hR, (2 : P.field.K) ^ 9, ?_, ?_⟩,
    ⟨Unit, inferInstance, weightKraus, 1, Nat.one_pos, rfl⟩,
    normalizedGramChannel_identity weightKraus Nat.one_pos weightKraus_covariance,
    normalizedGramChannel_adjoint_identity weightKraus Nat.one_pos weightKraus_covariance',
    weightChannel_uniform⟩
  · intro h
    have := congrArg P.field.complexEmbedding h
    rw [complexEmbedding_two_pow, map_zero] at this
    norm_num at this
  · ext ⟨a, b⟩ ⟨c, d⟩
    simp only [Matrix.map_apply, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, complexEmbedding_two_pow,
      weightChannel_apply]
    change P.field.complexEmbedding ((weightOperator R hL hR).table ![.inl a, .inl b] ![.inl c, .inl d]) = _
    rw [table_weightOperator R hL hR P.field.complexEmbedding fourier]
    norm_num

/-! ### The carried channel of `T` -/

section Carried

variable (C : NativeUniformCodeModel R false leftColour P.field.complexEmbedding)

/-- **The carried channel of `T` is the channel of the weight after the least expectation.** -/
theorem carriedCurrentChannel_matT : C.carriedCurrentChannel matT = weightChannel * C.expectation := by
  apply ext_entries
  intro Y
  rw [← Matrix.mulVec_mulVec, ← C.carriedCurrentChannel_one]
  unfold NativeUniformCodeModel.carriedCurrentChannel
  rw [normalizedGramChannel_kraus, normalizedGramChannel_kraus, weightChannel_mulVec]
  congr 1
  have h (W : Matrix (Fin 8) (Fin 8) ℂ) (z : Fin C.split.blockCount) :
      adjacentKraus (leftKrausFactor W (C.codeAtomMatrix.submatrix Prod.swap id)) z =
        W * adjacentKraus (C.codeAtomMatrix.submatrix Prod.swap id) z := rfl
  simp only [h, Matrix.one_mul, Nat.cast_one, inv_one, one_smul, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.conjTranspose_mul, Matrix.mul_assoc]

include hL hR fourier in
/-- **The carried channel of `T` is a native anchored channel.** -/
theorem carriedChannel_matT :
    NativeAnchoredChannel R (neutralChannelWord false) (physicalChannelNumbering leftColour)
      P.field.complexEmbedding (C.carriedCurrentChannel matT) := by
  rw [carriedCurrentChannel_matT]
  exact NativeAnchoredChannel.series (physicalChannelNumbering_complete leftColour leftColour_complete)
    C.member.1 (weightChannel_mem hL hR fourier)

/-! ### The placed current -/

include hL hR fourier in
/-- The components of `T` with the identity permutation of the bank classes. -/
theorem matT_components (DL : NativeBankShoreData C) (i j : Fin 8)
    (h : Quotient.mk DL.classes i ≠ (Equiv.refl _) (Quotient.mk DL.classes j)) : matT i j = 0 := by
  rw [matT_apply]
  refine ite_eq_right fun hij => h (Quotient.sound ?_)
  refine classes_of_parity (hL := hL) (hR := hR) (fourier := fourier) C DL i j ?_
  rw [hij]
  have key : ∀ y : ZMod 8, 4 * (3 * y - y) = 0 := by decide
  exact key _

include hL hR fourier in
/-- **The matrix `T` of the weight is a placed based current of the left side** of `F₈`: for every selected left
shore with its bank data there is a native based current placement with representative `T`. -/
theorem exists_weightPlacement (DL : NativeBankShoreData C) :
    ∃ M : NativeBasedCurrentPlacement C DL.root DL.classes, M.representative = matT := by
  have source := carriedChannel_matT hL hR fourier C
  obtain ⟨G, s, live, read⟩ := C.exists_nativeCarriedAtomProjector leftColour_complete ⟨0⟩
    DL.finiteHost _ Nat.one_pos source matT matT_iso matT_coiso DL.root (C.mem_carriedAtomKrausSpan matT)
    DL.control.mirror DL.control.conjugate DL.control.compatible DL.control.edge DL.control.left DL.control.right
  exact ⟨⟨matT, matT_iso, matT_coiso, matT_mulVec_one, Equiv.refl _,
    matT_components hL hR fourier C DL, source, G, Units.mk0 s live, read⟩, rfl⟩

/-- A matrix of the form `T Q` with `Q` in the code lies in the range of the carried chart of `T`. -/
theorem mem_range_chart (Q : Matrix (Fin 8) (Fin 8) ℂ) (hQ : Q ∈ C.codeAtoms.code) (root : Fin C.split.blockCount) :
    ∃ y, C.carriedAtomProbeChart matT root *ᵥ y = entries (matT * Q) := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hQ
  have hc' : ∑ a : Fin C.split.blockCount, c a • C.split.codeAtom a = Q := hc
  refine (C.carriedAtomProbeChart_range matT root _ (C.mem_carriedAtomKrausSpan matT) _).mp ?_
  refine (C.mem_carriedAtomKrausSpan matT (matT * Q)).mpr ⟨c, ?_⟩
  rw [← hc', Matrix.mul_sum]
  simp only [Matrix.mul_smul]

include hL hR fourier in
/-- **A bank label of the left side whose chart reaches `T` and its two pieces**: for every selected left shore with
its bank data there are a placed current with representative `T` and, for its bank label, the carried chart `V` of the
selected placement, an isometry whose range contains `T`, `T (1 + X⁴)/2` and `T (1 - X⁴)/2`. These are the charts
to which `restrictedPassage_pieces` applies. -/
theorem exists_label_reaching_pieces (DL : NativeBankShoreData C) :
    ∃ M : NativeBasedCurrentPlacement C DL.root DL.classes, M.representative = matT ∧
      (C.carriedAtomProbeChart (ActualCurrentBank.label M).selected.representative DL.root)ᴴ *
          C.carriedAtomProbeChart (ActualCurrentBank.label M).selected.representative DL.root = 1 ∧
      (∃ y, C.carriedAtomProbeChart (ActualCurrentBank.label M).selected.representative DL.root *ᵥ y =
          fun p => matT p.1 p.2) ∧
      ∀ s : Bool, ∃ y, C.carriedAtomProbeChart (ActualCurrentBank.label M).selected.representative DL.root *ᵥ y =
        fun p => piece s p.1 p.2 := by
  obtain ⟨M, hM⟩ := exists_weightPlacement hL hR fourier C DL
  let N := (ActualCurrentBank.label M).selected
  have range : N.occupiedRange = M.occupiedRange := ActualCurrentBank.selected_range (ActualCurrentBank.label M)
  have reach : ∀ v, (∃ y, C.carriedAtomProbeChart matT DL.root *ᵥ y = v) →
      ∃ y, C.carriedAtomProbeChart N.representative DL.root *ᵥ y = v := by
    rintro v ⟨y, hy⟩
    have mem : v ∈ M.occupiedRange := by
      rw [NativeBasedCurrentPlacement.occupiedRange, hM]
      exact ⟨y, hy⟩
    rw [← range] at mem
    obtain ⟨y', hy'⟩ := mem
    exact ⟨y', hy'⟩
  have code (s : Bool) : (2 : ℂ)⁻¹ • (X2 0 + (if s then -1 else 1 : ℂ) • X2 2) ∈ C.codeAtoms.code :=
    Submodule.smul_mem _ _ (Submodule.add_mem _ (translation_mem_code R hL hR fourier DL.finiteHost C 0)
      (Submodule.smul_mem _ _ (translation_mem_code R hL hR fourier DL.finiteHost C 2)))
  refine ⟨M, hM, C.carriedAtomProbeChart_isometry _ N.iso N.coiso DL.root, ?_, fun s => ?_⟩
  · refine reach _ ?_
    obtain ⟨y, hy⟩ := mem_range_chart C 1 (by
      rw [← C.codeAtoms.total]
      exact Submodule.sum_mem _ fun a _ => C.codeAtoms.atom_mem a) DL.root
    refine ⟨y, ?_⟩
    rw [hy, Matrix.mul_one]
    rfl
  · refine reach _ ?_
    obtain ⟨y, hy⟩ := mem_range_chart C _ (code s) DL.root
    refine ⟨y, ?_⟩
    rw [hy, ← piece_eq]
    rfl

end Carried

end SymPlGH.Paper.LeafF8
