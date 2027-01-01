module

public import SymPlGH.Decision.Even.Exist.BankDuals
public import SymPlGH.Decision.Even.Exist.BankProducts
public import SymPlGH.Decision.Even.Exist.TransportUnitary
public import SymPlGH.Even.Direct.ExprNaturality
public import SymPlGH.Even.Direct.BankLetterCoordinates
public import SymPlGH.Even.Direct.Table.TableTransportVacuum
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The currents of the banks in both orientations

Section 14 and Theorem 42.1, test 4 (`ω_M` is transparent
for the opposite passage, and the linear dual covector of `ω_(M^v)` is `ω_M^*` under the specified pairing). A
current of an even certificate is a letter of a bank current of the replay table in one of its two orientations. On the
letter `(n_M, false)` its vacuum is the canonical vacuum `ω_M` (`canonVac`); on the genuine dual `(n_M, true)` it is the
conjugate `conj ω_M`, and the inverse current `M^v` represents it: the change of coordinates `U_M` of `BankDuals`,
divided by the scale at which it carries `conj ω_M` to `ω_(M^v)`, is a natural unitary `Φ_M` with `Φ_M (conj ω_M) =
ω_(M^v)` exactly (`dualMap`). The scale has modulus one because `U_M` is unitary and both vacua are unit vectors.

On the letters of the banks (natural numbers, as for the coordinates `strandCoord`) this gives, for every current `x`
of the bank of the shore `s` and orientation `o`: the vacuum `vacN s x o`, the representative `repN s x o` (the
current itself, or its inverse current on the dual orientation) of the same dimension, and the natural unitary
`phiN s x o : (x, o) → (repN s x o, false)` carrying the vacuum to the canonical vacuum of the representative.

* `isNaturalMap_adjoint`: the adjoint of a natural map between words of magic letters is natural.
* `dim_bankN`: all letters of the currents of a bank have the dimension of its chart.
* `canonVac_row`: the canonical vacuum is the conjugate of the row sums of the coordinates times one scale per shore.
* `dualMap`, `dualMap_vac`, `dualMap_iso`, `dualMap_coiso`, `dualMap_natural`.
* `cvacN`, `vacN`, `dualN`, `repN`, `phiN` with their laws.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.NativeOwner
open scoped BigOperators Matrix

section Adjoint

variable {K : Type} [CommRing K] [StarRing K] {dim : ℕ → ℕ} {letters : List ℕ} {n : ℕ} {h : Blocks K}

/-- **The adjoint of a natural map is natural** (Theorem 42.1, test 4: naturality passes to the adjoint by unitarity
of the passages): the blocks of a word of magic letters are self-adjoint. -/
theorem isNaturalMap_adjoint (M : MagicBlocks dim letters n h) {X Y : Word} (oX : MagicBlocks.OnWord letters X)
    (oY : MagicBlocks.OnWord letters Y) {f : List ℕ → List ℕ → K} (nat : IsNaturalMap dim n h X Y f) :
    IsNaturalMap dim n h Y X (fun x y => star (f y x)) := by
  intro i j hi hj x' y vx' vy
  have starSum : ∀ (W : Word) (g : List ℕ → K), sumOver dim W (fun z => star (g z)) = star (sumOver dim W g) :=
    fun W g => sumOver_map_hom dim (starAddEquiv : K ≃+ K).toAddMonoidHom W g
  have e := nat i j hi hj y x' vy vx'
  calc sumOver dim X (fun x => wordBlock n h X j i x' x * star (f y x))
      = star (sumOver dim X (fun x => f y x * wordBlock n h X j i x x')) := by
        rw [← starSum]
        refine sumOver_congr dim X fun x _ => ?_
        rw [star_mul', wordBlock_star M X oX]
        exact mul_comm _ _
    _ = star (sumOver dim Y (fun y'' => wordBlock n h Y j i y y'' * f y'' x')) := by rw [e]
    _ = sumOver dim Y (fun y'' => star (f y'' x') * wordBlock n h Y j i y'' y) := by
        rw [← starSum]
        refine sumOver_congr dim Y fun y'' _ => ?_
        rw [star_mul', wordBlock_star M Y oY]
        exact mul_comm _ _

end Adjoint

/-- A unitary matrix between two finite types identifies their cardinalities. -/
theorem card_eq_of_unitary {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A] (B : Matrix S A ℂ)
    (h₁ : Bᴴ * B = 1) (h₂ : B * Bᴴ = 1) : Fintype.card S = Fintype.card A := by
  apply le_antisymm
  · calc Fintype.card S = (1 : Matrix S S ℂ).rank := Matrix.rank_one.symm
      _ = (B * Bᴴ).rank := by rw [h₂]
      _ ≤ B.rank := Matrix.rank_mul_le_left _ _
      _ ≤ Fintype.card A := Matrix.rank_le_card_width _
  · calc Fintype.card A = (1 : Matrix A A ℂ).rank := Matrix.rank_one.symm
      _ = (Bᴴ * B).rank := by rw [h₁]
      _ ≤ Bᴴ.rank := Matrix.rank_mul_le_left _ _
      _ ≤ Fintype.card S := Matrix.rank_le_card_width _

/-- Summing the indicator of `k` against `f` over `Fin n` gives `f k`. -/
theorem sum_ite_eq_fin' {n : ℕ} (k : ℕ) (hk : k < n) (f : ℕ → ℂ) :
    ∑ c : Fin n, (if k = c.val then f c.val else 0) = f k := by
  rw [Finset.sum_eq_single ⟨k, hk⟩]
  · simp
  · intro c _ hc
    have : k ≠ c.val := fun e => hc (Fin.ext e.symm)
    simp [this]
  · simp

/-- Sums over `Fin n` and `Fin m` of a function of the index agree when `n = m`. -/
theorem sum_fin_congr_dim {M : Type} [AddCommMonoid M] {n m : ℕ} (h : n = m) (f : ℕ → M) :
    ∑ i : Fin n, f i.val = ∑ i : Fin m, f i.val := by
  subst h
  rfl

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

variable (E : EvenTableLetters D DL DR C)

/-! ### The dimension of the bank letters -/

/-- The dimension of the chart of the bank of a shore. -/
def bankDimS : Bool → ℕ
  | false => L.split.blockCount
  | true => T.split.blockCount

/-- **All letters of the currents of a bank have the dimension of its chart** (Section 14): the comparison of the
coordinates of the letter with the chart is unitary. -/
theorem dim_bankN : ∀ (s : Bool) (M : TableBank DL DR s), E.dim (E.bankN s M) = bankDimS (L := L) (T := T) s
  | false, M => by
    have e := card_eq_of_unitary (E.bankBL M) (E.bankBL_iso M) (E.bankBL_coiso M)
    rw [← Fintype.card_congr (E.coordEquiv (bankKey DL DR false M)), Fintype.card_fin, Fintype.card_fin] at e
    exact e
  | true, M => by
    have e := card_eq_of_unitary (E.bankBR M) (E.bankBR_iso M) (E.bankBR_coiso M)
    rw [← Fintype.card_congr (E.coordEquiv (bankKey DL DR true M)), Fintype.card_fin, Fintype.card_fin] at e
    exact e

/-- Any two letters of the strand bank on side `s` have the same dimension. -/
theorem dim_strandBank (s : Bool) (x x' : ℕ)
    (hx : x ∈ EvenTableLetters.strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s)
    (hx' : x' ∈ EvenTableLetters.strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s) :
    E.dim x = E.dim x' := by
  obtain ⟨M, rfl⟩ := hx
  obtain ⟨M', rfl⟩ := hx'
  exact (dim_bankN E s M).trans (dim_bankN E s M').symm

/-! ### The canonical vacuum and the row sums -/

/-- The length of the root atom of the chart of a shore. -/
def shoreLen : Bool → ℂ
  | false => L.codeAtomLength DL.root
  | true => T.codeAtomLength DR.root

/-- **The canonical vacuum is the conjugate of the row sums of the coordinates of the current, times one scale for the
whole shore** (Section 14 and Lemma 14.20). -/
theorem canonVac_row : ∀ (s : Bool) (M : TableBank DL DR s) (a : Fin (E.dim (E.bankN s M))),
    canonVac E s M a.val =
      star (shoreLen (L := L) (T := T) (DL := DL) (DR := DR) s) *
        star (E.K.complexEmbedding (E.strandRow s (E.bankN s M) a.val))
  | false, M, a => by
    have eL : E.strandRow false (E.bankN false M) a.val =
        ∑ v : Fin q, E.bankCoordL M a.val (Classical.arbitrary (Fin q)) v := by
      unfold EvenTableLetters.strandRow
      simp only [E.strandCoord_bankLetter, E.tableBankCoord_fin]
      rfl
    have hα := star_ne_zero.2 (L.atomChartLength_live DL.root)
    rw [eL, E.bankCoordL_rowRead M a, canonVac_readL, star_mul', star_star, ← mul_assoc, star_inv₀]
    simp only [shoreLen, mul_inv_cancel₀ hα, one_mul]
  | true, M, a => by
    have eR : E.strandRow true (E.bankN true M) a.val =
        ∑ v : Fin q, E.bankCoordR M a.val (Classical.arbitrary (Fin q)) v := by
      unfold EvenTableLetters.strandRow
      simp only [E.strandCoord_bankLetter, E.tableBankCoord_fin]
      rfl
    have hα := star_ne_zero.2 (T.atomChartLength_live DR.root)
    rw [eR, E.bankCoordR_rowRead M a, canonVac_readR, star_mul', star_star, ← mul_assoc, star_inv₀]
    simp only [shoreLen, mul_inv_cancel₀ hα, one_mul]

/-! ### The inverse currents -/

variable {E}

/-- The scale at which `U_M` carries the conjugate of the canonical vacuum of `M` to the canonical vacuum of `M^v`. -/
def dualScale (BD : BankDuals E) (s : Bool) (M : TableBank DL DR s) : ℂ :=
  (BD.vacuum s M).choose * bankVacScale (DL := DL) (DR := DR) s (BD.dual s M) *
    (star (bankVacScale (DL := DL) (DR := DR) s M))⁻¹

/-- The dual scale of every bank is nonzero. -/
theorem dualScale_ne_zero (BD : BankDuals E) (s : Bool) (M : TableBank DL DR s) : dualScale BD s M ≠ 0 :=
  mul_ne_zero (mul_ne_zero (BD.vacuum s M).choose_spec.1 (bankVacScale_ne_zero s _))
    (inv_ne_zero (star_ne_zero.2 (bankVacScale_ne_zero s M)))

/-- The dual unitary sends the conjugate canonical vacuum to the dual scale times the canonical
    vacuum of the dual bank. -/
theorem dualScale_spec (BD : BankDuals E) (s : Bool) (M : TableBank DL DR s) (a : ℕ) (ha : a < E.dim (E.bankN s M)) :
    ∑ b : Fin (E.dim (E.bankN s M)), BD.U s M a b.val * star (canonVac E s M b.val) =
      dualScale BD s M * canonVac E s (BD.dual s M) a := by
  have e := (BD.vacuum s M).choose_spec.2 a ha
  have hs := star_ne_zero.2 (bankVacScale_ne_zero (DL := DL) (DR := DR) s M)
  unfold dualScale
  generalize (BD.vacuum s M).choose = c at e ⊢
  simp only [fun b : Fin (E.dim (E.bankN s M)) => bankVacState_read E s M b] at e
  have hv : E.K.complexEmbedding (bankVacMap E s (BD.dual s M) [a] []) =
      bankVacScale (DL := DL) (DR := DR) s (BD.dual s M) * canonVac E s (BD.dual s M) a := by
    simp only [canonVac]
    rw [← mul_assoc, mul_inv_cancel₀ (bankVacScale_ne_zero s _), one_mul]
  rw [hv] at e
  have e' : star (bankVacScale (DL := DL) (DR := DR) s M) *
      ∑ b : Fin (E.dim (E.bankN s M)), BD.U s M a b.val * star (canonVac E s M b.val) =
      star (bankVacScale (DL := DL) (DR := DR) s M) * (c * bankVacScale (DL := DL) (DR := DR) s (BD.dual s M) *
        (star (bankVacScale (DL := DL) (DR := DR) s M))⁻¹ * canonVac E s (BD.dual s M) a) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_congr rfl fun b _ => by ring).trans (e.trans ?_)
    rw [show star (bankVacScale (DL := DL) (DR := DR) s M) * (c * bankVacScale (DL := DL) (DR := DR) s (BD.dual s M) *
        (star (bankVacScale (DL := DL) (DR := DR) s M))⁻¹ * canonVac E s (BD.dual s M) a) =
        (star (bankVacScale (DL := DL) (DR := DR) s M) * (star (bankVacScale (DL := DL) (DR := DR) s M))⁻¹) *
          (c * (bankVacScale (DL := DL) (DR := DR) s (BD.dual s M) * canonVac E s (BD.dual s M) a)) by ring,
      mul_inv_cancel₀ hs, one_mul]
  exact mul_left_cancel₀ hs e'

/-- The unit vector `conj ω_M` has norm one. -/
theorem canonVac_unit' (s : Bool) (M : TableBank DL DR s) :
    ∑ a : Fin (E.dim (E.bankN s M)), star (star (canonVac E s M a.val)) * star (canonVac E s M a.val) = 1 := by
  rw [← canonVac_unit E s M]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [star_star, mul_comm]

/-- **The scale of the inverse current has modulus one.** -/
theorem dualScale_norm (BD : BankDuals E) (s : Bool) (M : TableBank DL DR s) :
    star (dualScale BD s M) * dualScale BD s M = 1 := by
  set d := E.dim (E.bankN s M)
  set v : ℕ → ℂ := fun a => star (canonVac E s M a)
  -- the norm of `U v` is the norm of `v`
  have normU : ∑ b : Fin d, star (∑ a : Fin d, BD.U s M b.val a.val * v a.val) *
      ∑ a : Fin d, BD.U s M b.val a.val * v a.val = 1 := by
    have e : ∀ b : Fin d, star (∑ a : Fin d, BD.U s M b.val a.val * v a.val) *
        ∑ a : Fin d, BD.U s M b.val a.val * v a.val =
        ∑ a : Fin d, ∑ a' : Fin d, star (v a.val) * v a'.val *
          (star (BD.U s M b.val a.val) * BD.U s M b.val a'.val) := by
      intro b
      rw [star_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
      rw [star_mul']
      ring
    simp only [e]
    rw [Finset.sum_comm]
    have e2 : ∀ a : Fin d, ∑ b : Fin d, ∑ a' : Fin d, star (v a.val) * v a'.val *
        (star (BD.U s M b.val a.val) * BD.U s M b.val a'.val) = star (v a.val) * v a.val := by
      intro a
      rw [Finset.sum_comm]
      have e3 : ∀ a' : Fin d, ∑ b : Fin d, star (v a.val) * v a'.val *
          (star (BD.U s M b.val a.val) * BD.U s M b.val a'.val) =
          star (v a.val) * v a'.val * (if a.val = a'.val then 1 else 0) := fun a' => by
        rw [← Finset.mul_sum, BD.iso s M a.val a'.val a.isLt a'.isLt]
      simp only [e3, mul_ite, mul_one, mul_zero, Fin.val_inj, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp only [e2]
    exact canonVac_unit' s M
  -- and `U v = κ ω_(M^v)`
  have hU : ∀ b : Fin d, ∑ a : Fin d, BD.U s M b.val a.val * v a.val =
      dualScale BD s M * canonVac E s (BD.dual s M) b.val := fun b => dualScale_spec BD s M b.val b.isLt
  simp only [hU] at normU
  have hd : E.dim (E.bankN s (BD.dual s M)) = d := BD.dim_dual s M
  have unitD := canonVac_unit E s (BD.dual s M)
  rw [sum_fin_congr_dim hd (fun a => star (canonVac E s (BD.dual s M) a) * canonVac E s (BD.dual s M) a)] at unitD
  rw [← normU]
  rw [show ∑ b : Fin d, star (dualScale BD s M * canonVac E s (BD.dual s M) b.val) *
      (dualScale BD s M * canonVac E s (BD.dual s M) b.val) =
      star (dualScale BD s M) * dualScale BD s M *
        ∑ b : Fin d, star (canonVac E s (BD.dual s M) b.val) * canonVac E s (BD.dual s M) b.val by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [star_mul']; ring]
  rw [unitD, mul_one]

/-- **The natural unitary of an inverse current**: `U_M` divided by its scale, a map from the genuine dual
`(n_M, true)` to the letter of the inverse current. -/
def dualMap (BD : BankDuals E) (s : Bool) (M : TableBank DL DR s) (b a : ℕ) : ℂ :=
  (dualScale BD s M)⁻¹ * BD.U s M b a

/-- **`Φ_M` carries the vacuum `conj ω_M` of the genuine dual to the canonical vacuum of the inverse current.** -/
theorem dualMap_vac (BD : BankDuals E) (s : Bool) (M : TableBank DL DR s) (b : ℕ) (hb : b < E.dim (E.bankN s M)) :
    ∑ a : Fin (E.dim (E.bankN s M)), dualMap BD s M b a.val * star (canonVac E s M a.val) =
      canonVac E s (BD.dual s M) b := by
  simp only [dualMap, mul_assoc, ← Finset.mul_sum]
  rw [dualScale_spec BD s M b hb, ← mul_assoc, inv_mul_cancel₀ (dualScale_ne_zero BD s M), one_mul]

/-- The inverse dual scale has modulus one. -/
theorem dualScale_inv_norm (BD : BankDuals E) (s : Bool) (M : TableBank DL DR s) :
    star (dualScale BD s M)⁻¹ * (dualScale BD s M)⁻¹ = 1 := by
  rw [star_inv₀, ← mul_inv, dualScale_norm, inv_one]

/-- **`Φ_M` is an isometry.** -/
theorem dualMap_iso (BD : BankDuals E) (s : Bool) (M : TableBank DL DR s) (a a' : ℕ)
    (ha : a < E.dim (E.bankN s M)) (ha' : a' < E.dim (E.bankN s M)) :
    ∑ b : Fin (E.dim (E.bankN s M)), star (dualMap BD s M b.val a') * dualMap BD s M b.val a =
      if a' = a then 1 else 0 := by
  simp only [dualMap, star_mul']
  rw [← BD.iso s M a' a ha' ha]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [show star (dualScale BD s M)⁻¹ * star (BD.U s M b.val a') * ((dualScale BD s M)⁻¹ * BD.U s M b.val a) =
    (star (dualScale BD s M)⁻¹ * (dualScale BD s M)⁻¹) * (star (BD.U s M b.val a') * BD.U s M b.val a) by ring,
    dualScale_inv_norm, one_mul]

/-- **`Φ_M` is natural for both strands** (Section 14 and Lemma 14.20): `U_M` carries the mate
passages of the genuine dual
to the passages of the letter of the inverse current. -/
theorem dualMap_natural (BD : BankDuals E) (s t : Bool) (M : TableBank DL DR s) :
    IsNaturalMap E.dim q (tableBlocksC E t) [(E.bankN s M, true)] [(E.bankN s (BD.dual s M), false)]
      (fun y x => dualMap BD s M (y.headD 0) (x.headD 0)) := by
  intro i j hi hj y' x vy' vx
  obtain ⟨b, rfl, hb⟩ := valid_one_letter (M := (E.bankN s (BD.dual s M), false)) vy'
  obtain ⟨a, rfl, ha⟩ := valid_one_letter (M := (E.bankN s M, true)) vx
  have hd : E.dim (E.bankN s (BD.dual s M)) = E.dim (E.bankN s M) := BD.dim_dual s M
  simp only at hb ha
  rw [hd] at hb
  simp only [sumOver, wordBlock_single, hj, ite_true, List.headD_cons]
  rw [sum_fin_congr_dim hd (fun b' => tableBlocksC E t (E.bankN s (BD.dual s M), false) j i b b' *
    dualMap BD s M b' a)]
  simp only [tableBlocksC]
  simp only [fun b' : Fin (E.dim (E.bankN s M)) => BD.pass s M t j i b b'.val hj hi hb b'.isLt]
  -- `Σ_b' (Σ_c Σ_d U b c P c d conj U b' d) Φ b' a = Σ_c U b c P c a / κ`
  have lhs : ∑ b' : Fin (E.dim (E.bankN s M)),
      (∑ c : Fin (E.dim (E.bankN s M)), ∑ d : Fin (E.dim (E.bankN s M)),
        BD.U s M b c.val * E.K.complexEmbedding (E.pass t (E.bankN s M, true) j i c.val d.val) *
          star (BD.U s M b'.val d.val)) * dualMap BD s M b'.val a =
      ∑ c : Fin (E.dim (E.bankN s M)), BD.U s M b c.val *
        E.K.complexEmbedding (E.pass t (E.bankN s M, true) j i c.val a) * (dualScale BD s M)⁻¹ := by
    simp only [dualMap, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    have e : ∀ d : Fin (E.dim (E.bankN s M)), ∑ b' : Fin (E.dim (E.bankN s M)),
        BD.U s M b c.val * E.K.complexEmbedding (E.pass t (E.bankN s M, true) j i c.val d.val) *
          star (BD.U s M b'.val d.val) * ((dualScale BD s M)⁻¹ * BD.U s M b'.val a) =
        BD.U s M b c.val * E.K.complexEmbedding (E.pass t (E.bankN s M, true) j i c.val d.val) *
          (dualScale BD s M)⁻¹ * (if d.val = a then 1 else 0) := by
      intro d
      rw [← BD.iso s M d.val a d.isLt ha, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b' _ => by ring
    simp only [e, mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq_fin a ha (fun d => BD.U s M b c.val *
      E.K.complexEmbedding (E.pass t (E.bankN s M, true) j i c.val d) * (dualScale BD s M)⁻¹)]
  rw [lhs]
  simp only [dualMap]
  exact Finset.sum_congr rfl fun c _ => by ring

/-! ### The currents of a bank on their letters -/

section Labels

variable (E)

/-- The canonical vacuum of the current with the letter `x` of the bank of the shore `s` (zero on the other
letters). -/
def cvacN (s : Bool) (x a : ℕ) : ℂ :=
  if h : ∃ M, bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M = x then canonVac E s h.choose a
  else 0

/-- The canonical vacuum of the numbered bank letter of `M` is the canonical vacuum of `M`. -/
theorem cvacN_bank (s : Bool) (M : TableBank DL DR s) : cvacN E s (E.bankN s M) = canonVac E s M := by
  funext a
  have h : ∃ N, bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s N = E.bankN s M := ⟨M, rfl⟩
  simp only [cvacN, h, dite_true]
  rw [EvenTableLetters.bankLetter_injective s h.choose_spec]

/-- **The vacuum of a current in an orientation**: the canonical vacuum, its conjugate on the genuine dual. -/
def vacN (s : Bool) (x : ℕ) (o : Bool) (a : ℕ) : ℂ := if o then star (cvacN E s x a) else cvacN E s x a

/-- **The vacuum of a current is natural for the passage of the opposite strand** (Section 14), in both
orientations. -/
theorem vacN_natural (s : Bool) (x : ℕ)
    (hx : x ∈ EvenTableLetters.strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s)
    (o : Bool) :
    IsNaturalState E.dim q (tableBlocksC E (!s)) [(x, o)] (fun y => vacN E s x o (y.headD 0)) := by
  obtain ⟨M, rfl⟩ := hx
  cases o
  · simpa only [vacN, cvacN_bank, Bool.false_eq_true, ite_false] using canonVac_natural E s M
  · simpa only [vacN, cvacN_bank, ite_true] using canonVac_star_natural E s M

/-- The canonical vacuum on the letters of a bank is the conjugate of the row sums times one scale per shore. -/
theorem cvacN_row (s : Bool) (x : ℕ)
    (hx : x ∈ EvenTableLetters.strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s)
    (a : ℕ) (ha : a < E.dim x) :
    cvacN E s x a = star (shoreLen (L := L) (T := T) (DL := DL) (DR := DR) s) *
      star (E.K.complexEmbedding (E.strandRow s x a)) := by
  obtain ⟨M, rfl⟩ := hx
  rw [cvacN_bank]
  exact canonVac_row E s M ⟨a, ha⟩

variable {E}

/-- The letter of the inverse current of the current with the letter `x` (`x` on the other letters). -/
def dualN (BD : BankDuals E) (s : Bool) (x : ℕ) : ℕ :=
  if h : ∃ M, bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M = x then
    E.bankN s (BD.dual s h.choose) else x

/-- The dual of the numbered bank letter of `M` is the numbered bank letter of the dual of `M`. -/
theorem dualN_bank (BD : BankDuals E) (s : Bool) (M : TableBank DL DR s) :
    dualN BD s (E.bankN s M) = E.bankN s (BD.dual s M) := by
  have h : ∃ N, bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s N = E.bankN s M := ⟨M, rfl⟩
  simp only [dualN, h, dite_true]
  rw [EvenTableLetters.bankLetter_injective s h.choose_spec]

/-- **The representative of an oriented current**: the current itself, or its inverse current on the genuine
dual. -/
def repN (BD : BankDuals E) (s : Bool) (x : ℕ) (o : Bool) : ℕ := if o then dualN BD s x else x

/-- The representative of every letter of the strand bank is a bank letter. -/
theorem repN_mem (BD : BankDuals E) (s : Bool) (x : ℕ)
    (hx : x ∈ EvenTableLetters.strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s)
    (o : Bool) :
    repN BD s x o ∈ EvenTableLetters.strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s := by
  obtain ⟨M, rfl⟩ := hx
  cases o
  · exact ⟨M, rfl⟩
  · simp only [repN, ite_true, dualN_bank]
    exact ⟨_, rfl⟩

/-- The representative of every letter of the strand bank has its dimension. -/
theorem dim_repN (BD : BankDuals E) (s : Bool) (x : ℕ)
    (hx : x ∈ EvenTableLetters.strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s)
    (o : Bool) : E.dim (repN BD s x o) = E.dim x :=
  dim_strandBank E s _ _ (repN_mem BD s x hx o) hx

/-- **The natural unitary of an oriented current onto its representative**: the identity on `(x, false)`, the
normalized change of coordinates `Φ_M` of the inverse current on the genuine dual. -/
def phiN (BD : BankDuals E) (s : Bool) (x : ℕ) (o : Bool) (b a : ℕ) : ℂ :=
  if o then
    (if h : ∃ M, bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M = x then
      dualMap BD s h.choose b a else 0)
  else if b = a then 1 else 0

/-- The map `φ` of the numbered bank letter of `M` at `true` is the dual map of `M`. -/
theorem phiN_bank_true (BD : BankDuals E) (s : Bool) (M : TableBank DL DR s) :
    phiN BD s (E.bankN s M) true = dualMap BD s M := by
  funext b a
  have h : ∃ N, bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s N = E.bankN s M := ⟨M, rfl⟩
  simp only [phiN, h, dite_true, ite_true]
  rw [EvenTableLetters.bankLetter_injective s h.choose_spec]

/-- The map `phiN` read on one-letter assignments. -/
def phiL (BD : BankDuals E) (s : Bool) (x : ℕ) (o : Bool) (y w : List ℕ) : ℂ := phiN BD s x o (y.headD 0) (w.headD 0)

/-- **The natural unitary of an oriented current is natural for both strands.** -/
theorem phiL_natural (BD : BankDuals E) (s t : Bool) (x : ℕ)
    (hx : x ∈ EvenTableLetters.strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s)
    (o : Bool) :
    IsNaturalMap E.dim q (tableBlocksC E t) [(x, o)] [(repN BD s x o, false)] (phiL BD s x o) := by
  obtain ⟨M, rfl⟩ := hx
  cases o
  · have nat := isNaturalMap_identity (dim := E.dim) (n := q) (h := tableBlocksC E t) [(E.bankN s M, false)]
    intro i j hi hj y' w vy' vw
    obtain ⟨b, rfl, hb⟩ := valid_one_letter (M := (E.bankN s M, false)) vy'
    obtain ⟨a, rfl, ha⟩ := valid_one_letter (M := (E.bankN s M, false)) vw
    have e := nat i j hi hj [b] [a] vy' vw
    have h1 : ∀ c : ℕ, phiL BD s (E.bankN s M) false [c] [a] = if [c] = [a] then 1 else 0 := fun c => by
      simp [phiL, phiN]
    have h2 : ∀ c : ℕ, phiL BD s (E.bankN s M) false [b] [c] = if [b] = [c] then 1 else 0 := fun c => by
      simp [phiL, phiN]
    simp only [repN, Bool.false_eq_true, ite_false]
    simp only [sumOver] at e ⊢
    simp only [h1, h2]
    exact e
  · simp only [repN, ite_true, dualN_bank]
    have nat := dualMap_natural BD s t M
    intro i j hi hj y' w vy' vw
    have e := nat i j hi hj y' w vy' vw
    simpa only [phiL, phiN_bank_true] using e

/-- **The natural unitary of an oriented current is an isometry.** -/
theorem phiN_iso (BD : BankDuals E) (s : Bool) (x : ℕ)
    (hx : x ∈ EvenTableLetters.strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s)
    (o : Bool) (a a' : ℕ) (ha : a < E.dim x) (ha' : a' < E.dim x) :
    ∑ b : Fin (E.dim (repN BD s x o)), star (phiN BD s x o b.val a') * phiN BD s x o b.val a =
      if a' = a then 1 else 0 := by
  rw [sum_fin_congr_dim (dim_repN BD s x hx o) (fun b => star (phiN BD s x o b a') * phiN BD s x o b a)]
  obtain ⟨M, rfl⟩ := hx
  cases o
  · simp only [phiN, Bool.false_eq_true, ite_false, apply_ite star, star_one, star_zero, ite_mul, one_mul,
      zero_mul]
    exact sum_ite_eq_fin a' ha' (fun b => if b = a then (1 : ℂ) else 0)
  · rw [phiN_bank_true]
    exact dualMap_iso BD s M a a' ha ha'

/-- **The natural unitary of an oriented current carries its vacuum to the canonical vacuum of the
representative.** -/
theorem phiN_vac (BD : BankDuals E) (s : Bool) (x : ℕ)
    (hx : x ∈ EvenTableLetters.strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s)
    (o : Bool) (b : ℕ) (hb : b < E.dim x) :
    ∑ a : Fin (E.dim x), phiN BD s x o b a.val * vacN E s x o a.val = cvacN E s (repN BD s x o) b := by
  obtain ⟨M, rfl⟩ := hx
  cases o
  · simp only [repN, phiN, vacN, Bool.false_eq_true, ite_false, ite_mul, one_mul, zero_mul]
    exact sum_ite_eq_fin' b hb (fun a => cvacN E s (E.bankN s M) a)
  · simp only [repN, phiN_bank_true, vacN, ite_true, dualN_bank, cvacN_bank]
    exact dualMap_vac BD s M b hb

/-- **The adjoint of the natural unitary carries the canonical vacuum of the representative back to the vacuum.** -/
theorem phiN_adjVac (BD : BankDuals E) (s : Bool) (x : ℕ)
    (hx : x ∈ EvenTableLetters.strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s)
    (o : Bool) (a : ℕ) (ha : a < E.dim x) :
    ∑ b : Fin (E.dim (repN BD s x o)), star (phiN BD s x o b.val a) * cvacN E s (repN BD s x o) b.val =
      vacN E s x o a := by
  have hd := dim_repN BD s x hx o
  have e : ∀ b : Fin (E.dim (repN BD s x o)), cvacN E s (repN BD s x o) b.val =
      ∑ a' : Fin (E.dim x), phiN BD s x o b.val a'.val * vacN E s x o a'.val :=
    fun b => (phiN_vac BD s x hx o b.val (hd ▸ b.isLt)).symm
  simp only [e, Finset.mul_sum]
  rw [Finset.sum_comm]
  have e2 : ∀ a' : Fin (E.dim x), ∑ b : Fin (E.dim (repN BD s x o)),
      star (phiN BD s x o b.val a) * (phiN BD s x o b.val a'.val * vacN E s x o a'.val) =
      (if a = a'.val then 1 else 0) * vacN E s x o a'.val := by
    intro a'
    rw [← phiN_iso BD s x hx o a'.val a a'.isLt ha, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => by ring
  simp only [e2, ite_mul, one_mul, zero_mul]
  exact sum_ite_eq_fin' a ha (fun a' => vacN E s x o a')

end Labels

end SymPlGH.Decision.Even.Exist
