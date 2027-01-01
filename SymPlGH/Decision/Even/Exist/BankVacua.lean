module

public import SymPlGH.Decision.Even.Exist.BankDuals
public import SymPlGH.Decision.Even.Exist.WholeTable
public import SymPlGH.Even.Direct.Table.TableTransfer
public import SymPlGH.Even.Direct.FlaggedVacua

/-!
# The canonical vacua of the banks of the replay table

Section 14 (`omega_M := W P_0 / d_Q^(1/2) = X_0` is a unit vector of
`M`, `omega_(M^v) = omega_M^*`, and opposite transparency), read in the coordinates of the letters of the replay table
and in `ℂ`. The vacuum of a current `M` of a bank is its coupon divided by the scale of the placed vacuum
(`canonVac`); it is the column of the comparison of the letter coordinates with the chart of the current at the root
atom (`canonVac_read`), so it is a unit vector (`canonVac_unit`). It is natural for the passage of the opposite strand
on the letter of `M` (`canonVac_natural`), and its conjugate is natural on the genuine dual `(n_M, true)`
(`canonVac_star_natural`).

* `IsNaturalState.map`, `IsNaturalMap.map`: naturality passes to the images under a ring homomorphism.
* `IsNaturalState.smul`, `IsNaturalState.unflag`: scaling, and the converse of the flag of a natural state.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Decision.Even.Cert
open scoped BigOperators

section Transfer

variable {K K' : Type} [CommRing K] [CommRing K'] (φ : K →+* K') {dim : ℕ → ℕ} {n : ℕ} {h : Blocks K}

/-- **Naturality passes to the images under a ring homomorphism.** -/
theorem IsNaturalState.map {W : Word} {t : List ℕ → K} (nat : IsNaturalState dim n h W t) :
    IsNaturalState dim n (mapBlocks φ h) W (fun y => φ (t y)) := by
  intro i j hi hj y' vy'
  have e := congrArg φ (nat i j hi hj y' vy')
  rw [map_sumOver] at e
  simp only [map_mul, map_wordBlock] at e
  rw [e]
  split_ifs <;> simp

/-- **Naturality of maps passes to the images under a ring homomorphism.** -/
theorem IsNaturalMap.map {X Y : Word} {f : List ℕ → List ℕ → K} (nat : IsNaturalMap dim n h X Y f) :
    IsNaturalMap dim n (mapBlocks φ h) X Y (fun y x => φ (f y x)) := by
  intro i j hi hj y' x vy' vx
  have e := congrArg φ (nat i j hi hj y' x vy' vx)
  rw [map_sumOver, map_sumOver] at e
  simp only [map_mul, map_wordBlock] at e
  exact e

end Transfer

section Scale

variable {K : Type} [CommRing K] {dim : ℕ → ℕ} {n : ℕ} {h : Blocks K}

/-- A scalar multiple of a natural state is natural. -/
theorem IsNaturalState.smul {W : Word} {t : List ℕ → K} (c : K) (nat : IsNaturalState dim n h W t) :
    IsNaturalState dim n h W (fun y => c * t y) := by
  intro i j hi hj y' vy'
  have e := nat i j hi hj y' vy'
  calc sumOver dim W (fun y => wordBlock n h W j i y' y * (c * t y))
        = c * sumOver dim W (fun y => wordBlock n h W j i y' y * t y) := by
          rw [← sumOver_mul_left]
          exact sumOver_congr dim W fun y _ => by ring
    _ = _ := by rw [e]; split_ifs <;> simp

/-- A scalar multiple of a natural map is natural. -/
theorem IsNaturalMap.smul {X Y : Word} {f : List ℕ → List ℕ → K} (c : K) (nat : IsNaturalMap dim n h X Y f) :
    IsNaturalMap dim n h X Y (fun y x => c * f y x) := by
  intro i j hi hj y' x vy' vx
  have e := nat i j hi hj y' x vy' vx
  calc sumOver dim Y (fun y => wordBlock n h Y j i y' y * (c * f y x))
        = c * sumOver dim Y (fun y => wordBlock n h Y j i y' y * f y x) := by
          rw [← sumOver_mul_left]
          exact sumOver_congr dim Y fun y _ => by ring
    _ = c * sumOver dim X (fun x' => f y' x' * wordBlock n h X j i x' x) := by rw [e]
    _ = _ := by
          rw [← sumOver_mul_left]
          exact sumOver_congr dim X fun x' _ => by ring

variable [StarRing K]

/-- **The converse of the flag**: a state natural on the genuine dual `[(m, true)]` gives, conjugated, a state
natural on `[(m, false)]`, for self-adjoint blocks with the mates on the dual letter. -/
theorem IsNaturalState.unflag {m : ℕ}
    (selfAdjoint : ∀ j i a b, star (h (m, true) j i a b) = h (m, true) j i b a)
    (mate : ∀ j i a b, h (m, true) j i a b = h (m, false) i j b a)
    {t : List ℕ → K} (nat : IsNaturalState dim n h [(m, true)] t) :
    IsNaturalState dim n h [(m, false)] (fun l => star (t l)) := by
  intro i j hi hj y' vy'
  obtain ⟨a', rfl, ha'⟩ := valid_one_letter (M := (m, false)) vy'
  have e := nat j i hj hi [a'] (List.Forall₂.cons ha' List.Forall₂.nil)
  simp only [sumOver, wordBlock_single, hi, ite_true] at e
  simp only [sumOver, wordBlock_single, hj, ite_true]
  have e' := congrArg star e
  rw [star_sum] at e'
  calc ∑ b : Fin (dim (m, false).1), h (m, false) j i a' b.val * star (t [b.val])
        = ∑ b : Fin (dim (m, true).1), star (h (m, true) i j a' b.val * t [b.val]) :=
          Finset.sum_congr rfl fun b _ => by rw [star_mul', selfAdjoint, mate, mul_comm]
    _ = _ := by
          rw [e']
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij, Ne.symm hij]

end Scale

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

variable (E : EvenTableLetters D DL DR C)

/-- The scale of the placed vacuum of a current, read in the letter coordinates. -/
def bankVacScale : (s : Bool) → TableBank DL DR s → ℂ
  | false, M => EvenTableLetters.vacScaleL (DR := DR) M
  | true, M => EvenTableLetters.vacScaleR (DL := DL) M

/-- The vacuum scale of every bank table is nonzero. -/
theorem bankVacScale_ne_zero : ∀ (s : Bool) (M : TableBank DL DR s), bankVacScale (DL := DL) (DR := DR) s M ≠ 0
  | false, M => EvenTableLetters.vacScaleL_ne_zero (DR := DR) M
  | true, M => EvenTableLetters.vacScaleR_ne_zero (DL := DL) M

/-- **The canonical vacuum of a current** (Section 14): its vacuum coupon divided by the scale of the placed vacuum,
on the letter `(n_M, false)`. -/
def canonVac (s : Bool) (M : TableBank DL DR s) (a : ℕ) : ℂ :=
  (bankVacScale (DL := DL) (DR := DR) s M)⁻¹ * E.K.complexEmbedding (bankVacMap E s M [a] [])

/-- **The canonical vacuum of a current of `Bank_L` is the root column of the comparison of the letter coordinates
with the chart.** -/
theorem canonVac_readL (M : TableBank DL DR false) (a : Fin (E.dim (E.bankN false M))) :
    canonVac E false M a.val = E.bankBL M (E.coordEquiv (bankKey DL DR false M) a) DL.root := by
  have ha : a.val < (E.letter (bankKey DL DR false M)).dim := (E.dim_index _) ▸ a.isLt
  simp only [canonVac, bankVacMap, bankVacScale]
  rw [E.vacMapL_read M a.val ha, E.coordEquiv_apply _ a ha, ← mul_assoc,
    inv_mul_cancel₀ (EvenTableLetters.vacScaleL_ne_zero (DR := DR) M), one_mul]

/-- **The canonical vacuum of a current of `Bank_R` is the root column of the comparison of the letter coordinates
with the chart.** -/
theorem canonVac_readR (M : TableBank DL DR true) (a : Fin (E.dim (E.bankN true M))) :
    canonVac E true M a.val = E.bankBR M (E.coordEquiv (bankKey DL DR true M) a) DR.root := by
  have ha : a.val < (E.letter (bankKey DL DR true M)).dim := (E.dim_index _) ▸ a.isLt
  simp only [canonVac, bankVacMap, bankVacScale]
  rw [E.vacMapR_read M a.val ha, E.coordEquiv_apply _ a ha, ← mul_assoc,
    inv_mul_cancel₀ (EvenTableLetters.vacScaleR_ne_zero (DL := DL) M), one_mul]

/-- A sum over the coordinates of a table letter is the sum over its index set. -/
theorem sum_coordEquiv {M' : Type} [AddCommMonoid M'] (k : EntranceTableKey D period phasePeriod DL DR)
    (g : E.S k → M') : ∑ a : Fin (E.dim (tableLetterIndex D DL DR k)), g (E.coordEquiv k a) = ∑ x : E.S k, g x :=
  Fintype.sum_equiv (E.coordEquiv k) _ _ fun _ => rfl

/-- **The canonical vacuum is a unit vector.** -/
theorem canonVac_unit : ∀ (s : Bool) (M : TableBank DL DR s),
    ∑ a : Fin (E.dim (E.bankN s M)), star (canonVac E s M a.val) * canonVac E s M a.val = 1
  | false, M => by
    simp only [canonVac_readL]
    refine (sum_coordEquiv E (bankKey DL DR false M) (fun x => star (E.bankBL M x DL.root) * E.bankBL M x DL.root)).trans ?_
    have e := congrFun (congrFun (E.bank_iso_l M) DL.root) DL.root
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at e
    simpa only [Matrix.conjTranspose_apply] using e
  | true, M => by
    simp only [canonVac_readR]
    refine (sum_coordEquiv E (bankKey DL DR true M) (fun x => star (E.bankBR M x DR.root) * E.bankBR M x DR.root)).trans ?_
    have e := congrFun (congrFun (E.bank_iso_r M) DR.root) DR.root
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at e
    simpa only [Matrix.conjTranspose_apply] using e

/-- The flagged vacuum is the conjugate of the canonical vacuum times the conjugate scale. -/
theorem bankVacState_read : ∀ (s : Bool) (M : TableBank DL DR s) (a : Fin (E.dim (E.bankN s M))),
    E.K.complexEmbedding (bankVacState E s M [a.val]) =
      star (bankVacScale (DL := DL) (DR := DR) s M) * star (canonVac E s M a.val)
  | false, M, a => by
    rw [canonVac_readL]
    simp only [bankVacState, bankVacScale]
    rw [E.vacStateL_read M a, star_mul']
  | true, M, a => by
    rw [canonVac_readR]
    simp only [bankVacState, bankVacScale]
    rw [E.vacStateR_read M a, star_mul']

/-- The flagged vacuum of a current is natural for the passage of the opposite strand on the genuine dual. -/
theorem bankVacState_natural : ∀ (s : Bool) (M : TableBank DL DR s),
    IsNaturalState E.dim q (E.pass (!s)) [(E.bankN s M, true)] (bankVacState E s M)
  | false, M => E.vacStateL_natural M
  | true, M => E.vacStateR_natural M

/-- **The conjugate of the canonical vacuum is natural for the opposite strand on the genuine dual** (Section 14). -/
theorem canonVac_star_natural (s : Bool) (M : TableBank DL DR s) :
    IsNaturalState E.dim q (tableBlocksC E (!s)) [(E.bankN s M, true)] (fun y => star (canonVac E s M (y.headD 0))) := by
  have nat := IsNaturalState.smul (star (bankVacScale (DL := DL) (DR := DR) s M))⁻¹
    (IsNaturalState.map E.K.complexEmbedding (bankVacState_natural E s M))
  refine IsNaturalState.congr_valid (fun y vy => ?_) nat
  obtain ⟨a, rfl, ha⟩ := valid_one_letter (M := (E.bankN s M, true)) vy
  rw [bankVacState_read E s M ⟨a, ha⟩, ← mul_assoc, inv_mul_cancel₀ (star_ne_zero.2 (bankVacScale_ne_zero s M)),
    one_mul]
  rfl

/-- **The canonical vacuum is natural for the passage of the opposite strand** (Section 14). -/
theorem canonVac_natural (s : Bool) (M : TableBank DL DR s) :
    IsNaturalState E.dim q (tableBlocksC E (!s)) [(E.bankN s M, false)] (fun y => canonVac E s M (y.headD 0)) := by
  have hm := E.bankKey_mem s M
  have nat := IsNaturalState.unflag (m := E.bankN s M)
    (fun j i a b => (magicBlocks_C E (!s)).selfAdjoint (E.bankN s M, true) hm j i a b)
    (fun j i a b => mate_C E (!s) (E.bankN s M, false) hm j i a b) (canonVac_star_natural E s M)
  simpa only [star_star] using nat

end SymPlGH.Decision.Even.Exist
