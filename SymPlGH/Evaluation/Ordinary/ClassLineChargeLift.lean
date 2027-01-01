module

public import SymPlGH.Evaluation.Ordinary.ClassStateCharge

@[expose] public section

attribute [local simp] Function.swap

/-!
# The code charges of the odd lines of an ordinary sheet

See Section 17.
The odd line of residue `r` read through the presentation of the reference residue `r₀` is the host
state `g(a, b) = S̄(a, b) W_a(r) Σ_x S(b, x) conj W_x(r₀)` (`lineG`), placed by
`oddLineState_mem`. Its normalisation (`lineT`) is a unit state of the pair; the returns and
coreturns of its passage through the pinching are anchored expectations, so the blocks of its
passage permute the code atoms (`lineCharge_spec`): the code charge of the line is the permutation
`lineCharge` of the atoms, and the passage of the code pair moves `vec P_bᵀ ⊗ t` to
`t ⊗ vec P_{σ b}ᵀ` (`lineCharge_passage`).
-/

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Evaluation.Parity SymPlGH.Assembly
open SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames SymPlGH.Decision.Spaces Word
open OrderedCoordinateMatrix Matrix
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

/-- The host state of the odd line of residue `r` read through the reference residue `r₀`. -/
def lineG (r₀ r : ℕ) : Fin L.order × Fin L.order → ℂ := fun p =>
  star (L.core p.1 p.2) * liftMoment L p.1 r * fieldV L r₀ p.2

/-- The squared norm of the line state. -/
def lineNorm (r₀ r : ℕ) : ℝ := ∑ p, Complex.normSq (lineG L r₀ r p)

/-- The normalised line state. -/
def lineT (r₀ r : ℕ) : Fin L.order × Fin L.order → ℂ := fun p =>
  ((Real.sqrt (lineNorm L r₀ r) : ℝ) : ℂ)⁻¹ * lineG L r₀ r p

/-- The line vector has a nonzero entry when both lift moments are nonzero. -/
theorem lineG_ne_zero {r₀ r : ℕ} (hW₀ : ∃ a, liftMoment L a r₀ ≠ 0) (hW : ∃ a, liftMoment L a r ≠ 0) :
    ∃ p, lineG L r₀ r p ≠ 0 := by
  by_contra h
  simp only [not_exists, not_not] at h
  -- the line state vanishes only if one of the two moment vectors does
  have hV : ∃ b, fieldV L r₀ b ≠ 0 := by
    by_contra hV
    simp only [not_exists, not_not] at hV
    have := fieldV_norm L r₀
    simp only [hV, star_zero, zero_mul, Finset.sum_const_zero] at this
    have hn : (L.order : ℂ) ≠ 0 := by exact_mod_cast L.order_pos.ne'
    exact (mul_ne_zero hn (momentNorm_ne_zero L hW₀)) this.symm
  obtain ⟨b, hb⟩ := hV
  obtain ⟨a, ha⟩ := hW
  have := h (a, b)
  simp only [lineG] at this
  have hc : star (L.core a b) ≠ 0 := by
    intro h0
    have := core_unit L a b
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  exact mul_ne_zero (mul_ne_zero hc ha) hb this

/-- The norm of the odd line state is positive when the two lift moments are nonzero. -/
theorem lineNorm_pos {r₀ r : ℕ} (hW₀ : ∃ a, liftMoment L a r₀ ≠ 0) (hW : ∃ a, liftMoment L a r ≠ 0) :
    0 < lineNorm L r₀ r := by
  obtain ⟨p, hp⟩ := lineG_ne_zero L hW₀ hW
  exact lt_of_lt_of_le (Complex.normSq_pos.mpr hp)
    (Finset.single_le_sum (fun p _ => Complex.normSq_nonneg _) (Finset.mem_univ p))

/-- The normalized odd line state is a unit vector. -/
theorem lineT_norm {r₀ r : ℕ} (hW₀ : ∃ a, liftMoment L a r₀ ≠ 0) (hW : ∃ a, liftMoment L a r ≠ 0) :
    ∑ p, star (lineT L r₀ r p) * lineT L r₀ r p = 1 := by
  have hpos := lineNorm_pos L hW₀ hW
  have hs : ((Real.sqrt (lineNorm L r₀ r) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
  have e : ∀ p, star (lineT L r₀ r p) * lineT L r₀ r p =
      ((lineNorm L r₀ r : ℝ) : ℂ)⁻¹ * (Complex.normSq (lineG L r₀ r p) : ℂ) := by
    intro p
    simp only [lineT, star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal]
    rw [Complex.normSq_eq_conj_mul_self]
    have hsq : ((Real.sqrt (lineNorm L r₀ r) : ℝ) : ℂ) * ((Real.sqrt (lineNorm L r₀ r) : ℝ) : ℂ) =
        (lineNorm L r₀ r : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]
    rw [← hsq]
    field_simp
  simp only [e, ← Finset.mul_sum]
  rw [← Complex.ofReal_sum]
  change ((lineNorm L r₀ r : ℝ) : ℂ)⁻¹ * ((lineNorm L r₀ r : ℝ) : ℂ) = 1
  exact inv_mul_cancel₀ (by exact_mod_cast hpos.ne')

/-- **The normalised line state is placed** in the class library. -/
theorem lineT_placed (hdiag : ∀ a, L.core a a = 1) {r₀ r : ℕ} (hr₀ : Odd r₀) (hr : Odd r)
    (hrh₀ : r₀ < L.period) (hW₀ : ∃ a, liftMoment L a r₀ ≠ 0) (hW : ∃ a, liftMoment L a r ≠ 0) :
    Nonempty (PlacedRectangular (classLibrary L) (RingHom.id ℂ)
      (rectOf L.order (X := .empty) (Y := Structural.pair)
        (Matrix.of fun x _ => lineT L r₀ r x : Matrix (Fin L.order × Fin L.order) Unit ℂ))) := by
  have hg := oddLineState_mem L hdiag hr₀ hr hrh₀
  have hpos := lineNorm_pos L hW₀ hW
  have hs : ((Real.sqrt (lineNorm L r₀ r) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
  refine ⟨unscale hs ((boundaryPlace (a := 0) (b := 2) _ hg).congr ?_)⟩
  ext y x
  have e0 : TwoSorted.operatorContour x y 0 = y 0 := contour_right x y 0
  have e1 : TwoSorted.operatorContour x y 1 = y 1 := contour_right x y 1
  change star (L.core (TwoSorted.operatorContour x y 0) (TwoSorted.operatorContour x y 1)) *
      liftMoment L (TwoSorted.operatorContour x y 0) r *
      ∑ x', L.core (TwoSorted.operatorContour x y 1) x' * star (liftMoment L x' r₀) =
    ((Real.sqrt (lineNorm L r₀ r) : ℝ) : ℂ) * lineT L r₀ r (y 0, y 1)
  rw [e0, e1, lineT, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]
  rfl


/-- **The passage blocks of a normalised odd line permute the code atoms** (for Lemma 17.8). -/
theorem lineCharge_spec (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1) (frt : OrdinaryFRT M)
    {r₀ r : ℕ} (hr₀ : Odd r₀) (hr : Odd r) (hrh₀ : r₀ < L.period)
    (hW₀ : ∃ a, liftMoment L a r₀ ≠ 0) (hW : ∃ a, liftMoment L a r ≠ 0) :
    ∃ σ : (codeAtomsOf (liftCodeModel L frt)).A ≃ (codeAtomsOf (liftCodeModel L frt)).A,
      ∀ y b, stateBlock (triangleDataOfLift L hdiag) (lineT L r₀ r) y *
          (codeAtomsOf (liftCodeModel L frt)).P b =
        (codeAtomsOf (liftCodeModel L frt)).P (σ b) *
          stateBlock (triangleDataOfLift L hdiag) (lineT L r₀ r) y := by
  have : NeZero L.order := ⟨L.order_pos.ne'⟩
  have hstar : ∀ m f, f ∈ (classLibrary L).values m →
      (fun y => star (f y)) ∈ (classLibrary L).values m :=
    fun _ _ hf => classLibrary_star L scale hf
  have ht := lineT_norm L hW₀ hW
  obtain ⟨F0⟩ := exists_placed_read_state (triangleDataOfLift L hdiag)
    (Matrix.of fun x _ => lineT L r₀ r x) L.order_pos hstar
    (unit_mem L) (wire_mem L) (copy_mem L) (four_mem L) (lineT_placed L hdiag hr₀ hr hrh₀ hW₀ hW)
    (stateWDiagram (triangleDataOfLift L hdiag) (Matrix.of fun x _ => lineT L r₀ r x))
  have F := F0.congr (by rw [read_stateWDiagram])
  obtain ⟨FK⟩ := code_pk_place L (liftCodeModel L frt)
  have fin4 := pullLibrary_finite (M.map ι) L.row_card L.rowSize_pos
    ((ordinaryFRT_map_iff M ι).mpr frt) 4
  have mR := returnPinch_mem (triangleDataOfLift L hdiag) (codeAtomsOf (liftCodeModel L frt))
    hstar ht F FK fin4
  have mC := coreturnPinch_mem (triangleDataOfLift L hdiag) (codeAtomsOf (liftCodeModel L frt))
    hstar ht F FK fin4
  have kR := returnPinch_kraus_mem_code L hdiag (liftCodeModel L frt) ht mR
  have kC := coreturnPinch_kraus_mem_code L hdiag (liftCodeModel L frt) ht mC
  refine exists_atom_perm (stateBlock_isometry _ ht) (stateBlock_unital _ ht) (fun y z => ?_)
    (fun y a z => kC (y, (a, z)))
  have e : (stateBlock (triangleDataOfLift L hdiag) (lineT L r₀ r) y)ᴴ *
      stateBlock (triangleDataOfLift L hdiag) (lineT L r₀ r) z =
      ∑ a, returnKraus (triangleDataOfLift L hdiag) (codeAtomsOf (liftCodeModel L frt))
        (lineT L r₀ r) (y, (a, z)) := by
    simp only [returnKraus]
    rw [← Matrix.mul_sum, ← Finset.sum_mul, (codeAtomsOf (liftCodeModel L frt)).total,
      Matrix.one_mul]
  rw [e]
  exact Submodule.sum_mem _ fun a _ => kR (y, (a, z))

/-- **The code charge of the odd line** of residue `r` against the reference residue `r₀`. -/
def lineCharge (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1) (frt : OrdinaryFRT M)
    {r₀ r : ℕ} (hr₀ : Odd r₀) (hr : Odd r) (hrh₀ : r₀ < L.period)
    (hW₀ : ∃ a, liftMoment L a r₀ ≠ 0) (hW : ∃ a, liftMoment L a r ≠ 0) :
    Equiv.Perm (codeAtomsOf (liftCodeModel L frt)).A :=
  Classical.choose (lineCharge_spec L hdiag scale frt hr₀ hr hrh₀ hW₀ hW)

end SymPlGH.Evaluation.Ordinary
