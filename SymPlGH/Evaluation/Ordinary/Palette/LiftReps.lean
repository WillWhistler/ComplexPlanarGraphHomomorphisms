module

public import SymPlGH.Evaluation.Ordinary.Palette.Hosts
public import SymPlGH.Evaluation.Ordinary.ClassCodeOpening

/-!
# The placed pieces of the physical palette of an ordinary sheet

Lemmas 17.7 and 17.9. On the class library of an ordinary
sheet at the normal form (diagonal one, unit scale), with a reference odd residue `r₀` of nonzero
moment, the pieces of the host maps that carry a field or the code are represented:

* the class library holds the structural maps (`class_struct_ok`);
* the field vector `φ₀ = U conj W(r₀) / ‖W(r₀)‖` of the reference field is a unit vector
  (`phi₀_norm`), and the split tilde, the left action tilde on `Xᵛ` and the code projection are
  placed (`splitTilde_rep`, `leftActDualTilde_rep`, `codePK_rep`);
* the even weight of an even residue (`diagW_rep`);
* the odd line `j W(r)` and the dual odd line `jᵛ W(r)` of an odd residue (`lineOdd_rep`,
  `lineOddDual_rep`): multiples of the placed odd line and dual odd line, or zero when `W(r) = 0`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.Palette

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Structural
open PlanarHom SymPlGH SymPlGH.Assembly SymPlGH.FiniteType
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

local notation "Ast" => (Word.letter () : Word Unit)
local notation "Pr" => (Word.tensor (Word.letter ()) (Word.letter ()) : Word Unit)

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

/-- **The data of the physical palette** of an ordinary sheet (Section 17): the normal form, a
reference odd residue `r₀ < h` with a nonzero moment (a nonzero actual odd field),
and physical finite raw type (for the code). -/
structure PaletteData where
  hdiag : ∀ a, L.core a a = 1
  scale : L.scale = 1
  r₀ : ℕ
  odd₀ : Odd r₀
  lt₀ : r₀ < L.period
  live₀ : ∃ a, liftMoment L a r₀ ≠ 0
  frt : OrdinaryFRT M

variable {L} (P : PaletteData L)

namespace PaletteData

/-- The normalized core. -/
abbrev tri : TriangleData L.order := triangleDataOfLift L P.hdiag

/-- `‖W(r₀)‖`. -/
def c₀ : ℂ := chartNorm fun a => liftMoment L a P.r₀

/-- The field vector `φ₀ = U conj W(r₀) / ‖W(r₀)‖` of the chart of the odd strand. -/
def φ₀ : Fin L.order → ℂ := liftPhi L P.r₀ P.c₀

/-- The code model. -/
abbrev code : PlacedUniformCodeModel (classLibrary L) (RingHom.id ℂ) := liftCodeModel L P.frt

/-- The atoms of the code. -/
abbrev atoms : CodeAtoms (Fin L.order) := codeAtomsOf P.code

/-- The base scalar `c₀` of the physical palette is nonzero. -/
theorem c₀_ne_zero : P.c₀ ≠ 0 := by
  intro h
  have h1 := chartNorm_mul_star (fun a => liftMoment L a P.r₀)
  rw [show chartNorm (fun a => liftMoment L a P.r₀) = P.c₀ from rfl, h, zero_mul] at h1
  exact momentNorm_ne_zero L P.live₀ (h1.symm.trans rfl)

/-- The base scalar `c₀` of the physical palette is real. -/
theorem c₀_star : star P.c₀ = P.c₀ := Complex.conj_ofReal _

/-- The base vector `φ₀` of the physical palette is a unit vector. -/
theorem φ₀_norm : ∑ b, star (P.φ₀ b) * P.φ₀ b = 1 := by
  have h := phiNorm_liftPhi L P.r₀ P.c₀_ne_zero
  have h1 := chartNorm_mul_star (fun a => liftMoment L a P.r₀)
  change P.c₀ * star P.c₀ = momentNorm L P.r₀ at h1
  change phiNorm P.φ₀ = 1
  rw [φ₀, h, ← h1, mul_comm P.c₀]
  exact inv_mul_cancel₀ (mul_ne_zero (star_ne_zero.mpr P.c₀_ne_zero) P.c₀_ne_zero)

end PaletteData

variable (L) in
/-- The class library holds the structural maps of the normalized core. -/
theorem class_struct_ok (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1) :
    StructOK (triangleDataOfLift L hdiag) (classLibrary L) where
  pos := L.order_pos
  conj := fun _ _ hf => classLibrary_star L scale hf
  unit := unit_mem L
  wire := wire_mem L
  copy := copy_mem L
  four := four_mem L

namespace PaletteData

/-- The triangle data of the palette are structurally valid for the class library. -/
theorem ok : StructOK P.tri (classLibrary L) := class_struct_ok L P.hdiag P.scale

/-- The split tilde is represented in the class library. -/
theorem splitTilde_rep :
    LibRep (classLibrary L) (X := Pr) (Y := .tensor Pr Ast) (splitTilde P.tri P.φ₀) :=
  LibRep.gen ⟨splitTildePlace L P.hdiag P.odd₀ P.lt₀ P.c₀_ne_zero⟩

/-- The dual left-action tilde is represented in the class library. -/
theorem leftActDualTilde_rep :
    LibRep (classLibrary L) (X := .tensor Ast Pr) (Y := Pr) (leftActDualTilde P.tri P.φ₀) :=
  LibRep.gen ⟨leftActDualTildePlace L P.hdiag P.scale P.odd₀ P.lt₀ P.c₀_ne_zero⟩

/-- The code projection is represented in the class library. -/
theorem codePK_rep : LibRep (classLibrary L) (X := Pr) (Y := Pr) (codePK P.atoms) :=
  LibRep.gen (code_pk_place L P.code)

variable (L) in
/-- The even weight of an even residue is placed. -/
theorem diagW_rep (hdiag : ∀ a, L.core a a = 1) {r : ℕ} (hr : Even r) :
    LibRep (classLibrary L) (X := Ast) (Y := Ast) (diagW fun a => liftMoment L a r) := by
  refine LibRep.gen ⟨(boundaryPlace (a := 1) (b := 1) _ (evenWeight_mem' L hdiag hr)).congr ?_⟩
  ext y x
  have e0 : TwoSorted.operatorContour x y 0 = x 0 := contour_left x y 0
  have e1 : TwoSorted.operatorContour x y 1 = y 0 := contour_right x y 0
  change (if TwoSorted.operatorContour x y 1 = TwoSorted.operatorContour x y 0 then
      liftMoment L (TwoSorted.operatorContour x y 0) r else 0) =
    (if y 0 = x 0 then liftMoment L (x 0) r else 0)
  rw [e0, e1]

/-- The scalar of the odd line of residue `r` against its normalized placed state. -/
def lineScale (r : ℕ) : ℂ :=
  P.c₀⁻¹ * ((Real.sqrt L.order : ℂ))⁻¹ * ((Real.sqrt (lineNorm L P.r₀ r) : ℝ) : ℂ)

/-- For a live degree, the odd line map of the lift moments is the palette line map. -/
theorem lineOdd_eq {r : ℕ} (hW : ∃ a, liftMoment L a r ≠ 0) :
    lineOdd P.tri P.φ₀ (fun a => liftMoment L a r) =
      P.lineScale r • (Matrix.of fun x (_ : Unit) => lineT L P.r₀ r x) := by
  have hpos := lineNorm_pos L P.live₀ hW
  have hs : ((Real.sqrt (lineNorm L P.r₀ r) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
  ext ⟨a, b⟩ u
  simp only [lineOdd, oddIso, vecCol, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul, lineT, lineG, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [PaletteData.φ₀, liftPhi_eq, lineScale]
  simp only [PaletteData.tri, triangleDataOfLift]
  field_simp

/-- For a dead degree, the odd line map of the lift moments is zero. -/
theorem lineOdd_zero {r : ℕ} (hW : ¬ ∃ a, liftMoment L a r ≠ 0) :
    lineOdd P.tri P.φ₀ (fun a => liftMoment L a r) = 0 := by
  simp only [not_exists, not_not] at hW
  ext p u
  simp [lineOdd, Matrix.mul_apply, vecCol, hW]

/-- **The odd line `j W(r)` of an odd residue is represented.** -/
theorem lineOdd_rep {r : ℕ} (hr : Odd r) :
    LibRep (classLibrary L) (X := .empty) (Y := Pr) (lineOdd P.tri P.φ₀ (fun a => liftMoment L a r)) := by
  by_cases hW : ∃ a, liftMoment L a r ≠ 0
  · rw [P.lineOdd_eq hW]
    exact (LibRep.gen (lineT_placed L P.hdiag P.odd₀ hr P.lt₀ P.live₀ hW)).smul _
  · rw [P.lineOdd_zero hW, ← zero_smul ℂ (classDiag (n := L.order))]
    exact (classDiag_rep P.ok).smul 0

/-- The complement of an odd degree below the even period is odd. -/
theorem odd_complement {r : ℕ} (hr : Odd r) (hrh : r < L.period) : Odd (L.period - r) := by
  obtain ⟨k, hk⟩ := lift_period_even L
  obtain ⟨m, rfl⟩ := hr
  exact ⟨k - m - 1, by omega⟩

/-- For a live degree, the dual odd line map of the lift moments is the palette dual line map. -/
theorem lineOddDual_eq {r : ℕ} (hrh : r < L.period) (hW : ∃ a, liftMoment L a r ≠ 0) :
    lineOddDual P.tri P.φ₀ (fun a => liftMoment L a r) =
      P.lineScale (L.period - r) • (Matrix.of fun x (_ : Unit) => dualLineT L P.r₀ (L.period - r) x) := by
  have hW' : ∃ a, liftMoment L a (L.period - r) ≠ 0 := by
    obtain ⟨a, ha⟩ := hW
    exact ⟨a, by rw [liftMoment_complement L hrh.le]; exact star_ne_zero.mpr ha⟩
  have hpos := lineNorm_pos L P.live₀ hW'
  have hs : ((Real.sqrt (lineNorm L P.r₀ (L.period - r)) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
  have hc := P.c₀_star
  ext ⟨b, a⟩ u
  simp only [lineOddDual, oddDualIso, vecCol, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul, dualLineT, lineT, lineG, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, liftMoment_complement L hrh.le, star_mul', star_star, star_inv₀, Complex.conj_ofReal,
    Complex.star_def]
  rw [PaletteData.φ₀, liftPhi_eq, lineScale]
  have hc' : (starRingEnd ℂ) P.c₀ = P.c₀ := hc
  simp only [PaletteData.tri, triangleDataOfLift, star_mul', star_inv₀, Complex.star_def,
    Complex.conj_ofReal, fieldV, map_sum, map_mul, map_inv₀, Complex.conj_conj, hc']
  field_simp

/-- For a dead degree, the dual odd line map of the lift moments is zero. -/
theorem lineOddDual_zero {r : ℕ} (hW : ¬ ∃ a, liftMoment L a r ≠ 0) :
    lineOddDual P.tri P.φ₀ (fun a => liftMoment L a r) = 0 := by
  simp only [not_exists, not_not] at hW
  ext p u
  simp [lineOddDual, Matrix.mul_apply, vecCol, hW]

/-- **The dual odd line `jᵛ W(r)` of an odd residue is represented.** -/
theorem lineOddDual_rep {r : ℕ} (hr : Odd r) (hrh : r < L.period) :
    LibRep (classLibrary L) (X := .empty) (Y := Pr)
      (lineOddDual P.tri P.φ₀ (fun a => liftMoment L a r)) := by
  by_cases hW : ∃ a, liftMoment L a r ≠ 0
  · have hW' : ∃ a, liftMoment L a (L.period - r) ≠ 0 := by
      obtain ⟨a, ha⟩ := hW
      exact ⟨a, by rw [liftMoment_complement L hrh.le]; exact star_ne_zero.mpr ha⟩
    rw [P.lineOddDual_eq hrh hW]
    exact (LibRep.gen (dualLineT_placed L P.hdiag P.scale P.odd₀ (odd_complement hr hrh) P.lt₀
      P.live₀ hW')).smul _
  · rw [P.lineOddDual_zero hW, ← zero_smul ℂ (classDiag (n := L.order))]
    exact (classDiag_rep P.ok).smul 0

end PaletteData

end SymPlGH.Evaluation.Ordinary.Palette
