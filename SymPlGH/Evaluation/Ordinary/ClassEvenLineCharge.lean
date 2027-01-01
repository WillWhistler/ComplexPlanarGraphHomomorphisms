module

public import SymPlGH.Evaluation.Ordinary.ClassCableReturn
public import SymPlGH.Evaluation.Ordinary.ClassEvenLine

/-!
# The code charges of the even lines

See Section 17. An even
line is a state `u` of one strand. Its passage `W = R (1 ⊗ u)` is the read of a diagram of the word
state alphabet of one letter, and its channel is placed by gluing `W` with its conjugate along the
single strand of the state (`letterChannelPlace`). For the even line `W(r)/‖W(r)‖` of an even residue
(`evenLineT`, placed by `evenLineState_mem`), the blocks of its passage permute the code atoms
(`evenLineCharge_spec`, `evenLineCharge`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Evaluation.Parity SymPlGH.Assembly
open SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames SymPlGH.Decision.Spaces Word
open OrderedCoordinateMatrix Matrix
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

section Gluing

open SymPlGH.TwoSorted (operatorContour)

variable {n : ℕ} {Lib : OrderedTensorLibrary (Fin n) ℂ}

local notation "PR" => PlacedRectangular Lib (RingHom.id ℂ)
local notation "Ast" => (Word.letter () : Word Unit)

theorem letter_frontPorts (x y : Fin 2 → Fin n) (z : Fin 1 → Fin n) :
    Fin.append (fun i : Fin 2 => ((operatorContour x y ∘ (finAddFlip : Fin (1 + 3) ≃ Fin (3 + 1))) ∘
        Fin.rev) (Fin.castAdd 2 i)) z ∘ (finAddFlip : Fin (2 + 1) ≃ Fin (1 + 2)) =
      operatorContour ![x 0] ![z 0, y 0] := by
  funext i
  fin_cases i <;> rfl

theorem letter_backPorts (x y : Fin 2 → Fin n) (z : Fin 1 → Fin n) :
    Fin.append (fun j : Fin 2 => ((operatorContour x y ∘ (finAddFlip : Fin (1 + 3) ≃ Fin (3 + 1))) ∘
        Fin.rev) (Fin.natAdd 2 j.rev)) z ∘ (finAddFlip : Fin (2 + 1) ≃ Fin (1 + 2)) =
      operatorContour ![x 1] ![z 0, y 1] := by
  funext i
  fin_cases i <;> rfl

/-- **The channel of the passage of a state of one strand is placed**: glue the placed passage
with its conjugate along the strand of the state. -/
def letterChannelPlace (c : Fin n × Fin n → Fin n × Fin n → ℂ) (t : Fin n → ℂ)
    (F : PR (rectOf n (X := Ast) (Y := .tensor Ast Ast) (Matrix.of (cableW c t))))
    (G : PR ((rectOf n (X := Ast) (Y := .tensor Ast Ast) (Matrix.of (cableW c t))).map star)) :
    PR ((cableChannel c t).submatrix (finTwoArrowEquiv (Fin n)) (finTwoArrowEquiv (Fin n))) := by
  let first := ordinaryRectangularTensor (a := 1) (b := 2) F.table
  let second := ordinaryRectangularTensor (a := 1) (b := 2) G.table
  let front (p : Fin 3 → Fin n) := first (p ∘ (finAddFlip : Fin (2 + 1) ≃ Fin (1 + 2)))
  let back (p : Fin 3 → Fin n) := second (p ∘ (finAddFlip : Fin (2 + 1) ≃ Fin (1 + 2)))
  have frontActual : front ∈ Lib.values 3 := Lib.rotateBlocks (a := 2) (b := 1) F.actual
  have backActual : back ∈ Lib.values 3 := Lib.rotateBlocks (a := 2) (b := 1) G.actual
  let glued := boundarySeamContraction (a := 2) (b := 1) (c := 2) front back
  have gluedActual : glued ∈ Lib.values 4 :=
    Lib.joinSeam (a := 2) (b := 1) (c := 2) frontActual backActual
  let result (p : Fin 4 → Fin n) :=
    glued ((p ∘ (finAddFlip : Fin (1 + 3) ≃ Fin (3 + 1))) ∘ Fin.rev)
  have actual : result ∈ Lib.values 4 :=
    Lib.rotateBlocks (a := 1) (b := 3) (Lib.reflect gluedActual)
  refine ⟨ordinaryRectangularTable (a := 2) (b := 2) result,
    Lib.rectangular_of_boundary (a := 2) (b := 2) result actual,
    F.scale * G.scale, mul_ne_zero F.nonzero G.nonzero, ?_⟩
  ext y x
  let p := (operatorContour x y ∘ (finAddFlip : Fin (1 + 3) ≃ Fin (3 + 1))) ∘ Fin.rev
  change glued p = (F.scale * G.scale) * cableChannel c t (y 0, y 1) (x 0, x 1)
  have summand (z : Fin 1 → Fin n) :
      front (Fin.append (fun i => p (Fin.castAdd 2 i)) z) *
        back (Fin.append (fun i : Fin 2 => p (Fin.natAdd 2 i.rev)) z) =
        (F.scale * G.scale) *
          (cableW c t (z 0, y 0) (x 0) * star (cableW c t (z 0, y 1) (x 1))) := by
    change first (Fin.append (fun i => p (Fin.castAdd 2 i)) z ∘
        (finAddFlip : Fin (2 + 1) ≃ Fin (1 + 2))) *
      second (Fin.append (fun i : Fin 2 => p (Fin.natAdd 2 i.rev)) z ∘
        (finAddFlip : Fin (2 + 1) ≃ Fin (1 + 2))) = _
    rw [letter_frontPorts x y z, letter_backPorts x y z]
    dsimp only [first, second]
    erw [ordinaryRectangularTensor_contour, ordinaryRectangularTensor_contour]
    have firstRead := congrArg (fun M : Matrix (Fin 2 → Fin n) (Fin 1 → Fin n) ℂ =>
      M ![z 0, y 0] ![x 0]) F.read
    have secondRead := congrArg (fun M : Matrix (Fin 2 → Fin n) (Fin 1 → Fin n) ℂ =>
      M ![z 0, y 1] ![x 1]) G.read
    change F.table _ _ = F.scale * cableW c t (z 0, y 0) (x 0) at firstRead
    change G.table _ _ = G.scale * star (cableW c t (z 0, y 1) (x 1)) at secondRead
    rw [firstRead, secondRead]
    ring
  change ∑ z : Fin 1 → Fin n, front (Fin.append (fun i => p (Fin.castAdd 2 i)) z) *
    back (Fin.append (fun i : Fin 2 => p (Fin.natAdd 2 i.rev)) z) = _
  simp_rw [summand]
  rw [← Finset.mul_sum, cableChannel_apply]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin n)) _ _ (fun _ => rfl)

end Gluing


section Lift

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

/-- The squared norm of the moment vector of residue `r`. -/
def evenLineNorm (r : ℕ) : ℝ := ∑ C, Complex.normSq (liftMoment L C r)

/-- The normalised line of residue `r` on one strand. -/
def evenLineT (r : ℕ) : Fin L.order → ℂ := fun C =>
  ((Real.sqrt (evenLineNorm L r) : ℝ) : ℂ)⁻¹ * liftMoment L C r

/-- The norm of the even line state of degree `r` is positive when some lift moment of degree `r`
    is nonzero. -/
theorem evenLineNorm_pos {r : ℕ} (hW : ∃ a, liftMoment L a r ≠ 0) : 0 < evenLineNorm L r := by
  obtain ⟨a, ha⟩ := hW
  exact lt_of_lt_of_le (Complex.normSq_pos.mpr ha)
    (Finset.single_le_sum (f := fun C => Complex.normSq (liftMoment L C r))
      (fun p _ => Complex.normSq_nonneg _) (Finset.mem_univ a))

/-- The normalized even line state of degree `r` is a unit vector. -/
theorem evenLineT_norm {r : ℕ} (hW : ∃ a, liftMoment L a r ≠ 0) :
    ∑ C, star (evenLineT L r C) * evenLineT L r C = 1 := by
  have hpos := evenLineNorm_pos L hW
  have e : ∀ C, star (evenLineT L r C) * evenLineT L r C =
      ((evenLineNorm L r : ℝ) : ℂ)⁻¹ * (Complex.normSq (liftMoment L C r) : ℂ) := by
    intro C
    simp only [evenLineT, star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal]
    rw [Complex.normSq_eq_conj_mul_self]
    have hsq : ((Real.sqrt (evenLineNorm L r) : ℝ) : ℂ) * ((Real.sqrt (evenLineNorm L r) : ℝ) : ℂ) =
        (evenLineNorm L r : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]
    rw [← hsq]
    have hs : ((Real.sqrt (evenLineNorm L r) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
    field_simp
  simp only [e, ← Finset.mul_sum]
  rw [← Complex.ofReal_sum]
  change ((evenLineNorm L r : ℝ) : ℂ)⁻¹ * ((evenLineNorm L r : ℝ) : ℂ) = 1
  exact inv_mul_cancel₀ (by exact_mod_cast hpos.ne')

/-- For an even degree `r ≥ 1` with a nonzero lift moment, the even line state is placed in the
    class library. -/
theorem evenLineT_placed (hdiag : ∀ a, L.core a a = 1) {r : ℕ} (hr : Even r) (hr1 : 1 ≤ r)
    (hW : ∃ a, liftMoment L a r ≠ 0) :
    Nonempty (PlacedRectangular (classLibrary L) (RingHom.id ℂ)
      (rectOf L.order (X := .empty) (Y := .letter ())
        (Matrix.of fun x _ => evenLineT L r x : Matrix (Fin L.order) Unit ℂ))) := by
  have hg := evenLineState_mem L hdiag hr hr1
  have hpos := evenLineNorm_pos L hW
  have hs : ((Real.sqrt (evenLineNorm L r) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
  refine ⟨unscale hs ((boundaryPlace (a := 0) (b := 1) _ hg).congr ?_)⟩
  ext y x
  have e0 : TwoSorted.operatorContour x y 0 = y 0 := contour_right x y 0
  change liftMoment L (TwoSorted.operatorContour x y 0) r =
    ((Real.sqrt (evenLineNorm L r) : ℝ) : ℂ) * evenLineT L r (y 0)
  rw [e0, evenLineT, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]

/-- **The code charge of an even line** (for Lemma 17.8): the blocks of its passage permute the code
atoms. -/
theorem evenLineCharge_spec (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
    (frt : OrdinaryFRT M) {r : ℕ} (hr : Even r) (hr1 : 1 ≤ r) (hW : ∃ a, liftMoment L a r ≠ 0) :
    ∃ σ : (codeAtomsOf (liftCodeModel L frt)).A ≃ (codeAtomsOf (liftCodeModel L frt)).A,
      ∀ y b, cableBlock (wordCable (triangleDataOfLift L hdiag)
          (codePK (codeAtomsOf (liftCodeModel L frt))) (.letter ())) (evenLineT L r) y *
          (codeAtomsOf (liftCodeModel L frt)).P b =
        (codeAtomsOf (liftCodeModel L frt)).P (σ b) *
          cableBlock (wordCable (triangleDataOfLift L hdiag)
            (codePK (codeAtomsOf (liftCodeModel L frt))) (.letter ())) (evenLineT L r) y := by
  have : NeZero L.order := ⟨L.order_pos.ne'⟩
  have hstar : ∀ m f, f ∈ (classLibrary L).values m →
      (fun y => star (f y)) ∈ (classLibrary L).values m :=
    fun _ _ hf => classLibrary_star L scale hf
  let tv : Matrix (Fin L.order) Unit ℂ := Matrix.of fun x _ => evenLineT L r x
  obtain ⟨F0⟩ := exists_placed_read_wordState (triangleDataOfLift L hdiag) (.letter ()) tv
    L.order_pos hstar (unit_mem L) (wire_mem L) (copy_mem L) (four_mem L)
    (evenLineT_placed L hdiag hr hr1 hW) (wordStateWDiagram (triangleDataOfLift L hdiag) (.letter ()) tv)
  have hcab : (wordCableS (triangleDataOfLift L hdiag) (.letter ()) tv (.letter ()) :
      Matrix (Index (fun _ : Unit => L.order) (.letter ()) × Fin L.order)
        (Fin L.order × Index (fun _ : Unit => L.order) (.letter ())) ℂ) =
      wordCable (triangleDataOfLift L hdiag) (codePK (codeAtomsOf (liftCodeModel L frt)))
        (.letter ()) :=
    wordCableS_eq _ _ _ _ (.letter ())
  have F := F0.congr (by rw [read_wordStateWDiagram, hcab]; rfl :
    rectOf L.order ((wordStateAlphabet (triangleDataOfLift L hdiag) (.letter ()) tv).read'
        (wordStateWDiagram (triangleDataOfLift L hdiag) (.letter ()) tv)) =
      rectOf L.order (X := .letter ()) (Y := .tensor (.letter ()) (.letter ()))
        (Matrix.of (cableW (wordCable (triangleDataOfLift L hdiag)
          (codePK (codeAtomsOf (liftCodeModel L frt))) (.letter ())) (evenLineT L r))))
  have laws := wordCable_laws (triangleDataOfLift L hdiag)
    (codePK (codeAtomsOf (liftCodeModel L frt))) (.letter ())
  exact cableCharge_spec L scale frt laws (evenLineT_norm L hW)
    (letterChannelPlace _ (evenLineT L r) F (conjPlace hstar F))

/-- The code charge of the even line of residue `r`. -/
def evenLineCharge (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1) (frt : OrdinaryFRT M)
    {r : ℕ} (hr : Even r) (hr1 : 1 ≤ r) (hW : ∃ a, liftMoment L a r ≠ 0) :
    Equiv.Perm (codeAtomsOf (liftCodeModel L frt)).A :=
  Classical.choose (evenLineCharge_spec L hdiag scale frt hr hr1 hW)

end Lift

end SymPlGH.Evaluation.Ordinary
