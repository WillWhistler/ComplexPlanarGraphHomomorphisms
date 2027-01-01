module

public import SymPlGH.Hardness.Ordinary.CableEq3
public import SymPlGH.Hardness.Ordinary.CableFieldPair
public import SymPlGH.Problem.Four.FourRootGadget

/-!
# The reading of the four-root gadget on the class alphabet

See Lemma 37.5. The labels of the four-root
gadget (`FourIndex`): the crossing of Lemma 32.4 for the band, the spokes
`H, H̄, H, H̄`, the code `F` between consecutive roots, the matching ties
`H, H̄, E`, the leg `E` (scaled) and the field pair `Φ_n`. Its complex value
(`fourGadget_read`) is the sum over the roots, the reader and the tag of the
products of the label readings; the band contributes the codes `E` on the
legs and `O` on the tags (`band_read`).
-/

@[expose] public section

noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace SymPlGH.Hardness.Ordinary.Moments

open SymPlGH.Hardness.Ordinary PlanarCounting.Statement SymPlGH.Drawn SymPlGH.Cable
open scoped ComplexConjugate

variable {q : ℕ} {P : SymPlGH.GHStatement.Presentation q} {L : OrdLift P}
  {X : Matrix (Fin L.order) (Fin L.order) ℝ} (C : SeparatedChart P L X)
variable {m : ℕ} {R : Fin m → Matrix (Fin L.order) (Fin L.order) Qbar}

/-- Summing the O-code against a function constant on outer classes gives the outer size times its
    value. -/
theorem sum_oCode_mul' (u : Fin L.order) (G : Fin L.order → ℂ)
    (hG : ∀ v v', (C.label v).1 = (C.label v').1 → G v = G v') (c : ℂ) :
    ∑ w, oCode C u w * G w * c = outerSize C * G u * c := by
  rw [← Finset.sum_mul, sum_oCode_mul C u G hG]

/-- The band read on classes. -/
theorem band_read (Lb : ChartLabels L R) (bi : BasicIndex C R) (o₀ b₁ o₁ b₂ o₂ b₃ o₃ r₃ r₂ r₁ l : Fin L.order) :
    Lb.F.complexEmbedding ((tagBand (identityGadget C Lb bi) (Lb.lab bi.iO)).value Lb.M
      ![o₀, b₁, o₁, b₂, o₂, b₃, o₃, r₃, r₂, r₁, l]) =
      (outerSize C : ℂ) ^ 3 * (eCode C b₁ r₁ * eCode C b₂ r₂ * eCode C b₃ r₃) *
        (oCode C o₀ l * oCode C o₀ o₁ * oCode C o₀ o₂ * oCode C o₀ o₃) := by
  rw [bandGadget_value]
  simp only [map_sum, map_mul, identityGadget_read, Lb.labRead, bi.readO, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    ite_sameO]
  have L0 : ∀ w₁, ∑ w₀, oCode C o₀ w₀ * oCode C w₀ l * (eCode C b₁ r₁ * oCode C w₀ w₁ * oCode C o₁ w₁) =
      outerSize C * (oCode C o₀ l * oCode C o₀ w₁) * (eCode C b₁ r₁ * oCode C o₁ w₁) := by
    intro w₁
    rw [← sum_oCode_mul' C o₀ (fun w => oCode C w l * oCode C w w₁)
      (fun v v' h => by simp only [oCode, h]) (eCode C b₁ r₁ * oCode C o₁ w₁)]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [L0]
  have L1 : ∀ w₂, ∑ w₁, outerSize C * (oCode C o₀ l * oCode C o₀ w₁) * (eCode C b₁ r₁ * oCode C o₁ w₁) *
      (eCode C b₂ r₂ * oCode C w₁ w₂ * oCode C o₂ w₂) =
      outerSize C * (oCode C o₀ o₁ * oCode C o₀ w₂) *
        (outerSize C * oCode C o₀ l * eCode C b₁ r₁ * eCode C b₂ r₂ * oCode C o₂ w₂) := by
    intro w₂
    calc _ = ∑ w₁, oCode C o₀ w₁ * (oCode C o₁ w₁ * oCode C w₁ w₂) *
          (outerSize C * oCode C o₀ l * eCode C b₁ r₁ * eCode C b₂ r₂ * oCode C o₂ w₂) :=
          Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
          rw [sum_oCode_mul' C o₀ (fun w => oCode C o₁ w * oCode C w w₂) (fun v v' h => by simp only [oCode, h]),
            oCode_symm C o₁ o₀]
  simp only [L1]
  calc _ = ∑ w₂, oCode C o₀ w₂ * (oCode C o₂ w₂ * oCode C w₂ o₃) *
        (outerSize C * oCode C o₀ o₁ * outerSize C * oCode C o₀ l * eCode C b₁ r₁ * eCode C b₂ r₂ * eCode C b₃ r₃) :=
        Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        rw [sum_oCode_mul' C o₀ (fun w => oCode C o₂ w * oCode C w o₃) (fun v v' h => by simp only [oCode, h]),
          oCode_symm C o₂ o₀]
        ring

/-- The constant of the four-root tensor. -/
def fourConst : ℂ :=
  (fibreSize C : ℂ) ^ 4 * (outerSize C : ℂ) ^ 3 * crossConst C * (C.h : ℂ) ^ 7 * C.s * 2 ^ C.e

/-- The labels of the four-root tensor of the moment `n`. -/
structure FourIndex (C : SeparatedChart P L X) (R : Fin m → Matrix (Fin L.order) (Fin L.order) Qbar) (n : ℕ)
    extends BasicIndex C R where
  iE4 : Fin m
  iPhi4 : Fin m
  readE4 : ∀ u v, SymPlGH.Bridge.qbarComplexEmbedding (R iE4 u v) = if SameE C u v then (fourConst C)⁻¹ else 0
  readPhi4 : ∀ u v, SymPlGH.Bridge.qbarComplexEmbedding (R iPhi4 u v) = phiClass P L n u v

/-- The code `F` as a binary. -/
def fCode (u v : Fin L.order) : ℂ := if SameF C u v then 1 else 0

/-- **The drawing of the four-root tensor.** -/
def fourDrawing (Lb : ChartLabels L R) {n : ℕ} (fi : FourIndex C R n) : Gadget Lb.nb 8 :=
  fourGadget (identityGadget C Lb fi.toBasicIndex) ![Lb.hp, Lb.hm, Lb.hp, Lb.hm] Lb.hp Lb.hm (Lb.lab fi.iO)
    (Lb.lab fi.iE4) (Lb.lab fi.iF) Lb.hp Lb.hm (Lb.lab fi.iE) (Lb.lab fi.iPhi4)

/-- The matching path `Σ_m H(m, c) H̄(a, m) E(a, m)`. -/
def matchPath (a c : Fin L.order) : ℂ := ∑ m, L.core m c * conj (L.core a m) * eCode C a m

/-- The reader square with its tie. -/
def readerSquare (lk u r₀ : Fin L.order) : ℂ :=
  ∑ li, conj (L.core r₀ li) * L.core u li * conj (L.core lk u) * L.core r₀ lk * oCode C li r₀

/-- The centre: `Σ_w H(r₀, w) H̄(r₁, w) H(r₂, w) H̄(r₃, w)`. -/
def centreSum (r₀ r₁ r₂ r₃ : Fin L.order) : ℂ :=
  ∑ w, L.core r₀ w * conj (L.core r₁ w) * L.core r₂ w * conj (L.core r₃ w)

/-- **The reading of the four-root gadget.** -/
theorem fourDrawing_read (Lb : ChartLabels L R) {n : ℕ} (fi : FourIndex C R n)
    (b₀ o₀ b₁ o₁ b₂ o₂ b₃ o₃ : Fin L.order) :
    Lb.F.complexEmbedding ((fourDrawing C Lb fi).value Lb.M ![b₀, o₀, b₁, o₁, b₂, o₂, b₃, o₃]) =
      ∑ r₃, ∑ r₂, ∑ r₁, ∑ lk, ((outerSize C : ℂ) ^ 3 * (eCode C b₁ r₁ * eCode C b₂ r₂ * eCode C b₃ r₃) *
        (oCode C o₀ lk * oCode C o₀ o₁ * oCode C o₀ o₂ * oCode C o₀ o₃)) *
        ∑ u, ∑ r₀, ((fourConst C)⁻¹ * eCode C r₀ b₀ * readerSquare C lk u r₀) *
          (phiClass P L n u r₁ * phiClass P L n r₂ r₃ * matchPath C r₂ r₃ *
            (matchPath C r₀ r₁ * (centreSum r₀ r₁ r₂ r₃ * fCode C r₀ r₁ * fCode C r₁ r₂ * fCode C r₂ r₃))) := by
  unfold fourDrawing
  rw [fourGadget_value]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun r₃ _ => Finset.sum_congr rfl fun r₂ _ =>
    Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun lk _ => ?_
  rw [map_mul, band_read, innerGadget_value]
  simp only [map_sum]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  refine Finset.sum_congr rfl fun r₀ _ => ?_
  rw [map_mul, readerGadget_value, coreGadget_value]
  simp only [map_sum, map_mul, map_prod, Lb.labRead, Lb.hpRead, Lb.hmRead, fi.readE4, fi.readPhi4, fi.readE,
    fi.readF, fi.readO, Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, ite_sameO]
  rw [ite_sameE, eCode_symm C b₀ r₀]
  simp only [readerSquare, matchPath, centreSum, fCode, eCode]

end SymPlGH.Hardness.Ordinary.Moments
