module

public import SymPlGH.Paper.Section14StepsCarriedRealisableC
public import SymPlGH.Paper.Section14StepsBankRigidity
public import SymPlGH.Paper.Section14StepsCrossingAnchor
public import SymPlGH.Paper.Section14StepsChargedFramed

/-!
# A crossing commutes with the passages of the labels: the range of the squares and the right colour
(Lemma 14.42, `X = W^(a)`)

Let the framed label wires `𝔻` and `B` (the right colour wire) pass a charged wire `X` by realisable passages `f`
and `g`, and let `S` be a realisable passage of `𝔻` through `B` between label wires. If for every label `y` of `B`
there is a nonzero vector `ξ_y` of `X` matched for `f` at `α(y)` and for `g` at `y`, and `S(e_{α(y)} ⊗ e_y) =
e_y ⊗ e_{α(y)}`, then the carried passage `S^X` (Step D, realisable at charged `X`) agrees with `S` at these
vectors (`carried_apply_of_matched`), and the two are equal by rigidity (`bank_eq_of_anchors`), finite type at four
legs of `𝔻` given (`crossing_of_matched`). For `X = W^(a)` the vectors are `e^{(-1)}_{j(y)}` (14.taumatched and the
matched vectors of Lemma 14.15) and `S(e_{j(y)} ⊗ e_y) = e_y ⊗ e_{j(y)}` is (14.gmatched).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsCrossingSquares

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Paper.StepsFiveWire
  SymPlGH.Paper.CarriedPassage SymPlGH.Paper.StepsCarriedThrough SymPlGH.Paper.StepsCarriedRealisableC
  SymPlGH.Paper.StepsBankRigidity SymPlGH.Paper.StepsCrossingAnchor SymPlGH.TwoSorted.LabelWireRigidity
open scoped Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {D : FramedProductData P R}

local notation "read" => D.presentation.field.complexEmbedding

variable {A B X : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype X] [DecidableEq X]

theorem neutral_of_chargedPassage {Va : FramedWire D A} {Vb : FramedWire D B} {S : Matrix (B × A) (A × B) ℂ}
    (h : RealisablePassageC Va.toCharged Vb.toCharged S) : RealisablePassage Va Vb S := by
  unfold RealisablePassageC at h
  unfold RealisablePassage
  have e : ∀ {a b : ℕ}, Fin.append (0 : Fin a → D.residuePalette.PortCurrent) (0 : Fin b → _) = 0 := by
    intro a b; funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  simp only [FramedWire.toCharged_cur, FramedWire.toCharged_word, FramedWire.toCharged_chart, e] at h
  exact neutralBank_of_currentBank h

/-- **Lemma 14.42 at matched vectors**: the carried passage is `S` itself. -/
theorem crossing_of_matched [Nonempty A] [Nonempty B] [Nonempty X] (Va : FramedWire D A) (Vb : FramedWire D B)
    (Wx : ChargedWire D X)
    (mirror : MarkedMirrorPlacement D.residuePalette)
    (edges : ∀ x y, read (D.presentation.block x y ^ (mirror.period - 1)) = star (read (D.presentation.block x y)))
    (left : ∀ m x, read (D.presentation.leftFields.get (mirror.leftLabel m) x) =
      star (read (D.presentation.leftFields.get m x)))
    (right : ∀ m y, read (D.presentation.rightFields.get (mirror.rightLabel m) y) =
      star (read (D.presentation.rightFields.get m y)))
    (conj : D.presentation.field.K →+* D.presentation.field.K) (compatible : ∀ z, read (conj z) = star (read z))
    (copyA : coordinateCopy (C := A) ∈ D.neutralCodeMapBank Va.word (Fin.append Va.word Va.word) Va.chart
      (orderedProductChart Va.chart Va.chart))
    (onesA : onesColumn A ∈ D.neutralCodeMapBank (Fin.elim0 : Fin 0 → Bool) Va.word emptyPacketChart Va.chart)
    (copyB : coordinateCopy (C := B) ∈ D.neutralCodeMapBank Vb.word (Fin.append Vb.word Vb.word) Vb.chart
      (orderedProductChart Vb.chart Vb.chart))
    (onesB : onesColumn B ∈ D.neutralCodeMapBank (Fin.elim0 : Fin 0 → Bool) Vb.word emptyPacketChart Vb.chart)
    (finite : (ResidueBoundaryGadget.rays D.residuePalette
      (operatorContour (Fin.append Va.word Va.word) (Fin.append Va.word Va.word))).Finite)
    {f : Matrix (X × A) (A × X) ℂ} {g : Matrix (X × B) (B × X) ℂ} {S : Matrix (B × A) (A × B) ℂ}
    (hf : RealisablePassageC Va.toCharged Wx f) (hg : RealisablePassageC Vb.toCharged Wx g)
    (hS : RealisablePassageC Va.toCharged Vb.toCharged S)
    (bf : CheckerboardBlockProjections f) (bg : CheckerboardBlockProjections g) (lS : IsLabelPassage S)
    (fin : CarriedFinite f g S) (α : B → A) (ξ : B → X → ℂ) (live : ∀ y, ξ y ≠ 0)
    (mf : ∀ y a', passageBlock f a' (α y) *ᵥ ξ y = if a' = α y then ξ y else 0)
    (mg : ∀ y y', passageBlock g y' y *ᵥ ξ y = if y' = y then ξ y else 0)
    (mS : ∀ y, S *ᵥ Pi.single (α y, y) 1 = Pi.single (y, α y) 1) :
    carriedPassage f g S = S := by
  obtain ⟨lT, slide⟩ := carried_exists bf bg lS fin
  have hT := neutral_of_chargedPassage (carriedC_realisable mirror edges left right conj compatible hf hg hS)
  have hS' := neutral_of_chargedPassage hS
  refine bank_eq_of_anchors Va Vb mirror edges left right copyA onesA copyB onesB finite hT hS' lT.iso lS.iso
    lS.coiso lT.units lS.units α fun y => ?_
  rw [carried_apply_of_matched slide (live y) (mf y) (mg y) (mS y), mS y]

end SymPlGH.Paper.StepsCrossingSquares
