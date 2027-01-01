module

public import SymPlGH.Evaluation.Odd.Record.RealizedActual

/-!
# The record placement of a palette frame data is matched with its bank (Section 44)

Lemma 13.19 (crossings extend to words by cabling; one physical boundary at the palette),
Section 15.

A palette frame data places the codes and the letters of the opened words on a palette; its bank is the frame matrices
that are members at the charts of the frame beside the words (`Fine.PaletteFrameData.bank`). Reading the letters of a
record as letters of the words gives a placement of the record (`Fine.PaletteFrameData.toPlacement`), and the two
placements of a word agree up to the identification of the pins and of the coordinates (`CutAgree`,
`Fine.PaletteFrameData.toPlacement_shapeAgree`). So the members of the record between opened words of letters are the
nonzero multiples of the members of the bank (`Fine.PaletteFrameData.placementMatch`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Decision.Spaces
  SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Record.Direct
open scoped Kronecker

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr}

/-- **Two placements of a word agree** up to the lengths of their pin words and an equivalence of their coordinates:
the shores and the currents agree along the identification of the pins, and so do the charts along the equivalence. -/
structure CutAgree {a a' : ℕ} {I I' : Type} (u : Fin a → Bool) (p : Fin a → Rp.PortCurrent)
    (A : Matrix (Fin a → Fin qP ⊕ Fin qP) I ℂ) (u' : Fin a' → Bool) (p' : Fin a' → Rp.PortCurrent)
    (A' : Matrix (Fin a' → Fin qP ⊕ Fin qP) I' ℂ) (e : I' ≃ I) : Prop where
  /-- The lengths of the pin words agree. -/
  lenEq : a' = a
  /-- The shores agree along the identification of the pins. -/
  shoresEq : u ∘ Fin.cast lenEq = u'
  /-- The currents agree along the identification of the pins. -/
  currentsEq : p ∘ Fin.cast lenEq = p'
  /-- The charts agree along the identification of the pins and the equivalence of the coordinates. -/
  chartEq : A.submatrix (fun pins => pins ∘ Fin.cast lenEq.symm) e = A'

namespace CutAgree

variable {a a' b b' : ℕ} {I I' J J' : Type} {u : Fin a → Bool} {p : Fin a → Rp.PortCurrent}
  {A : Matrix (Fin a → Fin qP ⊕ Fin qP) I ℂ} {u' : Fin a' → Bool} {p' : Fin a' → Rp.PortCurrent}
  {A' : Matrix (Fin a' → Fin qP ⊕ Fin qP) I' ℂ} {e : I' ≃ I} {v : Fin b → Bool} {s : Fin b → Rp.PortCurrent}
  {B : Matrix (Fin b → Fin qP ⊕ Fin qP) J ℂ} {v' : Fin b' → Bool} {s' : Fin b' → Rp.PortCurrent}
  {B' : Matrix (Fin b' → Fin qP ⊕ Fin qP) J' ℂ} {e' : J' ≃ J}

/-- A placement agrees with itself. -/
theorem refl' (u : Fin a → Bool) (p : Fin a → Rp.PortCurrent) (A : Matrix (Fin a → Fin qP ⊕ Fin qP) I ℂ) :
    CutAgree u p A u p A (Equiv.refl I) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Agreement is symmetric. -/
theorem symm (h : CutAgree u p A u' p' A' e) : CutAgree u' p' A' u p A e.symm := by
  obtain ⟨len, hu, hp, hA⟩ := h
  subst len hu hp hA
  refine ⟨rfl, rfl, rfl, ?_⟩
  ext z x
  exact congrArg (A z) (e.apply_symm_apply x)

/-- **Agreement of the parts gives agreement of the ordered products.** -/
theorem append (h : CutAgree u p A u' p' A' e) (h' : CutAgree v s B v' s' B' e') :
    CutAgree (Fin.append u v) (Fin.append p s) (orderedProductChart A B) (Fin.append u' v') (Fin.append p' s')
      (orderedProductChart A' B') (e.prodCongr e') := by
  obtain ⟨len, hu, hp, hA⟩ := h
  obtain ⟨len', hv, hs, hB⟩ := h'
  subst len len' hu hp hA hv hs hB
  refine ⟨rfl, rfl, rfl, ?_⟩
  ext z ⟨x, y⟩
  rfl

/-- **A product word agrees with the ordered product of its halves.** -/
theorem ofTensor {X Y : Word (Letter Rp)} {C : Matrix (Fin (len (.tensor X Y)) → Fin qP ⊕ Fin qP) I ℂ}
    (h : CutAgree (Fin.append (shores X) (shores Y)) (Fin.append (currents X) (currents Y)) C u' p' A' e) :
    CutAgree (shores (.tensor X Y)) (currents (.tensor X Y)) C u' p' A' e := by
  obtain ⟨hl, hu, hp, hA⟩ := h
  exact ⟨hl, by rw [shores_tensor]; exact hu, by rw [currents_tensor]; exact hp, hA⟩

end CutAgree

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Evaluation.Odd.Fine.PaletteFrameData

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Decision.Spaces
  SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Record SymPlGH.Record.Direct
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {L : ExactFieldPresentation} {D : RecordDatum L} {F : CodeFamily D.sorts} {qP : ℕ}
  {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {Lt : Type} {Y : Lt → Type} [∀ a, Fintype (Y a)]
  [∀ a, DecidableEq (Y a)] (Dp : PaletteFrameData Rp F Y) (ℓ : Fin D.letters → Lt)
  (e : ∀ a, Fin (D.letterDim a) ≃ Y (ℓ a))
  (codeTyped : ∀ s z, ¬ (∀ j, shoreSide (z j) = shores (Dp.codeWord s) j) → ∀ x, Dp.codeChart s z x = 0)
  (letterTyped : ∀ a z, ¬ (∀ j, shoreSide (z j) = shores (Dp.letterWord (ℓ a)) j) →
    ∀ y, Dp.letterChart (ℓ a) z y = 0)

/-- **The record placement of a palette frame data** at a letter map with coordinates: the codes and their charts, and
each letter of the record placed as its letter, read through its coordinates. -/
def toPlacement : SlotPlacementData D F (Rp := Rp) where
  codeWord := Dp.codeWord
  codeChart := Dp.codeChart
  codeIso := Dp.codeIso
  codeTyped := codeTyped
  codeWire := Dp.codeWire
  letterWord a := Dp.letterWord (ℓ a)
  letterChart a := (Dp.letterChart (ℓ a)).submatrix id (e a)
  letterIso a := isometry_submatrix _ (e a) (Dp.letterIso (ℓ a))
  letterTyped a z hz x := letterTyped a z hz (e a x)
  letterWire a := by
    have h := Rp.currentCodeMapBank_recastCuts (Dp.letterWire (ℓ a)) rfl rfl rfl rfl rfl rfl (e a) (e a) rfl rfl
    rwa [Matrix.submatrix_one_equiv] at h
  emptyWire := Dp.emptyWire

/-- The placement of a letter of the record agrees with the placement of its letter. -/
theorem toPlacement_letterAgree (a : Fin D.letters) :
    CutAgree (shores (Dp.letterWord (ℓ a))) (currents (Dp.letterWord (ℓ a)))
      ((Dp.toPlacement ℓ e codeTyped letterTyped).letterChart a) (shores (Dp.letterWord (ℓ a)))
      (currents (Dp.letterWord (ℓ a))) (Dp.letterChart (ℓ a)) (e a).symm := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  ext z y
  exact congrArg (Dp.letterChart (ℓ a) z) ((e a).apply_symm_apply y)

/-- **The placement of a word of the record agrees with the placement of its word of letters.** -/
theorem toPlacement_wordAgree : ∀ u : List (Fin D.letters),
    CutAgree (shores ((Dp.toPlacement ℓ e codeTyped letterTyped).wordW u))
      (currents ((Dp.toPlacement ℓ e codeTyped letterTyped).wordW u))
      ((Dp.toPlacement ℓ e codeTyped letterTyped).wordCh u) (Dp.palShores (lettersWord ℓ u))
      (Dp.palCurrents (lettersWord ℓ u)) (Dp.palChart (lettersWord ℓ u)) (lettersEquiv ℓ e u).symm
  | [] => CutAgree.refl' _ _ _
  | a :: w => CutAgree.ofTensor
      (CutAgree.append (Dp.toPlacement_letterAgree ℓ e codeTyped letterTyped a) (toPlacement_wordAgree w))

variable {n : ℕ} (sort : Fin (n + 2) → D.sorts)

/-- **The placement of an opened word of the record agrees with the frame beside its word of letters.** -/
theorem toPlacement_shapeAgree (u : List (Fin D.letters)) :
    CutAgree (shores ((Dp.toPlacement ℓ e codeTyped letterTyped).shapeWord sort (.prod .ref (.word u))))
      (currents ((Dp.toPlacement ℓ e codeTyped letterTyped).shapeWord sort (.prod .ref (.word u))))
      ((Dp.toPlacement ℓ e codeTyped letterTyped).shapeChart sort (.prod .ref (.word u)))
      (Dp.fullShores sort (lettersWord ℓ u)) (Dp.fullCurrents sort (lettersWord ℓ u))
      (Dp.fullChart sort (lettersWord ℓ u)) ((Equiv.refl (F.Tup sort)).prodCongr (lettersEquiv ℓ e u)).symm :=
  CutAgree.ofTensor (CutAgree.append (CutAgree.refl' _ _ _) (Dp.toPlacement_wordAgree ℓ e codeTyped letterTyped u))

variable {P : ∀ a, F.Carrier (Y a)}

/-- **A palette frame data and its record placement are matched** with the bank of the palette frame data: the members
of the record between opened words of letters are the nonzero multiples of the members of the bank. -/
def placementMatch (adj : Rp.AdjointClosed) (hP : Dp.SlotPassesBank P) (fin : Dp.RaysFinite sort) :
    PlacementMatch (Dp.toPlacement ℓ e codeTyped letterTyped) (Dp.bankFrameBank sort adj hP fin) where
  letter := ℓ
  coord := e
  mem_iff u v M := by
    have cu := Dp.toPlacement_shapeAgree ℓ e codeTyped letterTyped sort u
    have cv := Dp.toPlacement_shapeAgree ℓ e codeTyped letterTyped sort v
    constructor
    · rintro (rfl | ⟨c, hc, hcM⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨c, hc, Rp.currentCodeMapBank_recastCuts hcM cu.lenEq cv.lenEq cu.shoresEq cv.shoresEq
          cu.currentsEq cv.currentsEq _ _ cu.chartEq cv.chartEq⟩
    · rintro (rfl | ⟨c, hc, hmem⟩)
      · exact (Dp.toPlacement ℓ e codeTyped letterTyped).shapeMem_zero sort _ _
      · refine Or.inr ⟨c, hc, ?_⟩
        have k := Rp.currentCodeMapBank_recastCuts hmem cu.symm.lenEq cv.symm.lenEq cu.symm.shoresEq
          cv.symm.shoresEq cu.symm.currentsEq cv.symm.currentsEq _ _ cu.symm.chartEq cv.symm.chartEq
        have back : (Matrix.reindex ((Equiv.refl (F.Tup sort)).prodCongr (lettersEquiv ℓ e v))
            ((Equiv.refl (F.Tup sort)).prodCongr (lettersEquiv ℓ e u)) (c • M)).submatrix
              ((Equiv.refl (F.Tup sort)).prodCongr (lettersEquiv ℓ e v)).symm.symm
              ((Equiv.refl (F.Tup sort)).prodCongr (lettersEquiv ℓ e u)).symm.symm = c • M := by
          rw [Matrix.reindex_apply, Matrix.submatrix_submatrix, Equiv.symm_symm, Equiv.symm_symm,
            Equiv.symm_comp_self, Equiv.symm_comp_self, Matrix.submatrix_id_id]
        rwa [back] at k

end SymPlGH.Evaluation.Odd.Fine.PaletteFrameData
