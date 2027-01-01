module

public import SymPlGH.Evaluation.Odd.Record.Member.MemberRootTerm

@[expose] public section

attribute [local simp] Function.swap

/-!
# Root insertions from a frame state that is a member up to a nonzero factor

Section 13, Lemma 15.17 (an element is actual when a nonzero multiple of it is an actual state), Lemma 15.18
(the root restricted by `h` with the section `σ`).

The root `h` of the record datum is actual: `h = ιᴴ w` for a frame state `w` with `c w` a member for some `c ≠ 0`.
The left multiplication by `h` is then realized (`LinePlacement.realized_leftMul_scaled`, at any placement of the
member frame where the frame product is a member and the regular projection is central for it): the left
multiplication by the compression of the member `c w` is realized (`realized_leftMul`), and realized maps are closed
under nonzero multiples. At the placement of a code family every composite of record terms and root insertions is then
realized (`realized_rootTerm_of_leftMul`), and the values at the unit of their squares are zero or actual
(`rootTerm_frameAct_of_leftMul`), as in `realized_rootTerm` and `rootTerm_frameAct` with the realized left
multiplication by the root in place of the exact membership of its state; both are instances of
`LinePlacement.RootPieces.realized_rootTerm` and `LinePlacement.RootPieces.rootTerm_frameAct`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Decision.Spaces
  SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Fine SymPlGH.CopyPartition
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

/-! ## Root insertions from a scaled member state at a placement of the member frame -/

namespace LinePlacement

variable {L : ExactFieldPresentation} {D : RecordDatum L} {P : Type} [Fintype P] [DecidableEq P]
  {sortP : P → D.sorts} {T : Type} [Fintype T] [DecidableEq T] {qP : ℕ} {Pr : Presentation qP qP}
  {Rp : ResiduePalette Pr} (Lp : LinePlacement D sortP T (Rp := Rp)) {ι : Matrix T D.Reg ℂ} (hι : ιᴴ * ι = 1)
  {frameMul : Matrix T (T × T) ℂ}
  (mulF : frameMul ∈ Rp.currentCodeMapBank (Fin.append (shores Lp.frameWord) (shores Lp.frameWord))
    (shores Lp.frameWord) (Fin.append (currents Lp.frameWord) (currents Lp.frameWord)) (currents Lp.frameWord)
    (orderedProductChart Lp.frameChart Lp.frameChart) Lp.frameChart)
  (regL : frameMul * ((ι * ιᴴ) ⊗ₖ (1 : Matrix T T ℂ)) = ι * ιᴴ * frameMul)
  (regR : frameMul * ((1 : Matrix T T ℂ) ⊗ₖ (ι * ιᴴ)) = ι * ιᴴ * frameMul)

include hι mulF regL regR in
/-- **The left multiplication by the compression of a frame state that is a member up to a nonzero factor is
realized** (Lemmas 13.28 and 15.17): realized maps are closed under nonzero multiples. -/
theorem realized_leftMul_scaled (w₀ : T → ℂ) {c : ℂ} (hc : c ≠ 0)
    (state : c • (Matrix.of fun t (_ : Unit) => w₀ t : Matrix T Unit ℂ) ∈ Rp.currentCodeMapBank
      (shores (.empty : Word (Letter Rp))) (shores Lp.frameWord) (currents (.empty : Word (Letter Rp)))
      (currents Lp.frameWord) (emptyChart qP) Lp.frameChart) :
    Lp.Realized ι .ref .ref (lineCompLeftMul (ιᴴ * frameMul * (ι ⊗ₖ ι)) (ιᴴ *ᵥ w₀)) := by
  have hs : (Matrix.of fun t (_ : Unit) => (c • w₀) t : Matrix T Unit ℂ) =
      c • (Matrix.of fun t (_ : Unit) => w₀ t : Matrix T Unit ℂ) := by
    ext t u
    simp
  have h := Lp.realized_leftMul hι mulF regL regR (c • w₀) (hs ▸ state)
  have e : lineCompLeftMul (ιᴴ * frameMul * (ι ⊗ₖ ι)) (ιᴴ *ᵥ (c • w₀)) =
      c • lineCompLeftMul (ιᴴ * frameMul * (ι ⊗ₖ ι)) (ιᴴ *ᵥ w₀) := by
    ext i b
    simp only [lineCompLeftMul, Matrix.of_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e] at h
  have h' := h.smul Lp ι c⁻¹
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h'

end LinePlacement

/-! ## At the placement of a code family -/

variable {L : ExactFieldPresentation} {D : RecordDatum L} {F : CodeFamily D.sorts} {n : ℕ}
  (sort : Fin (n + 2) → D.sorts) {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr}
  (S : SlotPlacementData D F (Rp := Rp)) (R : F.SlotResolution sort D.rdim) (laws : D.Laws)
  (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (slotOf : Fin D.slotWidth → Fin (n + 2))
  (hunit : ∀ r, L.complexEmbedding (D.unit r) = (R.ιᴴ *ᵥ F.frameUnit sort) r)
  (hmul : ∀ r r₁ r₂, L.complexEmbedding (D.mul r (r₁, r₂)) = F.compMulOf sort R.ι r (r₁, r₂))
  (P : ∀ a : Fin D.letters, F.Carrier (Fin (D.letterDim a)))
  (hpass : ∀ (w : List (Fin D.letters)) y'' r r' y,
    L.complexEmbedding ((wordPassage (D.refPassage laws) w).c (y'', r) (r', y)) =
      F.compPass (wordCarrier D F P w) sort R.ι (y'', r) (r', y))
  (ρ : ∀ a : Fin D.letters, F.Pt → Matrix (Fin (D.letterDim a)) (Fin (D.letterDim a)) ℂ)
  (hreader : ∀ (a : Fin D.letters) (i : Fin (D.readerCount a)) (k' : D.Reg) (y' : WordIdx D.letterDim [a])
    (k : D.Reg) (y : WordIdx D.letterDim [a]), L.complexEmbedding (D.wordReader a i (k', y') (k, y)) =
      legProdS (M := Matrix (D.Reg × WordIdx D.letterDim [a]) (D.Reg × WordIdx D.letterDim [a]) ℂ)
        (fun s j => mergedLineRd D (R.toMergedFrame full) slotOf a (ρ a) s j) (D.readerSys a).w
        ((D.readerSys a).legs i) (k', y') (k, y))
  (hslotSort : ∀ (s : D.sorts) (i : Fin (D.slots s)), sort (slotOf (D.globalSlot ⟨s, i⟩)) = s)
  (hact : SlotActionTie D F R slotOf)
  (mul : ∀ s, copyProduct (F.X s) ∈ Rp.currentCodeMapBank
    (Fin.append (shores (S.codeWord s)) (shores (S.codeWord s))) (shores (S.codeWord s))
    (Fin.append (currents (S.codeWord s)) (currents (S.codeWord s))) (currents (S.codeWord s))
    (orderedProductChart (S.codeChart s) (S.codeChart s)) (S.codeChart s))
  (cross : ∀ s t, F.cross s t ∈ Rp.currentCodeMapBank
    (Fin.append (shores (S.codeWord s)) (shores (S.codeWord t)))
    (Fin.append (shores (S.codeWord t)) (shores (S.codeWord s)))
    (Fin.append (currents (S.codeWord s)) (currents (S.codeWord t)))
    (Fin.append (currents (S.codeWord t)) (currents (S.codeWord s)))
    (orderedProductChart (S.codeChart s) (S.codeChart t)) (orderedProductChart (S.codeChart t) (S.codeChart s)))
  (unitC : ∀ s, unitColumn (F.X s) ∈ Rp.currentCodeMapBank (shores (.empty : Word (Letter Rp)))
    (shores (S.codeWord s)) (currents (.empty : Word (Letter Rp))) (currents (S.codeWord s)) (emptyChart qP)
    (S.codeChart s))
  (adj : Rp.AdjointClosed)
  (hP : ∀ a s, (P a).pass s ∈ Rp.currentCodeMapBank
    (Fin.append (shores (S.codeWord s)) (shores (S.letterWord a)))
    (Fin.append (shores (S.letterWord a)) (shores (S.codeWord s)))
    (Fin.append (currents (S.codeWord s)) (currents (S.letterWord a)))
    (Fin.append (currents (S.letterWord a)) (currents (S.codeWord s)))
    (orderedProductChart (S.codeChart s) (S.letterChart a)) (orderedProductChart (S.letterChart a) (S.codeChart s)))
  (hδ : ∀ (a : Fin D.letters) (t : Fin (D.readerSys a).w.length),
    (fun (cy : F.X ((D.readerSys a).w.get t) × Fin (D.letterDim a)) y => ρ a ⟨(D.readerSys a).w.get t, cy.1⟩ cy.2 y) ∈
    Rp.currentCodeMapBank (shores (S.letterWord a))
      (Fin.append (shores (S.codeWord ((D.readerSys a).w.get t))) (shores (S.letterWord a)))
      (currents (S.letterWord a))
      (Fin.append (currents (S.codeWord ((D.readerSys a).w.get t))) (currents (S.letterWord a))) (S.letterChart a)
      (orderedProductChart (S.codeChart ((D.readerSys a).w.get t)) (S.letterChart a)))
  (hcoupon : ∀ k : Fin D.signature.coupons, S.ShapeMem sort (.word (D.signature.input k))
    (.word (D.signature.output k)) ((D.signatureMat k).map L.complexEmbedding))

namespace SlotPlacementData

include mul cross in
/-- **The left multiplication by the compression of a frame state that is a member up to a nonzero factor is
realized** (Lemmas 13.28 and 15.17). -/
theorem realized_leftMul_scaled (w₀ : F.Tup sort → ℂ) {c : ℂ} (hc : c ≠ 0)
    (state : c • (Matrix.of fun t (_ : Unit) => w₀ t : Matrix (F.Tup sort) Unit ℂ) ∈ Rp.currentCodeMapBank
      (shores (.empty : Word (Letter Rp))) (shores (S.frameWord sort)) (currents (.empty : Word (Letter Rp)))
      (currents (S.frameWord sort)) (emptyChart qP) (S.frameChart sort)) :
    S.Realized sort R .ref .ref (compLeftMul sort R (R.ιᴴ *ᵥ w₀)) :=
  (S.toLine sort).realized_leftMul_scaled R.iso
    (palette_frameMul F S.codeWord S.codeChart S.codeIso S.codeWire mul cross sort)
    R.frameMul_regular_left R.frameMul_regular_right w₀ hc state

variable (w₀ : F.Tup sort → ℂ) (hL : S.Realized sort R .ref .ref (compLeftMul sort R (R.ιᴴ *ᵥ w₀)))
  (hroot : ∀ i, L.complexEmbedding (D.root i) = (R.ιᴴ *ᵥ w₀) i)

end SlotPlacementData

end SymPlGH.Evaluation.Odd.Record
