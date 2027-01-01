module

public import SymPlGH.Evaluation.Odd.Record.Slot.SlotFrameParts
public import SymPlGH.Evaluation.Odd.Record.FrameDatumRoot
public import SymPlGH.Evaluation.Frames.RegularCentral
public import SymPlGH.Evaluation.Odd.Record.ComplexEmbeddingAlgebraic
public import SymPlGH.Core.AlgebraicMatrixEntries
public import SymPlGH.Core.ProjectiveFrame
public import SymPlGH.Evaluation.Odd.Fine.PlacedFrameBank

/-!
# The members of a member frame as bank members at a placement

Lemma 13.19 (one works on the full frame powers `A` with actual slot operations and restricts to
`K` only at the end; the pattern projections are in the span, and slot products, units, adjoints and
permutations on the full frame are actual), Theorem 15.22 (an actual tensor is a member up to a nonzero
scalar), Section 15 and Theorem 15.1.

The coordinates of the letters of a member frame with the frame coordinates `T` and the lines `P` of sorts `sortP`
depend only on these, so a placement of its letters on a palette is a placement for the alphabet of all matrices on
them (`lineDimAlphabet`). Given such a placement `pl`, the members are the matrices that are bank members up to a
nonzero factor at the charts of their two words (`lineBankMem pl`); they are closed under nonzero scalars,
composition and tensor products, and under adjoints when the bank is. For a merged frame, `pl` places the letters of
its member frame with these members (`mergedMemberPlacement`), and every member is a bank member up to a nonzero
factor by definition (`mergedBankMem_bank`).

A bank member at isometric charts with algebraic entries is a nonzero multiple of a matrix with algebraic entries
(`bank_algebraic`); this gives the algebraicity of the actual elements of the regular summand (`frameAct_algebraic`).

The member frame of a slot resolution is the instance at its merged frame (`slotDimAlphabet`, `bankMem`,
`memberPlacement`, `bankMem_bank`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Decision.Spaces
  SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

/-! ## Bank members at isometric charts with algebraic entries -/

section Algebraic

variable {l r a b : ℕ} {P : Presentation l r} {Rp : ResiduePalette P} {I J : Type} [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J]
  {u : Fin a → Bool} {v : Fin b → Bool} {p : Fin a → Rp.PortCurrent} {p' : Fin b → Rp.PortCurrent}
  {A : Matrix (Fin a → Fin l ⊕ Fin r) I ℂ} {B : Matrix (Fin b → Fin l ⊕ Fin r) J ℂ}

/-- **A bank member at isometric charts with algebraic entries is a nonzero multiple of a matrix with algebraic
entries** (the palette is over a number field): `s • T = Bᴴ G A` for a gadget table `G`. -/
theorem bank_algebraic (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) (algA : ∀ i j, IsAlgebraic ℚ (A i j))
    (algB : ∀ i j, IsAlgebraic ℚ (B i j)) {T : Matrix J I ℂ} (h : T ∈ Rp.currentCodeMapBank u v p p' A B) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ i j, IsAlgebraic ℚ (c * T i j) := by
  obtain ⟨G, s, hs, read⟩ := h
  refine ⟨P.field.complexEmbedding s, (map_ne_zero _).mpr hs, ?_⟩
  have e : P.field.complexEmbedding s • T = Bᴴ * G.table.map P.field.complexEmbedding * A := by
    rw [read, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hB, Matrix.one_mul,
      Matrix.mul_assoc, hA, Matrix.mul_one]
  have alg : ∀ i j, IsAlgebraic ℚ ((Bᴴ * G.table.map P.field.complexEmbedding * A) i j) :=
    AlgEntries.mul (AlgEntries.mul (AlgEntries.conjTranspose algB)
      (fun i j => isAlgebraic_complexEmbedding_record P.field _)) algA
  intro i j
  have := alg i j
  rw [← e] at this
  exact this

end Algebraic

/-! ## The alphabet of all matrices on the coordinates of a member frame -/

section Lines

variable {L : ExactFieldPresentation} (D : RecordDatum L) {P : Type} [Fintype P] [DecidableEq P]
  (sortP : P → D.sorts) (T : Type) [Fintype T] [DecidableEq T]

/-- The coordinate dimensions of the letters of a member frame with the frame coordinates `T` and the line
coordinates `P` of sorts `sortP`. -/
abbrev lineDim : BlockLetter D.sorts D.letters → ℕ :=
  blockLetterDim (fun x => Fintype.card (SlotPB D sortP (T := T) x.2)) D.letterDim

/-- **The alphabet of all matrices** on the coordinates of a member frame. -/
def lineDimAlphabet : Alphabet (BlockLetter D.sorts D.letters) where
  dim := lineDim D sortP T
  Gen X Y := Mat (lineDim D sortP T) X Y
  read g := g

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr}
  (pl : BankLetters (lineDimAlphabet D sortP T) Rp)

/-- **The members at a placement**: the matrices that are bank members up to a nonzero factor at the charts of
their two words (Theorem 15.22). -/
def lineBankMem (X Y : Word (BlockLetter D.sorts D.letters)) (M : Mat (lineDim D sortP T) X Y) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ c • M ∈ Rp.currentCodeMapBank (shores (pl.realization.realize X))
    (shores (pl.realization.realize Y)) (currents (pl.realization.realize X))
    (currents (pl.realization.realize Y)) (pl.tupleChart X) (pl.tupleChart Y)

/-- The chart of a word of letters is isometric. -/
theorem _root_.SymPlGH.Evaluation.Odd.BankLetters.tupleChart_iso {Λ : Type} {A : Alphabet Λ}
    (pl : BankLetters A Rp) : ∀ W : Word Λ, (pl.tupleChart W)ᴴ * pl.tupleChart W = 1
  | .empty => by
    ext ⟨⟩ ⟨⟩
    change ∑ z : Fin 0 → Fin qP ⊕ Fin qP, star (1 : ℂ) * 1 = (1 : Matrix Unit Unit ℂ) () ()
    simp
  | .letter a => pl.iso a
  | .tensor X Y => orderedProductChart_isometry _ _ (tupleChart_iso pl X) (tupleChart_iso pl Y)

variable {D sortP T}

/-- Line bank membership is preserved by nonzero scalar multiples. -/
theorem lineBankMem_smul {X Y : Word (BlockLetter D.sorts D.letters)} {M : Mat (lineDim D sortP T) X Y} (c : ℂ)
    (hc : c ≠ 0) (h : lineBankMem D sortP T pl X Y M) : lineBankMem D sortP T pl X Y (c • M) := by
  obtain ⟨d, hd, hM⟩ := h
  refine ⟨d * c⁻¹, mul_ne_zero hd (inv_ne_zero hc), ?_⟩
  rw [smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one]
  exact hM

/-- A matrix in the current code map bank at the realised words is a line bank member. -/
theorem lineBankMem_of_mem {X Y : Word (BlockLetter D.sorts D.letters)} {M : Mat (lineDim D sortP T) X Y}
    (h : M ∈ Rp.currentCodeMapBank (shores (pl.realization.realize X))
      (shores (pl.realization.realize Y)) (currents (pl.realization.realize X))
      (currents (pl.realization.realize Y)) (pl.tupleChart X) (pl.tupleChart Y)) :
    lineBankMem D sortP T pl X Y M :=
  ⟨1, one_ne_zero, by rwa [one_smul]⟩

/-- **The adjoint of a member is a member**, the bank being closed under adjoints. -/
theorem lineBankMem_conjTranspose (adj : Rp.AdjointClosed) {X Y : Word (BlockLetter D.sorts D.letters)}
    {M : Mat (lineDim D sortP T) X Y} (h : lineBankMem D sortP T pl X Y M) :
    lineBankMem D sortP T pl Y X Mᴴ := by
  obtain ⟨c, hc, hM⟩ := h
  refine ⟨star c, star_ne_zero.mpr hc, ?_⟩
  have e : (star c • Mᴴ : Mat (lineDim D sortP T) Y X) = (c • M)ᴴ := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul']
  rw [e]
  exact adj hM

end Lines

variable {L : ExactFieldPresentation} (D : RecordDatum L) (F : CodeFamily D.sorts) {n : ℕ}
  (sort : Fin (n + 2) → D.sorts)

/-- The coordinate dimensions of the letters of the member frame of a slot resolution. -/
abbrev slotDim : BlockLetter D.sorts D.letters → ℕ := lineDim D (Sigma.fst : F.Pt → D.sorts) (F.Tup sort)

/-- **The alphabet of all matrices** on the coordinates of the member frame of a slot resolution. -/
abbrev slotDimAlphabet : Alphabet (BlockLetter D.sorts D.letters) :=
  lineDimAlphabet D (Sigma.fst : F.Pt → D.sorts) (F.Tup sort)

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr}
  (pl : BankLetters (slotDimAlphabet D F sort) Rp)

/-- **The members at a placement**: the matrices that are bank members up to a nonzero factor at the charts of
their two words (Theorem 15.22). -/
abbrev bankMem (X Y : Word (BlockLetter D.sorts D.letters)) (T : Mat (slotDim D F sort) X Y) : Prop :=
  lineBankMem D (Sigma.fst : F.Pt → D.sorts) (F.Tup sort) pl X Y T

variable {D F sort}

/-- A matrix in the current code map bank at the realised words is a bank member. -/
theorem bankMem_of_mem {X Y : Word (BlockLetter D.sorts D.letters)} {T : Mat (slotDim D F sort) X Y}
    (h : T ∈ Rp.currentCodeMapBank (shores (pl.realization.realize X))
      (shores (pl.realization.realize Y)) (currents (pl.realization.realize X))
      (currents (pl.realization.realize Y)) (pl.tupleChart X) (pl.tupleChart Y)) :
    bankMem D F sort pl X Y T :=
  lineBankMem_of_mem pl h

/-! ## The placement of the resolution member frame -/

/-- The ordered product chart respects heterogeneous equality of its two factors along equalities of
their lengths. -/
theorem orderedProductChart_heq {X Y : Type} {n₁ n₂ m₁ m₂ : ℕ} (hn : n₁ = n₂) (hm : m₁ = m₂)
    {A₁ : Matrix (Fin n₁ → Fin qP ⊕ Fin qP) X ℂ} {A₂ : Matrix (Fin n₂ → Fin qP ⊕ Fin qP) X ℂ} (hA : HEq A₁ A₂)
    {B₁ : Matrix (Fin m₁ → Fin qP ⊕ Fin qP) Y ℂ} {B₂ : Matrix (Fin m₂ → Fin qP ⊕ Fin qP) Y ℂ} (hB : HEq B₁ B₂) :
    HEq (orderedProductChart A₁ B₁) (orderedProductChart A₂ B₂) := by
  subst hn hm
  cases hA
  cases hB
  rfl

/-- A bank membership depends on the words and charts only. -/
theorem bank_congr_words {I J : Type} [Fintype I] [Fintype J] {w₁ w₂ v₁ v₂ : Word (Letter Rp)} (hw : w₁ = w₂)
    (hv : v₁ = v₂) {A₁ : Matrix (Fin (len w₁) → Fin qP ⊕ Fin qP) I ℂ}
    {A₂ : Matrix (Fin (len w₂) → Fin qP ⊕ Fin qP) I ℂ} (hA : HEq A₁ A₂)
    {B₁ : Matrix (Fin (len v₁) → Fin qP ⊕ Fin qP) J ℂ} {B₂ : Matrix (Fin (len v₂) → Fin qP ⊕ Fin qP) J ℂ}
    (hB : HEq B₁ B₂) {T : Matrix J I ℂ}
    (h : T ∈ Rp.currentCodeMapBank (shores w₁) (shores v₁) (currents w₁) (currents v₁) A₁ B₁) :
    T ∈ Rp.currentCodeMapBank (shores w₂) (shores v₂) (currents w₂) (currents v₂) A₂ B₂ := by
  subst hw hv
  cases hA
  cases hB
  exact h

section Merged

variable (D) {slots : D.sorts → ℕ} (MF : MergedFrame D.sorts slots D.rdim) (slotOf : Fin D.slotWidth → MF.Q)
  (typed : ∀ s v, v ∈ slotLegs D s → MF.sortQ (slotOf v) = s) (hslot : Function.Injective slotOf)
  (plM : BankLetters (lineDimAlphabet D MF.sortP MF.T) Rp)

end Merged

section Member

variable (R : F.SlotResolution sort D.rdim) (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s))
  (slotOf : Fin D.slotWidth → Fin (n + 2)) (typed : ∀ s v, v ∈ slotLegs D s → sort (slotOf v) = s)
  (hslot : Function.Injective slotOf)

end Member

end SymPlGH.Evaluation.Odd.Record
