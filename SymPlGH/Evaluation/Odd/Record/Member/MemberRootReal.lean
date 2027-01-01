module

public import SymPlGH.Evaluation.Odd.Record.Member.MemberPassage
public import SymPlGH.Evaluation.Odd.Fine.ScaledBank
public import SymPlGH.Evaluation.Odd.Record.LabelledCalculus

@[expose] public section

attribute [local simp] Function.swap

/-!
# Maps of shapes realized by members of the frame, with no leg

Section 13 (the frame realization of the record generators), Lemma 15.17 and Theorem 15.20.

A shape (references and words of letters) is placed at a placement of a member frame on the words of its parts:
every reference is the frame (`LinePlacement.shapeWord`, `LinePlacement.shapeChart`), every letter its word and chart.
Its coordinates are the coordinates of the frame and of the letters (`Shape.Idx T D.letterDim`); a regular isometry
`ι` opens the references (`lineOpenR`), with range projection `lineProjR`.

A map `T` between the regular coordinates of two shapes is **realized** (`LinePlacement.Realized`) when there is a
matrix `M` between their frame coordinates, zero or a member up to a nonzero factor, with `lineOpenR ι t * M =
T * lineOpenR ι s` (the opening intertwines `M` with `T`) and commuting with the range projections. Realized maps are
closed under products, tensor products, adjoints (when the palette is closed under adjoints) and nonzero multiples, and
a member commuting with the range projections realizes its compression (`LinePlacement.realized_compress`).

At the placement of a code family the frame is the frame cable of the codes and `ι` the regular isometry of the slot
resolution (`SlotPlacementData.shapeWord`, `shapeChart`, `ShapeMem`, `openR`, `projR`, `Realized`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Decision.Spaces
  SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Fine
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

/-- The regular coordinates of a shape. -/
abbrev RIdx {L : ExactFieldPresentation} {D : RecordDatum L} (s : Shape D.letters) : Type :=
  Shape.Idx D.Reg D.letterDim s

namespace LinesPlacement

variable {L : ExactFieldPresentation} {D : RecordDatum L} {P : Type} [Fintype P] [DecidableEq P]
  {sortP : P → D.sorts} {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr}
  (Lp : LinesPlacement D sortP (Rp := Rp))

/-- The word of a word of letters: the words of its letters in order. -/
def wordW : List (Fin D.letters) → Word (Letter Rp)
  | [] => .empty
  | a :: w => .tensor (Lp.letterWord a) (wordW w)

/-- The chart of a word of letters: the ordered product of the letter charts. -/
def wordCh : (w : List (Fin D.letters)) →
    Matrix (Fin (len (Lp.wordW w)) → Fin qP ⊕ Fin qP) (WordIdx D.letterDim w) ℂ
  | [] => emptyChart qP
  | a :: w => orderedProductChart (Lp.letterChart a) (wordCh w)

/-- The chart of a word is an isometry. -/
theorem wordCh_iso : ∀ w : List (Fin D.letters), (Lp.wordCh w)ᴴ * Lp.wordCh w = 1
  | [] => emptyChart_iso
  | a :: w => orderedProductChart_isometry _ _ (Lp.letterIso a) (wordCh_iso w)

/-- The identity of a word is in the current code map bank. -/
theorem wordCh_wire : ∀ w : List (Fin D.letters),
    (1 : Matrix (WordIdx D.letterDim w) (WordIdx D.letterDim w) ℂ) ∈ Rp.currentCodeMapBank (shores (Lp.wordW w))
      (shores (Lp.wordW w)) (currents (Lp.wordW w)) (currents (Lp.wordW w)) (Lp.wordCh w) (Lp.wordCh w)
  | [] => Lp.emptyWire
  | a :: w => by
    have pair := Rp.currentCodeMapBank_parallel (Lp.letterWire a) (wordCh_wire w)
    rw [Matrix.one_kronecker_one] at pair
    have h := Rp.currentCodeMapBank_recastCuts (u' := shores (Lp.wordW (a :: w)))
      (v' := shores (Lp.wordW (a :: w))) (p' := currents (Lp.wordW (a :: w))) (q' := currents (Lp.wordW (a :: w)))
      (A' := Lp.wordCh (a :: w)) (B' := Lp.wordCh (a :: w)) pair rfl rfl
      (shores_tensor _ _).symm (shores_tensor _ _).symm (currents_tensor _ _).symm (currents_tensor _ _).symm
      (Equiv.refl _) (Equiv.refl _) rfl rfl
    rwa [Matrix.submatrix_one_equiv] at h

end LinesPlacement

namespace LinePlacement

variable {L : ExactFieldPresentation} {D : RecordDatum L} {P : Type} [Fintype P] [DecidableEq P]
  {sortP : P → D.sorts} {T : Type} [Fintype T] [DecidableEq T] {qP : ℕ} {Pr : Presentation qP qP}
  {Rp : ResiduePalette Pr} (Lp : LinePlacement D sortP T (Rp := Rp))

/-- **The word of a shape**: the frame at every reference, the words of the letters. -/
def shapeWord : Shape D.letters → Word (Letter Rp)
  | .ref => Lp.frameWord
  | .word w => Lp.wordW w
  | .prod s t => .tensor (shapeWord s) (shapeWord t)

/-- **The chart of a shape** on its frame coordinates. -/
def shapeChart : (s : Shape D.letters) →
    Matrix (Fin (len (Lp.shapeWord s)) → Fin qP ⊕ Fin qP) (Shape.Idx T D.letterDim s) ℂ
  | .ref => Lp.frameChart
  | .word w => Lp.wordCh w
  | .prod s t => orderedProductChart (shapeChart s) (shapeChart t)

/-- The chart of a shape is an isometry. -/
theorem shapeChart_iso : ∀ s : Shape D.letters, (Lp.shapeChart s)ᴴ * Lp.shapeChart s = 1
  | .ref => Lp.frame_iso
  | .word w => Lp.wordCh_iso w
  | .prod s t => orderedProductChart_isometry _ _ (shapeChart_iso s) (shapeChart_iso t)

/-- The identity of a shape is in the current code map bank. -/
theorem shapeChart_wire : ∀ s : Shape D.letters,
    (1 : Matrix (Shape.Idx T D.letterDim s) (Shape.Idx T D.letterDim s) ℂ) ∈ Rp.currentCodeMapBank
      (shores (Lp.shapeWord s)) (shores (Lp.shapeWord s)) (currents (Lp.shapeWord s)) (currents (Lp.shapeWord s))
      (Lp.shapeChart s) (Lp.shapeChart s)
  | .ref => Lp.frame_wire
  | .word w => Lp.wordCh_wire w
  | .prod s t => by
    have pair := Rp.currentCodeMapBank_parallel (shapeChart_wire s) (shapeChart_wire t)
    rw [Matrix.one_kronecker_one] at pair
    have h := Rp.currentCodeMapBank_recastCuts (u' := shores (Lp.shapeWord (.prod s t)))
      (v' := shores (Lp.shapeWord (.prod s t))) (p' := currents (Lp.shapeWord (.prod s t)))
      (q' := currents (Lp.shapeWord (.prod s t))) (A' := Lp.shapeChart (.prod s t))
      (B' := Lp.shapeChart (.prod s t)) pair rfl rfl
      (shores_tensor _ _).symm (shores_tensor _ _).symm (currents_tensor _ _).symm (currents_tensor _ _).symm
      (Equiv.refl _) (Equiv.refl _) (by ext z x; rfl) (by ext z x; rfl)
    rwa [Matrix.submatrix_one_equiv] at h

/-- **The members between two shapes**: zero, or a member up to a nonzero factor at the charts of the shapes. -/
def ShapeMem (s t : Shape D.letters) (M : Matrix (Shape.Idx T D.letterDim t) (Shape.Idx T D.letterDim s) ℂ) : Prop :=
  M = 0 ∨ M ∈ Rp.ScaledMem (shores (Lp.shapeWord s)) (shores (Lp.shapeWord t))
    (currents (Lp.shapeWord s)) (currents (Lp.shapeWord t)) (Lp.shapeChart s) (Lp.shapeChart t)

/-- The zero map between shapes is a shape member. -/
theorem shapeMem_zero (s t : Shape D.letters) : Lp.ShapeMem s t 0 := Or.inl rfl

/-- The identity of a shape is a shape member. -/
theorem shapeMem_one (s : Shape D.letters) : Lp.ShapeMem s s 1 :=
  Or.inr (ResiduePalette.scaledMem_of_mem (Lp.shapeChart_wire s))

/-- Shape members are closed under composition. -/
theorem shapeMem_comp {s t r : Shape D.letters} {M : Matrix (Shape.Idx T D.letterDim t) (Shape.Idx T D.letterDim s) ℂ}
    {N : Matrix (Shape.Idx T D.letterDim r) (Shape.Idx T D.letterDim t) ℂ} (hM : Lp.ShapeMem s t M)
    (hN : Lp.ShapeMem t r N) : Lp.ShapeMem s r (N * M) := by
  rcases hM with rfl | hM
  · exact Or.inl (Matrix.mul_zero _)
  rcases hN with rfl | hN
  · exact Or.inl (Matrix.zero_mul _)
  exact Or.inr (ResiduePalette.scaledMem_series (Lp.shapeChart_iso t) hM hN)

/-- Shape members are closed under Kronecker products. -/
theorem shapeMem_kron {s t s' t' : Shape D.letters}
    {M : Matrix (Shape.Idx T D.letterDim t) (Shape.Idx T D.letterDim s) ℂ}
    {N : Matrix (Shape.Idx T D.letterDim t') (Shape.Idx T D.letterDim s') ℂ} (hM : Lp.ShapeMem s t M)
    (hN : Lp.ShapeMem s' t' N) : Lp.ShapeMem (.prod s s') (.prod t t') (M ⊗ₖ N) := by
  rcases hM with rfl | hM
  · exact Or.inl (Matrix.zero_kronecker _)
  rcases hN with rfl | hN
  · exact Or.inl (Matrix.kronecker_zero _)
  right
  have h := ResiduePalette.scaledMem_parallel hM hN
  have r := ResiduePalette.scaledMem_recastCuts (u' := shores (Lp.shapeWord (.prod s s')))
    (v' := shores (Lp.shapeWord (.prod t t'))) (p' := currents (Lp.shapeWord (.prod s s')))
    (q' := currents (Lp.shapeWord (.prod t t'))) (A' := Lp.shapeChart (.prod s s'))
    (B' := Lp.shapeChart (.prod t t')) h rfl rfl
    (shores_tensor _ _).symm (shores_tensor _ _).symm (currents_tensor _ _).symm (currents_tensor _ _).symm
    (Equiv.refl _) (Equiv.refl _) rfl rfl
  exact r

/-- Shape members are closed under scalar multiples. -/
theorem shapeMem_smul {s t : Shape D.letters} {M : Matrix (Shape.Idx T D.letterDim t) (Shape.Idx T D.letterDim s) ℂ}
    (hM : Lp.ShapeMem s t M) (c : ℂ) : Lp.ShapeMem s t (c • M) := by
  by_cases hc : c = 0
  · exact Or.inl (by rw [hc, zero_smul])
  rcases hM with rfl | hM
  · exact Or.inl (smul_zero c)
  exact Or.inr (ResiduePalette.scaledMem_smul hM hc)

/-- Shape members are closed under adjoints when the palette is adjoint-closed. -/
theorem shapeMem_adjoint (adj : Rp.AdjointClosed) {s t : Shape D.letters}
    {M : Matrix (Shape.Idx T D.letterDim t) (Shape.Idx T D.letterDim s) ℂ} (hM : Lp.ShapeMem s t M) :
    Lp.ShapeMem t s Mᴴ := by
  rcases hM with rfl | hM
  · exact Or.inl (Matrix.conjTranspose_zero)
  exact Or.inr (ResiduePalette.scaledMem_adjoint' adj hM)

end LinePlacement

section Open

variable {L : ExactFieldPresentation} {D : RecordDatum L} {T : Type} [Fintype T] [DecidableEq T]
  (ι : Matrix T D.Reg ℂ)

/-- **The opening of a shape**: the regular coordinates at every reference, the identity on the letters. -/
def lineOpenR : (s : Shape D.letters) → Matrix (RIdx s) (Shape.Idx T D.letterDim s) ℂ
  | .ref => ιᴴ
  | .word _ => 1
  | .prod s t => lineOpenR s ⊗ₖ lineOpenR t

/-- The range projection of the opening. -/
abbrev lineProjR (s : Shape D.letters) : Matrix (Shape.Idx T D.letterDim s) (Shape.Idx T D.letterDim s) ℂ :=
  (lineOpenR ι s)ᴴ * lineOpenR ι s

variable {ι} (hι : ιᴴ * ι = 1)

include hι in
/-- The line opening of a shape is a coisometry. -/
theorem lineOpenR_coiso : ∀ s : Shape D.letters, lineOpenR ι s * (lineOpenR ι s)ᴴ = 1
  | .ref => by
    change ιᴴ * ιᴴᴴ = 1
    rw [Matrix.conjTranspose_conjTranspose, hι]
  | .word _ => by
    change (1 : Matrix _ _ ℂ) * (1 : Matrix _ _ ℂ)ᴴ = 1
    rw [Matrix.conjTranspose_one, Matrix.one_mul]
  | .prod s t => by
    change (lineOpenR ι s ⊗ₖ lineOpenR ι t) * (lineOpenR ι s ⊗ₖ lineOpenR ι t)ᴴ = 1
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, lineOpenR_coiso s, lineOpenR_coiso t,
      Matrix.one_kronecker_one]

include hι in
/-- The line opening of a shape absorbs the line projection on the right. -/
theorem lineOpenR_projR (s : Shape D.letters) : lineOpenR ι s * lineProjR ι s = lineOpenR ι s := by
  rw [lineProjR, ← Matrix.mul_assoc, lineOpenR_coiso hι, Matrix.one_mul]

end Open

namespace LinePlacement

variable {L : ExactFieldPresentation} {D : RecordDatum L} {P : Type} [Fintype P] [DecidableEq P]
  {sortP : P → D.sorts} {T : Type} [Fintype T] [DecidableEq T] {qP : ℕ} {Pr : Presentation qP qP}
  {Rp : ResiduePalette Pr} (Lp : LinePlacement D sortP T (Rp := Rp)) (ι : Matrix T D.Reg ℂ)

/-- **A map of regular coordinates realized by a member** with no leg: a frame matrix, zero or a member, intertwined
with the map by the openings and commuting with the range projections. -/
def Realized (s t : Shape D.letters) (Tm : Matrix (RIdx t) (RIdx s) ℂ) : Prop :=
  ∃ M : Matrix (Shape.Idx T D.letterDim t) (Shape.Idx T D.letterDim s) ℂ, Lp.ShapeMem s t M ∧
    lineOpenR ι t * M = Tm * lineOpenR ι s ∧ lineProjR ι t * M = M * lineProjR ι s

/-- Realized maps are closed under composition. -/
theorem Realized.comp {s t r : Shape D.letters} {Tm : Matrix (RIdx t) (RIdx s) ℂ} {U : Matrix (RIdx r) (RIdx t) ℂ}
    (hT : Lp.Realized ι s t Tm) (hU : Lp.Realized ι t r U) : Lp.Realized ι s r (U * Tm) := by
  obtain ⟨M, hM, fM, cM⟩ := hT
  obtain ⟨N, hN, fN, cN⟩ := hU
  refine ⟨N * M, Lp.shapeMem_comp hM hN, ?_, ?_⟩
  · rw [← Matrix.mul_assoc, fN, Matrix.mul_assoc, fM, Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc, cN, Matrix.mul_assoc, cM, Matrix.mul_assoc]

/-- The identity of a shape is realized. -/
theorem Realized.one (s : Shape D.letters) : Lp.Realized ι s s 1 :=
  ⟨1, Lp.shapeMem_one s, by rw [Matrix.mul_one, Matrix.one_mul], by rw [Matrix.mul_one, Matrix.one_mul]⟩

/-- The zero map between shapes is realized. -/
theorem Realized.zero (s t : Shape D.letters) : Lp.Realized ι s t 0 :=
  ⟨0, Lp.shapeMem_zero s t, by rw [Matrix.mul_zero, Matrix.zero_mul], by rw [Matrix.mul_zero, Matrix.zero_mul]⟩

/-- Realized maps are closed under scalar multiples. -/
theorem Realized.smul {s t : Shape D.letters} {Tm : Matrix (RIdx t) (RIdx s) ℂ} (hT : Lp.Realized ι s t Tm)
    (c : ℂ) : Lp.Realized ι s t (c • Tm) := by
  obtain ⟨M, hM, fM, cM⟩ := hT
  refine ⟨c • M, Lp.shapeMem_smul hM c, ?_, ?_⟩
  · rw [Matrix.mul_smul, fM, Matrix.smul_mul]
  · rw [Matrix.mul_smul, cM, Matrix.smul_mul]

/-- A realized map guarded by a decidable proposition is realized. -/
theorem Realized.ite {s t : Shape D.letters} {Tm : Matrix (RIdx t) (RIdx s) ℂ} (hT : Lp.Realized ι s t Tm)
    (p : Prop) [Decidable p] : Lp.Realized ι s t (if p then Tm else 0) := by
  split_ifs
  · exact hT
  · exact Realized.zero Lp ι s t

/-- Realization is preserved along equality of matrices. -/
theorem Realized.congr {s t : Shape D.letters} {Tm Tm' : Matrix (RIdx t) (RIdx s) ℂ} (hT : Lp.Realized ι s t Tm)
    (h : Tm = Tm') : Lp.Realized ι s t Tm' := h ▸ hT

/-- Realized maps are closed under Kronecker products. -/
theorem Realized.kron {s t s' t' : Shape D.letters} {Tm : Matrix (RIdx t) (RIdx s) ℂ}
    {Tm' : Matrix (RIdx t') (RIdx s') ℂ} (hT : Lp.Realized ι s t Tm) (hT' : Lp.Realized ι s' t' Tm') :
    Lp.Realized ι (.prod s s') (.prod t t') (Tm ⊗ₖ Tm') := by
  obtain ⟨M, hM, fM, cM⟩ := hT
  obtain ⟨N, hN, fN, cN⟩ := hT'
  refine ⟨M ⊗ₖ N, Lp.shapeMem_kron hM hN, ?_, ?_⟩
  · change (lineOpenR ι t ⊗ₖ lineOpenR ι t') * (M ⊗ₖ N) = (Tm ⊗ₖ Tm') * (lineOpenR ι s ⊗ₖ lineOpenR ι s')
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, fM, fN]
  · change (lineOpenR ι t ⊗ₖ lineOpenR ι t')ᴴ * (lineOpenR ι t ⊗ₖ lineOpenR ι t') * (M ⊗ₖ N) =
      (M ⊗ₖ N) * ((lineOpenR ι s ⊗ₖ lineOpenR ι s')ᴴ * (lineOpenR ι s ⊗ₖ lineOpenR ι s'))
    simp only [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
    rw [cM, cN]

/-- **The adjoint of a realized map is realized** when the palette is closed under adjoints. -/
theorem Realized.adjoint {ι} (hι : ιᴴ * ι = 1) (adj : Rp.AdjointClosed) {s t : Shape D.letters}
    {Tm : Matrix (RIdx t) (RIdx s) ℂ} (hT : Lp.Realized ι s t Tm) : Lp.Realized ι t s Tmᴴ := by
  obtain ⟨M, hM, fM, cM⟩ := hT
  refine ⟨Mᴴ, Lp.shapeMem_adjoint adj hM, ?_, ?_⟩
  · -- `O Mᴴ = O P_s Mᴴ = O Mᴴ P_t = O Mᴴ O'ᴴ O' = O Oᴴ Tᴴ O' = Tᴴ O'`
    have hc : lineProjR ι s * Mᴴ = Mᴴ * lineProjR ι t := by
      have := congrArg Matrix.conjTranspose cM
      simpa [Matrix.conjTranspose_mul, lineProjR, Matrix.mul_assoc] using this.symm
    have hf : Mᴴ * (lineOpenR ι t)ᴴ = (lineOpenR ι s)ᴴ * Tmᴴ := by
      have := congrArg Matrix.conjTranspose fM
      simpa [Matrix.conjTranspose_mul] using this
    calc lineOpenR ι s * Mᴴ = lineOpenR ι s * lineProjR ι s * Mᴴ := by rw [lineOpenR_projR hι]
      _ = lineOpenR ι s * (Mᴴ * lineProjR ι t) := by rw [Matrix.mul_assoc, hc]
      _ = lineOpenR ι s * (Mᴴ * (lineOpenR ι t)ᴴ) * lineOpenR ι t := by
          simp only [lineProjR, Matrix.mul_assoc]
      _ = Tmᴴ * lineOpenR ι t := by
          rw [hf, ← Matrix.mul_assoc, lineOpenR_coiso hι, Matrix.one_mul]
  · have := congrArg Matrix.conjTranspose cM
    simpa [Matrix.conjTranspose_mul, lineProjR, Matrix.mul_assoc] using this.symm

/-- **A member commuting with the range projections realizes its compression**: a frame matrix `M`, zero or a member,
with `lineProjR ι t * M = M * lineProjR ι s` realizes `lineOpenR ι t * M * (lineOpenR ι s)ᴴ`, since then
`lineOpenR ι t * M = lineOpenR ι t * lineProjR ι t * M = lineOpenR ι t * M * lineProjR ι s`. -/
theorem realized_compress {ι} (hι : ιᴴ * ι = 1) {s t : Shape D.letters}
    {M : Matrix (Shape.Idx T D.letterDim t) (Shape.Idx T D.letterDim s) ℂ} (hM : Lp.ShapeMem s t M)
    (comm : lineProjR ι t * M = M * lineProjR ι s) :
    Lp.Realized ι s t (lineOpenR ι t * M * (lineOpenR ι s)ᴴ) := by
  refine ⟨M, hM, ?_, comm⟩
  calc lineOpenR ι t * M = lineOpenR ι t * lineProjR ι t * M := by rw [lineOpenR_projR hι]
    _ = lineOpenR ι t * (M * lineProjR ι s) := by rw [Matrix.mul_assoc, comm]
    _ = lineOpenR ι t * M * (lineOpenR ι s)ᴴ * lineOpenR ι s := by simp only [lineProjR, Matrix.mul_assoc]

end LinePlacement

/-! ## Shapes at the placement of a code family -/

variable {L : ExactFieldPresentation} {D : RecordDatum L} {F : CodeFamily D.sorts} {n : ℕ}
  (sort : Fin (n + 2) → D.sorts) {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr}
  (S : SlotPlacementData D F (Rp := Rp))

variable (F) in
/-- The frame coordinates of a shape: the tuples of the frame at every reference. -/
abbrev PIdx (s : Shape D.letters) : Type := Shape.Idx (F.Tup sort) D.letterDim s

namespace SlotPlacementData

/-- The word of a word of letters: the words of its letters in order. -/
def wordW : List (Fin D.letters) → Word (Letter Rp) := S.toLines.wordW

/-- The chart of a word of letters: the ordered product of the letter charts. -/
def wordCh : (w : List (Fin D.letters)) →
    Matrix (Fin (len (S.wordW w)) → Fin qP ⊕ Fin qP) (WordIdx D.letterDim w) ℂ :=
  S.toLines.wordCh

/-- The chart of a word is an isometry. -/
theorem wordCh_iso (w : List (Fin D.letters)) : (S.wordCh w)ᴴ * S.wordCh w = 1 :=
  S.toLines.wordCh_iso w

/-- The identity of a word is in the current code map bank. -/
theorem wordCh_wire (w : List (Fin D.letters)) :
    (1 : Matrix (WordIdx D.letterDim w) (WordIdx D.letterDim w) ℂ) ∈ Rp.currentCodeMapBank (shores (S.wordW w))
      (shores (S.wordW w)) (currents (S.wordW w)) (currents (S.wordW w)) (S.wordCh w) (S.wordCh w) :=
  S.toLines.wordCh_wire w

/-- **The word of a shape**: the frame cable at every reference, the words of the letters. -/
def shapeWord : Shape D.letters → Word (Letter Rp) := (S.toLine sort).shapeWord

/-- **The chart of a shape** on its frame coordinates. -/
def shapeChart : (s : Shape D.letters) →
    Matrix (Fin (len (S.shapeWord sort s)) → Fin qP ⊕ Fin qP) (PIdx F sort s) ℂ :=
  (S.toLine sort).shapeChart

/-- The chart of a shape is an isometry. -/
theorem shapeChart_iso (s : Shape D.letters) : (S.shapeChart sort s)ᴴ * S.shapeChart sort s = 1 :=
  (S.toLine sort).shapeChart_iso s

/-- The identity of a shape is in the current code map bank. -/
theorem shapeChart_wire (s : Shape D.letters) :
    (1 : Matrix (PIdx F sort s) (PIdx F sort s) ℂ) ∈ Rp.currentCodeMapBank (shores (S.shapeWord sort s))
      (shores (S.shapeWord sort s)) (currents (S.shapeWord sort s)) (currents (S.shapeWord sort s))
      (S.shapeChart sort s) (S.shapeChart sort s) :=
  (S.toLine sort).shapeChart_wire s

/-- **The members between two shapes**: zero, or a member up to a nonzero factor at the charts of the shapes. -/
def ShapeMem (s t : Shape D.letters) (M : Matrix (PIdx F sort t) (PIdx F sort s) ℂ) : Prop :=
  M = 0 ∨ M ∈ Rp.ScaledMem (shores (S.shapeWord sort s)) (shores (S.shapeWord sort t))
    (currents (S.shapeWord sort s)) (currents (S.shapeWord sort t)) (S.shapeChart sort s) (S.shapeChart sort t)

/-- The members between two shapes are the members at the line placement of the code family. -/
theorem shapeMem_iff (s t : Shape D.letters) (M : Matrix (PIdx F sort t) (PIdx F sort s) ℂ) :
    S.ShapeMem sort s t M ↔ (S.toLine sort).ShapeMem s t M :=
  Iff.rfl

/-- The zero map between shapes is a shape member. -/
theorem shapeMem_zero (s t : Shape D.letters) : S.ShapeMem sort s t 0 := (S.toLine sort).shapeMem_zero s t

/-- The identity of a shape is a shape member. -/
theorem shapeMem_one (s : Shape D.letters) : S.ShapeMem sort s s 1 := (S.toLine sort).shapeMem_one s

/-- Shape members are closed under composition. -/
theorem shapeMem_comp {s t r : Shape D.letters} {M : Matrix (PIdx F sort t) (PIdx F sort s) ℂ}
    {N : Matrix (PIdx F sort r) (PIdx F sort t) ℂ} (hM : S.ShapeMem sort s t M) (hN : S.ShapeMem sort t r N) :
    S.ShapeMem sort s r (N * M) :=
  (S.toLine sort).shapeMem_comp hM hN

/-- Shape members are closed under Kronecker products. -/
theorem shapeMem_kron {s t s' t' : Shape D.letters} {M : Matrix (PIdx F sort t) (PIdx F sort s) ℂ}
    {N : Matrix (PIdx F sort t') (PIdx F sort s') ℂ} (hM : S.ShapeMem sort s t M) (hN : S.ShapeMem sort s' t' N) :
    S.ShapeMem sort (.prod s s') (.prod t t') (M ⊗ₖ N) :=
  (S.toLine sort).shapeMem_kron hM hN

/-- Shape members are closed under scalar multiples. -/
theorem shapeMem_smul {s t : Shape D.letters} {M : Matrix (PIdx F sort t) (PIdx F sort s) ℂ}
    (hM : S.ShapeMem sort s t M) (c : ℂ) : S.ShapeMem sort s t (c • M) :=
  (S.toLine sort).shapeMem_smul hM c

/-- Shape members are closed under adjoints when the palette is adjoint-closed. -/
theorem shapeMem_adjoint (adj : Rp.AdjointClosed) {s t : Shape D.letters}
    {M : Matrix (PIdx F sort t) (PIdx F sort s) ℂ} (hM : S.ShapeMem sort s t M) : S.ShapeMem sort t s Mᴴ :=
  (S.toLine sort).shapeMem_adjoint adj hM

end SlotPlacementData

variable (R : F.SlotResolution sort D.rdim)

/-- **The opening of a shape**: the regular coordinates at every reference, the identity on the letters. -/
def openR : (s : Shape D.letters) → Matrix (RIdx s) (PIdx F sort s) ℂ := lineOpenR R.ι

/-- The range projection of the opening. -/
abbrev projR (s : Shape D.letters) : Matrix (PIdx F sort s) (PIdx F sort s) ℂ := (openR sort R s)ᴴ * openR sort R s

/-- The opening of a shape is a coisometry. -/
theorem openR_coiso (s : Shape D.letters) : openR sort R s * (openR sort R s)ᴴ = 1 :=
  lineOpenR_coiso R.iso s

namespace SlotPlacementData

/-- **A map of regular coordinates realized by a member** with no leg: a frame matrix, zero or a member, intertwined
with the map by the openings and commuting with the range projections. -/
def Realized (s t : Shape D.letters) (T : Matrix (RIdx t) (RIdx s) ℂ) : Prop :=
  ∃ M : Matrix (PIdx F sort t) (PIdx F sort s) ℂ, S.ShapeMem sort s t M ∧
    openR sort R t * M = T * openR sort R s ∧ projR sort R t * M = M * projR sort R s

/-- Realized maps are closed under composition. -/
theorem Realized.comp {s t r : Shape D.letters} {T : Matrix (RIdx t) (RIdx s) ℂ} {U : Matrix (RIdx r) (RIdx t) ℂ}
    (hT : S.Realized sort R s t T) (hU : S.Realized sort R t r U) : S.Realized sort R s r (U * T) :=
  LinePlacement.Realized.comp (S.toLine sort) R.ι hT hU

/-- The identity of a shape is realized. -/
theorem Realized.one (s : Shape D.letters) : S.Realized sort R s s 1 :=
  LinePlacement.Realized.one (S.toLine sort) R.ι s

/-- The zero map between shapes is realized. -/
theorem Realized.zero (s t : Shape D.letters) : S.Realized sort R s t 0 :=
  LinePlacement.Realized.zero (S.toLine sort) R.ι s t

/-- Realized maps are closed under scalar multiples. -/
theorem Realized.smul {s t : Shape D.letters} {T : Matrix (RIdx t) (RIdx s) ℂ} (hT : S.Realized sort R s t T)
    (c : ℂ) : S.Realized sort R s t (c • T) :=
  LinePlacement.Realized.smul (S.toLine sort) R.ι hT c

/-- A realized map guarded by a decidable proposition is realized. -/
theorem Realized.ite {s t : Shape D.letters} {T : Matrix (RIdx t) (RIdx s) ℂ} (hT : S.Realized sort R s t T)
    (p : Prop) [Decidable p] : S.Realized sort R s t (if p then T else 0) :=
  LinePlacement.Realized.ite (S.toLine sort) R.ι hT p

/-- Realization is preserved along equality of matrices. -/
theorem Realized.congr {s t : Shape D.letters} {T T' : Matrix (RIdx t) (RIdx s) ℂ} (hT : S.Realized sort R s t T)
    (h : T = T') : S.Realized sort R s t T' :=
  LinePlacement.Realized.congr (S.toLine sort) R.ι hT h

/-- Realized maps are closed under Kronecker products. -/
theorem Realized.kron {s t s' t' : Shape D.letters} {T : Matrix (RIdx t) (RIdx s) ℂ}
    {T' : Matrix (RIdx t') (RIdx s') ℂ} (hT : S.Realized sort R s t T) (hT' : S.Realized sort R s' t' T') :
    S.Realized sort R (.prod s s') (.prod t t') (T ⊗ₖ T') :=
  LinePlacement.Realized.kron (S.toLine sort) R.ι hT hT'

/-- **The adjoint of a realized map is realized** when the palette is closed under adjoints. -/
theorem Realized.adjoint (adj : Rp.AdjointClosed) {s t : Shape D.letters} {T : Matrix (RIdx t) (RIdx s) ℂ}
    (hT : S.Realized sort R s t T) : S.Realized sort R t s Tᴴ :=
  LinePlacement.Realized.adjoint (S.toLine sort) R.iso adj hT

end SlotPlacementData

end SymPlGH.Evaluation.Odd.Record
