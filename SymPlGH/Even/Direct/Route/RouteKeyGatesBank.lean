module

public import SymPlGH.Even.Direct.Route.RouteKeyGates
public import SymPlGH.Even.Direct.BankReaderSquares

@[expose] public section

attribute [local simp] Function.swap

/-!
# The reader squares of the bank keys at the gates of the route

For Lemma 14.24: on a current `M` right multiplication by `Q_s` is used, and the naturality for the matrix product
restricts to the reader on `M`. Its squares for physical strands are Lemma 14.13 with second current the
identity at the right endpoint. Its carried action is left multiplication by the atoms (Lemma 13.23); the own
rectangle of `Q_s` on its own shore, and the opposite crossings of `Q_s` are independent of the source (Lemma 14.24);
with Lemmas 14.13 and 14.32 and Section 14.

A key of the table other than a tag is a current of `Bank_L` or `Bank_R` at the source one, a pad `N_t[a → b]` (the
identity current of the bank of the shore `t` on the path `a → b`) or a field current on the path `u → 1`. Its
labelled name is read by the left action of the atoms of the pointed code `Q_t` of its shore (the carried reader of
the right action of Lemma 13.23), at the local code `.inr t`, and its dual by the transposed right action, both moved to
the coordinates of its letter (`routeKeyLabelledName`). The passage of the strand `A_s` through its packet is the own
passage `F_rᴴ F_l` on the own shore and the restricted mixed cable of the crossings at the ends of the path on the
opposite shore (the packet reads `ownRead`, `oppositeRead`, `rightIdentitySourcePath_left`,
`rightIdentitySourcePath_right`).

The reader squares come from the product squares of Lemma 14.13 with the identity current `Q_t`
(`BankReaderSquares`): the left action is the product `Q_t ⊗ M → M` with the identity current at the left end of the
path, and the transposed right action on the dual is the adjoint of the product `M ⊗ Q_t → M` with the identity
current at the right end. The passage of the identity current through the strand is the passage of `Q_t` through the
dual rail read in the table (`railTab_code_maximal`): on the own shore the own passage of the identity current is the
inverse of the own rectangle (`codeStrand_own_left`, `codeStrand_own_right`); on the opposite shore its restricted
cable is the inverse of the opposite crossing of `Q_t` at the same source, the crossing being its own time reversal,
and that crossing does not depend on the source (`codeStrand_opposite_left`, `codeStrand_opposite_right`). So every
bank key has the reader square at the gates of both strands, in both orientations (`routeKeyGateSquare_bank`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Even.Support
open scoped Matrix

/-- **The inverse cable of a crossing is the mixed cable of the crossing of the adjoint matrix** (Lemma 14.13):
the crossing is its own time reversal, and the crossing of `Hᴴ` is the inverse of the crossing of `H`. -/
theorem restrictCable_crossing_conjTranspose {I Z : Type} [Fintype I] [DecidableEq I] [Fintype Z] [DecidableEq Z]
    (J : Matrix (I × I) Z ℂ) (H : Matrix I I ℂ) :
    restrictProbePassage J (successiveCablePassage (checkerboardSourceCrossing H) (checkerboardSourceCrossing H))ᴴ =
      restrictProbePassage J (mixedProbePassage (checkerboardSourceCrossing Hᴴ) (checkerboardSourceCrossing Hᴴ)) := by
  rw [successiveCablePassage_conjTranspose_eq_mixed _ (fun f c y x => checkerboardSourceCrossing_turn H f c y x),
    checkerboardSourceCrossing_conjTranspose]

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping)

/-! ## The passages of the pointed codes through the dual rails -/

/-- **The passage of a pointed code through the dual rail of a strand, read in the table, is the inverse of its
passage through the strand at the source one** (Lemma 14.24):
`conj(r(x, x')_(m' m)) = (c_(Q_t, A_s))ᴴ((x, m'), (m, x'))`. -/
theorem railTab_code_maximal (s b : Bool) (r : ℕ)
    (x x' : (localFamily (R := ClassVariant D DL DR C) (routeCodes X)).X (.inr b)) (m m' : Fin q) :
    star ((routeLetters X).railTab s (.inr b) (r, true)
      ((routeLetters X).Ts.eZ (LocalCode.forget (.inr b : VariantCode D DL DR C)) x)
      ((routeLetters X).Ts.eZ (LocalCode.forget (.inr b : VariantCode D DL DR C)) x') m' m) =
    ((routeLetters X).codeStrand s ((routeLetters X).sourceAt 1)
      (LocalCode.forget (.inr b : VariantCode D DL DR C)))ᴴ (x, m') (m, x') := by
  have h := (routeLetters X).localPassage_maximal s b m m' x' x
  simp only [EvenTableLetters.railTab, ite_true]
  rw [h]
  rfl

/-- **On its own shore `Q_L` passes `A_L` by the inverse of the own passage of the identity
current** (Lemmas 14.13 and 14.24: its own physical passage is the inverse of `c_(Q_s, A_s)`). -/
theorem codeStrand_own_left :
    ((routeLetters X).codeStrand false ((routeLetters X).sourceAt 1)
      (LocalCode.forget (.inr false : VariantCode D DL DR C)))ᴴ = codeOwnPass DL :=
  Matrix.conjTranspose_conjTranspose _

/-- **On its own shore `Q_R` passes `A_R` by the inverse of the own passage of the identity
current** (Lemmas 14.13 and 14.24). -/
theorem codeStrand_own_right :
    ((routeLetters X).codeStrand true ((routeLetters X).sourceAt 1)
      (LocalCode.forget (.inr true : VariantCode D DL DR C)))ᴴ = codeOwnPass DR :=
  Matrix.conjTranspose_conjTranspose _

/-- **`Q_L` passes `A_R` by the inverse of the opposite passage of the identity current at every source** (Lemma 14.24:
the opposite crossings of `Q_s` do not depend on the source; Lemma 14.13): the restricted cable of the
mirrored crossing at `u`, inverted, is the restricted cable of the crossing at `u`. -/
theorem codeStrand_opposite_left (u : NativeSourceUnit period phasePeriod) :
    ((routeLetters X).codeStrand true ((routeLetters X).sourceAt 1)
      (LocalCode.forget (.inr false : VariantCode D DL DR C)))ᴴ =
      codeOppositePass DL (C.source DL.control u).matrix := by
  have e : (routeLetters X).codeStrand true ((routeLetters X).sourceAt 1)
      (LocalCode.forget (.inr false : VariantCode D DL DR C)) = codeStrandR D DL DR C u .left :=
    codeStrandR_left_eq D DL DR C X.fixed X.finite _ u
  rw [e]
  show (restrictProbePassage (L.codeAtomProbeChart DL.root)
      (successiveCablePassage (checkerboardSourceCrossing (C.source DL.control u).matrixᴴ)
        (checkerboardSourceCrossing (C.source DL.control u).matrixᴴ))ᴴ)ᴴᴴ =
    restrictProbePassage (L.codeAtomProbeChart DL.root)
      (mixedProbePassage (checkerboardSourceCrossing (C.source DL.control u).matrix)
        (checkerboardSourceCrossing (C.source DL.control u).matrix))
  rw [Matrix.conjTranspose_conjTranspose, restrictCable_crossing_conjTranspose, Matrix.conjTranspose_conjTranspose]

/-- **`Q_R` passes `A_L` by the inverse of the opposite passage of the identity current at every
source** (Lemmas 14.13 and 14.24): the restricted cable of the crossing at `u`, inverted, is the restricted cable of the
mirrored crossing at `u`. -/
theorem codeStrand_opposite_right (u : NativeSourceUnit period phasePeriod) :
    ((routeLetters X).codeStrand false ((routeLetters X).sourceAt 1)
      (LocalCode.forget (.inr true : VariantCode D DL DR C)))ᴴ =
      codeOppositePass DR ((C.source DL.control u).mirrorSource DL.control).matrix := by
  have e : (routeLetters X).codeStrand false ((routeLetters X).sourceAt 1)
      (LocalCode.forget (.inr true : VariantCode D DL DR C)) = codeStrandL D DL DR C u .right :=
    codeStrandL_right_eq D DL DR C X.fixed X.finite _ u
  rw [e]
  exact (Matrix.conjTranspose_conjTranspose _).trans (restrictCable_crossing_conjTranspose _ _)

/-! ## The packet squares of the bank keys -/

/-- The reader square of the left action on a current of `Bank_L` at `A_L` (Lemma 14.13, own passages). -/
theorem bankL_ownSquare (x : DL.Label)
    (P : Matrix (Fin L.split.blockCount × Fin q) (Fin q × Fin L.split.blockCount) ℂ) (hP : P = ownPass D DL x)
    (z m : Fin q) (g : Fin L.split.blockCount) :
    passageBlock P z m * shoreReader D DL x g =
      ∑ g', ∑ h, ((routeLetters X).codeStrand false ((routeLetters X).sourceAt 1)
        (LocalCode.forget (.inr false : VariantCode D DL DR C)))ᴴ (g', h) (m, g) •
          (shoreReader D DL x g' * passageBlock P z h) := by
  subst hP
  rw [codeStrand_own_left X]
  exact bankOwn_readerSquare DL x z m g

/-- The reader square of the left action on a current of `Bank_L` at `A_R` (Lemma 14.13, opposite passages). -/
theorem bankL_oppositeSquare (x : DL.Label) (u v : NativeSourceUnit period phasePeriod)
    (P : Matrix (Fin L.split.blockCount × Fin q) (Fin q × Fin L.split.blockCount) ℂ)
    (hP : P = bankOppositePass DL x (C.source DL.control u).matrix (C.source DL.control v).matrix)
    (z m : Fin q) (g : Fin L.split.blockCount) :
    passageBlock P z m * shoreReader D DL x g =
      ∑ g', ∑ h, ((routeLetters X).codeStrand true ((routeLetters X).sourceAt 1)
        (LocalCode.forget (.inr false : VariantCode D DL DR C)))ᴴ (g', h) (m, g) •
          (shoreReader D DL x g' * passageBlock P z h) := by
  subst hP
  rw [codeStrand_opposite_left X u]
  exact bankOpposite_readerSquare DL DR.control x (C.source DL.control u) (C.source DL.control v) z m g

/-- The reader square of the transposed right action on the dual of a current of `Bank_L` at `A_L`. -/
theorem bankL_ownDualSquare (x : DL.Label)
    (P : Matrix (Fin L.split.blockCount × Fin q) (Fin q × Fin L.split.blockCount) ℂ) (hP : P = ownPass D DL x)
    (z m : Fin q) (g : Fin L.split.blockCount) :
    passageBlock (oppositeProbePassage P) z m *
        embeddedOperator (diagonalReaderOf (Equiv.refl (Fin L.split.blockCount)).symm) g =
      ∑ g', ∑ h, ((routeLetters X).codeStrand false ((routeLetters X).sourceAt 1)
        (LocalCode.forget (.inr false : VariantCode D DL DR C)))ᴴ (g', h) (m, g) •
          (embeddedOperator (diagonalReaderOf (Equiv.refl (Fin L.split.blockCount)).symm) g' *
            passageBlock (oppositeProbePassage P) z h) := by
  subst hP
  rw [codeStrand_own_left X]
  exact bankOwn_dualSquare DL x z m g

/-- The reader square of the transposed right action on the dual of a current of `Bank_L` at `A_R`. -/
theorem bankL_oppositeDualSquare (x : DL.Label) (u v : NativeSourceUnit period phasePeriod)
    (P : Matrix (Fin L.split.blockCount × Fin q) (Fin q × Fin L.split.blockCount) ℂ)
    (hP : P = bankOppositePass DL x (C.source DL.control u).matrix (C.source DL.control v).matrix)
    (z m : Fin q) (g : Fin L.split.blockCount) :
    passageBlock (oppositeProbePassage P) z m *
        embeddedOperator (diagonalReaderOf (Equiv.refl (Fin L.split.blockCount)).symm) g =
      ∑ g', ∑ h, ((routeLetters X).codeStrand true ((routeLetters X).sourceAt 1)
        (LocalCode.forget (.inr false : VariantCode D DL DR C)))ᴴ (g', h) (m, g) •
          (embeddedOperator (diagonalReaderOf (Equiv.refl (Fin L.split.blockCount)).symm) g' *
            passageBlock (oppositeProbePassage P) z h) := by
  subst hP
  rw [codeStrand_opposite_left X v]
  exact bankOpposite_dualSquare DL DR.control x (C.source DL.control u) (C.source DL.control v) z m g

/-- The reader square of the left action on a current of `Bank_R` at `A_R` (Lemma 14.13, own passages). -/
theorem bankR_ownSquare (y : DR.Label)
    (P : Matrix (Fin T.split.blockCount × Fin q) (Fin q × Fin T.split.blockCount) ℂ) (hP : P = ownPass D DR y)
    (z m : Fin q) (g : Fin T.split.blockCount) :
    passageBlock P z m * shoreReader D DR y g =
      ∑ g', ∑ h, ((routeLetters X).codeStrand true ((routeLetters X).sourceAt 1)
        (LocalCode.forget (.inr true : VariantCode D DL DR C)))ᴴ (g', h) (m, g) •
          (shoreReader D DR y g' * passageBlock P z h) := by
  subst hP
  rw [codeStrand_own_right X]
  exact bankOwn_readerSquare DR y z m g

/-- The reader square of the left action on a current of `Bank_R` at `A_L` (Lemma 14.13, opposite passages between
the mirrored crossings). -/
theorem bankR_oppositeSquare (y : DR.Label) (u v : NativeSourceUnit period phasePeriod)
    (P : Matrix (Fin T.split.blockCount × Fin q) (Fin q × Fin T.split.blockCount) ℂ)
    (hP : P = bankOppositePass DR y ((C.source DL.control u).mirrorSource DL.control).matrix
      ((C.source DL.control v).mirrorSource DL.control).matrix)
    (z m : Fin q) (g : Fin T.split.blockCount) :
    passageBlock P z m * shoreReader D DR y g =
      ∑ g', ∑ h, ((routeLetters X).codeStrand false ((routeLetters X).sourceAt 1)
        (LocalCode.forget (.inr true : VariantCode D DL DR C)))ᴴ (g', h) (m, g) •
          (shoreReader D DR y g' * passageBlock P z h) := by
  subst hP
  rw [codeStrand_opposite_right X u]
  exact bankOpposite_readerSquare DR DL.control y ((C.source DL.control u).mirrorSource DL.control)
    ((C.source DL.control v).mirrorSource DL.control) z m g

/-- The reader square of the transposed right action on the dual of a current of `Bank_R` at `A_R`. -/
theorem bankR_ownDualSquare (y : DR.Label)
    (P : Matrix (Fin T.split.blockCount × Fin q) (Fin q × Fin T.split.blockCount) ℂ) (hP : P = ownPass D DR y)
    (z m : Fin q) (g : Fin T.split.blockCount) :
    passageBlock (oppositeProbePassage P) z m *
        embeddedOperator (diagonalReaderOf (Equiv.refl (Fin T.split.blockCount)).symm) g =
      ∑ g', ∑ h, ((routeLetters X).codeStrand true ((routeLetters X).sourceAt 1)
        (LocalCode.forget (.inr true : VariantCode D DL DR C)))ᴴ (g', h) (m, g) •
          (embeddedOperator (diagonalReaderOf (Equiv.refl (Fin T.split.blockCount)).symm) g' *
            passageBlock (oppositeProbePassage P) z h) := by
  subst hP
  rw [codeStrand_own_right X]
  exact bankOwn_dualSquare DR y z m g

/-- The reader square of the transposed right action on the dual of a current of `Bank_R` at `A_L`. -/
theorem bankR_oppositeDualSquare (y : DR.Label) (u v : NativeSourceUnit period phasePeriod)
    (P : Matrix (Fin T.split.blockCount × Fin q) (Fin q × Fin T.split.blockCount) ℂ)
    (hP : P = bankOppositePass DR y ((C.source DL.control u).mirrorSource DL.control).matrix
      ((C.source DL.control v).mirrorSource DL.control).matrix)
    (z m : Fin q) (g : Fin T.split.blockCount) :
    passageBlock (oppositeProbePassage P) z m *
        embeddedOperator (diagonalReaderOf (Equiv.refl (Fin T.split.blockCount)).symm) g =
      ∑ g', ∑ h, ((routeLetters X).codeStrand false ((routeLetters X).sourceAt 1)
        (LocalCode.forget (.inr true : VariantCode D DL DR C)))ᴴ (g', h) (m, g) •
          (embeddedOperator (diagonalReaderOf (Equiv.refl (Fin T.split.blockCount)).symm) g' *
            passageBlock (oppositeProbePassage P) z h) := by
  subst hP
  rw [codeStrand_opposite_right X v]
  exact bankOpposite_dualSquare DR DL.control y ((C.source DL.control u).mirrorSource DL.control)
    ((C.source DL.control v).mirrorSource DL.control) z m g

/-! ## The reader squares of the bank keys -/

/-- **A reader of a pointed code moved to the coordinates of a letter has the reader square at a gate** (Lemma 14.24 and
Section 14): when the reader is `V θ Vᴴ`, the strand blocks are the packet blocks moved by `V`, and the packet
square holds with the inverse of the passage of the code through the strand, the passage of the code through the
dual rail being read in the table. -/
theorem readerSquareAt_bank (b s : Bool) {n : ℕ}
    {Pc : (localFamily (R := ClassVariant D DL DR C) (routeCodes X)).Carrier (Fin n)}
    (ρ : (localFamily (R := ClassVariant D DL DR C) (routeCodes X)).Reader Pc (.inr b))
    {Yc : Type} [Fintype Yc] [DecidableEq Yc] (V : Matrix (Fin n) Yc ℂ) (iso : Vᴴ * V = 1)
    (θ : (localFamily (R := ClassVariant D DL DR C) (routeCodes X)).X (.inr b) → Matrix Yc Yc ℂ)
    (hρ : ∀ y, ρ.proj y = unitaryConj V (θ y)) (P : Matrix (Yc × Fin q) (Fin q × Yc) ℂ)
    (hA : ℕ → ℕ → ℕ → ℕ → ℂ)
    (hH : ∀ (i m : Fin q) (a' a : Fin n), hA i m a' a = unitaryConj V (strandBlockAt P i m) a' a)
    (sq : ∀ (z m : Fin q) (g : (localFamily (R := ClassVariant D DL DR C) (routeCodes X)).X (.inr b)),
      passageBlock P z m * θ g = ∑ g', ∑ h : Fin q,
        ((routeLetters X).codeStrand s ((routeLetters X).sourceAt 1)
          (LocalCode.forget (.inr b : VariantCode D DL DR C)))ᴴ (g', h) (m, g) • (θ g' * passageBlock P z h))
    (r : ℕ) :
    ReaderSquareAt ρ q q (fun t => (routeLetters X).railTab s t (r, true)) (fun c j => (routeLetters X).Ts.eZ c j)
      hA := by
  intro x' m i a' a
  rw [show ρ.proj = fun y => unitaryConj V (θ y) from funext hρ]
  refine readerSquare_matrix_conj (F₀ := routeCodes X) (t := .inr b) θ V iso q q
    (fun t => (routeLetters X).railTab s t (r, true)) (fun c j => (routeLetters X).Ts.eZ c j) (strandBlockAt P) hA hH
    (fun x' m i => ?_) x' m i a' a
  rw [strandBlockAt_fin, sq i m x']
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun m' _ => ?_
  rw [strandBlockAt_fin]
  exact congrArg (· • _) (railTab_code_maximal X s b r x x' m m').symm

/-- **A key of `Bank_L` has the reader square of its forward orientation at the gates of both
strands** (Lemmas 14.13 and 14.24 with the identity current at the left end of the path,
Lemma 13.23): its packet passes `A_L` by the own
passage of the label `x` and `A_R` by the restricted mixed cable of the crossings at `u` and `v`. -/
theorem bankL_gateSquare (s : Bool) {n : ℕ}
    {Pc : (localFamily (R := ClassVariant D DL DR C) (routeCodes X)).Carrier (Fin n)}
    (ρ : (localFamily (R := ClassVariant D DL DR C) (routeCodes X)).Reader Pc (.inr false))
    (V : Matrix (Fin n) (Fin L.split.blockCount) ℂ) (iso : Vᴴ * V = 1) (x : DL.Label)
    (hρ : ∀ y, ρ.proj y = unitaryConj V (shoreReader D DL x y))
    (Pf : Bool → Matrix (Fin L.split.blockCount × Fin q) (Fin q × Fin L.split.blockCount) ℂ)
    (u v : NativeSourceUnit period phasePeriod) (hown : Pf false = ownPass D DL x)
    (hopp : Pf true = bankOppositePass DL x (C.source DL.control u).matrix (C.source DL.control v).matrix)
    (n₀ : ℕ) (hH : ∀ (i m : Fin q) (a' a : Fin n), (routeLetters X).K.complexEmbedding
      ((routeLetters X).pass s (n₀, false) i m a' a) = unitaryConj V (strandBlockAt (Pf s) i m) a' a) (r : ℕ) :
    ReaderSquareAt ρ q q (fun t => (routeLetters X).railTab s t (r, true)) (fun c j => (routeLetters X).Ts.eZ c j)
      (fun i m a' a => (routeLetters X).K.complexEmbedding ((routeLetters X).pass s (n₀, false) i m a' a)) := by
  cases s
  · exact readerSquareAt_bank X false false ρ V iso (shoreReader D DL x) hρ (Pf false)
      (fun i m a' a => (routeLetters X).K.complexEmbedding ((routeLetters X).pass false (n₀, false) i m a' a)) hH
      (bankL_ownSquare X x _ hown) r
  · exact readerSquareAt_bank X false true ρ V iso (shoreReader D DL x) hρ (Pf true)
      (fun i m a' a => (routeLetters X).K.complexEmbedding ((routeLetters X).pass true (n₀, false) i m a' a)) hH
      (bankL_oppositeSquare X x u v _ hopp) r

/-- **A key of `Bank_L` has the reader square of its dual orientation at the gates of both strands** (Lemma 14.24:
genuine bends give the duals; Lemma 14.13 with the identity current at the right end of the path, in adjoint form;
Lemma 13.23). -/
theorem bankL_gateSquareDual (s : Bool) {n : ℕ}
    {Pc : (localFamily (R := ClassVariant D DL DR C) (routeCodes X)).Carrier (Fin n)}
    (ρ : (localFamily (R := ClassVariant D DL DR C) (routeCodes X)).Reader Pc (.inr false))
    (V : Matrix (Fin n) (Fin L.split.blockCount) ℂ) (iso : Vᴴ * V = 1) (x : DL.Label)
    (hρ : ∀ y, ρ.proj y = unitaryConj V
      (embeddedOperator (diagonalReaderOf (Equiv.refl (Fin L.split.blockCount)).symm) y))
    (Pf : Bool → Matrix (Fin L.split.blockCount × Fin q) (Fin q × Fin L.split.blockCount) ℂ)
    (u v : NativeSourceUnit period phasePeriod) (hown : Pf false = ownPass D DL x)
    (hopp : Pf true = bankOppositePass DL x (C.source DL.control u).matrix (C.source DL.control v).matrix)
    (n₀ : ℕ) (hH : ∀ (i m : Fin q) (a' a : Fin n), (routeLetters X).K.complexEmbedding
      ((routeLetters X).pass s (n₀, true) i m a' a) =
        unitaryConj V (strandBlockAt (oppositeProbePassage (Pf s)) i m) a' a) (r : ℕ) :
    ReaderSquareAt ρ q q (fun t => (routeLetters X).railTab s t (r, true)) (fun c j => (routeLetters X).Ts.eZ c j)
      (fun i m a' a => (routeLetters X).K.complexEmbedding ((routeLetters X).pass s (n₀, true) i m a' a)) := by
  cases s
  · exact readerSquareAt_bank X false false ρ V iso _ hρ (oppositeProbePassage (Pf false))
      (fun i m a' a => (routeLetters X).K.complexEmbedding ((routeLetters X).pass false (n₀, true) i m a' a)) hH
      (bankL_ownDualSquare X x _ hown) r
  · exact readerSquareAt_bank X false true ρ V iso _ hρ (oppositeProbePassage (Pf true))
      (fun i m a' a => (routeLetters X).K.complexEmbedding ((routeLetters X).pass true (n₀, true) i m a' a)) hH
      (bankL_oppositeDualSquare X x u v _ hopp) r

/-- **A key of `Bank_R` has the reader square of its forward orientation at the gates of both
strands** (Lemmas 14.13, 14.24 and 14.32): its packet passes `A_R` by the own passage of the label
`y` and `A_L` by the restricted mixed
cable of the mirrored crossings at `u` and `v`. -/
theorem bankR_gateSquare (s : Bool) {n : ℕ}
    {Pc : (localFamily (R := ClassVariant D DL DR C) (routeCodes X)).Carrier (Fin n)}
    (ρ : (localFamily (R := ClassVariant D DL DR C) (routeCodes X)).Reader Pc (.inr true))
    (V : Matrix (Fin n) (Fin T.split.blockCount) ℂ) (iso : Vᴴ * V = 1) (y : DR.Label)
    (hρ : ∀ z, ρ.proj z = unitaryConj V (shoreReader D DR y z))
    (Pf : Bool → Matrix (Fin T.split.blockCount × Fin q) (Fin q × Fin T.split.blockCount) ℂ)
    (u v : NativeSourceUnit period phasePeriod) (hown : Pf true = ownPass D DR y)
    (hopp : Pf false = bankOppositePass DR y ((C.source DL.control u).mirrorSource DL.control).matrix
      ((C.source DL.control v).mirrorSource DL.control).matrix)
    (n₀ : ℕ) (hH : ∀ (i m : Fin q) (a' a : Fin n), (routeLetters X).K.complexEmbedding
      ((routeLetters X).pass s (n₀, false) i m a' a) = unitaryConj V (strandBlockAt (Pf s) i m) a' a) (r : ℕ) :
    ReaderSquareAt ρ q q (fun t => (routeLetters X).railTab s t (r, true)) (fun c j => (routeLetters X).Ts.eZ c j)
      (fun i m a' a => (routeLetters X).K.complexEmbedding ((routeLetters X).pass s (n₀, false) i m a' a)) := by
  cases s
  · exact readerSquareAt_bank X true false ρ V iso (shoreReader D DR y) hρ (Pf false)
      (fun i m a' a => (routeLetters X).K.complexEmbedding ((routeLetters X).pass false (n₀, false) i m a' a)) hH
      (bankR_oppositeSquare X y u v _ hopp) r
  · exact readerSquareAt_bank X true true ρ V iso (shoreReader D DR y) hρ (Pf true)
      (fun i m a' a => (routeLetters X).K.complexEmbedding ((routeLetters X).pass true (n₀, false) i m a' a)) hH
      (bankR_ownSquare X y _ hown) r

/-- **A key of `Bank_R` has the reader square of its dual orientation at the gates of both strands** (Lemma 14.24,
Lemma 14.13 in adjoint form, Lemma 13.23). -/
theorem bankR_gateSquareDual (s : Bool) {n : ℕ}
    {Pc : (localFamily (R := ClassVariant D DL DR C) (routeCodes X)).Carrier (Fin n)}
    (ρ : (localFamily (R := ClassVariant D DL DR C) (routeCodes X)).Reader Pc (.inr true))
    (V : Matrix (Fin n) (Fin T.split.blockCount) ℂ) (iso : Vᴴ * V = 1) (y : DR.Label)
    (hρ : ∀ z, ρ.proj z = unitaryConj V
      (embeddedOperator (diagonalReaderOf (Equiv.refl (Fin T.split.blockCount)).symm) z))
    (Pf : Bool → Matrix (Fin T.split.blockCount × Fin q) (Fin q × Fin T.split.blockCount) ℂ)
    (u v : NativeSourceUnit period phasePeriod) (hown : Pf true = ownPass D DR y)
    (hopp : Pf false = bankOppositePass DR y ((C.source DL.control u).mirrorSource DL.control).matrix
      ((C.source DL.control v).mirrorSource DL.control).matrix)
    (n₀ : ℕ) (hH : ∀ (i m : Fin q) (a' a : Fin n), (routeLetters X).K.complexEmbedding
      ((routeLetters X).pass s (n₀, true) i m a' a) =
        unitaryConj V (strandBlockAt (oppositeProbePassage (Pf s)) i m) a' a) (r : ℕ) :
    ReaderSquareAt ρ q q (fun t => (routeLetters X).railTab s t (r, true)) (fun c j => (routeLetters X).Ts.eZ c j)
      (fun i m a' a => (routeLetters X).K.complexEmbedding ((routeLetters X).pass s (n₀, true) i m a' a)) := by
  cases s
  · exact readerSquareAt_bank X true false ρ V iso _ hρ (oppositeProbePassage (Pf false))
      (fun i m a' a => (routeLetters X).K.complexEmbedding ((routeLetters X).pass false (n₀, true) i m a' a)) hH
      (bankR_oppositeDualSquare X y u v _ hopp) r
  · exact readerSquareAt_bank X true true ρ V iso _ hρ (oppositeProbePassage (Pf true))
      (fun i m a' a => (routeLetters X).K.complexEmbedding ((routeLetters X).pass true (n₀, true) i m a' a)) hH
      (bankR_ownDualSquare X y _ hown) r


/-- **The reader squares of a current of `Bank_L` at the source one** (Lemmas 14.13, 14.24 and 14.32): its packet
passes `A_L` by its own passage and `A_R` by the restricted cable of the crossing at the source one. -/
theorem routeKeyGateSquare_currentL (x : DL.Label) (o s : Bool) :
    RouteKeyGateSquare X R (.inl (.inr (.inl x))) o s := by
  cases o
  · exact bankL_gateSquare X s (routeKeyLabelledName X (.inl (.inr (.inl x)))).reader
      (letterChange (routeLetters X) (.inl (.inr (.inl x))))
      (letterChange_iso (routeLetters X) (.inl (.inr (.inl x)))) x (fun _ => rfl)
      (fun s' => (packetPassage (entranceTableSegment D DL DR C (.inl (.inr (.inl x)))).packet s').operator)
      (nativeSourceOne C.large) (nativeSourceOne C.large)
      (DL.selectedBankPacket DR.control x (C.source DL.control (nativeSourceOne C.large))).ownRead
      (DL.selectedBankPacket DR.control x (C.source DL.control (nativeSourceOne C.large))).oppositeRead _
      (keyPass_conj (routeLetters X) (.inl (.inr (.inl x))) s) _
  · exact bankL_gateSquareDual X s (routeKeyLabelledName X (.inl (.inr (.inl x)))).readerDual
      ((letterChange (routeLetters X) (.inl (.inr (.inl x)))).map star)
      (map_star_iso (letterChange_iso (routeLetters X) (.inl (.inr (.inl x))))) x (fun _ => rfl)
      (fun s' => (packetPassage (entranceTableSegment D DL DR C (.inl (.inr (.inl x)))).packet s').operator)
      (nativeSourceOne C.large) (nativeSourceOne C.large)
      (DL.selectedBankPacket DR.control x (C.source DL.control (nativeSourceOne C.large))).ownRead
      (DL.selectedBankPacket DR.control x (C.source DL.control (nativeSourceOne C.large))).oppositeRead _
      (keyPass_conj_dual (routeLetters X) (.inl (.inr (.inl x))) s) _

/-- **The reader squares of a current of `Bank_R` at the source one** (Lemmas 14.13, 14.24 and 14.32): its packet
passes `A_R` by its own passage and `A_L` by the restricted cable of the mirrored crossing at the source one. -/
theorem routeKeyGateSquare_currentR (y : DR.Label) (o s : Bool) :
    RouteKeyGateSquare X R (.inl (.inr (.inr y))) o s := by
  cases o
  · exact bankR_gateSquare X s (routeKeyLabelledName X (.inl (.inr (.inr y)))).reader
      (letterChange (routeLetters X) (.inl (.inr (.inr y))))
      (letterChange_iso (routeLetters X) (.inl (.inr (.inr y)))) y (fun _ => rfl)
      (fun s' => (packetPassage (entranceTableSegment D DL DR C (.inl (.inr (.inr y)))).packet s').operator)
      (nativeSourceOne C.large) (nativeSourceOne C.large)
      (DR.selectedBankPacket DL.control y
        ((C.source DL.control (nativeSourceOne C.large)).mirrorSource DL.control)).ownRead
      (DR.selectedBankPacket DL.control y
        ((C.source DL.control (nativeSourceOne C.large)).mirrorSource DL.control)).oppositeRead _
      (keyPass_conj (routeLetters X) (.inl (.inr (.inr y))) s) _
  · exact bankR_gateSquareDual X s (routeKeyLabelledName X (.inl (.inr (.inr y)))).readerDual
      ((letterChange (routeLetters X) (.inl (.inr (.inr y)))).map star)
      (map_star_iso (letterChange_iso (routeLetters X) (.inl (.inr (.inr y))))) y (fun _ => rfl)
      (fun s' => (packetPassage (entranceTableSegment D DL DR C (.inl (.inr (.inr y)))).packet s').operator)
      (nativeSourceOne C.large) (nativeSourceOne C.large)
      (DR.selectedBankPacket DL.control y
        ((C.source DL.control (nativeSourceOne C.large)).mirrorSource DL.control)).ownRead
      (DR.selectedBankPacket DL.control y
        ((C.source DL.control (nativeSourceOne C.large)).mirrorSource DL.control)).oppositeRead _
      (keyPass_conj_dual (routeLetters X) (.inl (.inr (.inr y))) s) _

/-- **The reader squares of a pad of the shore L** (Lemmas 14.13, 14.21, 14.24 and 14.32): the identity
current of `Bank_L` on the path `a → b` passes `A_R` by the restricted mixed cable of the crossings at `a` and `b`. -/
theorem routeKeyGateSquare_padL (a b : NativeSourceUnit period phasePeriod) (o s : Bool) :
    RouteKeyGateSquare X R (.inr (.inl (false, a, b))) o s := by
  cases o
  · exact bankL_gateSquare X s (routeKeyLabelledName X (.inr (.inl (false, a, b)))).reader
      (letterChange (routeLetters X) (.inr (.inl (false, a, b))))
      (letterChange_iso (routeLetters X) (.inr (.inl (false, a, b)))) DL.identityBankLabel (fun _ => rfl)
      (fun s' => (packetPassage (entranceTableSegment D DL DR C (.inr (.inl (false, a, b)))).packet s').operator) a b
      (DL.selectedBankPathPacket DR.control DL.identityBankLabel (C.source DL.control a)
        (C.source DL.control b)).ownRead
      (DL.selectedBankPathPacket DR.control DL.identityBankLabel (C.source DL.control a)
        (C.source DL.control b)).oppositeRead _
      (keyPass_conj (routeLetters X) (.inr (.inl (false, a, b))) s) _
  · exact bankL_gateSquareDual X s (routeKeyLabelledName X (.inr (.inl (false, a, b)))).readerDual
      ((letterChange (routeLetters X) (.inr (.inl (false, a, b)))).map star)
      (map_star_iso (letterChange_iso (routeLetters X) (.inr (.inl (false, a, b))))) DL.identityBankLabel
      (fun _ => rfl)
      (fun s' => (packetPassage (entranceTableSegment D DL DR C (.inr (.inl (false, a, b)))).packet s').operator) a b
      (DL.selectedBankPathPacket DR.control DL.identityBankLabel (C.source DL.control a)
        (C.source DL.control b)).ownRead
      (DL.selectedBankPathPacket DR.control DL.identityBankLabel (C.source DL.control a)
        (C.source DL.control b)).oppositeRead _
      (keyPass_conj_dual (routeLetters X) (.inr (.inl (false, a, b))) s) _

/-- **The reader squares of a pad of the shore R** (Lemmas 14.13, 14.21, 14.24 and 14.32): the identity
current of `Bank_R` on the path `a → b` passes `A_L` by the restricted mixed cable of the mirrored crossings at `a`
and `b`. -/
theorem routeKeyGateSquare_padR (a b : NativeSourceUnit period phasePeriod) (o s : Bool) :
    RouteKeyGateSquare X R (.inr (.inl (true, a, b))) o s := by
  cases o
  · exact bankR_gateSquare X s (routeKeyLabelledName X (.inr (.inl (true, a, b)))).reader
      (letterChange (routeLetters X) (.inr (.inl (true, a, b))))
      (letterChange_iso (routeLetters X) (.inr (.inl (true, a, b)))) DR.identityBankLabel (fun _ => rfl)
      (fun s' => (packetPassage (entranceTableSegment D DL DR C (.inr (.inl (true, a, b)))).packet s').operator) a b
      (DR.rightIdentitySourcePath_right DL.control (C.source DL.control) a b)
      (DR.rightIdentitySourcePath_left DL.control (C.source DL.control) a b) _
      (keyPass_conj (routeLetters X) (.inr (.inl (true, a, b))) s) _
  · exact bankR_gateSquareDual X s (routeKeyLabelledName X (.inr (.inl (true, a, b)))).readerDual
      ((letterChange (routeLetters X) (.inr (.inl (true, a, b)))).map star)
      (map_star_iso (letterChange_iso (routeLetters X) (.inr (.inl (true, a, b))))) DR.identityBankLabel
      (fun _ => rfl)
      (fun s' => (packetPassage (entranceTableSegment D DL DR C (.inr (.inl (true, a, b)))).packet s').operator) a b
      (DR.rightIdentitySourcePath_right DL.control (C.source DL.control) a b)
      (DR.rightIdentitySourcePath_left DL.control (C.source DL.control) a b) _
      (keyPass_conj_dual (routeLetters X) (.inr (.inl (true, a, b))) s) _

/-- **The reader squares of a field current of `Bank_L`** (Lemmas 14.13, 14.21, 14.24 and 14.32): the current
on the path `u → 1` passes `A_R` by the restricted mixed cable of the crossings at `u` and at the source one. -/
theorem routeKeyGateSquare_fieldL (x : DL.Label) (u : {u : NativeSourceUnit period phasePeriod // u.val.val ≠ 1})
    (o s : Bool) : RouteKeyGateSquare X R (.inr (.inr (.inl (x, u)))) o s := by
  cases o
  · exact bankL_gateSquare X s (routeKeyLabelledName X (.inr (.inr (.inl (x, u))))).reader
      (letterChange (routeLetters X) (.inr (.inr (.inl (x, u)))))
      (letterChange_iso (routeLetters X) (.inr (.inr (.inl (x, u))))) x (fun _ => rfl)
      (fun s' => (packetPassage (entranceTableSegment D DL DR C (.inr (.inr (.inl (x, u))))).packet s').operator)
      u.val (nativeSourceOne C.large)
      (DL.selectedBankPathPacket DR.control x (C.source DL.control u.val)
        (C.source DL.control (nativeSourceOne C.large))).ownRead
      (DL.selectedBankPathPacket DR.control x (C.source DL.control u.val)
        (C.source DL.control (nativeSourceOne C.large))).oppositeRead _
      (keyPass_conj (routeLetters X) (.inr (.inr (.inl (x, u)))) s) _
  · exact bankL_gateSquareDual X s (routeKeyLabelledName X (.inr (.inr (.inl (x, u))))).readerDual
      ((letterChange (routeLetters X) (.inr (.inr (.inl (x, u))))).map star)
      (map_star_iso (letterChange_iso (routeLetters X) (.inr (.inr (.inl (x, u)))))) x (fun _ => rfl)
      (fun s' => (packetPassage (entranceTableSegment D DL DR C (.inr (.inr (.inl (x, u))))).packet s').operator)
      u.val (nativeSourceOne C.large)
      (DL.selectedBankPathPacket DR.control x (C.source DL.control u.val)
        (C.source DL.control (nativeSourceOne C.large))).ownRead
      (DL.selectedBankPathPacket DR.control x (C.source DL.control u.val)
        (C.source DL.control (nativeSourceOne C.large))).oppositeRead _
      (keyPass_conj_dual (routeLetters X) (.inr (.inr (.inl (x, u)))) s) _

/-- **The reader squares of a field current of `Bank_R`** (Lemmas 14.13, 14.21, 14.24 and 14.32): the current
on the path `u → 1` passes `A_L` by the restricted mixed cable of the mirrored crossings at `u` and at the source
one. -/
theorem routeKeyGateSquare_fieldR (y : DR.Label) (u : {u : NativeSourceUnit period phasePeriod // u.val.val ≠ 1})
    (o s : Bool) : RouteKeyGateSquare X R (.inr (.inr (.inr (y, u)))) o s := by
  cases o
  · exact bankR_gateSquare X s (routeKeyLabelledName X (.inr (.inr (.inr (y, u))))).reader
      (letterChange (routeLetters X) (.inr (.inr (.inr (y, u)))))
      (letterChange_iso (routeLetters X) (.inr (.inr (.inr (y, u))))) y (fun _ => rfl)
      (fun s' => (packetPassage (entranceTableSegment D DL DR C (.inr (.inr (.inr (y, u))))).packet s').operator)
      u.val (nativeSourceOne C.large)
      (DR.selectedBankPathPacket DL.control y ((C.source DL.control u.val).mirrorSource DL.control)
        ((C.source DL.control (nativeSourceOne C.large)).mirrorSource DL.control)).ownRead
      (DR.selectedBankPathPacket DL.control y ((C.source DL.control u.val).mirrorSource DL.control)
        ((C.source DL.control (nativeSourceOne C.large)).mirrorSource DL.control)).oppositeRead _
      (keyPass_conj (routeLetters X) (.inr (.inr (.inr (y, u)))) s) _
  · exact bankR_gateSquareDual X s (routeKeyLabelledName X (.inr (.inr (.inr (y, u))))).readerDual
      ((letterChange (routeLetters X) (.inr (.inr (.inr (y, u))))).map star)
      (map_star_iso (letterChange_iso (routeLetters X) (.inr (.inr (.inr (y, u)))))) y (fun _ => rfl)
      (fun s' => (packetPassage (entranceTableSegment D DL DR C (.inr (.inr (.inr (y, u))))).packet s').operator)
      u.val (nativeSourceOne C.large)
      (DR.selectedBankPathPacket DL.control y ((C.source DL.control u.val).mirrorSource DL.control)
        ((C.source DL.control (nativeSourceOne C.large)).mirrorSource DL.control)).ownRead
      (DR.selectedBankPathPacket DL.control y ((C.source DL.control u.val).mirrorSource DL.control)
        ((C.source DL.control (nativeSourceOne C.large)).mirrorSource DL.control)).oppositeRead _
      (keyPass_conj_dual (routeLetters X) (.inr (.inr (.inr (y, u)))) s) _

/-- **Every bank key has the reader square at the gate of every strand, in both orientations** (Lemma 14.24, second
bullet; Lemmas 14.13 and 14.32): the currents of both banks at the source one, the pads `N_t[a → b]` and the field
currents on the paths `u → 1`; the forward orientation is read by the left action of the atoms of the pointed code of
its shore, the dual by the transposed right action, and the passage of the pointed code through the dual rail of the
strand is read in the table. -/
theorem routeKeyGateSquare_bank (k : EntranceTableKey D period phasePeriod DL DR)
    (hk : ∀ tag : RightCarryLabel period phasePeriod, k ≠ .inl (.inl tag)) (o s : Bool) :
    RouteKeyGateSquare X R k o s := by
  rcases k with ((tag | x | y) | ⟨_ | _, a, b⟩ | (⟨x, u⟩ | ⟨y, u⟩))
  · exact absurd rfl (hk tag)
  · exact routeKeyGateSquare_currentL X R x o s
  · exact routeKeyGateSquare_currentR X R y o s
  · exact routeKeyGateSquare_padL X R a b o s
  · exact routeKeyGateSquare_padR X R a b o s
  · exact routeKeyGateSquare_fieldL X R x u o s
  · exact routeKeyGateSquare_fieldR X R y u o s

end SymPlGH.Record.Direct
