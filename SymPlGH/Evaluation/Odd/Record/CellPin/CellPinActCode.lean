module

public import SymPlGH.Evaluation.Odd.Record.PinMovedPass
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinAct
public import SymPlGH.Evaluation.Odd.Record.Cell.CellNaturalHost
public import SymPlGH.Evaluation.Odd.Record.Cell.CellRealizeWireRead
public import SymPlGH.Evaluation.Odd.Record.Cell.CellKPairRead
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJMiddleRead
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The action with the pin moved past `Wᵛ` is natural for a new code (Lemma 15.17)

Lemma 15.17 (the passage of a new code
through an opened word: the inverse passages of the outer codes at the pins, then the letters), Lemma 13.19.

The passage of an object through a word of three parts is the successive passage through the parts
(`wordCable_append_apply`, `wordCable_split`, `wordCable_mid`). At the cell, for a map `θ : (Wᵛ X) W → Wᵛ W`, the
pinned reading in the coordinates of the opened words of the letters and of `X` (`cellPinMidK`), with the pin moved
past `Wᵛ` by the inverse passage of the pins through the opened word of `Wᵛ` (`cellPinMatK`), is natural for the
passages of a new code realized at the pair of slots of the cell (`cellPinMatK_newSquare`): from the square of the
realization of `θ` with the cut crossing of the code (`cellPinMidK_cutNatural`), the half-braid of the pins with the
letter (`pins_letter_swap`) and the counit of the pins, cut by the range of the code and compressed.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

section Refl

variable {U X : Type} [Fintype U] [DecidableEq U] [Fintype X] [DecidableEq X]

/-- A passage read on its own coordinates. -/
theorem reindexCarrierPassage_refl_left (P : Matrix (X × U) (U × X) ℂ) :
    reindexCarrierPassage (Equiv.refl X) P = P :=
  Matrix.submatrix_id_id P

end Refl

section Words

variable {q : ℕ} {period : ℕ} [NeZero period] {K : Type} [Fintype K] [DecidableEq K]
  (f : Fin (Charged.dLetters period) → Matrix (Fin q × K) (K × Fin q) ℂ)

/-- **The passage through a concatenation is the successive passage through the two words** (Lemma 13.19). -/
theorem wordCable_append_apply : ∀ (u u' : List (Fin (Charged.dLetters period)))
    (i i' : WordIdx (fun _ : Fin (Charged.dLetters period) => q) (u ++ u')) (k k' : K),
    listCable f (u ++ u') (i, k) (k', i') = ∑ h,
      listCable f u ((appendEquiv (fun _ : Fin (Charged.dLetters period) => q) u u' i).1, h)
        (k', (appendEquiv (fun _ : Fin (Charged.dLetters period) => q) u u' i').1) *
      listCable f u' ((appendEquiv (fun _ : Fin (Charged.dLetters period) => q) u u' i).2, k)
        (h, (appendEquiv (fun _ : Fin (Charged.dLetters period) => q) u u' i').2)
  | [], u', i, i', k, k' => by
    rw [appendEquiv_nil_apply, appendEquiv_nil_apply, Finset.sum_eq_single k']
    · change _ = coordinateCodeExchange (D := K) (X := Unit) ((), k') (k', ()) * _
      simp [coordinateCodeExchange, Matrix.one_apply]
    · intro h _ hh
      change coordinateCodeExchange (D := K) (X := Unit) ((), h) (k', ()) * _ = 0
      simp [coordinateCodeExchange, hh]
    · intro hk
      exact absurd (Finset.mem_univ k') hk
  | a :: u, u', ⟨ia, i⟩, ⟨ia', i'⟩, k, k' => by
    rw [appendEquiv_cons_apply, appendEquiv_cons_apply]
    change successiveCarrierPassage (f a) (listCable f (u ++ u')) ((ia, i), k) (k', (ia', i')) = ∑ h,
      successiveCarrierPassage (f a) (listCable f u) ((ia, _), h) (k', (ia', _)) * _
    simp only [successiveCarrierPassage_apply, wordCable_append_apply u u' i i', Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun m _ => by ring

/-- **The passage through a word equal to a concatenation, read on the pairs of coordinates of the two words.** -/
theorem wordCable_split {w u u' : List (Fin (Charged.dLetters period))} (hw : w = u ++ u')
    (z z' : WordIdx (fun _ : Fin (Charged.dLetters period) => q) u ×
      WordIdx (fun _ : Fin (Charged.dLetters period) => q) u') (k k' : K) :
    listCable f w (((Equiv.cast (congrArg (WordIdx (fun _ : Fin (Charged.dLetters period) => q)) hw)).trans
        (appendEquiv (fun _ : Fin (Charged.dLetters period) => q) u u')).symm z, k)
      (k', ((Equiv.cast (congrArg (WordIdx (fun _ : Fin (Charged.dLetters period) => q)) hw)).trans
        (appendEquiv (fun _ : Fin (Charged.dLetters period) => q) u u')).symm z') =
      successiveCarrierPassage (listCable f u) (listCable f u') (z, k) (k', z') := by
  subst hw
  rw [wordCable_append_apply, successiveCarrierPassage_apply]
  simp

/-- **The passage through a word of two parts in their coordinates.** -/
theorem wordCable_two (l₀ l₁ : List Bool) :
    reindexCarrierPassage (keptCoord2 q period l₀ l₁).symm (listCable f (wireKept period (l₀ ++ l₁))) =
      successiveCarrierPassage (listCable f (wireKept period l₀)) (listCable f (wireKept period l₁)) := by
  ext ⟨z, k⟩ ⟨k', z'⟩
  exact wordCable_split f (wireKept_append period l₀ l₁) z z' k k'

/-- **The passage through a word of three parts in their coordinates.** -/
theorem wordCable_mid (l₀ l l₁ : List Bool) :
    reindexCarrierPassage (keptCoord3 q period l₀ l l₁).symm (listCable f (wireKept period (l₀ ++ l ++ l₁))) =
      successiveCarrierPassage (successiveCarrierPassage (listCable f (wireKept period l₀))
        (listCable f (wireKept period l))) (listCable f (wireKept period l₁)) := by
  have e : reindexCarrierPassage (keptCoord3 q period l₀ l l₁).symm (listCable f (wireKept period (l₀ ++ l ++ l₁))) =
      reindexCarrierPassage ((keptCoord2 q period l₀ l).symm.prodCongr (Equiv.refl _))
        (reindexCarrierPassage (keptCoord2 q period (l₀ ++ l) l₁).symm
          (listCable f (wireKept period (l₀ ++ l ++ l₁)))) :=
    rfl
  rw [e, wordCable_two, ← successiveCarrierPassage_reindexCarrier, wordCable_two, reindexCarrierPassage_refl_left]

end Words

section Reindex

variable {U X X' Y Y' : Type} [Fintype U] [DecidableEq U] [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
  [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']

/-- **A natural map read on new coordinates of its carriers is natural.** -/
theorem OnePassHom.reindex {P : Matrix (X × U) (U × X) ℂ} {Q : Matrix (Y × U) (U × Y) ℂ} {M : Matrix Y X ℂ}
    (h : OnePassHom P Q M) (e : X' ≃ X) (e' : Y' ≃ Y) :
    OnePassHom (reindexCarrierPassage e P) (reindexCarrierPassage e' Q) (M.submatrix e' e) := fun a b => by
  rw [passageBlock_reindexCarrier, passageBlock_reindexCarrier, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv, h a b]

/-- A passage cut at its input read on new coordinates is the passage read on them, cut. -/
theorem reindexCarrierPassage_cut (e : X' ≃ X) (P : Matrix (X × U) (U × X) ℂ) (E : Matrix U U ℂ) :
    reindexCarrierPassage e (P * (E ⊗ₖ (1 : Matrix X X ℂ))) =
      reindexCarrierPassage e P * (E ⊗ₖ (1 : Matrix X' X' ℂ)) := by
  ext ⟨x, u⟩ ⟨u', x'⟩
  change (P * (E ⊗ₖ (1 : Matrix X X ℂ))) (e x, u) (u', e x') = _
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp [reindexCarrierPassage, kroneckerMap_apply, Matrix.one_apply, e.injective.eq_iff]

/-- Naturality along equal passages. -/
theorem OnePassHom.congr {P P' : Matrix (X × U) (U × X) ℂ} {Q Q' : Matrix (Y × U) (U × Y) ℂ} {M : Matrix Y X ℂ}
    (hP : P = P') (hQ : Q = Q') (h : OnePassHom P Q M) : OnePassHom P' Q' M := hP ▸ hQ ▸ h

/-- A natural map in the block form is natural in the matrix form. -/
theorem OnePassHom.matrix {P : Matrix (X × U) (U × X) ℂ} {Q : Matrix (Y × U) (U × Y) ℂ} {M : Matrix Y X ℂ}
    (h : OnePassHom P Q M) : Q * ((1 : Matrix U U ℂ) ⊗ₖ M) = (M ⊗ₖ (1 : Matrix U U ℂ)) * P :=
  (matrixCarrierNaturality_iff_block P Q M).mpr h

/-- A natural map in the matrix form is natural in the block form. -/
theorem OnePassHom.of_matrix {P : Matrix (X × U) (U × X) ℂ} {Q : Matrix (Y × U) (U × Y) ℂ} {M : Matrix Y X ℂ}
    (h : Q * ((1 : Matrix U U ℂ) ⊗ₖ M) = (M ⊗ₖ (1 : Matrix U U ℂ)) * P) : OnePassHom P Q M :=
  (matrixCarrierNaturality_iff_block P Q M).mp h

/-- **A map natural for passages cut by the range of an isometry is natural for the compressed passages.** -/
theorem OnePassHom.compress {H : Type} [Fintype H] [DecidableEq H] (J : Matrix U H ℂ) (iso : Jᴴ * J = 1)
    {P : Matrix (X × U) (U × X) ℂ} {Q : Matrix (Y × U) (U × Y) ℂ} {M : Matrix Y X ℂ}
    (h : OnePassHom (P * ((J * Jᴴ) ⊗ₖ (1 : Matrix X X ℂ))) (Q * ((J * Jᴴ) ⊗ₖ (1 : Matrix Y Y ℂ))) M) :
    OnePassHom (passCompress J P) (passCompress J Q) M := by
  have hc := passCompress_carrier J h.matrix
  rw [passCompress_cut J iso, passCompress_cut J iso] at hc
  exact OnePassHom.of_matrix hc

/-- **A pinned map natural for the passages through the pins and a word is natural for the passages through the
pins and the parts of the word**, read on the coordinates of the parts. -/
theorem OnePassHom.split {A Z Z' T T' : Type} [Fintype A] [DecidableEq A] [Fintype Z] [DecidableEq Z] [Fintype Z']
    [DecidableEq Z'] [Fintype T] [DecidableEq T] [Fintype T'] [DecidableEq T'] {Pn : Matrix (A × U) (U × A) ℂ}
    {Ls : Matrix (Z × U) (U × Z) ℂ} {Lt : Matrix (T × U) (U × T) ℂ} {R : Matrix (A × T) (A × Z) ℂ}
    (h : OnePassHom (successiveCarrierPassage Pn Ls) (successiveCarrierPassage Pn Lt) R) (e₃ : Z' ≃ Z) (e₂ : T' ≃ T)
    {As : Matrix (Z' × U) (U × Z') ℂ} {Bt : Matrix (T' × U) (U × T') ℂ} (hm : reindexCarrierPassage e₃ Ls = As)
    (ht : reindexCarrierPassage e₂ Lt = Bt) :
    OnePassHom (successiveCarrierPassage Pn As) (successiveCarrierPassage Pn Bt)
      (R.submatrix ((Equiv.refl A).prodCongr e₂) ((Equiv.refl A).prodCongr e₃)) := by
  have h' := h.reindex ((Equiv.refl A).prodCongr e₃) ((Equiv.refl A).prodCongr e₂)
  rw [← successiveCarrierPassage_reindexCarrier, ← successiveCarrierPassage_reindexCarrier,
    reindexCarrierPassage_refl_left, hm, ht] at h'
  exact h'

/-- **The same for passages cut at the input of the word.** -/
theorem OnePassHom.split_cut {A Z Z' T T' : Type} [Fintype A] [DecidableEq A] [Fintype Z] [DecidableEq Z]
    [Fintype Z'] [DecidableEq Z'] [Fintype T] [DecidableEq T] [Fintype T'] [DecidableEq T']
    {Pn : Matrix (A × U) (U × A) ℂ} {Ls : Matrix (Z × U) (U × Z) ℂ} {Lt : Matrix (T × U) (U × T) ℂ}
    {R : Matrix (A × T) (A × Z) ℂ} (E : Matrix U U ℂ)
    (h : OnePassHom (successiveCarrierPassage Pn (Ls * (E ⊗ₖ (1 : Matrix Z Z ℂ))))
      (successiveCarrierPassage Pn (Lt * (E ⊗ₖ (1 : Matrix T T ℂ)))) R) (e₃ : Z' ≃ Z) (e₂ : T' ≃ T)
    {As : Matrix (Z' × U) (U × Z') ℂ} {Bt : Matrix (T' × U) (U × T') ℂ} (hm : reindexCarrierPassage e₃ Ls = As)
    (ht : reindexCarrierPassage e₂ Lt = Bt) :
    OnePassHom (successiveCarrierPassage Pn (As * (E ⊗ₖ (1 : Matrix Z' Z' ℂ))))
      (successiveCarrierPassage Pn (Bt * (E ⊗ₖ (1 : Matrix T' T' ℂ))))
      (R.submatrix ((Equiv.refl A).prodCongr e₂) ((Equiv.refl A).prodCongr e₃)) :=
  h.split e₃ e₂ (by rw [reindexCarrierPassage_cut, hm]) (by rw [reindexCarrierPassage_cut, ht])

/-- A passage keeping `E` at its output passes the cut of the input. -/
theorem successiveCarrierPassage_cut_out {A Z : Type} [Fintype A] [DecidableEq A] [Fintype Z] [DecidableEq Z]
    {Pn : Matrix (A × U) (U × A) ℂ} {E : Matrix U U ℂ} (hk : MatrixPassNatural Pn Pn E)
    (L : Matrix (Z × U) (U × Z) ℂ) :
    successiveCarrierPassage Pn (L * (E ⊗ₖ (1 : Matrix Z Z ℂ))) =
      successiveCarrierPassage Pn L * (E ⊗ₖ (1 : Matrix (A × Z) (A × Z) ℂ)) := by
  rw [← successiveCarrierPassage_kron_mul, ← hk, ← successiveCarrierPassage_mul_kron]

/-- **The reading with the pin moved is natural for passages of one code cut by a range kept by the pins**, the
pinned map natural for the passages cut at the input of the words. -/
theorem pinMovedRead_onePassHom_cut' {A Y₁ V Y₂ : Type} [Fintype A] [DecidableEq A] [Fintype Y₁] [DecidableEq Y₁]
    [Fintype V] [DecidableEq V] [Fintype Y₂] [DecidableEq Y₂] {Pn : Matrix (A × U) (U × A) ℂ}
    {C₁ : Matrix (Y₁ × U) (U × Y₁) ℂ} {Ck : Matrix (V × U) (U × V) ℂ} {C₂ : Matrix (Y₂ × U) (U × Y₂) ℂ}
    {M : Matrix (A × (Y₁ × Y₂)) (A × ((Y₁ × V) × Y₂)) ℂ} (E : Matrix U U ℂ) (hk : MatrixPassNatural Pn Pn E)
    (hM : OnePassHom (successiveCarrierPassage Pn (successiveCarrierPassage (successiveCarrierPassage C₁ Ck) C₂ *
        (E ⊗ₖ (1 : Matrix ((Y₁ × V) × Y₂) ((Y₁ × V) × Y₂) ℂ))))
      (successiveCarrierPassage Pn (successiveCarrierPassage C₁ C₂ * (E ⊗ₖ (1 : Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ)))) M)
    {B : Matrix (Y₁ × A) (A × Y₁) ℂ}
    (hB : OnePassHom (successiveCarrierPassage C₁ Pn) (successiveCarrierPassage Pn C₁) Bᴴ)
    (hU : CarrierRowUnit Pn) :
    OnePassHom (successiveCarrierPassage (successiveCarrierPassage C₁ (successiveCarrierPassage Pn Ck)) C₂ *
        (E ⊗ₖ (1 : Matrix ((Y₁ × (A × V)) × Y₂) ((Y₁ × (A × V)) × Y₂) ℂ)))
      (successiveCarrierPassage C₁ C₂ * (E ⊗ₖ (1 : Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ))) (pinMovedRead M B) := by
  rw [successiveCarrierPassage_cut_out hk, successiveCarrierPassage_cut_out hk] at hM
  exact pinMovedRead_onePassHom_cut E hM hB hU

end Reindex

section Pins

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {X : Type} [Fintype X] [DecidableEq X]

/-- **The inverse passage of the pins through a carrier has the carrier row sums**: the blocks of the passages of
the outer codes sum to the identity along a row. -/
theorem pairPassage_adj_rowUnit (Pc : S.outer.Carrier X) : CarrierRowUnit (pairPassage Pc)ᴴ := by
  intro u w a
  have e : ∑ x : oneSlotPt S, passageBlock (Pc.pass false) a.1 x.1 * passageBlock (Pc.pass true) a.2 x.2 = 1 := by
    rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, (Pc.magic false).rowSum, (Pc.magic true).rowSum,
      Matrix.one_mul]
  have h : ∑ x : oneSlotPt S, pairPassage Pc (u, a) (x, w) = if u = w then 1 else 0 := by
    have e' := congrFun (congrFun e u) w
    rw [Matrix.sum_apply, Matrix.one_apply] at e'
    exact e'
  change ∑ x, star (pairPassage Pc (u, a) (x, w)) = _
  rw [← star_sum, h]
  split_ifs <;> simp

end Pins

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.EActY Notation.PBY Notation.CBaseY Notation.AlphY Notation.PosEY


/-- **The pinned reading of a map `(Wᵛ X) W → Wᵛ W` on the coordinates of the opened words of the letters and of
`X`.** -/
abbrev cellPinMidK {X : Detectors.Alpha.AWords (LObjY)} (θ : (cellWv Y ⊗ X) ⊗ cellW Y ⟶ cellWv Y ⊗ cellW Y) :
    Matrix (oneSlotPt S × (WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period [true]) ×
        WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period [false])))
      (oneSlotPt S × ((WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period [true]) ×
        WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y X)) ×
          WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period [false]))) ℂ :=
  (rhat Y θ).submatrix ((Equiv.refl (oneSlotPt S)).prodCongr (keptCoord2 q period [true] [false]).symm)
    ((Equiv.refl (oneSlotPt S)).prodCongr (keptCoord3 q period [true] ((AlphY).rword X) [false]).symm)

/-- **The pinned reading with the pin moved past `Wᵛ`**, on the coordinates of the opened words. -/
abbrev cellPinMatK {X : Detectors.Alpha.AWords (LObjY)} (θ : (cellWv Y ⊗ X) ⊗ cellW Y ⟶ cellWv Y ⊗ cellW Y) :
    Matrix (WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period [true]) ×
        WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period [false]))
      ((WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period [true]) × openedIdx S (keptWord Y X)) ×
        WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period [false])) ℂ :=
  pinMovedRead (cellPinMidK Y θ) (pairPassage (oldWordCarrier S (wireKept period [true])))

variable {Y}

section New

variable {X : Detectors.Alpha.AWords (LObjY)} {θ : (cellWv Y ⊗ X) ⊗ cellW Y ⟶ cellWv Y ⊗ cellW Y}
  {Os : OpenedCode S}

/-- **The reading of an actual map at the opened words is natural for the cut passages of a new code**
(Lemma 15.17), from the square of its realization with the cut crossing of the code at two independent slot pairs. -/
theorem rhat_cutNatural {U W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W} (hg : g.hom ∈ (EActY).actual)
    (Xs : RealizedCode (onePairRead Y) Os)
    (sq : (kPairRead Y).beside ((onePairRead Y).wire Xs.l) (Y.realizeWire g) ≫
        (kPairRead Y).place (Xs.cutCab (WireTree.ofList ((AlphY).rword W))) =
      (kPairRead Y).place (Xs.cutCab (WireTree.ofList ((AlphY).rword U))) ≫
        (kPairRead Y).beside' ((onePairRead Y).wire Xs.l) (Y.realizeWire g)) :
    OnePassHom (successiveCarrierPassage (pairPassage (oldCarrier S Os.word))ᴴ
        (listCable Os.letterPassA (keptWord Y U) * ((Os.emb * Os.embᴴ) ⊗ₖ
          (1 : Matrix (WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y U))
            (WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y U)) ℂ))))
      (successiveCarrierPassage (pairPassage (oldCarrier S Os.word))ᴴ
        (listCable Os.letterPassA (keptWord Y W) * ((Os.emb * Os.embᴴ) ⊗ₖ
          (1 : Matrix (WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y W))
            (WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y W)) ℂ))))
      (rhat Y g) :=
  OnePassHom.of_matrix (listPassive_intertwines (kPairRead Y) Xs ((AlphY).rword U) ((AlphY).rword W)
    (Y.realizeWire_act hg) (Y.realizeWire_oldNatural hg) sq _ (Y.realizeWire_read g))

/-- **The pinned reading is natural for the cut passages of a new code** (Lemma 15.17), on the coordinates of the
opened words of the letters and of `X`. -/
theorem cellPinMidK_cutNatural (hθ : θ.hom ∈ (EActY).actual) (Xs : RealizedCode (onePairRead Y) Os)
    (sq : (kPairRead Y).beside ((onePairRead Y).wire Xs.l) (Y.realizeWire θ) ≫
        (kPairRead Y).place (Xs.cutCab (WireTree.ofList ((AlphY).rword (cellWv Y ⊗ cellW Y)))) =
      (kPairRead Y).place (Xs.cutCab (WireTree.ofList ((AlphY).rword ((cellWv Y ⊗ X) ⊗ cellW Y)))) ≫
        (kPairRead Y).beside' ((onePairRead Y).wire Xs.l) (Y.realizeWire θ)) :
    OnePassHom (successiveCarrierPassage (pairPassage (oldCarrier S Os.word))ᴴ
        (successiveCarrierPassage (successiveCarrierPassage (listCable Os.letterPassA (wireKept period [true]))
          (listCable Os.letterPassA (keptWord Y X))) (listCable Os.letterPassA (wireKept period [false])) *
        ((Os.emb * Os.embᴴ) ⊗ₖ (1 : Matrix ((WordIdx (fun _ : Fin (Charged.dLetters period) => q)
          (wireKept period [true]) × WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y X)) ×
            WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period [false]))
          ((WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period [true]) ×
            WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y X)) ×
              WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period [false])) ℂ))))
      (successiveCarrierPassage (pairPassage (oldCarrier S Os.word))ᴴ
        (successiveCarrierPassage (listCable Os.letterPassA (wireKept period [true]))
          (listCable Os.letterPassA (wireKept period [false])) *
        ((Os.emb * Os.embᴴ) ⊗ₖ (1 : Matrix (WordIdx (fun _ : Fin (Charged.dLetters period) => q)
          (wireKept period [true]) × WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period [false]))
          (WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period [true]) ×
            WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period [false])) ℂ))))
      (cellPinMidK Y θ) :=
  (rhat_cutNatural hθ Xs sq).split_cut _ (keptCoord3 q period [true] ((AlphY).rword X) [false]).symm
    (keptCoord2 q period [true] [false]).symm (wordCable_mid _ _ _ _) (wordCable_two _ _ _)

/-- The passage of the pins through the opened word of a code keeps its range. -/
theorem pins_keep (Os : OpenedCode S) :
    MatrixPassNatural (pairPassage (oldCarrier S Os.word))ᴴ (pairPassage (oldCarrier S Os.word))ᴴ
      (Os.emb * Os.embᴴ) := by
  have hk := successiveCarrierPassage_keep Os.E_hermitian (Os.oldCable_adjoint_keep false)
    (Os.oldCable_adjoint_keep true)
  rwa [oldCables_adjoint] at hk

/-- **The reading with the pin moved is natural for the cut passages of a new code**: the pinned reading for the cut
passages, the half-braid of the pins with the opened word of `Wᵛ` (`pins_letter_swap`) and the counit of the pins. -/
theorem cellPinMatK_cutSquare (hθ : θ.hom ∈ (EActY).actual) (Xs : RealizedCode (onePairRead Y) Os)
    (sq : (kPairRead Y).beside ((onePairRead Y).wire Xs.l) (Y.realizeWire θ) ≫
        (kPairRead Y).place (Xs.cutCab (WireTree.ofList ((AlphY).rword (cellWv Y ⊗ cellW Y)))) =
      (kPairRead Y).place (Xs.cutCab (WireTree.ofList ((AlphY).rword ((cellWv Y ⊗ X) ⊗ cellW Y)))) ≫
        (kPairRead Y).beside' ((onePairRead Y).wire Xs.l) (Y.realizeWire θ)) :
    OnePassHom (successiveCarrierPassage (successiveCarrierPassage (listCable Os.letterPassA (wireKept period [true]))
        (successiveCarrierPassage (pairPassage (oldCarrier S Os.word))ᴴ (listCable Os.letterPassA (keptWord Y X))))
          (listCable Os.letterPassA (wireKept period [false])) * ((Os.emb * Os.embᴴ) ⊗ₖ (1 : Matrix _ _ ℂ)))
      (successiveCarrierPassage (listCable Os.letterPassA (wireKept period [true]))
        (listCable Os.letterPassA (wireKept period [false])) * ((Os.emb * Os.embᴴ) ⊗ₖ (1 : Matrix _ _ ℂ)))
      (cellPinMatK Y θ) := by
  have hs := pins_letter_swap (listCable_hom_wire Os [true])
  have hB := (OnePassHom.of_matrix hs).inverse _
    (pairPassage_unitary (oldWordCarrier S (wireKept period [true]))).1
    (pairPassage_unitary (oldWordCarrier S (wireKept period [true]))).2
  exact pinMovedRead_onePassHom_cut' (Os.emb * Os.embᴴ) (pins_keep Os) (cellPinMidK_cutNatural hθ Xs sq) hB
    (pairPassage_adj_rowUnit (oldCarrier S Os.word))

/-- The opened cable of a code through a word: the inverse passage of the pins, then the letters. -/
theorem openedCable_eq_pins (Os : OpenedCode S) (w : List (Fin (Charged.dLetters period))) :
    Os.openedCable w = successiveCarrierPassage (pairPassage (oldCarrier S Os.word))ᴴ (listCable Os.letterPassA w) := by
  unfold OpenedCode.openedCable
  rw [oldCables_adjoint]

/-- **The reading with the pin moved past `Wᵛ` is natural for the passages of a new code**
(Lemma 15.17): the code passes `Wᵛ`, the opened word of `X` and `W`, or the pair `Wᵛ W`. -/
theorem cellPinMatK_newSquare (hθ : θ.hom ∈ (EActY).actual) (Xs : RealizedCode (onePairRead Y) Os)
    (sq : (kPairRead Y).beside ((onePairRead Y).wire Xs.l) (Y.realizeWire θ) ≫
        (kPairRead Y).place (Xs.cutCab (WireTree.ofList ((AlphY).rword (cellWv Y ⊗ cellW Y)))) =
      (kPairRead Y).place (Xs.cutCab (WireTree.ofList ((AlphY).rword ((cellWv Y ⊗ X) ⊗ cellW Y)))) ≫
        (kPairRead Y).beside' ((onePairRead Y).wire Xs.l) (Y.realizeWire θ)) :
    OnePassHom (successiveCarrierPassage (successiveCarrierPassage (Os.wordCable (wireKept period [true]))
        (Os.cable (keptWord Y X))) (Os.wordCable (wireKept period [false])))
      (successiveCarrierPassage (Os.wordCable (wireKept period [true])) (Os.wordCable (wireKept period [false])))
      (cellPinMatK Y θ) := by
  have h := (cellPinMatK_cutSquare hθ Xs sq).compress Os.emb Os.embIso
  rw [passCompress_successive Os.emb Os.embIso _ _ (Os.listCable_keep _),
    passCompress_successive Os.emb Os.embIso _ _ (Os.listCable_keep _),
    passCompress_successive Os.emb Os.embIso _ _
      (successiveCarrierPassage_keep Os.E_hermitian (pins_keep Os) (Os.listCable_keep _)),
    ← openedCable_eq_pins, ← Os.cable_eq_compress _ (wireKept_kept _),
    ← Os.wordCable_eq_compress _ (wireKept_kept _), ← Os.wordCable_eq_compress _ (wireKept_kept _)] at h
  exact h

end New


section Old

variable {X : Detectors.Alpha.AWords (LObjY)} {θ : (cellWv Y ⊗ X) ⊗ cellW Y ⟶ cellWv Y ⊗ cellW Y}

/-- **The pinned reading is natural for an outer code** passing the pins and the opened words of the letters and of
`X` (Lemma 15.17, old naturality). -/
theorem cellPinMidK_oldNatural (hθ : θ.hom ∈ (EActY).actual) (o : Bool) :
    OnePassHom (successiveCarrierPassage ((pinCarrier S).pass o)
        (successiveCarrierPassage (successiveCarrierPassage ((oldWordCarrier S (wireKept period [true])).pass o)
          ((oldWordCarrier S (keptWord Y X)).pass o)) ((oldWordCarrier S (wireKept period [false])).pass o)))
      (successiveCarrierPassage ((pinCarrier S).pass o)
        (successiveCarrierPassage ((oldWordCarrier S (wireKept period [true])).pass o)
          ((oldWordCarrier S (wireKept period [false])).pass o)))
      (cellPinMidK Y θ) := by
  have h0 : OnePassHom (successiveCarrierPassage ((pinCarrier S).pass o)
      ((oldWordCarrier S (keptWord Y ((cellWv Y ⊗ X) ⊗ cellW Y))).pass o))
      (successiveCarrierPassage ((pinCarrier S).pass o) ((oldWordCarrier S (keptWord Y (cellWv Y ⊗ cellW Y))).pass o))
      (rhat Y θ) := fun a b => rhat_oldNatural Y hθ o a b
  have hm : reindexCarrierPassage (keptCoord3 q period [true] ((AlphY).rword X) [false]).symm
      ((oldWordCarrier S (keptWord Y ((cellWv Y ⊗ X) ⊗ cellW Y))).pass o) =
      successiveCarrierPassage (successiveCarrierPassage ((oldWordCarrier S (wireKept period [true])).pass o)
        ((oldWordCarrier S (keptWord Y X)).pass o)) ((oldWordCarrier S (wireKept period [false])).pass o) := by
    simp only [oldWordCarrier_pass]
    exact wordCable_mid _ _ _ _
  have ht : reindexCarrierPassage (keptCoord2 q period [true] [false]).symm
      ((oldWordCarrier S (keptWord Y (cellWv Y ⊗ cellW Y))).pass o) =
      successiveCarrierPassage ((oldWordCarrier S (wireKept period [true])).pass o)
        ((oldWordCarrier S (wireKept period [false])).pass o) := by
    simp only [oldWordCarrier_pass]
    exact wordCable_two _ _ _
  exact h0.split _ _ hm ht

/-- **The reading with the pin moved past `Wᵛ` is natural for an outer code** (Lemma 15.17): the code passes
`Wᵛ`, the opened word of `X` (its pins, then its letters) and `W`, or the pair `Wᵛ W`. -/
theorem cellPinMatK_oldSquare (hθ : θ.hom ∈ (EActY).actual) (o : Bool) :
    OnePassHom (successiveCarrierPassage (successiveCarrierPassage
        ((oldWordCarrier S (wireKept period [true])).pass o) (oldCable S o (keptWord Y X)))
          ((oldWordCarrier S (wireKept period [false])).pass o))
      (successiveCarrierPassage ((oldWordCarrier S (wireKept period [true])).pass o)
        ((oldWordCarrier S (wireKept period [false])).pass o))
      (cellPinMatK Y θ) := by
  have hB := (OnePassHom.of_matrix ((matrixCarrierNaturality_iff_block _ _ _).mpr
    (fun a b => pairPassage_hom (oldWordCarrier S (wireKept period [true])) o a b))).inverse _
    (pairPassage_unitary (oldWordCarrier S (wireKept period [true]))).1
    (pairPassage_unitary (oldWordCarrier S (wireKept period [true]))).2
  exact pinMovedRead_onePassHom (cellPinMidK_oldNatural hθ o) hB (pinCarrier_rowUnit S o)

end Old


section Bridge

set_option maxHeartbeats 600000 in
/-- **The coordinates of the opened word of a tensor of words are the pairs of coordinates of its factors**, through
the base words. -/
theorem cellKeptEquiv_tensor (U U' : Detectors.Alpha.AWords (LObjY))
    (p : WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period ((AlphY).rword U)) ×
      WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period ((AlphY).rword U'))) :
    cellKeptEquiv Y (U ⊗ U') ((keptCoord2 q period ((AlphY).rword U) ((AlphY).rword U')).symm p) =
      (cellAppendEquiv Y U U').symm (cellKeptEquiv Y U p.1, cellKeptEquiv Y U' p.2) := by
  rw [Equiv.eq_symm_apply]
  have h := wireCoordEquiv_append Y ((AlphY).rword U) ((AlphY).rword U')
    ((appendEquiv (fun _ : Fin (Charged.dLetters period) => q) (wireKept period ((AlphY).rword U))
      (wireKept period ((AlphY).rword U'))).symm p)
  have e : Prod.map (wireCoordEquiv Y ((AlphY).rword U)) (wireCoordEquiv Y ((AlphY).rword U'))
      ((appendEquiv (fun _ : Fin (Charged.dLetters period) => q) (wireKept period ((AlphY).rword U))
        (wireKept period ((AlphY).rword U')))
        ((appendEquiv (fun _ : Fin (Charged.dLetters period) => q) (wireKept period ((AlphY).rword U))
          (wireKept period ((AlphY).rword U'))).symm p)) = (cellKeptEquiv Y U p.1, cellKeptEquiv Y U' p.2) := by
    rw [Equiv.apply_symm_apply]
    rfl
  exact h.trans e

/-- The coordinate of the letter `Wᵛ` as the coordinate of its opened word. -/
theorem cellKeptEquiv_wv (y : Fin q) :
    cellKeptEquiv Y (cellWv Y) (y, ()) = (cellWireLetterEquiv Y true).symm y := by
  rw [Equiv.eq_symm_apply]
  exact congrArg Prod.fst (wireCoordEquiv_cons_true Y [] y ())

/-- The coordinates of the letter `W` as the coordinates of its opened word. -/
theorem cellKeptEquiv_w (y : Fin q × Unit) :
    cellKeptEquiv Y (cellW Y) y = (cellWEquiv Y).symm y := by
  rw [Equiv.eq_symm_apply]
  obtain ⟨y, ⟨⟩⟩ := y
  exact Prod.ext (congrArg Prod.fst (wireCoordEquiv_cons_false Y [] y ())) rfl

set_option maxHeartbeats 4100000 in
/-- **The action with the pin moved, on the coordinates of the opened words.** -/
theorem cellPinAct_eq_K {X₁ X₂ : Detectors.Alpha.AWords (LObjY)} (r : cellWv Y ⊗ X₁ ⟶ cellWv Y)
    (l : X₂ ⊗ cellW Y ⟶ cellW Y) (x : openedIdx S (keptWord Y (X₁ ⊗ X₂))) (y' y : Fin q × (Fin q × Unit)) :
    cellPinAct Y r l x y' y = cellPinMatK Y (cellMidTheta Y r l) ((y'.1, ()), y'.2) (((y.1, ()), x), y.2) := by
  dsimp only [cellPinAct, cellPinMat, cellPinMatK, pinMovedRead, cellPinMid, cellPinMidK]
  refine Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun s _ => ?_
  refine (Fintype.sum_equiv (cellKeptEquiv Y (cellWv Y)) _ _ fun z => ?_).symm
  have hB : pairPassage (oldWordCarrier S (wireKept period [true])) ((y.1, ()), x.1) (s, z) =
      cellPairPassMat Y (cellWv Y) ((cellWireLetterEquiv Y true).symm y.1, x.1) (s, cellKeptEquiv Y (cellWv Y) z) := by
    have e₁ : pairPassage (oldWordCarrier S (wireKept period [true])) =
        (pairPassage (wordCar (PBY) (wireBase Y [true]))).submatrix (Prod.map (wireCoordEquiv Y [true]) id)
          (Prod.map id (wireCoordEquiv Y [true])) := by
      rw [show oldWordCarrier S (wireKept period [true]) = _ from oldWordCarrier_wireKept Y [true],
        pairPassage_ofEquiv]
    rw [e₁, cellPairPassMat_eq_pairPassage, ← cellKeptEquiv_wv]
    rfl
  have hT : cellKeptEquiv Y (cellWv Y ⊗ cellW Y) ((keptCoord2 q period [true] [false]).symm ((y'.1, ()), y'.2)) =
      (cellPairSplit Y).symm ((cellWireLetterEquiv Y true).symm y'.1, (cellWEquiv Y).symm y'.2) := by
    have e := cellKeptEquiv_tensor (cellWv Y) (cellW Y) ((y'.1, ()), y'.2)
    dsimp only at e
    rw [cellKeptEquiv_wv, cellKeptEquiv_w] at e
    exact e
  have hS : cellKeptEquiv Y ((cellWv Y ⊗ (X₁ ⊗ X₂)) ⊗ cellW Y)
      ((keptCoord3 q period [true] ((AlphY).rword (X₁ ⊗ X₂)) [false]).symm ((z, x.2), y.2)) =
      (cellMidSplit Y (X₁ ⊗ X₂)).symm ((cellKeptEquiv Y (cellWv Y) z, cellKeptEquiv Y (X₁ ⊗ X₂) x.2),
        (cellWEquiv Y).symm y.2) := by
    exact (cellKeptEquiv_tensor (cellWv Y ⊗ (X₁ ⊗ X₂)) (cellW Y)
      ((keptCoord2 q period ((AlphY).rword (cellWv Y)) ((AlphY).rword (X₁ ⊗ X₂))).symm (z, x.2), y.2)).trans
      (congrArg (cellAppendEquiv Y (cellWv Y ⊗ (X₁ ⊗ X₂)) (cellW Y)).symm
        (Prod.ext (cellKeptEquiv_tensor (cellWv Y) (X₁ ⊗ X₂) (z, x.2)) (cellKeptEquiv_w y.2)))
  rw [hB]
  congr 1
  change pairReadAll Y (cellMidTheta Y r l)
      (s', cellKeptEquiv Y (cellWv Y ⊗ cellW Y) ((keptCoord2 q period [true] [false]).symm ((y'.1, ()), y'.2)))
      (s, cellKeptEquiv Y ((cellWv Y ⊗ (X₁ ⊗ X₂)) ⊗ cellW Y)
        ((keptCoord3 q period [true] ((AlphY).rword (X₁ ⊗ X₂)) [false]).symm ((z, x.2), y.2))) = _
  rw [hT, hS]

end Bridge

end RNatCell

end SymPlGH.Evaluation.Odd.Record
