module

public import SymPlGH.Evaluation.Odd.Structure.ShorePairMirror
public import SymPlGH.Evaluation.Odd.Structure.FineFamily
public import SymPlGH.Evaluation.Odd.Fine.WordCodeCarrier

@[expose] public section

attribute [local simp] Function.swap

/-!
# The code projection of a fine strand passes the S-host and the old passages (Lemmas 15.16 and 13.3)

Lemma 15.16 (in its proof the total-zero projections and the maximal code projection pass the original words with the
old target by Lemma 13.3, the tensor of units or the endomorphism identity lying in the range and passing literally),
Lemma 13.3.

The code projection `Q_K` of a fine strand (the commutant channel of its maximal code, the projection onto `vec K_D`)
is actual on the pair `D D` and fixes the vectorized identity `vec 1` of the strand (`commutantChannel_identity`).
The cable over the pair of a passage with checkerboard blocks, or of a unitary carrier passage with the carrier column
law and the unit flip, passes `vec 1` literally, so (Lemma 13.3) anchored at `vec 1` makes `Q_K` commute with that
cable.

* `cable_identity_of_blocks`: the cable over a pair of a passage with checkerboard blocks passes the identity of the
  pair; `adjCable_identityFlip`: the same for the cable of the reversed exchange;
* `pairCableMat_comm_of_identity`: **(Lemma 13.3) anchored at `vec 1` for the cable of an exchange
  with checkerboard blocks
  over a pair**: an actual orthogonal projection of the pair fixing `vec 1` commutes with the cable;
* `pairCable_fourCycle_comm_identity_of_core`, `SupportFinePalette.pairCable_fourCycle_comm_identity`: the same for
  the cable of the four-cycle `S` (its blocks are checkerboard, `fourCycleS_blocks`);
* `carrierCable_copy`, `carrierCable_identityFlip`, `carrierMagic_joint`: the cable over a pair of a unitary carrier
  passage with the carrier column law carries the coordinate coproduct and passes the identity of the pair; the joint
  passage of a literal exchange and such a passage has the law;
* `SupportFinePalette.jointCable_comm_identity`, `jointCable_comm_identity`: **(Lemma 13.3) anchored
  at `vec 1` for the cable
  over a pair of the joint passage of the two outer codes** through `D_R`, and through `D_L` (Lemma 15.16);
* `ShoreMatrices.family_blocksRL`, `family_blocksRR`: the self-passages of the fine family of the shore matrices have
  checkerboard blocks (Lemma 15.16, `SupportFinePalette.exists_fineFamilyRL`);
* `ShoreMatrices.codeProj_cableRL`, `codeProj_cableS`, `codeProj_outerHom`: **the code projection of `D_L` commutes with
  the two cables of the S-host of the left shore and is a carrier map of `D_L ⊗ D_L` for the outer code family**;
* `FineCodeData.codeProj_map_star_actual`, `_hermitian`, `_idem`, `_identity`: the conjugate code projection;
* `ShoreMatrices.rightCodeProj_hom`, `rightCodeProj_cableR`, `rightCodeProj_cableS`: **the same for the conjugate code
  projection of `D_R` at the mirror shore**.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.TwoSorted MarkedRectangularOperator
open SymPlGH.ChannelProjection (entries)
open SymPlGH.TwoSorted.FieldReaderCycle (leftColourEmbedding controlEmbedding)
open scoped Kronecker

section IdentityCable

variable {Y δ : Type} [Fintype Y] [DecidableEq Y] [Fintype δ] [DecidableEq δ]

/-- **The cable over a pair of a passage with checkerboard blocks passes the identity of the pair** literally. -/
theorem cable_identity_of_blocks (R : Matrix (Y × δ) (δ × Y) ℂ) (blocks : CheckerboardBlockProjections R)
    (x : Y → ℂ) :
    successiveCablePassage R R *ᵥ (fun q => entries (1 : Matrix δ δ ℂ) q.1 * x q.2) =
      fun q => x q.1 * entries (1 : Matrix δ δ ℂ) q.2 := by
  funext ⟨c, y, y'⟩
  rw [passage_mulVec_tens, Fintype.sum_prod_type (α₁ := δ) (α₂ := δ)]
  simp only [passageBlock_successiveCablePassage, entries, Matrix.one_apply]
  have inner : ∀ x₁ : δ, (∑ x₂ : δ, (if x₁ = x₂ then (1 : ℂ) else 0) *
      ((passageBlock R y x₁ * passageBlock R y' x₂) *ᵥ x) c) =
      ((if y = y' then passageBlock R y x₁ else 0) *ᵥ x) c := by
    intro x₁
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [blocks.columnProduct x₁ y y']
  simp only [inner]
  by_cases h : y = y'
  · subst h
    simp only [ite_true, mul_one]
    rw [← Finset.sum_apply c, ← Matrix.sum_mulVec, blocks.rowSum y, Matrix.one_mulVec]
  · simp [h]

end IdentityCable

section ExchangeIdentity

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P} {A B : Type} [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] {u : Fin a → Bool} {v : Fin b → Bool} {J : Matrix (Fin a → Fin l ⊕ Fin r) A ℂ}
  {K : Matrix (Fin b → Fin l ⊕ Fin r) B ℂ} (E : NativeProbeExchange R P.field.complexEmbedding u v J K)

/-- **The cable of the reversed exchange over the pair passes the identity of the pair**, for an exchange with
checkerboard blocks. -/
theorem adjCable_identityFlip (blocks : CheckerboardBlockProjections E.exchange) (x : B → ℂ) :
    successiveCarrierPassage E.exchangeᴴ E.exchangeᴴ *ᵥ (fun p => x p.1 * entries (1 : Matrix A A ℂ) p.2) =
      fun p => entries (1 : Matrix A A ℂ) p.1 * x p.2 := by
  have un := successiveCablePassage_unitary E.exchange E.exchange E.iso E.coiso E.iso E.coiso
  simp only at un
  have hT : successiveCarrierPassage E.exchangeᴴ E.exchangeᴴ =
      (successiveCablePassage E.exchange E.exchange)ᴴ := by
    simp only [successiveCarrierPassage, Matrix.conjTranspose_conjTranspose]
  rw [hT, ← cable_identity_of_blocks E.exchange blocks x, Matrix.mulVec_mulVec, un.1, Matrix.one_mulVec]

variable [Nonempty A] [Nonempty B]

/-- **Lemma 13.3 anchored at the identity for the cable of an exchange over a pair**: an actual orthogonal projection of
the pair fixing the vectorized identity commutes with the cable of a placed exchange with checkerboard blocks whose
passing strand is the pair: `cable (Q ⊗ 1) = (1 ⊗ Q) cable`. -/
theorem pairCableMat_comm_of_identity (blocks : CheckerboardBlockProjections E.exchange) (jIso : Jᴴ * J = 1)
    (kIso : Kᴴ * K = 1)
    (wireA : (1 : Matrix A A ℂ) ∈ R.currentCodeMapBank u u 0 0 J J)
    (wireB : (1 : Matrix B B ℂ) ∈ R.currentCodeMapBank v v 0 0 K K)
    (Q : Matrix (A × A) (A × A) ℂ) (herm : Q.IsHermitian) (idem : IsIdempotentElem Q)
    (fix : Q *ᵥ entries (1 : Matrix A A ℂ) = entries (1 : Matrix A A ℂ))
    (actual : Q ∈ R.currentCodeMapBank (Fin.append u u) (Fin.append u u) 0 0 (orderedProductChart J J)
      (orderedProductChart J J))
    (M : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
    (keep : ∀ z, P.field.complexEmbedding (conj z) = star (P.field.complexEmbedding z))
    (edge : ∀ x y, P.field.complexEmbedding (P.block x y ^ (M.period - 1)) =
      star (P.field.complexEmbedding (P.block x y)))
    (left : ∀ m x, P.field.complexEmbedding (P.leftFields.get (M.leftLabel m) x) =
      star (P.field.complexEmbedding (P.leftFields.get m x)))
    (right : ∀ m x, P.field.complexEmbedding (P.rightFields.get (M.rightLabel m) x) =
      star (P.field.complexEmbedding (P.rightFields.get m x)))
    (finite : (ResidueBoundaryGadget.rays R (operatorContour (Fin.append u u) (Fin.append u u))).Finite) :
    pairCableMat E.exchange * (Q ⊗ₖ (1 : Matrix B B ℂ)) = ((1 : Matrix B B ℂ) ⊗ₖ Q) * pairCableMat E.exchange := by
  rw [pairCableMat_eq]
  have un := successiveCablePassage_unitary E.exchange E.exchange E.iso E.coiso E.iso E.coiso
  simp only at un
  have hT : successiveCarrierPassage E.exchangeᴴ E.exchangeᴴ =
      (successiveCablePassage E.exchange E.exchange)ᴴ := by
    simp only [successiveCarrierPassage, Matrix.conjTranspose_conjTranspose]
  have Eact : E.exchange ∈ R.currentCodeMapBank (Fin.append u v) (Fin.append v u) 0 0
      (orderedProductChart J K) (orderedProductChart K J) := ⟨E.placement, E.scale, E.scaleLive, E.read⟩
  have Eadj := R.currentCodeMapBank_adjoint M edge left right conj keep Eact
  have Tact := R.currentCodeMapBank_successiveCarrierPassage kIso jIso jIso (bank_appendZero Eadj)
    (bank_appendZero Eadj) wireA wireA
  rw [zeroAppend_currents a a, zeroAppend_currents b (a + a), zeroAppend_currents (a + a) b] at Tact
  have ηne : entries (1 : Matrix A A ℂ) ≠ 0 := by
    intro h
    have e := congrFun h (Classical.arbitrary A, Classical.arbitrary A)
    simp [entries] at e
  have εne : (fun _ => (1 : ℂ) : B → ℂ) ≠ 0 := fun h => one_ne_zero (congrFun h (Classical.arbitrary _))
  have h := R.commutes_projection_of_placedAnchoredRange (orderedProductChart J J) K
    (orderedProductChart_isometry J J jIso jIso) kIso Q herm idem
    (successiveCarrierPassage E.exchangeᴴ E.exchangeᴴ) (by rw [hT, Matrix.conjTranspose_conjTranspose]; exact un.2)
    (entries (1 : Matrix A A ℂ)) (fun _ => 1) ηne εne fix (adjCable_identityFlip E blocks) (adjCable_probeFlip E)
    actual wireB Tact M conj keep edge left right finite
  rw [hT] at h
  have h' := FineCodeData.adjoint_comm_of_comm _ _ _ (by rw [Matrix.conjTranspose_conjTranspose]; exact un.2)
    (by rw [Matrix.conjTranspose_conjTranspose]; exact un.1) h
  rwa [Matrix.conjTranspose_conjTranspose] at h'

end ExchangeIdentity

section FourCycleCable

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {S : Finset (Fin q)}

local notation "emb" => P.field.complexEmbedding
local notation "Hm" => (Matrix.of fun i j : Fin q => P.field.complexEmbedding (P.block i j))
local notation "L" => physicalPinChart (leftColourEmbedding q q)
local notation "ls" => (fun _ : Fin 1 => false)

/-- **Lemma 13.3 anchored at the identity for the cable of the four-cycle `S` over the pair `D_L D_L`**, for the class
chart of a matrix equal to the core: an actual orthogonal projection of the pair fixing the vectorized identity
commutes with the cable of `S` through `A_R`. -/
theorem pairCable_fourCycle_comm_identity_of_core {H : Matrix (Fin q) (Fin q) ℂ} (hcore : Hm = H)
    {C : MaskedHadamardClassNumbering H S} [Nonempty S] (F : MaskedDoubleHadamardForm C)
    (hadamard : H.IsHadamard)
    (mk : ∀ C' : MaskedHadamardClassNumbering Hm S, MaskedDoubleHadamardForm C' →
      Nonempty (PlacedFineClassProjection R C'))
    (M : MarkedMirrorPlacement R) (positive : 0 < q)
    (power : ∀ a b, P.block a b ^ M.period = 1)
    (edge : ∀ a b, emb (P.block a b ^ (M.period - 1)) = star (emb (P.block a b)))
    (left : ∀ i a, emb (P.leftFields.get (M.leftLabel i) a) = star (emb (P.leftFields.get i a)))
    (right : ∀ i b, emb (P.rightFields.get (M.rightLabel i) b) = star (emb (P.rightFields.get i b)))
    (cj : P.field.K →+* P.field.K) (keep : ∀ a, emb (cj a) = star (emb a))
    (Q : Matrix (S × S) (S × S) ℂ) (herm : Q.IsHermitian) (idem : IsIdempotentElem Q)
    (fix : Q *ᵥ entries (1 : Matrix S S ℂ) = entries (1 : Matrix S S ℂ))
    (actual : Q ∈ R.currentCodeMapBank (Fin.append ls ls) (Fin.append ls ls) 0 0
      (orderedProductChart (L * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix C.row (Equiv.refl _))
        (L * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix C.row (Equiv.refl _)))
      (orderedProductChart (L * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix C.row (Equiv.refl _))
        (L * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix C.row (Equiv.refl _))))
    (wireA : (1 : Matrix S S ℂ) ∈ R.currentCodeMapBank ls ls 0 0
      (L * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix C.row (Equiv.refl _))
      (L * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix C.row (Equiv.refl _)))
    (finite : (ResidueBoundaryGadget.rays R (operatorContour (Fin.append ls ls) (Fin.append ls ls))).Finite) :
    pairCableMat (fourCycleS C F hadamard) * (Q ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) =
      ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ Q) * pairCableMat (fourCycleS C F hadamard) := by
  subst hcore
  obtain ⟨QL⟩ := mk C F
  have : Nonempty (Fin q) := ⟨⟨0, positive⟩⟩
  have wire := R.paid_neutralRightBankIdentity M positive power hadamard
  obtain ⟨Fs, hFs⟩ := exists_fourCycleExchange QL F hadamard M power edge wire
  have jIso : (L * C.fineInclusion)ᴴ * (L * C.fineInclusion) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (physicalPinChart (leftColourEmbedding q q))ᴴ,
      physicalPinChart_isometry, Matrix.one_mul, C.fineInclusion_isometry]
  have kIso := physicalPinChart_isometry (controlEmbedding q q)
  have blocks : CheckerboardBlockProjections Fs.exchange := by
    rw [hFs]
    exact (fourCycleS_blocks C F hadamard).1
  rw [← hFs]
  exact pairCableMat_comm_of_identity Fs blocks jIso kIso wireA wire Q herm idem fix actual M cj keep edge left right
    finite

/-- **Lemma 13.3 anchored at the identity for the cable of the four-cycle `S` over the pair `D_L D_L`** at the fine
palette of a support pair. -/
theorem _root_.SymPlGH.TwoSorted.SupportFinePalette.pairCable_fourCycle_comm_identity
    {H : Matrix (Fin q) (Fin q) ℂ} {T : Finset (Fin q)} (X : SupportFinePalette H S T)
    (C : MaskedHadamardClassNumbering H S) [Nonempty S] (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard)
    (Q : Matrix (S × S) (S × S) ℂ) (herm : Q.IsHermitian) (idem : IsIdempotentElem Q)
    (fix : Q *ᵥ entries (1 : Matrix S S ℂ) = entries (1 : Matrix S S ℂ))
    (actual : Q ∈ X.palette.currentCodeMapBank (Fin.append ls ls) (Fin.append ls ls) 0 0
      (orderedProductChart (L * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix C.row (Equiv.refl _))
        (L * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix C.row (Equiv.refl _)))
      (orderedProductChart (L * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix C.row (Equiv.refl _))
        (L * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix C.row (Equiv.refl _))))
    (wireA : (1 : Matrix S S ℂ) ∈ X.palette.currentCodeMapBank ls ls 0 0
      (L * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix C.row (Equiv.refl _))
      (L * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix C.row (Equiv.refl _))) :
    pairCableMat (fourCycleS C F hadamard) * (Q ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) =
      ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ Q) * pairCableMat (fourCycleS C F hadamard) := by
  obtain ⟨Gr⟩ := nonempty_placedMaskedReturn (R := X.palette) X.common X.periodic X.maskR X.placedMaskR S
    X.readMaskR
  exact pairCable_fourCycle_comm_identity_of_core X.core F hadamard
    (fun C' F' => Gr.nonempty_fineClassProjection C' F' X.hadamard X.mirror X.edge X.left X.right)
    X.mirror (Classical.arbitrary S).1.pos X.power X.edge X.left X.right X.conj X.keep Q herm idem fix actual wireA
    (X.finite _)

end FourCycleCable

section CarrierIdentity

variable {Y U : Type} [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U]

/-- **The cable over a pair of a unitary carrier passage with the carrier column law carries the coordinate
coproduct of the carrier**: `T (1 ⊗ Δ) = (Δ ⊗ 1) P` (the adjoint of the passage carries it,
`copyNatural_of_columnProduct`, and both passages are unitary). -/
theorem carrierCable_copy (P : Matrix (Y × U) (U × Y) ℂ) (iso : Pᴴ * P = 1) (coiso : P * Pᴴ = 1)
    (magic : CarrierMagic P) :
    successiveCarrierPassage P P * ((1 : Matrix U U ℂ) ⊗ₖ coordinateCopy (C := Y)) =
      (coordinateCopy (C := Y) ⊗ₖ (1 : Matrix U U ℂ)) * P := by
  have nat := copyNatural_of_columnProduct Pᴴ ((columnProduct_adjoint_iff P).mpr magic)
  unfold MatrixPassNatural at nat
  have un := successiveCablePassage_unitary Pᴴ Pᴴ (by rw [conjTranspose_conjTranspose]; exact coiso)
    (by rw [conjTranspose_conjTranspose]; exact iso) (by rw [conjTranspose_conjTranspose]; exact coiso)
    (by rw [conjTranspose_conjTranspose]; exact iso)
  simp only at un
  have hT : successiveCarrierPassage P P = (successiveCablePassage Pᴴ Pᴴ)ᴴ := by
    simp only [successiveCarrierPassage]
  calc successiveCarrierPassage P P * ((1 : Matrix U U ℂ) ⊗ₖ coordinateCopy (C := Y))
      = successiveCarrierPassage P P * (((1 : Matrix U U ℂ) ⊗ₖ coordinateCopy (C := Y)) * Pᴴ) * P := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, iso, Matrix.mul_one]
    _ = successiveCarrierPassage P P * (successiveCablePassage Pᴴ Pᴴ *
          (coordinateCopy (C := Y) ⊗ₖ (1 : Matrix U U ℂ))) * P := by rw [← nat]
    _ = (coordinateCopy (C := Y) ⊗ₖ (1 : Matrix U U ℂ)) * P := by
        rw [← Matrix.mul_assoc, hT, un.1, Matrix.one_mul]

/-- **The cable over a pair of a unitary carrier passage with the carrier column law, whose blocks fix the unit of
the carrier, passes the identity of the pair** literally. -/
theorem carrierCable_identityFlip (P : Matrix (Y × U) (U × Y) ℂ) (iso : Pᴴ * P = 1) (coiso : P * Pᴴ = 1)
    (magic : CarrierMagic P)
    (fix : ∀ c c', passageBlock P c c' *ᵥ (fun _ => (1 : ℂ)) = (if c = c' then (fun _ => (1 : ℂ)) else 0 : Y → ℂ))
    (x : U → ℂ) :
    successiveCarrierPassage P P *ᵥ (fun p => x p.1 * entries (1 : Matrix Y Y ℂ) p.2) =
      fun p => entries (1 : Matrix Y Y ℂ) p.1 * x p.2 := by
  have unitFlip := probePassage_flip_point P (fun _ => (1 : ℂ)) fix x
  have e1 : (fun p : U × (Y × Y) => x p.1 * entries (1 : Matrix Y Y ℂ) p.2) =
      ((1 : Matrix U U ℂ) ⊗ₖ coordinateCopy (C := Y)) *ᵥ (fun p : U × Y => x p.1 * (fun _ => (1 : ℂ)) p.2) := by
    funext ⟨u, y₁, y₂⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, entries,
      coordinateCopy, mul_one, ite_mul, one_mul, zero_mul]
    by_cases h : y₁ = y₂
    · subst h
      simp
    · have hz : ∀ z : Y, ¬ (y₁ = z ∧ y₂ = z) := fun z hz => h (hz.1.trans hz.2.symm)
      simp [h, hz]
  have e2 : (coordinateCopy (C := Y) ⊗ₖ (1 : Matrix U U ℂ)) *ᵥ (fun p : Y × U => (fun _ => (1 : ℂ)) p.1 * x p.2) =
      fun p => entries (1 : Matrix Y Y ℂ) p.1 * x p.2 := by
    funext ⟨⟨y₁, y₂⟩, u⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, entries,
      coordinateCopy, one_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    by_cases h : y₁ = y₂
    · subst h
      simp
    · have hz : ∀ z : Y, ¬ (y₁ = z ∧ y₂ = z) := fun z hz => h (hz.1.trans hz.2.symm)
      simp [h, hz]
  rw [e1, Matrix.mulVec_mulVec, carrierCable_copy P iso coiso magic, ← Matrix.mulVec_mulVec, unitFlip, e2]

variable {A' : Type} [Fintype A'] [DecidableEq A']

/-- **The joint passage of a literal exchange and a passage with the carrier column law has it.** -/
theorem carrierMagic_joint (P : Matrix (Y × U) (U × Y) ℂ) (magic : CarrierMagic P) :
    CarrierMagic (successiveCablePassage (coordinateCodeExchange (D := A') (X := Y)) P) := by
  rintro ⟨u₁, u₂⟩ ⟨w₁, w₂⟩ x a c
  simp only [passageBlock_successiveCablePassage, coordinateCodeExchange_block, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single u₁]
  · simp only [ite_true]
    by_cases hw : w₁ = u₁
    · subst hw
      simp only [ite_true, Matrix.one_mul]
      exact magic u₂ w₂ x a c
    · simp [hw]
  · intro v _ hv
    simp [hv]
  · simp

end CarrierIdentity

section JointIdentity

open SymPlGH.Evaluation.Odd.Structure

variable {q : ℕ}

/-- **Lemma 13.3 anchored at the identity for the cable over a pair of the old passages of `D_R`** (Lemma 15.16; in its
proof the endomorphism identity lies in the range and passes literally): at the fine palette of a support pair, an
actual orthogonal projection of `D_R D_R` fixing the vectorized identity commutes with the cable over the pair of the
joint passage of the two outer codes through `D_R` (Lemma 15.16), when the restricted neutral passage has the carrier
column law. -/
theorem _root_.SymPlGH.TwoSorted.SupportFinePalette.jointCable_comm_identity {H : Matrix (Fin q) (Fin q) ℂ}
    {S T : Finset (Fin q)} (X : SupportFinePalette H S T)
    (CR : MaskedHadamardClassNumbering H S) (FR : MaskedDoubleHadamardForm CR)
    (CL : MaskedHadamardClassNumbering Hᵀ T) (FL : MaskedDoubleHadamardForm CL) [Nonempty T]
    (Qm : Matrix (T × T) (T × T) ℂ) (herm : Qm.IsHermitian) (idem : IsIdempotentElem Qm)
    (fix : Qm *ᵥ entries (1 : Matrix T T ℂ) = entries (1 : Matrix T T ℂ))
    (actual : Qm ∈ X.palette.currentCodeMapBank (neutralChannelWord true) (neutralChannelWord true) 0 0
      (orderedProductChart (physicalPinChart (controlEmbedding q q) * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / T.card) × T) T ℂ).submatrix CL.row (Equiv.refl _))
        (physicalPinChart (controlEmbedding q q) * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / T.card) × T) T ℂ).submatrix CL.row (Equiv.refl _)))
      (orderedProductChart (physicalPinChart (controlEmbedding q q) * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / T.card) × T) T ℂ).submatrix CL.row (Equiv.refl _))
        (physicalPinChart (controlEmbedding q q) * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / T.card) × T) T ℂ).submatrix CL.row (Equiv.refl _))))
    (wire : (1 : Matrix T T ℂ) ∈ X.palette.currentCodeMapBank (fun _ : Fin 1 => true) (fun _ : Fin 1 => true)
      0 0 (physicalPinChart (controlEmbedding q q) * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / T.card) × T) T ℂ).submatrix CL.row (Equiv.refl _))
      (physicalPinChart (controlEmbedding q q) * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / T.card) × T) T ℂ).submatrix CL.row (Equiv.refl _)))
    (hostFix : ∀ c c', passageBlock (restrictProbePassage ((hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / T.card) × T) T ℂ).submatrix CL.row (Equiv.refl _))
        CR.neutralPassage) c c' *ᵥ (fun _ => (1 : ℂ)) = (if c = c' then (fun _ => (1 : ℂ)) else 0 : T → ℂ))
    (magic : CarrierMagic (restrictProbePassage ((hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / T.card) × T) T ℂ).submatrix CL.row (Equiv.refl _))
        CR.neutralPassage)) :
    successiveCarrierPassage
        (successiveCablePassage (coordinateCodeExchange (D := Fin (Fintype.card (Fin q) / T.card)) (X := T))
          (restrictProbePassage ((hadamardClassIncidence :
            Matrix (Fin (Fintype.card (Fin q) / T.card) × T) T ℂ).submatrix CL.row (Equiv.refl _))
            CR.neutralPassage))
        (successiveCablePassage (coordinateCodeExchange (D := Fin (Fintype.card (Fin q) / T.card)) (X := T))
          (restrictProbePassage ((hadamardClassIncidence :
            Matrix (Fin (Fintype.card (Fin q) / T.card) × T) T ℂ).submatrix CL.row (Equiv.refl _))
            CR.neutralPassage)) *
        ((1 : Matrix (Fin (Fintype.card (Fin q) / T.card) × Fin (Fintype.card (Fin q) / S.card))
          (Fin (Fintype.card (Fin q) / T.card) × Fin (Fintype.card (Fin q) / S.card)) ℂ) ⊗ₖ Qm) =
      (Qm ⊗ₖ (1 : Matrix (Fin (Fintype.card (Fin q) / T.card) × Fin (Fintype.card (Fin q) / S.card))
          (Fin (Fintype.card (Fin q) / T.card) × Fin (Fintype.card (Fin q) / S.card)) ℂ)) *
        successiveCarrierPassage
          (successiveCablePassage (coordinateCodeExchange (D := Fin (Fintype.card (Fin q) / T.card)) (X := T))
            (restrictProbePassage ((hadamardClassIncidence :
              Matrix (Fin (Fintype.card (Fin q) / T.card) × T) T ℂ).submatrix CL.row (Equiv.refl _))
              CR.neutralPassage))
          (successiveCablePassage (coordinateCodeExchange (D := Fin (Fintype.card (Fin q) / T.card)) (X := T))
            (restrictProbePassage ((hadamardClassIncidence :
              Matrix (Fin (Fintype.card (Fin q) / T.card) × T) T ℂ).submatrix CL.row (Equiv.refl _))
              CR.neutralPassage)) := by
  obtain ⟨Viso, Vcoiso, Vpoint, Vbank⟩ := X.jointFinePassage CR FR CL FL
  obtain ⟨hR, hL⟩ := X.classMean_mem_bank CR CL
  rw [SymPlGH.Evaluation.Odd.Record.rightPinChart_eq] at hR
  rw [SymPlGH.Evaluation.Odd.Record.leftPinChart_swap] at hL
  have codeWire := X.palette.currentCodeMapBank_parallel hL hR
  rw [Matrix.one_kronecker_one, zeroAppend_currents 1 1] at codeWire
  have kfIso : (physicalPinChart (controlEmbedding q q) * (hadamardClassIncidence :
      Matrix (Fin (Fintype.card (Fin q) / T.card) × T) T ℂ).submatrix CL.row (Equiv.refl _))ᴴ *
      (physicalPinChart (controlEmbedding q q) * (hadamardClassIncidence :
      Matrix (Fin (Fintype.card (Fin q) / T.card) × T) T ℂ).submatrix CL.row (Equiv.refl _)) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (physicalPinChart (controlEmbedding q q))ᴴ, physicalPinChart_isometry, Matrix.one_mul]
    exact SymPlGH.Evaluation.Odd.fineIncidence_isometry CL
  have jIso : (physicalPinChart (leftColourEmbedding q q) * CL.classInclusion)ᴴ *
      (physicalPinChart (leftColourEmbedding q q) * CL.classInclusion) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (physicalPinChart (leftColourEmbedding q q))ᴴ, physicalPinChart_isometry, Matrix.one_mul,
      CL.classInclusion_isometry]
  have eIso : (physicalPinChart (controlEmbedding q q) * CR.classInclusion)ᴴ *
      (physicalPinChart (controlEmbedding q q) * CR.classInclusion) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (physicalPinChart (controlEmbedding q q))ᴴ, physicalPinChart_isometry, Matrix.one_mul,
      CR.classInclusion_isometry]
  have jeIso := orderedProductChart_isometry _ _ jIso eIso
  have kkIso := orderedProductChart_isometry _ _ kfIso kfIso
  have Tact := X.palette.currentCodeMapBank_successiveCarrierPassage jeIso kfIso kfIso Vbank Vbank wire wire
  rw [zeroAppend_currents 1 1, zeroAppend_currents 2 2] at Tact
  have un := successiveCarrierPassage_unitary _ _ Viso Vcoiso Viso Vcoiso
  simp only at un
  have hostFlip := carrierCable_identityFlip _ Viso Vcoiso (carrierMagic_joint _ magic)
    (jointBlock_fix (A' := Fin (Fintype.card (Fin q) / T.card)) _ hostFix)
  have probeFlip := flip_of_point _ _ (MatrixPassNatural.successive_carrier_point Vpoint Vpoint)
  have ηne : entries (1 : Matrix T T ℂ) ≠ 0 := by
    intro h
    have e := congrFun h (Classical.arbitrary T, Classical.arbitrary T)
    simp [entries] at e
  have εne : (fun c => columnTensor (Matrix.of (fun (i : Fin (Fintype.card (Fin q) / T.card)) (_ : Unit) =>
      if i = CL.referenceClass then (1 : ℂ) else 0)) (Matrix.of (fun (i : Fin (Fintype.card (Fin q) / S.card))
      (_ : Unit) => if i = CR.referenceClass then (1 : ℂ) else 0)) c ()) ≠ 0 := fun h => by
    have := congrFun h (CL.referenceClass, CR.referenceClass)
    simp [columnTensor_apply] at this
  have : Nonempty (Fin (Fintype.card (Fin q) / S.card)) := ⟨CR.referenceClass⟩
  have : Nonempty (Fin (Fintype.card (Fin q) / T.card)) := ⟨CL.referenceClass⟩
  exact X.palette.commutes_projection_of_placedAnchoredRange _ _ kkIso jeIso Qm herm idem _ un.1
    (entries (1 : Matrix T T ℂ)) _ ηne εne fix hostFlip probeFlip actual codeWire Tact X.mirror X.conj X.keep
    X.edge X.left X.right (X.finite _)

/-- **Lemma 13.3 anchored at the identity for the cable over a pair of the old passages of `D_L`**: `D_L` is the strand
`D_R` of the transposed fine palette, where the joint passage is placed
(`SupportFinePalette.jointCable_comm_identity`). -/
theorem jointCable_comm_identity {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} (X : SupportFinePalette H S T)
    (CR : MaskedHadamardClassNumbering H S) (FR : MaskedDoubleHadamardForm CR)
    (CL : MaskedHadamardClassNumbering Hᵀ T) (FL : MaskedDoubleHadamardForm CL) [Nonempty S]
    (Qm : Matrix (S × S) (S × S) ℂ) (herm : Qm.IsHermitian) (idem : IsIdempotentElem Qm)
    (fix : Qm *ᵥ entries (1 : Matrix S S ℂ) = entries (1 : Matrix S S ℂ))
    (actual : Qm ∈ X.palette.currentCodeMapBank (neutralChannelWord false) (neutralChannelWord false) 0 0
      (orderedProductChart (physicalPinChart (leftColourEmbedding q q) * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix CR.row (Equiv.refl _))
        (physicalPinChart (leftColourEmbedding q q) * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix CR.row (Equiv.refl _)))
      (orderedProductChart (physicalPinChart (leftColourEmbedding q q) * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix CR.row (Equiv.refl _))
        (physicalPinChart (leftColourEmbedding q q) * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix CR.row (Equiv.refl _))))
    (wire : (1 : Matrix S S ℂ) ∈ X.palette.currentCodeMapBank (fun _ : Fin 1 => false) (fun _ : Fin 1 => false)
      0 0 (physicalPinChart (leftColourEmbedding q q) * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix CR.row (Equiv.refl _))
      (physicalPinChart (leftColourEmbedding q q) * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix CR.row (Equiv.refl _)))
    (hostFix : ∀ c c', passageBlock (restrictProbePassage ((hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix CR.row (Equiv.refl _))
        CL.neutralPassage) c c' *ᵥ (fun _ => (1 : ℂ)) = (if c = c' then (fun _ => (1 : ℂ)) else 0 : S → ℂ))
    (magic : CarrierMagic (restrictProbePassage ((hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix CR.row (Equiv.refl _))
        CL.neutralPassage)) :
    successiveCarrierPassage
        (successiveCablePassage (coordinateCodeExchange (D := Fin (Fintype.card (Fin q) / S.card)) (X := S))
          (restrictProbePassage ((hadamardClassIncidence :
            Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix CR.row (Equiv.refl _))
            CL.neutralPassage))
        (successiveCablePassage (coordinateCodeExchange (D := Fin (Fintype.card (Fin q) / S.card)) (X := S))
          (restrictProbePassage ((hadamardClassIncidence :
            Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix CR.row (Equiv.refl _))
            CL.neutralPassage)) *
        ((1 : Matrix (Fin (Fintype.card (Fin q) / S.card) × Fin (Fintype.card (Fin q) / T.card))
          (Fin (Fintype.card (Fin q) / S.card) × Fin (Fintype.card (Fin q) / T.card)) ℂ) ⊗ₖ Qm) =
      (Qm ⊗ₖ (1 : Matrix (Fin (Fintype.card (Fin q) / S.card) × Fin (Fintype.card (Fin q) / T.card))
          (Fin (Fintype.card (Fin q) / S.card) × Fin (Fintype.card (Fin q) / T.card)) ℂ)) *
        successiveCarrierPassage
          (successiveCablePassage (coordinateCodeExchange (D := Fin (Fintype.card (Fin q) / S.card)) (X := S))
            (restrictProbePassage ((hadamardClassIncidence :
              Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix CR.row (Equiv.refl _))
              CL.neutralPassage))
          (successiveCablePassage (coordinateCodeExchange (D := Fin (Fintype.card (Fin q) / S.card)) (X := S))
            (restrictProbePassage ((hadamardClassIncidence :
              Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix CR.row (Equiv.refl _))
              CL.neutralPassage)) := by
  have actT := X.palette.currentCodeMapBank_swapShores actual
  have wireT := X.palette.currentCodeMapBank_swapShores wire
  have hL := swapPacketChart_leftPin (q := q)
  have chartT : (physicalPinChart (leftColourEmbedding q q) * (hadamardClassIncidence :
      Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix CR.row (Equiv.refl _)).submatrix
        (fun x => Sum.swap ∘ x) id =
      physicalPinChart (controlEmbedding q q) * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix CR.row (Equiv.refl _) := by
    change swapPacketChart _ = _
    rw [swapPacketChart_mul, hL]
  have pairChartT : (orderedProductChart (physicalPinChart (leftColourEmbedding q q) * (hadamardClassIncidence :
      Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix CR.row (Equiv.refl _))
        (physicalPinChart (leftColourEmbedding q q) * (hadamardClassIncidence :
      Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix CR.row (Equiv.refl _))).submatrix
        (fun x => Sum.swap ∘ x) id =
      orderedProductChart (physicalPinChart (controlEmbedding q q) * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix CR.row (Equiv.refl _))
        (physicalPinChart (controlEmbedding q q) * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix CR.row (Equiv.refl _)) := by
    change swapPacketChart _ = _
    rw [swapPacketChart_product, swapPacketChart_mul, hL]
  have wordT : (Bool.not ∘ neutralChannelWord false : Fin 2 → Bool) = neutralChannelWord true := by
    funext i; fin_cases i <;> rfl
  have siteT : (Bool.not ∘ (fun _ : Fin 1 => false)) = (fun _ : Fin 1 => true) := by
    funext i; rfl
  change Qm ∈ X.palette.transpose.currentCodeMapBank _ _ (Prod.swap ∘ (0 : Fin 2 → X.palette.PortCurrent))
    (Prod.swap ∘ (0 : Fin 2 → X.palette.PortCurrent)) _ _ at actT
  change (1 : Matrix S S ℂ) ∈ X.palette.transpose.currentCodeMapBank _ _
    (Prod.swap ∘ (0 : Fin 1 → X.palette.PortCurrent)) (Prod.swap ∘ (0 : Fin 1 → X.palette.PortCurrent)) _ _ at wireT
  rw [wordT] at actT
  rw [siteT] at wireT
  change Qm ∈ X.transpose.palette.currentCodeMapBank (neutralChannelWord true) (neutralChannelWord true) 0 0
    _ _ at actT
  change (1 : Matrix S S ℂ) ∈ X.transpose.palette.currentCodeMapBank (fun _ : Fin 1 => true)
    (fun _ : Fin 1 => true) 0 0 _ _ at wireT
  rw [pairChartT] at actT
  rw [chartT] at wireT
  exact X.transpose.jointCable_comm_identity CL FL CR FR Qm herm idem fix actT wireT hostFix magic

end JointIdentity

end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.TwoSorted MarkedRectangularOperator
open SymPlGH.ChannelProjection (entries)
open SymPlGH.TwoSorted.FieldReaderCycle (leftColourEmbedding controlEmbedding)
open scoped Kronecker

namespace OddSupportPair.ShoreMatrices

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts)
  {CL : MaskedHadamardClassNumbering (core D.presentation)ᵀ pair.leftSupport}
  (d : FineCodeData M.X charts.right CL)

/-- **The self-passage `R_L` of the fine family of the shore matrices has checkerboard blocks** (Lemma 15.16): its
matrix is that of a fine family of Lemma 15.16 at the same fine palette and charts. -/
theorem family_blocksRL : CheckerboardBlockProjections (M.family.exchange false false).exchange := by
  obtain ⟨F, -, -, -, hB, -, -, -, -, hRL, -⟩ :=
    M.X.exists_fineFamilyRL charts.right charts.rightForm charts.left charts.leftForm
  rw [M.family_RL, ← hRL]
  exact hB

/-- **The code projection of `D_L` passes the cable of `R_L` over the pair** (Lemma 13.3 anchored at the identity). -/
theorem codeProj_cableRL :
    pairCableMat (M.family.exchange false false).exchange *
        ((d.D false).commutantChannel ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) =
      ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ (d.D false).commutantChannel) *
        pairCableMat (M.family.exchange false false).exchange := by
  have act := d.code false
  have hshore : d.F.shore false = M.family.shore false := by
    rw [d.shore, M.family_shore]
  have hchart : d.F.chart false = M.family.chart false := by
    rw [d.chartL, M.family_chart]
  rw [hshore, hchart] at act
  exact pairCableMat_comm_of_identity (M.family.exchange false false) M.family_blocksRL (M.family.isometry false)
    (M.family.isometry false) (M.family.wire false) (M.family.wire false) (d.D false).commutantChannel
    (d.D false).commutantChannel_hermitian (d.D false).commutantChannel_idempotent
    (commutantChannel_identity (d.D false)) act M.X.mirror M.X.conj M.X.keep M.X.edge M.X.left M.X.right
    (M.X.finite _)

/-- **The code projection of `D_L` passes the cable of the four-cycle `S` over the pair** (Lemma 13.3 anchored at the
identity). -/
theorem codeProj_cableS :
    pairCableMat (fourCycleS charts.right charts.rightForm M.hadamard) *
        ((d.D false).commutantChannel ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) =
      ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (d.D false).commutantChannel) *
        pairCableMat (fourCycleS charts.right charts.rightForm M.hadamard) := by
  have act := d.code false
  have wireA := d.F.wire false
  have hshore : d.F.shore false = false := congrFun d.shore false
  rw [hshore, d.chartL] at act
  rw [hshore, d.chartL] at wireA
  exact M.X.pairCable_fourCycle_comm_identity charts.right charts.rightForm M.hadamard (d.D false).commutantChannel
    (d.D false).commutantChannel_hermitian (d.D false).commutantChannel_idempotent
    (commutantChannel_identity (d.D false)) act wireA

/-- **The code projection of `D_L` is a carrier map of `D_L ⊗ D_L` for the outer code family** (Lemma 15.16; in its
proof the maximal code projection passes by Lemma 13.3 on the original words with the old target, the endomorphism
identity lying in the range and passing literally): the left outer code passes `D_L` literally, and the right one by
Lemma 13.3 anchored at the identity, its passage having the carrier column law (`DL_magic`). -/
theorem codeProj_outerHom :
    Carrier.Hom (M.DL.tensor M.DL) (M.DL.tensor M.DL) (d.D false).commutantChannel := by
  intro s a b
  cases s
  · have hU : M.DL.pass false = restrictProbePassage ((hadamardClassIncidence : Matrix
        (Fin (Fintype.card (Fin q) / pair.rightSupport.card) × pair.rightSupport) pair.rightSupport ℂ).submatrix
        charts.right.row (Equiv.refl _)) charts.left.neutralPassage := by
      rw [M.DL_false, mul_zero]
      exact congrArg (fun N => restrictProbePassage _ N) (charts.left.carrierPowerPassage_zero_eq_neutral')
    have hostFix := block_fix_of_rowUnit _ (M.DL.unitary false).2 (M.DL_rowUnit false)
    rw [hU] at hostFix
    have magic := M.DL_magic false
    rw [hU] at magic
    have act := d.code false
    have wire := d.F.wire false
    have hshore : d.F.shore false = false := congrFun d.shore false
    rw [hshore, d.chartL] at act
    rw [hshore, d.chartL] at wire
    have h := jointCable_comm_identity M.X charts.right charts.rightForm charts.left charts.leftForm
      (d.D false).commutantChannel (d.D false).commutantChannel_hermitian (d.D false).commutantChannel_idempotent
      (commutantChannel_identity (d.D false)) act wire hostFix magic
    have : Nonempty (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) := ⟨charts.right.referenceClass⟩
    have hb := cable_blocks_of_joint _ _ h a b
    change passageBlock (successiveCarrierPassage (M.DL.pass false) (M.DL.pass false)) a b * _ =
      _ * passageBlock (successiveCarrierPassage (M.DL.pass false) (M.DL.pass false)) a b
    rw [hU]
    exact hb
  · have e : passageBlock (successiveCarrierPassage (M.DL.pass true) (M.DL.pass true)) a b =
        if a = b then 1 else 0 := by
      rw [M.DL_true]
      exact literalCable_block a b
    change passageBlock (successiveCarrierPassage (M.DL.pass true) (M.DL.pass true)) a b * _ =
      _ * passageBlock (successiveCarrierPassage (M.DL.pass true) (M.DL.pass true)) a b
    rw [e]
    split_ifs <;> simp

end OddSupportPair.ShoreMatrices

namespace Fine.FineCodeData

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T} (d : FineCodeData X CR CL)

/-- **The conjugate of the code projection is actual** on the two sites of the strand, at the same charts: the charts
of the fine strands are real. -/
theorem codeProj_map_star_actual (i : Bool) :
    (d.D i).commutantChannel.map star ∈ X.palette.currentCodeMapBank (neutralChannelWord (d.F.shore i))
      (neutralChannelWord (d.F.shore i)) 0 0 (orderedProductChart (d.F.chart i) (d.F.chart i))
      (orderedProductChart (d.F.chart i) (d.F.chart i)) := by
  have h := X.palette.currentCodeMapBank_conjugate X.mirror X.conj X.keep X.edge X.left X.right (d.code i)
  have hc : (d.F.chart i).map (starRingEnd ℂ) = d.F.chart i := by
    ext x j
    exact d.real i x j
  rw [orderedProductChart_map_star, hc, neg_zero] at h
  exact h

/-- The entrywise conjugate of the commutant channel is Hermitian. -/
theorem codeProj_map_star_hermitian (i : Bool) : ((d.D i).commutantChannel.map star).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [← starMap_conjTranspose, (d.D i).commutantChannel_hermitian.eq]

/-- The entrywise conjugate of the commutant channel is idempotent. -/
theorem codeProj_map_star_idem (i : Bool) : IsIdempotentElem ((d.D i).commutantChannel.map star) := by
  unfold IsIdempotentElem
  rw [← starMap_mul, (d.D i).commutantChannel_idempotent.eq]

/-- The conjugate of the code projection fixes the vectorized identity, which is real. -/
theorem codeProj_map_star_identity (i : Bool) :
    (d.D i).commutantChannel.map star *ᵥ entries (1 : Matrix (FineProbeLabel S T i) (FineProbeLabel S T i) ℂ) =
      entries (1 : Matrix (FineProbeLabel S T i) (FineProbeLabel S T i) ℂ) := by
  have hr : ∀ y : FineProbeLabel S T i × FineProbeLabel S T i,
      star (entries (1 : Matrix (FineProbeLabel S T i) (FineProbeLabel S T i) ℂ) y) = entries 1 y := by
    intro y
    simp only [entries, Matrix.one_apply]
    split_ifs <;> simp
  funext x
  have e := congrArg star (congrFun (commutantChannel_identity (d.D i)) x)
  simp only [Matrix.mulVec, dotProduct, star_sum, star_mul', hr] at e
  simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply] using e

end Fine.FineCodeData

namespace OddSupportPair.ShoreMatrices

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts)
  (d : FineCodeData M.X charts.right charts.left)

/-- **The self-passage `R_R` of the fine family of the shore matrices has checkerboard blocks** (Lemma 15.16). -/
theorem family_blocksRR : CheckerboardBlockProjections (M.family.exchange true true).exchange := by
  obtain ⟨F, -, -, -, -, hB, -, -, -, -, hRR⟩ :=
    M.X.exists_fineFamilyRL charts.right charts.rightForm charts.left charts.leftForm
  rw [M.family_RR, ← hRR]
  exact hB

/-- **The conjugate code projection of `D_R` is a carrier map of `D_R ⊗ D_R` for the outer code family**: `O_L`
passes `D_R` literally, and the conjugate code projection, itself actual, commutes with the cable over the pair of
`O_R` through `D_R` by Lemma 13.3 anchored at the identity, its passage having the carrier column law (`DR_magic`). -/
theorem rightCodeProj_hom :
    Carrier.Hom (M.DR.tensor M.DR) (M.DR.tensor M.DR) ((d.D true).commutantChannel.map star) := by
  have hpass : M.DR.pass true = restrictProbePassage (fineIncidence charts.left) charts.right.neutralPassage := by
    rw [M.DR_true, MaskedHadamardClassNumbering.carrierPowerPassage_zero_eq_neutral']
    rfl
  have hostFix : ∀ c c', passageBlock (restrictProbePassage (fineIncidence charts.left)
      charts.right.neutralPassage) c c' *ᵥ (fun _ => (1 : ℂ)) =
      (if c = c' then (fun _ => (1 : ℂ)) else 0 : pair.leftSupport → ℂ) := by
    intro c c'
    rw [← hpass]
    exact block_fix_of_rowUnit (M.DR.pass true) (M.DR.unitary true).2 (M.DR_rowUnit true) c c'
  have magic := M.DR_magic true
  rw [hpass] at magic
  have hshore : d.F.shore true = true := congrFun d.shore true
  have act := d.codeProj_map_star_actual true
  rw [hshore, d.chartR] at act
  have wire := d.F.wire true
  rw [hshore, d.chartR] at wire
  have h := M.X.jointCable_comm_identity charts.right charts.rightForm charts.left charts.leftForm
    ((d.D true).commutantChannel.map star) (d.codeProj_map_star_hermitian true) (d.codeProj_map_star_idem true)
    (d.codeProj_map_star_identity true) act wire hostFix magic
  have : Nonempty (Fin (Fintype.card (Fin q) / pair.leftSupport.card)) := ⟨charts.left.referenceClass⟩
  intro s a b
  cases s
  · have e : passageBlock (successiveCarrierPassage (M.DR.pass false) (M.DR.pass false)) a b =
        if a = b then 1 else 0 := by
      rw [M.DR_false]
      exact literalCable_block a b
    change passageBlock (successiveCarrierPassage (M.DR.pass false) (M.DR.pass false)) a b * _ =
      _ * passageBlock (successiveCarrierPassage (M.DR.pass false) (M.DR.pass false)) a b
    rw [e]
    split_ifs <;> simp
  · have hb := cable_blocks_of_joint _ _ h a b
    change passageBlock (successiveCarrierPassage (M.DR.pass true) (M.DR.pass true)) a b * _ =
      _ * passageBlock (successiveCarrierPassage (M.DR.pass true) (M.DR.pass true)) a b
    rw [hpass]
    exact hb

/-- **The conjugate code projection of `D_R` passes the cable of the self-passage of the mirror S-host** (Lemma 13.3
anchored at the identity): the code projection passes the cable over the pair of the right fine self-passage, and the
self-passage of the mirror shore is its conjugate. -/
theorem rightCodeProj_cableR :
    pairCableMat ((M.family.exchange true true).exchange.map star) *
        ((d.D true).commutantChannel.map star ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) =
      ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ (d.D true).commutantChannel.map star) *
        pairCableMat ((M.family.exchange true true).exchange.map star) := by
  have act := d.code true
  have hshore : d.F.shore true = M.family.shore true := by
    rw [d.shore, M.family_shore]
  have hchart : d.F.chart true = M.family.chart true := by
    rw [d.chartR, M.family_chartR]
  rw [hshore, hchart] at act
  exact pairCable_comm_map_star _ _ (pairCableMat_comm_of_identity (M.family.exchange true true) M.family_blocksRR
    (M.family.isometry true) (M.family.isometry true) (M.family.wire true) (M.family.wire true)
    (d.D true).commutantChannel (d.D true).commutantChannel_hermitian (d.D true).commutantChannel_idempotent
    (commutantChannel_identity (d.D true)) act M.X.mirror M.X.conj M.X.keep M.X.edge M.X.left M.X.right
    (M.X.finite _))

/-- **The conjugate code projection of `D_R` passes the cable of the transit of the mirror S-host** (Lemma 13.3 anchored
at the identity): the code projection passes the cable over the pair of the four-cycle of the T-form, at the
transposed fine palette where `D_R` is the strand of the left chart, and the transit is its conjugate. -/
theorem rightCodeProj_cableS :
    pairCableMat (transitS charts.left charts.leftForm M.hadamard.transpose) *
        ((d.D true).commutantChannel.map star ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) =
      ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (d.D true).commutantChannel.map star) *
        pairCableMat (transitS charts.left charts.leftForm M.hadamard.transpose) := by
  have hshore : d.F.shore true = true := congrFun d.shore true
  have act := d.code true
  rw [hshore, d.chartR] at act
  have wire := d.F.wire true
  rw [hshore, d.chartR] at wire
  have actT := M.X.palette.currentCodeMapBank_swapShores act
  have wireT := M.X.palette.currentCodeMapBank_swapShores wire
  have hC : swapPacketChart (physicalPinChart (controlEmbedding q q)) =
      physicalPinChart (leftColourEmbedding q q) := by
    rw [← swapPacketChart_leftPin (q := q), swapPacketChart_involutive]
  have chartT : (physicalPinChart (controlEmbedding q q) * fineIncidence charts.left).submatrix
      (fun x => Sum.swap ∘ x) id = physicalPinChart (leftColourEmbedding q q) * fineIncidence charts.left := by
    change swapPacketChart _ = _
    rw [swapPacketChart_mul, hC]
  have pairChartT : (orderedProductChart (physicalPinChart (controlEmbedding q q) * fineIncidence charts.left)
      (physicalPinChart (controlEmbedding q q) * fineIncidence charts.left)).submatrix (fun x => Sum.swap ∘ x) id =
      orderedProductChart (physicalPinChart (leftColourEmbedding q q) * fineIncidence charts.left)
        (physicalPinChart (leftColourEmbedding q q) * fineIncidence charts.left) := by
    change swapPacketChart _ = _
    rw [swapPacketChart_product, swapPacketChart_mul, hC]
  have wordT : (Bool.not ∘ neutralChannelWord true : Fin 2 → Bool) = neutralChannelWord false := by
    funext i; fin_cases i <;> rfl
  have siteT : (Bool.not ∘ (fun _ : Fin 1 => true)) = (fun _ : Fin 1 => false) := by
    funext i; rfl
  change (d.D true).commutantChannel ∈ M.X.palette.transpose.currentCodeMapBank _ _
    (Prod.swap ∘ (0 : Fin 2 → M.X.palette.PortCurrent)) (Prod.swap ∘ (0 : Fin 2 → M.X.palette.PortCurrent)) _ _
    at actT
  change (1 : Matrix pair.leftSupport pair.leftSupport ℂ) ∈ M.X.palette.transpose.currentCodeMapBank _ _
    (Prod.swap ∘ (0 : Fin 1 → M.X.palette.PortCurrent)) (Prod.swap ∘ (0 : Fin 1 → M.X.palette.PortCurrent)) _ _
    at wireT
  rw [wordT] at actT
  rw [siteT] at wireT
  change (d.D true).commutantChannel ∈ M.X.transpose.palette.currentCodeMapBank (neutralChannelWord false)
    (neutralChannelWord false) 0 0 _ _ at actT
  change (1 : Matrix pair.leftSupport pair.leftSupport ℂ) ∈ M.X.transpose.palette.currentCodeMapBank
    (fun _ : Fin 1 => false) (fun _ : Fin 1 => false) 0 0 _ _ at wireT
  rw [pairChartT] at actT
  rw [chartT] at wireT
  have h := M.X.transpose.pairCable_fourCycle_comm_identity charts.left charts.leftForm M.hadamard.transpose
    (d.D true).commutantChannel (d.D true).commutantChannel_hermitian (d.D true).commutantChannel_idempotent
    (commutantChannel_identity (d.D true)) actT wireT
  have hc := pairCable_comm_map_star _ _ h
  rwa [fourCycleS_map_star] at hc

end OddSupportPair.ShoreMatrices

end SymPlGH.Evaluation.Odd
