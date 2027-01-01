module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellRealizeLeft
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTransportTensor
public import SymPlGH.Evaluation.Odd.Record.RecordChainCable
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

/-!
# The realization at the record of the cell takes tensor products to opened tensor products (Lemmas 15.16 and 15.17)

Lemma 15.17 (the realisation at the regular reference of the transported objects with their
passages), Lemma 15.16 (every structural map lifts to the transported objects), Lemma 13.19 (the passage
through a word is the passage of the frame through its carrier), Lemma 13.25 (the tensor rule).

* `overL_of_wordPassAt`, `overL_of_chainTie`: a passage of the target reference realizing the passage of a word is over
  the field of the record, and so is every passage of the old reference tied to it by a column chain whose Gram matrix
  is a nonzero scalar of the field.
* `cellTransportE_appendIso_tensorHom'`: on the pairs of coordinates of the base words, the transport of a tensor
  product of maps in the words of the wire is the right tensor rule of the first after the left tensor rule of the
  second (the interchange of the two tensor rules, from the functoriality of the transport).
* `otensor_realNat`: the opened tensor product of the realizations of two actual maps over the alphabet of the cell is
  the realization, on the pairs of coordinates of the base words of the factors, of the transport of their tensor
  product (the right tensor product with an identity, `otensor_oid_recordWordRealizeAtL`; the left one through the
  passage of the extra word, `oid_otensor_recordWordRealizeAtL` with `wordPassAt_wireWord` and
  `chainK_pass_wireWord`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

/-! ### Passages over the field of the record -/

section OverL

variable {L : ExactFieldPresentation}

namespace RecordDatum

variable {Rr : RecordDatum L} (laws : Rr.Laws) {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **A passage of the target reference realizing the passage of a word is over the field of the record.** -/
theorem overL_of_wordPassAt {c : Matrix (Y × Fin Rr.rdim) (Fin Rr.rdim × Y) ℂ} {x : List (Fin Rr.letters)}
    {et : WordIdx Rr.letterDim x ≃ Y} (hx : WordPassAt laws c x et) : MatOverL L c := by
  rintro ⟨t, r⟩ ⟨r', t'⟩
  have h : L.complexEmbedding ((wordPassage (Rr.refPassage laws) x).c (et.symm t, r) (r', et.symm t')) =
      c (et (et.symm t), r) (r', et (et.symm t')) := congrFun (congrFun hx _) _
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
  exact ⟨_, h⟩

end RecordDatum

/-- **A passage tied by a column chain to a passage over the field is over the field**, when the Gram matrix of the
chain is a nonzero scalar of the field: `c = s⁻¹ (1 ⊗ Kᴴ) c' (K ⊗ 1)`. -/
theorem overL_of_chainTie (conj : L.K →+* L.K)
    (hconj : ∀ z, L.complexEmbedding (conj z) = starRingEnd ℂ (L.complexEmbedding z)) {k k' : ℕ} {T : Type}
    [Fintype T] [DecidableEq T] {K : Matrix (Fin k') (Fin k) ℂ} (hK : MatOverL L K) {s : ℂ}
    (hsL : s ∈ L.complexEmbedding.range) (hs : s ≠ 0) (hiso : Kᴴ * K = s • 1)
    {c : Matrix (T × Fin k) (Fin k × T) ℂ} {c' : Matrix (T × Fin k') (Fin k' × T) ℂ}
    (htie : c' * (K ⊗ₖ (1 : Matrix T T ℂ)) = ((1 : Matrix T T ℂ) ⊗ₖ K) * c) (hc' : MatOverL L c') :
    MatOverL L c := by
  have h1 : ((1 : Matrix T T ℂ) ⊗ₖ Kᴴ) * c' * (K ⊗ₖ (1 : Matrix T T ℂ)) = s • c := by
    rw [Matrix.mul_assoc, htie, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hiso,
      Matrix.kronecker_smul, Matrix.one_kronecker_one, Matrix.smul_mul, Matrix.one_mul]
  have h2 : c = s⁻¹ • (((1 : Matrix T T ℂ) ⊗ₖ Kᴴ) * c' * (K ⊗ₖ (1 : Matrix T T ℂ))) := by
    rw [h1, smul_smul, inv_mul_cancel₀ hs, one_smul]
  obtain ⟨a, ha⟩ := hsL
  intro i j
  rw [h2, Matrix.smul_apply, smul_eq_mul]
  exact Subring.mul_mem _ ⟨a⁻¹, by rw [map_inv₀, ha]⟩
    (((MatOverL.one.kron (hK.conjTranspose conj hconj)).mul hc').mul (hK.kron MatOverL.one) i j)

end OverL

/-! ### The interchange of the tensor rules -/

section Tensor

variable {X Z T : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] [Fintype T] [DecidableEq T]
  {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']

/-- The left tensor rule through a passage is the tensor product on the left with an identity. -/
theorem ltensorMat_eq_openWhiskerLeft (c : Matrix (Z × X) (X × Z) ℂ) (g : Matrix (X × Y') (X × Y) ℂ) :
    ltensorMat c g = openWhiskerLeft c g := by
  unfold ltensorMat openWhiskerLeft
  have hP : ∀ (W : Type) [DecidableEq W], passInMat c W = passFirstC c W := fun W _ => by
    ext ⟨a, b, w⟩ ⟨b', a', w'⟩
    simp [passInMat, passFirstC, Matrix.one_apply]
  have hO : (1 : Matrix Z Z ℂ) ⊗ₖ g = onSecondC Z g := by
    ext ⟨a, p⟩ ⟨a', p'⟩
    simp [onSecondC, Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [hP, hP, hO]

end Tensor

namespace RNatCell

open SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.RngY Notation.BWY Notation.YB Notation.PcY Notation.ExtCY_2 Notation.WAY Notation.crWord

/-- **The left tensor rule of the identity at the whole old reference is the identity.** -/
theorem ltensor_one_cell {u : Word (ShoreCharged ⊕ Bool)} (w : Word (ShoreCharged ⊕ Bool)) :
    Fine.ltensor Y.O.res (PcY) w (1 : Matrix (Fin Y.O.k × Fine.wordTy (YB) u) (Fin Y.O.k × Fine.wordTy (YB) u) ℂ) =
      1 := by
  rw [ltensor_eq_ltensorMat]
  exact ltensorMat_one _ (Y.O.res.compPass_unitary' (P := Fine.wordCar (PcY) w)).1

/-- The left tensor rule at the whole old reference is the tensor product on the left with an identity through the
compressed passage. -/
theorem ltensor_eq_openWhiskerLeft {u v : Word (ShoreCharged ⊕ Bool)} (w : Word (ShoreCharged ⊕ Bool))
    (g : Matrix (Fin Y.O.k × Fine.wordTy (YB) v) (Fin Y.O.k × Fine.wordTy (YB) u) ℂ) :
    Fine.ltensor Y.O.res (PcY) w g =
      openWhiskerLeft (S.outer.compPass (Fine.wordCar (PcY) w) Y.O.sort Y.O.res.ι) g := by
  rw [ltensor_eq_ltensorMat, ltensorMat_eq_openWhiskerLeft]

/-- The right tensor rule is the tensor product on the right with an identity. -/
theorem rtensor_eq_openWhiskerRight {u v : Word (ShoreCharged ⊕ Bool)} (w : Word (ShoreCharged ⊕ Bool))
    (g : Matrix (Fin Y.O.k × Fine.wordTy (YB) v) (Fin Y.O.k × Fine.wordTy (YB) u) ℂ) :
    Fine.rtensor w g = openWhiskerRight (Fine.wordTy (YB) w) g := by
  unfold Fine.rtensor openWhiskerRight
  ext p q
  simp only [Matrix.of_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  rfl

set_option maxHeartbeats 1450000 in
/-- **The interchange of the tensor rules of the transport in the words of the wire** (Lemma 13.25): on the pairs of
coordinates of the base words, the transport of `(T T' ≅ T ⊗ T') ≫ (φ ⊗ ψ) ≫ (V ⊗ V' ≅ V V')` is the right tensor rule
of the transport of `φ` after the left tensor rule of the transport of `ψ`. -/
theorem cellTransportE_appendIso_tensorHom' {T T' V V' : List Bool} (φ : (ExtCY).wordObj T ⟶ (ExtCY).wordObj V)
    (ψ : (ExtCY).wordObj T' ⟶ (ExtCY).wordObj V') :
    (cellTransportE Y (((ExtCY).appendIso T T').hom ≫ (φ ⊗ₘ ψ) ≫ ((ExtCY).appendIso V V').inv)).submatrix
        (Prod.map id ((WAY) V V').symm) (Prod.map id ((WAY) T T').symm) =
      Fine.rtensor ((BWY) ((ExtCY).wordObj V')) (cellTransportE Y φ) *
        Fine.ltensor Y.O.res (PcY) ((BWY) ((ExtCY).wordObj T)) (cellTransportE Y ψ) := by
  have e : ((ExtCY).appendIso T T').hom ≫ (φ ⊗ₘ ψ) ≫ ((ExtCY).appendIso V V').inv =
      (((ExtCY).appendIso T T').hom ≫ (𝟙 _ ⊗ₘ ψ) ≫ ((ExtCY).appendIso T V').inv) ≫
        (((ExtCY).appendIso T V').hom ≫ (φ ⊗ₘ 𝟙 _) ≫ ((ExtCY).appendIso V V').inv) := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc, tensorHom_comp_tensorHom_assoc, Category.id_comp,
      Category.comp_id]
  have h1 := cellTransportE_appendIso_tensorHom Y (𝟙 ((ExtCY).wordObj T)) ψ
  have h2 := cellTransportE_appendIso_tensorHom Y φ (𝟙 ((ExtCY).wordObj V'))
  have i1 : cellTransportE Y (𝟙 ((ExtCY).wordObj T)) = 1 := cellTransportE_id_of_coiso Y (crWord T)
  have i2 : cellTransportE Y (𝟙 ((ExtCY).wordObj V')) = 1 := cellTransportE_id_of_coiso Y (crWord V')
  conv_rhs at h1 => rw [i1, rtensor_one_eq, Matrix.mul_one]
  conv_rhs at h2 => rw [i2, ltensor_one_cell, Matrix.one_mul]
  refine (congrArg (fun φ => (cellTransportE Y φ).submatrix (Prod.map id ((WAY) V V').symm)
    (Prod.map id ((WAY) T T').symm)) e).trans ?_
  refine (congrArg (fun M => M.submatrix (Prod.map id ((WAY) V V').symm) (Prod.map id ((WAY) T T').symm))
    (cellTransportE_comp Y _ _)).trans ?_
  refine (Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodCongr (Equiv.refl _) ((WAY) T V').symm) _).symm.trans ?_
  exact congrArg₂ (· * ·) h2 h1

section Realize

variable (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.RLaws Notation.cw Notation.Cfc Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY

include E hK in
/-- The compressed passage of the old reference through the carrier of the base word of a list of the letters of
the cell is over the field of the record: it is tied by the chain of the old reference to the passage of the datum
with the wire through the extra word. -/
theorem compPass_wireBase_overL (l : List Bool) :
    MatOverL X.L (S.outer.compPass (Fine.wordCar (PcY) (wireBase Y l)) Y.O.sort Y.O.res.ι) :=
  overL_of_chainTie X.conj X.hconj hK ⟨_, map_natCast _ _⟩ (Cfc).c_ne (Cfc).iso
    (chainK_pass_wireWord Y N R' X E l)
    (RecordDatum.overL_of_wordPassAt (RLaws) (wordPassAt_wireWord Y N R' X E (RLaws) l))

/-- **The transport of the tensor product of two maps over the alphabet of the cell**, on the pairs of coordinates of
the base words of the factors. -/
abbrev cellPairMat {U U' W W' : Detectors.Alpha.AWords (LObjY)} (g : U ⟶ W) (h : U' ⟶ W') :
    Matrix (Fin Y.O.k × (Fine.wordTy (YB) (wireBase Y ((AlphY).rword W)) ×
        Fine.wordTy (YB) (wireBase Y ((AlphY).rword W'))))
      (Fin Y.O.k × (Fine.wordTy (YB) (wireBase Y ((AlphY).rword U)) ×
        Fine.wordTy (YB) (wireBase Y ((AlphY).rword U')))) ℂ :=
  ((CTY) (g ⊗ₘ h)).submatrix (Prod.map id ((WAY) ((AlphY).rword W) ((AlphY).rword W')).symm)
    (Prod.map id ((WAY) ((AlphY).rword U) ((AlphY).rword U')).symm)

/-- The transport of a map over the alphabet of the cell is the transport of its realization in the words of the
wire. -/
theorem cellTransport_eq_cellTransportE {U W : Detectors.Alpha.AWords (LObjY)} (g : U ⟶ W) :
    (CTY) g = cellTransportE Y ((AlphY).realize g.hom) :=
  rfl

/-- **The transport of a tensor product of maps over the alphabet of the cell is the right tensor product of the
transport of the first with an identity after the left tensor product of the transport of the second through the
compressed passage of the base word of the first source.** -/
theorem cellPairMat_eq {U U' W W' : Detectors.Alpha.AWords (LObjY)} (g : U ⟶ W) (h : U' ⟶ W') :
    cellPairMat Y g h = openWhiskerRight _ ((CTY) g) *
      openWhiskerLeft (S.outer.compPass (Fine.wordCar (PcY) (wireBase Y ((AlphY).rword U))) Y.O.sort Y.O.res.ι)
        ((CTY) h) := by
  have e := congrArg (fun φ => (cellTransportE Y φ).submatrix
      (Prod.map id ((WAY) ((AlphY).rword W) ((AlphY).rword W')).symm)
      (Prod.map id ((WAY) ((AlphY).rword U) ((AlphY).rword U')).symm))
    (Detectors.Alpha.Realized.realize_tensor (AlphY) g.hom h.hom)
  refine (congrArg (fun M => M.submatrix (Prod.map id ((WAY) ((AlphY).rword W) ((AlphY).rword W')).symm)
    (Prod.map id ((WAY) ((AlphY).rword U) ((AlphY).rword U')).symm))
    (cellTransport_eq_cellTransportE Y (g ⊗ₘ h))).trans (e.trans ((cellTransportE_appendIso_tensorHom' Y _ _).trans ?_))
  exact congrArg₂ (· * ·)
    ((rtensor_eq_openWhiskerRight Y _ _).trans
      (congrArg (openWhiskerRight _) (cellTransport_eq_cellTransportE Y g).symm))
    ((ltensor_eq_openWhiskerLeft Y _ _).trans
      (congrArg (openWhiskerLeft _) (cellTransport_eq_cellTransportE Y h).symm))

include E hK hO in
/-- The transport of a tensor product of actual maps, on the pairs of coordinates, is over the field of the record. -/
theorem cellPairMat_overL {U U' W W' : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W} {h : U' ⟶ W'}
    (hg : g.hom ∈ (EActY).actual) (hh : h.hom ∈ (EActY).actual) : MatOverL X.L (cellPairMat Y g h) := by
  rw [cellPairMat_eq]
  exact (RecordDatum.openWhiskerRight_overL (realNat_overL Y N R' X hO hg)).mul
    (RecordDatum.openWhiskerLeft_overL X.conj X.hconj (compPass_wireBase_overL Y N R' X E hK _)
      (realNat_overL Y N R' X hO hh))

set_option maxHeartbeats 240000 in
/-- **The realization at the record of the cell takes tensor products to opened tensor products**
(Lemmas 13.25, 15.16 and 15.17): for actual maps `g
: U → W`, `h : U' → W'` over the alphabet of the cell, the opened tensor
product of their realizations is the realization of the transport of `g ⊗ h` on the pairs of coordinates of the base
words of the factors. -/
theorem otensor_realNat {U U' W W' : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W} {h : U' ⟶ W'}
    (hg : g.hom ∈ (EActY).actual) (hh : h.hom ∈ (EActY).actual) :
    RecordDatum.otensor (RLaws) (realNat Y N R' X E hK hO g hg) (realNat Y N R' X E hK hO h hh) =
      RecordDatum.recordWordRealizeAtL (RLaws) (Cfc) (realize_hm N R' X E)
        (RecordDatum.appendIdx (cellWordEquiv Y N R' X E U) (cellWordEquiv Y N R' X E U'))
        (RecordDatum.appendIdx (cellWordEquiv Y N R' X E W) (cellWordEquiv Y N R' X E W')) hK
        (oldUnitCol_overL Y N R' X hO) (cellPairMat_overL Y N R' X E hK hO hg hh) := by
  have hfg := realNat_overL Y N R' X hO hg
  have hfh := realNat_overL Y N R' X hO hh
  have hlh := realNat_leftLin Y hh
  have hcT := compPass_wireBase_overL Y N R' X E hK ((AlphY).rword U)
  have hcu := Y.O.res.compPass_unitary' (P := Fine.wordCar (PcY) (wireBase Y ((AlphY).rword U)))
  have hcu' := FrobCodeFamily.Coords.FrameResolution.carrierPass_unitary R'
    ((X.adjoinWireWordCarrier R' E false (((AlphY).rword U).map (cw))).ofEquiv
      (wireEquiv Y N R' X E ((AlphY).rword U)).symm)
  have hG := leftLin_openWhiskerLeft Y.O.res.specialDaggerFrobenius hcu.1 hcu.2 (Y.O.res.compPass_mul' _) hlh
  have hN := leftLin_openWhiskerLeft (Cfc).laws hcu'.1 hcu'.2
    (fun y' v x y'' y => FrobCodeFamily.Coords.FrameResolution.carrierPass_mul R' _ y' v x y y'')
    ((Cfc).leftLin_realizeMat ((CTY) h))
  have hG' := RecordDatum.openWhiskerLeft_overL X.conj X.hconj hcT hfh
  have hR := RecordDatum.otensor_oid_recordWordRealizeAtL (RLaws) (Cfc) (cellWordEquiv Y N R' X E U)
    (cellWordEquiv Y N R' X E W) (cellWordEquiv Y N R' X E W') (realize_hm N R' X E) hK
    (oldUnitCol_overL Y N R' X hO) hfg
  have hL := RecordDatum.oid_otensor_recordWordRealizeAtL (RLaws) (Cfc) (cellWordEquiv Y N R' X E U')
    (cellWordEquiv Y N R' X E W') (cellWordEquiv Y N R' X E U) (realize_hm N R' X E) hK
    (oldUnitCol_overL Y N R' X hO) (wordPassAt_wireWord Y N R' X E (RLaws) ((AlphY).rword U))
    (chainK_pass_wireWord Y N R' X E ((AlphY).rword U)) hcu.2 hcu'.1 hlh hG hN hfh hG'
  have hsplit : RecordDatum.otensor (RLaws) (realNat Y N R' X E hK hO g hg) (realNat Y N R' X E hK hO h hh) =
      RecordDatum.ocomp (RLaws)
        (RecordDatum.otensor (RLaws) (realNat Y N R' X E hK hO g hg)
          (RecordDatum.oid (RLaws) (cellWord Y N R' X E W')))
        (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) (cellWord Y N R' X E U))
          (realNat Y N R' X E hK hO h hh)) := by
    rw [RecordDatum.otensor_ocomp (RLaws) _ _ _ _ (RecordDatum.obimod_oid (RLaws) _).2.2
      (RecordDatum.obimod_oid (RLaws) _).2.1, RecordDatum.ocomp_oid_right,
      RecordDatum.ocomp_oid_left (RLaws) (realNat Y N R' X E hK hO h hh)
        (RecordDatum.leftLinear_leftExtend (RLaws) _)]
  rw [hsplit]
  unfold realNat realMat
  rw [hR, hL]
  refine (RecordDatum.ocomp_recordWordRealizeAtL (RLaws) (Cfc) (realize_hm N R' X E)
    (RecordDatum.appendIdx (cellWordEquiv Y N R' X E U) (cellWordEquiv Y N R' X E U'))
    (RecordDatum.appendIdx (cellWordEquiv Y N R' X E U) (cellWordEquiv Y N R' X E W'))
    (RecordDatum.appendIdx (cellWordEquiv Y N R' X E W) (cellWordEquiv Y N R' X E W')) hK
    (oldUnitCol_overL Y N R' X hO) hG (leftLin_openWhiskerRight (realNat_leftLin Y hg)) hG'
    (RecordDatum.openWhiskerRight_overL hfg)
    (by have hp := cellPairMat_overL Y N R' X E hK hO hg hh; rwa [cellPairMat_eq Y g h] at hp)).trans ?_
  congr 1
  exact (cellPairMat_eq Y g h).symm

end Realize

end RNatCell

end SymPlGH.Evaluation.Odd.Record
