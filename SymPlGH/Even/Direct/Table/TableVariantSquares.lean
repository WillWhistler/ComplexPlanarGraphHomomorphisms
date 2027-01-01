module

public import SymPlGH.Even.Direct.Table.TableVariantCubes

/-!
# The local squares of the letter transports for the copies of the class code

See Lemma 14.24: for a transport `β_(X,M) : X M → N X` the gate square and its mate are used on the two
`A_s` rails; on the `M` side the two code passages there are both `c_(σ_X P,A_s)` and on the `N` side both
`c_(P,A_s)`, and their cables restrict to the coordinates of the current, read as the local squares of the packed
code; with Lemma 14.34. The copy `r` passes a current `M` of the bank of the shore `s` by the restriction to its
coordinates of the cable of its passage through `A_s` (the unmixed code cable of a current, `variantPass_bankL`,
`variantPass_bankR`, `variantPass_current`). The gate squares of the copies at a letter and at its
dual give the cable identity of the
letter for the copy (`codeCable_of_gates`), and the code square of the letter transport
(`letterTransport_codeSquare`) is the local square of the packed code at the letter and the current
(`tableVariant_localSquares`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Even.Support FieldReaderCycle
open scoped Matrix Kronecker BigOperators

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (fixed : ∀ n ≤ q, ∃ root : D.presentation.field.K, D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (finite : ∀ m (word : Fin m → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite)

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- The variant passage at indices in range is the variant strand entry. -/
theorem variantPassage_lt (s : Bool) (v : ClassVariant D DL DR C) {f l y x : ℕ} (hf : f < q)
    (hl : l < E.codeSize 2) (hy : y < E.codeSize 2) (hx : x < q) :
    E.variantPassage s v f l y x =
      variantStrand s v (⟨f, hf⟩, (E.Ts.eZ .classCode).symm ⟨l, hl⟩) ((E.Ts.eZ .classCode).symm ⟨y, hy⟩, ⟨x, hx⟩) :=
  E.variantPassage_fin s v ⟨f, hf⟩ ⟨x, hx⟩ ⟨l, hl⟩ ⟨y, hy⟩

/-- The variant passage outside the ranges is zero. -/
theorem variantPassage_eq_zero (s : Bool) (v : ClassVariant D DL DR C) {f l y x : ℕ}
    (h : ¬ (f < q ∧ x < q ∧ l < E.codeSize 2 ∧ y < E.codeSize 2)) : E.variantPassage s v f l y x = 0 := by
  unfold variantPassage natBlock
  rw [dite_eq_right (show ¬ (f < q ∧ x < q ∧ l < E.Ts.size .classCode ∧ y < E.Ts.size .classCode) from h)]

include fixed finite in
/-- **The read of a copy through a current of `Bank_L`** (the unmixed code cable at the source one,
`c_(v,A) = v`). -/
theorem variantPass_bankL_read (r : ClassVariant D DL DR C) (M : TableBank DL DR false) (j i a b : ℕ) :
    E.K.complexEmbedding (E.variantPass (keyVariantReads D DL DR C fixed finite) r (E.bankN false M, false) j i a b) =
      natBlock (reindexPassage (E.eX (bankKey DL DR false M)) (E.Ts.eZ .classCode)
        (transportCodePassage (E.bankBL M)
          (restrictProbePassage (L.carriedAtomProbeChart (show DL.Label from M).selected.representative DL.root)
            (mixedProbePassage r.val r.val)))) j i a b := by
  have hRd : (keyVariantReads D DL DR C fixed finite (bankKey DL DR false M) r).operator =
      restrictProbePassage (L.carriedAtomProbeChart (show DL.Label from M).selected.representative DL.root)
        (mixedProbePassage r.val r.val) :=
    keyVariantReads_restricted D DL DR C fixed finite (bankKey DL DR false M) r
  rw [show E.bankN false M = tableLetterIndex D DL DR (bankKey DL DR false M) from rfl,
    E.variantPass_key (keyVariantReads D DL DR C fixed finite) r (bankKey DL DR false M), hRd]
  rfl

include fixed finite in
/-- **The read of a copy through a current of `Bank_R`** (the unmixed code cable at the source one,
`c_(v,B) = g⁻¹`). -/
theorem variantPass_bankR_read (r : ClassVariant D DL DR C) (M : TableBank DL DR true) (j i a b : ℕ) :
    E.K.complexEmbedding (E.variantPass (keyVariantReads D DL DR C fixed finite) r (E.bankN true M, false) j i a b) =
      natBlock (reindexPassage (E.eX (bankKey DL DR true M)) (E.Ts.eZ .classCode)
        (transportCodePassage (E.bankBR M)
          (restrictProbePassage (T.carriedAtomProbeChart (show DR.Label from M).selected.representative DR.root)
            (mixedProbePassage (codeStrandR D DL DR C (nativeSourceOne C.large) .classCode)
              (codeStrandR D DL DR C (nativeSourceOne C.large) .classCode))))) j i a b := by
  have hRd : (keyVariantReads D DL DR C fixed finite (bankKey DL DR true M) r).operator =
      restrictProbePassage (T.carriedAtomProbeChart (show DR.Label from M).selected.representative DR.root)
        (mixedProbePassage (codeStrandR D DL DR C (nativeSourceOne C.large) .classCode)
          (codeStrandR D DL DR C (nativeSourceOne C.large) .classCode)) :=
    keyVariantReads_restricted D DL DR C fixed finite (bankKey DL DR true M) r
  rw [show E.bankN true M = tableLetterIndex D DL DR (bankKey DL DR true M) from rfl,
    E.variantPass_key (keyVariantReads D DL DR C fixed finite) r (bankKey DL DR true M), hRd]
  rfl

include fixed finite in
/-- **A copy through a current of `Bank_L`, in the coordinates of the letter** (the unmixed code cable): the
restriction to the matrix coordinates `M_a` of the cable `X ↦ Σ_l v_(l i) X v_(l j)` of the passage `v` of the copy
through `A_L`. -/
theorem variantPass_bankL (r : ClassVariant D DL DR C) (M : TableBank DL DR false) (j i a' a : ℕ)
    (hj : j < E.codeSize 2) (hi : i < E.codeSize 2) (ha' : a' < E.dim (E.bankN false M))
    (ha : a < E.dim (E.bankN false M)) :
    E.K.complexEmbedding (E.variantPass (keyVariantReads D DL DR C fixed finite) r (E.bankN false M, false) j i a' a) =
      ∑ u : Fin q, ∑ v : Fin q,
        star (E.K.complexEmbedding (E.embed (E.bankN false M) a'
          (List.ofFn (physicalChannelNumbering (bankShoreColour q false) (u, v))))) *
        ∑ l : Fin (E.codeSize 2), ∑ u' : Fin q, ∑ v' : Fin q,
          E.variantPassage false r u.val l.val i u'.val *
            E.K.complexEmbedding (E.embed (E.bankN false M) a
              (List.ofFn (physicalChannelNumbering (bankShoreColour q false) (u', v')))) *
            E.variantPassage false r v'.val l.val j v.val := by
  have hd : E.dim (E.bankN false M) = (E.letter (bankKey DL DR false M)).dim := E.dim_index (bankKey DL DR false M)
  have ha₁ : a' < (E.letter (bankKey DL DR false M)).dim := lt_of_lt_of_eq ha' hd
  have ha₂ : a < (E.letter (bankKey DL DR false M)).dim := lt_of_lt_of_eq ha hd
  have hj₁ : j < E.Ts.size .classCode := hj
  have hi₁ : i < E.Ts.size .classCode := hi
  rw [E.variantPass_bankL_read fixed finite r M j i a' a, natBlock_lt _ hj₁ hi₁ ha₁ ha₂, passageBlock_reindexPassage,
    Matrix.submatrix_apply, transportCodePassage_block, restrictedMixed_conj_apply _ _ _ (E.chartCoordL M),
    show E.bankN false M = tableLetterIndex D DL DR (bankKey DL DR false M) from rfl]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  have e1 := E.embed_read (bankKey DL DR false M) ⟨a', ha₁⟩ (physicalChannelNumbering (bankShoreColour q false) (u, v))
  simp only at e1
  rw [pinChart_conjTranspose_mul]
  erw [e1]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  refine Fintype.sum_equiv (E.Ts.eZ .classCode) _ _ fun z => ?_
  refine Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun v' _ => ?_
  have e2 := E.embed_read (bankKey DL DR false M) ⟨a, ha₂⟩ (physicalChannelNumbering (bankShoreColour q false) (u', v'))
  simp only at e2
  rw [pinChart_conjTranspose_mul]
  erw [e2]
  rw [E.variantPassage_lt false r u.isLt (E.Ts.eZ .classCode z).isLt hi u'.isLt,
    E.variantPassage_lt false r v'.isLt (E.Ts.eZ .classCode z).isLt hj v.isLt]
  simp only [Fin.eta, Equiv.symm_apply_apply]
  rfl

include fixed finite in
/-- **A copy through a current of `Bank_R`, in the coordinates of the letter** (the unmixed code cable): the
restriction to the matrix coordinates `M_a` of the cable of the passage `g⁻¹` of the copy through `A_R`. -/
theorem variantPass_bankR (r : ClassVariant D DL DR C) (M : TableBank DL DR true) (j i a' a : ℕ)
    (hj : j < E.codeSize 2) (hi : i < E.codeSize 2) (ha' : a' < E.dim (E.bankN true M))
    (ha : a < E.dim (E.bankN true M)) :
    E.K.complexEmbedding (E.variantPass (keyVariantReads D DL DR C fixed finite) r (E.bankN true M, false) j i a' a) =
      ∑ u : Fin q, ∑ v : Fin q,
        star (E.K.complexEmbedding (E.embed (E.bankN true M) a'
          (List.ofFn (physicalChannelNumbering (bankShoreColour q true) (u, v))))) *
        ∑ l : Fin (E.codeSize 2), ∑ u' : Fin q, ∑ v' : Fin q,
          E.variantPassage true r u.val l.val i u'.val *
            E.K.complexEmbedding (E.embed (E.bankN true M) a
              (List.ofFn (physicalChannelNumbering (bankShoreColour q true) (u', v')))) *
            E.variantPassage true r v'.val l.val j v.val := by
  have hd : E.dim (E.bankN true M) = (E.letter (bankKey DL DR true M)).dim := E.dim_index (bankKey DL DR true M)
  have ha₁ : a' < (E.letter (bankKey DL DR true M)).dim := lt_of_lt_of_eq ha' hd
  have ha₂ : a < (E.letter (bankKey DL DR true M)).dim := lt_of_lt_of_eq ha hd
  have hj₁ : j < E.Ts.size .classCode := hj
  have hi₁ : i < E.Ts.size .classCode := hi
  rw [E.variantPass_bankR_read fixed finite r M j i a' a, natBlock_lt _ hj₁ hi₁ ha₁ ha₂, passageBlock_reindexPassage,
    Matrix.submatrix_apply, transportCodePassage_block, restrictedMixed_conj_apply _ _ _ (E.chartCoordR M),
    show E.bankN true M = tableLetterIndex D DL DR (bankKey DL DR true M) from rfl]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  have e1 := E.embed_read (bankKey DL DR true M) ⟨a', ha₁⟩ (physicalChannelNumbering (bankShoreColour q true) (u, v))
  simp only at e1
  rw [pinChart_conjTranspose_mul]
  erw [e1]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  refine Fintype.sum_equiv (E.Ts.eZ .classCode) _ _ fun z => ?_
  refine Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun v' _ => ?_
  have e2 := E.embed_read (bankKey DL DR true M) ⟨a, ha₂⟩ (physicalChannelNumbering (bankShoreColour q true) (u', v'))
  simp only at e2
  rw [pinChart_conjTranspose_mul]
  erw [e2]
  rw [E.variantPassage_lt true r u.isLt (E.Ts.eZ .classCode z).isLt hi u'.isLt,
    E.variantPassage_lt true r v'.isLt (E.Ts.eZ .classCode z).isLt hj v.isLt]
  simp only [Fin.eta, Equiv.symm_apply_apply]
  rfl

/-- **The blocks of a copy vanish out of range.** -/
theorem variantPass_eq_zero (reads : ∀ k (_ : ClassVariant D DL DR C), KeyCodeRead D DL DR C k .classCode)
    (r : ClassVariant D DL DR C) (k : EntranceTableKey D period phasePeriod DL DR) (j i a b : ℕ)
    (h : ¬ (j < E.codeSize 2 ∧ i < E.codeSize 2 ∧ a < E.dim (tableLetterIndex D DL DR k) ∧
      b < E.dim (tableLetterIndex D DL DR k))) :
    E.variantPass reads r (tableLetterIndex D DL DR k, false) j i a b = 0 := by
  apply E.K.complexEmbedding_injective
  rw [map_zero, E.variantPass_key reads r k]
  have hd := E.dim_index k
  have h' : ¬ (a < (E.letter k).dim ∧ b < (E.letter k).dim ∧ j < E.Ts.size .classCode ∧
      i < E.Ts.size .classCode) := by
    rw [← hd]
    exact fun h' => h ⟨h'.2.2.1, h'.2.2.2, h'.1, h'.2.1⟩
  unfold natBlock
  rw [dite_eq_right h']

include fixed finite in
/-- **The blocks of a copy through a current are the restricted cable of its passage through the strand of the
current** (the unmixed code cable), in the coordinates `strandCoord` of the current. -/
theorem variantPass_current (s : Bool) (r : ClassVariant D DL DR C) (M : ℕ)
    (hM : M ∈ strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s) (j i a' a : ℕ) :
    E.K.complexEmbedding (E.variantPass (keyVariantReads D DL DR C fixed finite) r (M, false) j i a' a) =
      TransportLabel.currentCode q (E.codeSize 2) (fun l y f x => E.variantPassage s r f l y x)
        (fun M a u v => E.K.complexEmbedding (E.strandCoord s M a u v)) M j i a' a := by
  obtain ⟨N, rfl⟩ := hM
  by_cases hr : j < E.codeSize 2 ∧ i < E.codeSize 2 ∧ a' < E.dim (E.bankN s N) ∧ a < E.dim (E.bankN s N)
  · obtain ⟨hj, hi, ha', ha⟩ := hr
    simp only [TransportLabel.currentCode, E.strandCoord_bank_fin]
    cases s
    · exact E.variantPass_bankL fixed finite r N j i a' a hj hi ha' ha
    · exact E.variantPass_bankR fixed finite r N j i a' a hj hi ha' ha
  · have hz : E.variantPass (keyVariantReads D DL DR C fixed finite) r (E.bankN s N, false) j i a' a = 0 :=
      E.variantPass_eq_zero _ r (bankKey DL DR s N) j i a' a hr
    rw [hz, map_zero]
    simp only [TransportLabel.currentCode]
    simp only [not_and_or, not_lt] at hr
    symm
    refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
    rcases hr with h | h | h | h
    · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun u' _ =>
        Finset.sum_eq_zero fun v' _ => ?_)
      rw [E.variantPassage_eq_zero s r (fun h' => absurd h'.2.2.2 (not_lt.mpr h)), mul_zero]
    · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun u' _ =>
        Finset.sum_eq_zero fun v' _ => ?_)
      rw [E.variantPassage_eq_zero s r (fun h' => absurd h'.2.2.2 (not_lt.mpr h)), zero_mul, zero_mul]
    · rw [E.strandCoord_eq_zero_of_le s _ a' _ _ h, map_zero, star_zero, zero_mul]
    · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun u' _ =>
        Finset.sum_eq_zero fun v' _ => ?_)
      rw [E.strandCoord_eq_zero_of_le s _ a _ _ h, map_zero, mul_zero, zero_mul]

include fixed finite in
/-- The letter of a current of a bank does not permute the copies. -/
theorem tablePerm_bank (s : Bool) (M : ℕ)
    (hM : M ∈ strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s) :
    tablePerm D DL DR C fixed finite (M, false) = 1 := by
  obtain ⟨N, rfl⟩ := hM
  exact tablePerm_current D DL DR C fixed finite (bankKey DL DR s N) (fun tag h => by cases s <;> cases h) false

include fixed finite in
/-- **The cable identity of a letter for a copy** (Lemma 14.24: the gate square and its mate on the two `A_s` rails):
the
gate square of the letter for the copy `r` and the gate square of the dual letter for the permuted copy. -/
theorem variant_codeCable (s : Bool) (x : Letter) (hx : x.1 ∈ E.oldLetters) (r : ClassVariant D DL DR C) :
    TransportLabel.CodeCable q (E.dim x.1) (E.codeSize 2) (mapBlocks E.K.complexEmbedding (E.pass s) x)
      (mapBlocks E.K.complexEmbedding (E.variantPass (keyVariantReads D DL DR C fixed finite) r) x)
      (fun l y f x' => E.variantPassage s r f l y x')
      (fun l y f x' => E.variantPassage s (tablePerm D DL DR C fixed finite x r) f l y x') := by
  have hshared := keyVariantReads_shared D DL DR C fixed finite
  have cubes : ∀ s k v, VariantPacketCube fixed finite (keyVariantReads D DL DR C fixed finite) s k v :=
    fun s k v => variantPacketCube_all fixed finite s k v
  have gate := E.variantGates_of_cubes fixed finite hshared cubes s x hx r
  have hx' : (x.1, !x.2).1 ∈ E.oldLetters := hx
  have dualRaw := E.variantGates_of_cubes fixed finite hshared cubes s (x.1, !x.2) hx'
    (tablePerm D DL DR C fixed finite x r)
  have back : tablePerm D DL DR C fixed finite (x.1, !x.2) (tablePerm D DL DR C fixed finite x r) = r := by
    rw [tablePerm_dual, Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
  rw [back] at dualRaw
  have pass : E.variantPass (keyVariantReads D DL DR C fixed finite) (tablePerm D DL DR C fixed finite x r) (x.1, !x.2) =
      E.variantPass (keyVariantReads D DL DR C fixed finite) r (x.1, !x.2) := by
    have h := E.variantPass_tablePerm fixed finite hshared (x.1, !x.2) hx' (tablePerm D DL DR C fixed finite x r)
    rw [back] at h
    exact h.symm
  have gateDual : LetterGate E.dim q (E.codeSize 2) (mapBlocks E.K.complexEmbedding (E.pass s))
      (mapBlocks E.K.complexEmbedding (E.variantPass (keyVariantReads D DL DR C fixed finite) r)) (x.1, !x.2)
      (E.variantPassage s (tablePerm D DL DR C fixed finite x r)) (E.variantPassage s r) := by
    intro y x' k' l i j hi hj
    have e := dualRaw y x' k' l i j hi hj
    simp only [mapBlocks, pass] at e ⊢
    exact e
  exact codeCable_of_gates gate gateDual
    (fun j i r' t => congrArg E.K.complexEmbedding (E.mate s x hx j i r' t))
    (fun j i r' t => congrArg E.K.complexEmbedding
      (E.variantPass_mate_self fixed finite hshared x hx r j i r' t))
    (E.variantPassage_unitary s r) (E.variantPassage_unitary s (tablePerm D DL DR C fixed finite x r))

include fixed finite in
/-- **The local squares of the letter transports for the copies of the class code** (for Lemma 14.13): at
every letter and every current of a bank the copies are not permuted at the current, and the letter transport is natural
for the passage of every copy, the copy at the current being permuted by the letter. -/
theorem tableVariant_localSquares :
    haveI : Finite (ClassVariant D DL DR C) := (classVariants_finite D DL DR C finite).to_subtype
    letI : Fintype (ClassVariant D DL DR C) := Fintype.ofFinite _
    letI : DecidableEq (ClassVariant D DL DR C) := Classical.decEq _
    PackedCodes.LocalSquares (n := E.codeSize 2) (tablePerm D DL DR C fixed finite)
      (E.variantPass (keyVariantReads D DL DR C fixed finite)) E.dim E.oldLetters E.letterTr E.letterBeta := by
  intro x hx M _
  by_cases hB : ∃ s, M ∈ strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s
  · obtain ⟨s, hS⟩ := hB
    right
    have hN := E.shoreTr_mem s x M hS
    refine ⟨tablePerm_bank (C := C) fixed finite s M hS, ?_, ?_⟩
    · rw [E.letterTr_of_mem s x M hS]
      exact tablePerm_bank (C := C) fixed finite s _ hN
    intro r i j n' b'' b a hn' hb'' hb ha
    rw [E.letterTr_of_mem s x M hS] at hn' ⊢
    rw [E.letterBeta_of_mem s x M hS]
    apply E.K.complexEmbedding_injective
    simp only [map_sum, map_mul, shoreBeta, TransportLabel.map_letterTransport E.K.complexEmbedding E.star_emb]
    have rng := E.shore_range s x hx M hS
    have square := TransportLabel.letterTransport_codeSquare (mapBlocks E.K.complexEmbedding (E.pass s) x)
      (mapBlocks E.K.complexEmbedding (E.variantPass (keyVariantReads D DL DR C fixed finite) r) x)
      (fun l y f x' => E.variantPassage s r f l y x')
      (fun l y f x' => E.variantPassage s (tablePerm D DL DR C fixed finite x r) f l y x')
      (fun a u v => E.K.complexEmbedding (E.strandCoord s M a u v))
      (fun n u v => E.K.complexEmbedding (E.strandCoord s (E.shoreTr s x M) n u v))
      (mapBlocks E.K.complexEmbedding
        (E.variantPass (keyVariantReads D DL DR C fixed finite) (tablePerm D DL DR C fixed finite x r)) (M, false))
      (mapBlocks E.K.complexEmbedding (E.variantPass (keyVariantReads D DL DR C fixed finite) r)
        (E.shoreTr s x M, false))
      (fun c y a' a => E.variantPass_current fixed finite s _ M hS c y a' a)
      (fun c y n' n => E.variantPass_current fixed finite s r _ hN c y n' n)
      (E.variant_codeCable fixed finite s x hx r)
      (fun b' a' u v j' hb' ha' hu hv hj' => by
        have e := congrArg E.K.complexEmbedding (rng.1 b' a' u v j' hb' ha' hu hv hj')
        simp only [map_sum, map_mul, TransportLabel.map_letterTransport E.K.complexEmbedding E.star_emb,
          TransportLabel.map_letterCable] at e
        exact e)
      (fun n₁ b₁ b₀ k j' hn₁ hb₁ hb₀ hk hj' => by
        have e := congrArg E.K.complexEmbedding (rng.2 n₁ b₁ b₀ k j' hn₁ hb₁ hb₀ hk hj')
        simp only [map_sum, map_mul, E.star_emb, TransportLabel.map_letterTransport E.K.complexEmbedding E.star_emb]
          at e
        exact e)
      i.val j.val i.isLt j.isLt n' b'' b a hn' hb'' hb ha
    unfold mapBlocks at square
    exact square
  · push Not at hB
    left
    intro v w b a
    rw [E.letterBeta_of_not_mem x M (hB false) (hB true)]

end EvenTableLetters

end SymPlGH.Record.Direct
