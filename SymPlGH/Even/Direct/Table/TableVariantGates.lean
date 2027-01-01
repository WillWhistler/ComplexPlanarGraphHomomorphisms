module

public import SymPlGH.Even.Direct.Even.EvenTableVariants
public import SymPlGH.Even.Direct.Table.TableCodeGates
public import SymPlGH.Problem.Native.NativeOriginalThreeCodeBank

/-!
# The gate squares of the copies of the class code from the cubes of the packets

Lemma 14.24 (the gate square: `(p_S^X ⊗ 1)(1 ⊗ h_P^X)(c_(P,S) ⊗ 1) = (1 ⊗ c_(σ_X P,S))(h_P^X ⊗ 1)(1 ⊗ p_S^X)`;
the passages of the copy `v` are `c_(v,A) = v` and `c_(v,B) = g⁻¹`). The copy `v` of the class code
passes `A_L` by `v` and `A_R` by `g⁻¹` (`variantStrand`, read
with the numbering of the colours of the class code: `variantPassage`). The gate square of a copy and a strand at a
numbered letter, between the passage of the copy and the passage of the copy permuted by the letter, is the cube of
the packet of its key for the copy (`VariantPacketCube`), read in the coordinates of the letter
(`letterGate_of_variantCube`); the dual letter has the square of the inverse permutation (`variantGates_of_cubes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Even.Support FieldReaderCycle
  SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker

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

/-- **The class code passes the host of `A_R` by `g⁻¹`, a placed exchange** (Section 13). -/
theorem exists_gInvExchange (t : NativeSourceUnit period phasePeriod) :
    ∃ Eg : NativeProbeExchange D.residuePalette D.presentation.field.complexEmbedding (entranceCodeWord .classCode)
        (fun _ : Fin 1 => true) (entranceCodeChart D DL DR C .classCode)
        (physicalPinChart (singleHostNumbering (FieldReaderCycle.rightCarryColour q q))),
      Eg.exchange = codeStrandR D DL DR C t .classCode := by
  obtain ⟨Gg, hGg, -⟩ := D.exists_originalBankRightFineOwnPassage DL DR C
  refine ⟨Gg.adjoint DR.control, ?_⟩
  change Gg.exchangeᴴ = _
  rw [hGg]
  rfl

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- **The passage of the copy `v` through a strand** (for Lemma 14.13): `v` through `A_L`, `g⁻¹` through `A_R`. -/
def variantStrand (s : Bool) (v : ClassVariant D DL DR C) :
    Matrix (Fin q × EntranceCodeType D (L := L) (T := T) DR .classCode)
      (EntranceCodeType D (L := L) (T := T) DR .classCode × Fin q) ℂ :=
  if s then codeStrandR D DL DR C (nativeSourceOne C.large) .classCode else v.val

/-- **The passage of a copy through a strand, numbered**: `σ(f, l; y, x)` with the colours of the class code numbered
as in the table; zero out of range. -/
def variantPassage (s : Bool) (v : ClassVariant D DL DR C) (f l y x : ℕ) : ℂ :=
  natBlock (reindexPassage (Equiv.refl (Fin q)) (E.Ts.eZ .classCode) (variantStrand s v)) l y f x

/-- The variant passage at values is the variant strand entry. -/
theorem variantPassage_fin (s : Bool) (v : ClassVariant D DL DR C) (f x : Fin q) (l y : Fin (E.codeSize 2)) :
    E.variantPassage s v f.val l.val y.val x.val =
      variantStrand s v (f, (E.Ts.eZ .classCode).symm l) ((E.Ts.eZ .classCode).symm y, x) := by
  unfold variantPassage natBlock
  rw [dite_eq_left (show f.val < q ∧ x.val < q ∧ l.val < E.Ts.size .classCode ∧ y.val < E.Ts.size .classCode from
    ⟨f.isLt, x.isLt, l.isLt, y.isLt⟩)]
  rfl

/-- **The passage of a copy through a strand is a placed exchange** (Lemma 14.24): the variant itself through `A_L`,
`g⁻¹` through `A_R`. -/
theorem variantStrand_exchange (s : Bool) (v : ClassVariant D DL DR C) :
    ∃ (b : ℕ) (word : Fin b → Bool) (K' : Matrix (Fin b → Fin q ⊕ Fin q) (Fin q) ℂ),
      ∃ X : NativeProbeExchange D.residuePalette D.presentation.field.complexEmbedding (entranceCodeWord .classCode)
        word (entranceCodeChart D DL DR C .classCode) K', X.exchange = variantStrand s v := by
  cases s
  · obtain ⟨X, hX⟩ := v.property
    exact ⟨_, _, _, X, hX⟩
  · obtain ⟨X, hX⟩ := exists_gInvExchange (D := D) (DL := DL) (DR := DR) (C := C) (nativeSourceOne C.large)
    exact ⟨_, _, _, X, hX⟩

/-- **The passages of the copies through the strands are unitary with hermitian blocks** (Lemma 14.24). -/
theorem variantStrand_laws (s : Bool) (v : ClassVariant D DL DR C) :
    (variantStrand s v)ᴴ * variantStrand s v = 1 ∧ variantStrand s v * (variantStrand s v)ᴴ = 1 ∧
      ∀ k i, (passageBlock (variantStrand s v) k i).IsHermitian := by
  obtain ⟨b, word, K', X, hX⟩ := variantStrand_exchange s v
  rw [← hX]
  exact ⟨X.iso, X.coiso, X.block_projections.hermitian⟩

/-- **The numbered passages of the copies are unitary with self-adjoint blocks.** -/
theorem variantPassage_unitary (s : Bool) (v : ClassVariant D DL DR C) :
    UnitaryPassage q (E.codeSize 2) (E.variantPassage s v) where
  iso w k w' k' := by
    simp only [E.variantPassage_fin]
    obtain ⟨iso, -, -⟩ := variantStrand_laws (D := D) (DL := DL) (DR := DR) (C := C) s v
    have h := congrFun (congrFun iso ((E.Ts.eZ .classCode).symm w, k)) ((E.Ts.eZ .classCode).symm w', k')
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply] at h
    simp only [Matrix.conjTranspose_apply] at h
    calc
      _ = ∑ z : Fin q, ∑ y : EntranceCodeType D (L := L) (T := T) DR .classCode,
            star (variantStrand s v (z, y) ((E.Ts.eZ .classCode).symm w, k)) *
              variantStrand s v (z, y) ((E.Ts.eZ .classCode).symm w', k') :=
        Finset.sum_congr rfl fun z _ => Fintype.sum_equiv (E.Ts.eZ .classCode).symm _ _ fun y => rfl
      _ = _ := h
      _ = _ := by
        have e : ∀ a b : Fin (E.codeSize 2),
            ((E.Ts.eZ .classCode).symm a = (E.Ts.eZ .classCode).symm b) = (a = b) :=
          fun a b => propext (E.Ts.eZ .classCode).symm.injective.eq_iff
        simp only [Prod.mk.injEq, e]
  coiso f c f' c' := by
    simp only [E.variantPassage_fin]
    obtain ⟨-, coiso, -⟩ := variantStrand_laws (D := D) (DL := DL) (DR := DR) (C := C) s v
    have h := congrFun (congrFun coiso (f', (E.Ts.eZ .classCode).symm c')) (f, (E.Ts.eZ .classCode).symm c)
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply] at h
    simp only [Matrix.conjTranspose_apply] at h
    calc
      _ = ∑ y : EntranceCodeType D (L := L) (T := T) DR .classCode, ∑ x : Fin q,
            variantStrand s v (f', (E.Ts.eZ .classCode).symm c') (y, x) *
              star (variantStrand s v (f, (E.Ts.eZ .classCode).symm c) (y, x)) :=
        Fintype.sum_equiv (E.Ts.eZ .classCode).symm _ _ fun y =>
          Finset.sum_congr rfl fun x _ => mul_comm _ _
      _ = _ := h
      _ = _ := by
        have e : ∀ a b : Fin (E.codeSize 2),
            ((E.Ts.eZ .classCode).symm a = (E.Ts.eZ .classCode).symm b) = (a = b) :=
          fun a b => propext (E.Ts.eZ .classCode).symm.injective.eq_iff
        simp only [Prod.mk.injEq, e, @eq_comm _ f' f, @eq_comm _ c' c]
  hermitian f c y x := by
    simp only [E.variantPassage_fin]
    obtain ⟨-, -, herm⟩ := variantStrand_laws (D := D) (DL := DL) (DR := DR) (C := C) s v
    have h := congrFun (congrFun (herm ((E.Ts.eZ .classCode).symm c) ((E.Ts.eZ .classCode).symm y)).eq x) f
    simpa only [Matrix.conjTranspose_apply, passageBlock] using h

variable (reads : ∀ k (_ : ClassVariant D DL DR C), KeyCodeRead D DL DR C k .classCode)

/-- **The blocks of a copy through a letter are the numbered transport of its read** (Lemma 14.24). -/
theorem variantPass_key (v : ClassVariant D DL DR C) (k : EntranceTableKey D period phasePeriod DL DR) (j i a b : ℕ) :
    E.K.complexEmbedding (E.variantPass reads v (tableLetterIndex D DL DR k, false) j i a b) =
      natBlock (reindexPassage (E.eX k) (E.Ts.eZ .classCode)
        (transportCodePassage ((E.J k)ᴴ * (entranceTableSegment D DL DR C k).packet.cut.chart)
          (reads k v).operator)) j i a b := by
  unfold variantPass keyedCodePass
  rw [codeBlocks_index _ (tableLetterIndex_injective D DL DR)]
  simp only [orientedPass, Bool.false_eq_true, ite_false, codeBlockOf]
  exact map_numberedCodeEntry E.ι E.star_emb E.ι_emb (E.Ls.eY k) (E.Ts.eZ .classCode) _ (E.Ls.coordinatesIso k)
    (E.Ts.chartIso .classCode) (E.Ls.E k) (E.Ls.read k) (E.Ts.E .classCode) (E.Ts.read .classCode) j i a b

/-- **The cube of the packet of a key for a copy** (the square of a letter with a physical strand): the passage of
the strand `s` through the packet of the key `k` and the passage of the copy `v` braid, from the passage of `v`
through the strand to the passage of the copy permuted by the letter. -/
def VariantPacketCube (s : Bool) (k : EntranceTableKey D period phasePeriod DL DR) (v : ClassVariant D DL DR C) :
    Prop :=
  successiveCablePassage (packetPassage (entranceTableSegment D DL DR C k).packet s).operator (reads k v).operator *
      (variantStrand s v ⊗ₖ
        (1 : Matrix (entranceTableSegment D DL DR C k).Index (entranceTableSegment D DL DR C k).Index ℂ)) =
    ((1 : Matrix (entranceTableSegment D DL DR C k).Index (entranceTableSegment D DL DR C k).Index ℂ) ⊗ₖ
        variantStrand s (tablePerm D DL DR C fixed finite (tableLetterIndex D DL DR k, false) v)) *
      successiveCablePassage (reads k v).operator (packetPassage (entranceTableSegment D DL DR C k).packet s).operator

/-- **The gate square of the letter of a key for a copy from the cube of its packet** (Lemma 14.24). -/
theorem letterGate_of_variantCube (s : Bool) (k : EntranceTableKey D period phasePeriod DL DR)
    (v : ClassVariant D DL DR C) (cube : VariantPacketCube fixed finite reads s k v) :
    LetterGate E.dim q (E.codeSize 2) (mapBlocks E.K.complexEmbedding (E.pass s))
      (mapBlocks E.K.complexEmbedding (E.variantPass reads v)) (tableLetterIndex D DL DR k, false)
      (E.variantPassage s v)
      (E.variantPassage s (tablePerm D DL DR C fixed finite (tableLetterIndex D DL DR k, false) v)) := by
  refine gateCube_of_matrixCube ((E.J k)ᴴ * (entranceTableSegment D DL DR C k).packet.cut.chart)
    (keyTransport_iso D DL DR C E.S E.J E.range k) (E.eX k) (E.Ts.eZ .classCode)
    (packetPassage (entranceTableSegment D DL DR C k).packet s).operator (reads k v).operator
    (variantStrand s v) (variantStrand s (tablePerm D DL DR C fixed finite (tableLetterIndex D DL DR k, false) v))
    cube (tableLetterIndex D DL DR k, false) (E.dim_index k) ?_ ?_ _ _ ?_ ?_
  · intro j i u w
    change E.K.complexEmbedding (keyedPass (tableLetterIndex D DL DR) E.letter s (tableLetterIndex D DL DR k, false)
      j i u w) = _
    rw [keyedPass_index _ E.letter (tableLetterIndex_injective D DL DR) s k false]
    exact E.passRead k s j i u w
  · intro j i u w
    exact E.variantPass_key reads v k j i u w
  · intro f x l y
    exact E.variantPassage_fin s v f x l y
  · intro f x l y
    exact E.variantPassage_fin s _ f x l y

variable {reads}

/-- At a letter the copy permuted by the letter passes as the copy: at a carrier all copies pass alike, elsewhere the
letter does not permute them. -/
theorem variantPass_tablePerm (hshared : ∀ k, KeyVariantShared D DL DR k → ∀ v w, reads k v = reads k w)
    (x : Letter) (hx : x.1 ∈ E.oldLetters) (v : ClassVariant D DL DR C) :
    E.variantPass reads (tablePerm D DL DR C fixed finite x v) x = E.variantPass reads v x := by
  obtain ⟨k, hk⟩ := (E.mem_oldLetters x.1).mp hx
  obtain ⟨n, o⟩ := x
  simp only at hk
  subst hk
  by_cases hs : KeyVariantShared D DL DR k
  · exact E.variantPass_shared hshared k hs _ v o
  · rw [tablePerm_of_not_shared D DL DR C fixed finite k hs o, Equiv.Perm.one_apply]

include fixed finite in
/-- The dual letter carries the mates of the blocks of every copy. -/
theorem variantPass_mate_self (hshared : ∀ k, KeyVariantShared D DL DR k → ∀ v w, reads k v = reads k w)
    (x : Letter) (hx : x.1 ∈ E.oldLetters) (v : ClassVariant D DL DR C) (j i a b : ℕ) :
    E.variantPass reads v (x.1, !x.2) j i a b = E.variantPass reads v x i j b a := by
  have h := E.variantPass_mate fixed finite hshared x hx v j i a b
  have e := E.variantPass_tablePerm fixed finite hshared (x.1, !x.2) hx (tablePerm D DL DR C fixed finite x v)
  rw [tablePerm_dual, Equiv.Perm.coe_inv, Equiv.symm_apply_apply] at e
  rw [← h, ← e]

/-- **The gate squares of the copies from the cubes of the packets** (for Lemma 14.13): every oriented letter
carries, for both strands and every copy, the gate square from the passage of the copy to the passage of the copy
permuted by the letter; the dual letters by `LetterGate.dual_of_unitary` with the inverse permutation. -/
theorem variantGates_of_cubes (hshared : ∀ k, KeyVariantShared D DL DR k → ∀ v w, reads k v = reads k w)
    (cubes : ∀ s k v, VariantPacketCube fixed finite reads s k v) (s : Bool) (x : Letter)
    (hx : x.1 ∈ E.oldLetters) (v : ClassVariant D DL DR C) :
    LetterGate E.dim q (E.codeSize 2) (mapBlocks E.K.complexEmbedding (E.pass s))
      (mapBlocks E.K.complexEmbedding (E.variantPass reads v)) x
      (E.variantPassage s v) (E.variantPassage s (tablePerm D DL DR C fixed finite x v)) := by
  obtain ⟨k, hk⟩ := (E.mem_oldLetters x.1).mp hx
  obtain ⟨n, o⟩ := x
  simp only at hk
  subst hk
  cases o
  · exact E.letterGate_of_variantCube fixed finite reads s k v (cubes s k v)
  · set w := (tablePerm D DL DR C fixed finite (tableLetterIndex D DL DR k, false))⁻¹ v with hw
    have hwv : tablePerm D DL DR C fixed finite (tableLetterIndex D DL DR k, false) w = v := by
      rw [hw, Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
    have base := E.letterGate_of_variantCube fixed finite reads s k w (cubes s k w)
    rw [hwv] at base
    have hx' : (tableLetterIndex D DL DR k, false).1 ∈ E.oldLetters := hx
    have uA := blockUnitary_of_magic (MagicBlocks.map E.K.complexEmbedding E.star_emb (E.magic s))
      (tableLetterIndex D DL DR k, false) hx'
    have uP := blockUnitary_of_magic (MagicBlocks.map E.K.complexEmbedding E.star_emb (E.variantPass_magic reads w))
      (tableLetterIndex D DL DR k, false) hx'
    have d := base.dual_of_unitary uA uP
      (fun j i r t => congrArg E.K.complexEmbedding (E.mate s (tableLetterIndex D DL DR k, false) hx' j i r t))
      (fun j i r t => congrArg E.K.complexEmbedding
        (E.variantPass_mate_self fixed finite hshared (tableLetterIndex D DL DR k, false) hx' w j i r t))
    have perm : tablePerm D DL DR C fixed finite (tableLetterIndex D DL DR k, true) v = w := by
      rw [show (tableLetterIndex D DL DR k, true) =
        ((tableLetterIndex D DL DR k, false).1, !(tableLetterIndex D DL DR k, false).2) from rfl, tablePerm_dual]
    have hd : LetterGate E.dim q (E.codeSize 2) (mapBlocks E.K.complexEmbedding (E.pass s))
        (mapBlocks E.K.complexEmbedding (E.variantPass reads w)) (tableLetterIndex D DL DR k, true)
        (E.variantPassage s v) (E.variantPassage s w) := d
    have pass : E.variantPass reads w (tableLetterIndex D DL DR k, true) =
        E.variantPass reads v (tableLetterIndex D DL DR k, true) := by
      rw [← perm]
      exact E.variantPass_tablePerm fixed finite hshared _ hx v
    rw [perm]
    intro y x k' l i j hi hj
    have e := hd y x k' l i j hi hj
    simp only [mapBlocks, pass] at e ⊢
    exact e

end EvenTableLetters

end SymPlGH.Record.Direct
