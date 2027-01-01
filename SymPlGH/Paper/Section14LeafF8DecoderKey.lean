module

public import SymPlGH.Paper.Section14LeafF8PermitInterface

/-!
# The coupon of the readout of the constant weight in the datum of the route (Section 14)

The decoder of a normalized state of the shore `R` is a coupon of the datum of the route: its occurrence on its type
(no input, the field word of the decoder followed by the strand `A_R`) is a key of the route catalogue
(`decoderKey_mem`), so a coupon of the untyped signature of the route is the decoder coupon (`exists_decoderCoupon`).
The matrix of the untyped signature at a decoder coupon is the entry of the decoder of the route (`routeMat_decoder`),
read at the index list of its output; at the weight `1` of `F₈` at the half-degree one it is the readout
`λ(y) tr(TᵀX)` of `routeDecoder_F8`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.LeafF8.Permit

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Envelope FieldReaderCycle SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.Decision.Even.Exist

variable {P₀ : Presentation 8 8} {R₀ : ResiduePalette P₀} {D : FramedProductData P₀ R₀} {period phasePeriod : ℕ}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin 8 ↪ Fin 8 ⊕ Fin 8) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour 8 8) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- The label of the decoder of a normalized state of the shore `R`. -/
abbrev decoderLabel (m : NormalState D period true) : ℕ :=
  EvenTableInputs.labelNumber (.fieldDecoder true m : TableLabel (TableBank DL DR) (NormalState D period)
    (SeedCat D period))

/-- The type of the decoder of a normalized state of the shore `R`: its field word followed by the strand `A_R`. -/
abbrev decoderWord (m : NormalState D period true) : Word :=
  (routeTableInputs X).fieldWord true m ++ [((routeTable X (routeTyping X)).L.strand true, false)]

/-- **The decoder of a normalized state is a decoder of the replay table of the route.** -/
theorem decoderLabel_mem (m : NormalState D period true) :
    decoderLabel (DL := DL) (DR := DR) m ∈ (routeTable X (routeTyping X)).decoders true :=
  (TableLabel.mem_numbersWhere _ _).mpr ⟨_, rfl, rfl⟩

/-- **The occurrence of the decoder on its type is a key of the route catalogue.** -/
theorem decoderKey_mem (m : NormalState D period true) :
    CouponKey.occ (decoderLabel (DL := DL) (DR := DR) m) [] (decoderWord X m) ∈
      (routeKeyData X (routeTyping X)).keys (T := routeTable X (routeTyping X)) := by
  rw [mem_keys_occ]
  have hdec : decoderLabel (DL := DL) (DR := DR) m ∈ decoderLabels (routeTable X (routeTyping X)) :=
    List.mem_append_right _ (decoderLabel_mem X m)
  have hold : decoderLabel (DL := DL) (DR := DR) m ∉ (routeTable X (routeTyping X)).oldLabels :=
    TableLabel.not_mem_numbersWhere_of (EvenTableInputs.decoder_not_old) (decoderLabel_mem X m)
  refine ⟨Or.inr ?_, ?_⟩
  · exact List.mem_append_left _ (List.mem_append_right _ hdec)
  · unfold routeTypes
    rw [ite_eq_right hold]
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    unfold decoderTypesAt
    rw [ite_eq_left hdec, (routeTableInputs X).decoderTypes_fieldDecoder]
    exact List.mem_singleton_self _

/-- **The decoder coupon exists**: a coupon of the untyped signature of the route is the occurrence of the
decoder of `m` on its type, with the table entry of the decoder. -/
theorem exists_decoderCoupon (m : NormalState D period true) :
    ∃ k, IsDecoderCoupon X m k := by
  have H := routeCouponsAt X (routeTyping X)
  have hmem : CouponKey.occ (decoderLabel (DL := DL) (DR := DR) m) [] (decoderWord X m) ∈
      (routeCatalogue (routeKeyData X (routeTyping X)) (T := routeTable X (routeTyping X))).keys :=
    decoderKey_mem X m
  set idx := (routeCatalogue (routeKeyData X (routeTyping X)) (T := routeTable X (routeTyping X))).index _
    hmem with hidx
  have hlt : (Fin.cast H.coupons idx).val <
      ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K)).signature.coupons := by
    have := (Fin.cast H.coupons idx).isLt
    change _ < (routeDatumAt X (routeTyping X)).coupons + _ + _
    omega
  refine ⟨⟨(Fin.cast H.coupons idx).val, hlt⟩, (Fin.cast H.coupons idx).isLt, ?_, ?_⟩
  · change (routeDatumAt X (routeTyping X)).couponWords (Fin.cast H.coupons idx) = _
    rw [H.words, hidx, Catalogue.couponWords_index]
    rfl
  · intro o i
    change (routeDatumAt X (routeTyping X)).couponTable (Fin.cast H.coupons idx) o i = _
    rw [H.table, hidx, Catalogue.couponTable_index]
    rfl

section General

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  {Lf : PlanarCounting.Statement.ExactFieldPresentation} {f : ℂ → Lf.K} {conj : Lf.K →+* Lf.K}

theorem idxList_cast {n : ℕ} {dim : Fin n → ℕ} {w w' : List (Fin n)} (h : w = w')
    (e : WordIdx dim w = WordIdx dim w') (o : WordIdx dim w) : idxList dim w' (cast e o) = idxList dim w o := by
  subst h; rfl

theorem idxList_nil_of {n : ℕ} {dim : Fin n → ℕ} {w : List (Fin n)} (h : w = []) (o : WordIdx dim w) :
    idxList dim w o = [] := by
  subst h; rfl

/-- **The matrix of the untyped signature at a coupon of the datum is its table**, read at the index lists. -/
theorem routeMat_eq_table (C₀ : EvenDatumCore Lf.K Lf.complexEmbedding names dimOf)
    (hf : ∀ z ∈ C₀.complexData.entries, Lf.complexEmbedding (f z) = z)
    (k : Fin (routeSignature C₀ f conj).coupons) (h : k.val < C₀.coupons) (o i) :
    routeMat C₀ f conj k o i =
      C₀.couponTable ⟨k.val, h⟩ (idxList C₀.dim ((routeSignature C₀ f conj).output k) o)
        (idxList C₀.dim ((routeSignature C₀ f conj).input k) i) := by
  refine (RecordDatum.signatureMat_lt_apply (R := C₀.datum f conj) k h o i).trans ?_
  refine (EvenDatumCore.coupon_entry C₀ hf (RingHom.id _) (fun _ => rfl) ⟨k.val, h⟩ _ _).trans ?_
  rw [RingHom.id_apply]
  congr 1
  · exact idxList_cast (RecordDatum.signature_output_lt (R := C₀.datum f conj) k h) _ o
  · exact idxList_cast (RecordDatum.signature_input_lt (R := C₀.datum f conj) k h) _ i

/-- A coupon of the datum with no input has the empty input word in the signature. -/
theorem routeSignature_input_nil (C₀ : EvenDatumCore Lf.K Lf.complexEmbedding names dimOf)
    (k : Fin (routeSignature C₀ f conj).coupons) (h : k.val < C₀.coupons) (hw : (C₀.couponWords ⟨k.val, h⟩).1 = []) :
    (routeSignature C₀ f conj).input k = [] := by
  refine (RecordDatum.signature_input_lt (R := C₀.datum f conj) k h).trans ?_
  show (C₀.couponWords ⟨k.val, h⟩).1.map C₀.lo = []
  rw [hw]
  rfl

end General

/-- The old coupons of the replay table of the route are the coupon table of its inputs. -/
theorem routeTable_old_coupon :
    (routeTable X (routeTyping X)).old.coupon = (routeTableInputs X).tableCoupon := rfl

/-- The entry of the field decoder of `m` on its type is its field entry. -/
theorem tableEntry_fieldDecoder (m : NormalState D period true) (o : List ℕ) :
    (routeTableInputs X).tableEntry (.fieldDecoder true m) [] (decoderWord X m) o [] =
      (routeDD X true m).entry o := by
  rw [EvenTableInputs.tableEntry.eq_1, ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, rfl, rfl⟩)]
  rfl

/-- **The matrix of a decoder coupon is the entry of the decoder** (Section 14): at a decoder coupon `k` of the
normalized state `m`, the matrix of the untyped signature of the route at an output index `o` is the entry of the
decoder of `m` in the replay table of the route at the index list of `o`. -/
theorem routeMat_decoder {m : NormalState D period true}
    {k : Fin (routeSignature (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).coupons} (hk : IsDecoderCoupon X m k) (o i) :
    routeMat (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
        k o i =
      (routeDD X true m).entry (idxList (routeDatumAt X (routeTyping X)).dim
        ((routeSignature (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K)).output k) o) := by
  obtain ⟨h, hw, ht⟩ := hk
  rw [routeMat_eq_table (routeDatumAt X (routeTyping X)) (routeDatum_rangeSection X _) k h o i, ht,
    ReplayTable.alphabet_coupon_decoder _ (decoderLabel_mem X m), routeTable_old_coupon,
    EvenTableInputs.tableCoupon_number,
    idxList_nil_of (routeSignature_input_nil _ k h (by rw [hw]))]
  exact tableEntry_fieldDecoder X m _

end SymPlGH.Paper.LeafF8.Permit
