module

public import SymPlGH.Paper.Section14RecordPlusEntryOldValues
public import SymPlGH.Paper.Section14RecordPlusEntryIslandRails
public import SymPlGH.Paper.Section14RecordPlusWords
public import SymPlGH.Paper.Section14RecordPlusDatumReadings

/-!
# The values of the equality tensors of the colour wires (Section 14.10; Lemma 14.37)

A local tensor of `D⁺` with the legs without readers (`PlusCatalogue.wrapOcc` at `PlusCatalogue.idLegs`) expands to
the coupon between the identities of its legs, so it has the value of the coupon (`wrapOcc_idLegs_value`): the
identities of the leaves of the letters of a word have the value one (`readsAt_idLegs_value`). At the kit the
equality tensors of the colour wire `A` of a side are those of the route and of the closure: the equality tensor of
one leg has the entry `1` (`kit_eqOne_value`), that of three legs `A → A A` the entry `1` on equal legs
(`kit_eqDup_value`), and that of two legs `Aᵛ A → []` the identity pairing (`kit_eqTwo_value`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit
open scoped Kronecker

/-! ## Compositions with identities -/

section Generic

variable {n : ℕ} {S : CouponSignature n} {𝕜 : Type} [CommRing 𝕜] (dim : Fin n → ℕ)
  (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜)

/-- An expression followed by one of value one, read across an equality of words, has the value of the expression. -/
theorem expValue_comp_castSource_one {a b c : List (Fin n)} (f : OExpr S a b) (g : OExpr S c c) (h : c = b)
    (hg : Expr.value dim mat g = 1) (F : List ℕ → List ℕ → 𝕜) :
    ExpValue dim mat (Expr.comp f (castSource h g)) F ↔ ExpValue dim mat f F := by
  subst h
  unfold ExpValue
  show (∀ o i, (Expr.value dim mat g * Expr.value dim mat f) o i = _) ↔ _
  rw [hg, Matrix.one_mul]

/-- An expression of value one followed by an expression has the value of the expression. -/
theorem expValue_comp_one_left {a b : List (Fin n)} (f : OExpr S a a) (g : OExpr S a b)
    (hf : Expr.value dim mat f = 1) (F : List ℕ → List ℕ → 𝕜) :
    ExpValue dim mat (Expr.comp f g) F ↔ ExpValue dim mat g F := by
  unfold ExpValue
  show (∀ o i, (Expr.value dim mat g * Expr.value dim mat f) o i = _) ↔ _
  rw [hf, Matrix.mul_one]

end Generic

/-! ## The legs without readers -/

section Legs

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (Xe : CompressedExpansion P.R.signature)
  (mat : ∀ k, Matrix (WordIdx P.R.letterDim (P.R.signature.output k)) (WordIdx P.R.letterDim (P.R.signature.input k))
    P.L.K)

/-- **The identities of the leaves of the letters of a word have the value one.** -/
theorem readsAt_idLegs_value : ∀ (off : ℕ) (w : Word), (∀ a ∈ w, a ∈ Cat.letters) →
    ∃ E : OExpr P.R.signature (w.map Xe.letterOf) (w.map Xe.letterOf),
      CExpr.expandVars Xe (Cat.plusProgram ws) (Cat.readsAt ws (Cat.idLegs ws) off w) = some (⟨_, _, E⟩, []) ∧
        Expr.value P.R.letterDim mat E = 1
  | _, [], _ => by
      refine ⟨Expr.id [], ?_, rfl⟩
      have hw : portWordAt (Cat.plusProgram ws) (Cat.emptyAddr ws, false) = [] := by
        simp [portWordAt, Cat.word_emptyAddr ws]
      show some ((⟨_, _, Expr.id ((portWordAt (Cat.plusProgram ws) (Cat.emptyAddr ws, false)).map Xe.letterOf)⟩ :
        Σ u v, OExpr P.R.signature u v), ([] : List ℕ)) = _
      rw [hw]
      rfl
  | off, a :: w, h => by
      obtain ⟨E, hE, hv⟩ := readsAt_idLegs_value (off + 1) w fun b hb => h b (List.mem_cons_of_mem a hb)
      refine ⟨Expr.tensor (Expr.id [Xe.letterOf a]) E, ?_, ?_⟩
      · have hw : portWordAt (Cat.plusProgram ws) (Cat.leafAddr ws a, false) = [a] := by
          simp [portWordAt, Cat.word_leafAddr ws a (h a List.mem_cons_self)]
        simp only [PlusCatalogue.readsAt, PlusCatalogue.idLegs, CExpr.expandVars, hE]
        rw [hw]
        rfl
      · show (Expr.value P.R.letterDim mat (Expr.id (S := P.R.signature) [Xe.letterOf a]) ⊗ₖ
          Expr.value P.R.letterDim mat E).submatrix _ _ = 1
        rw [hv]
        show ((1 : Matrix _ _ P.L.K) ⊗ₖ (1 : Matrix _ _ P.L.K)).submatrix _ _ = 1
        rw [Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

/-- **A local tensor with the legs without readers has the value of its coupon**: the expansion has the words of the
local tensor, and its value read on index lists is that of the coupon. -/
theorem wrapOcc_idLegs_value (k : Fin P.R.signature.coupons) (u v : Word) (hu : ∀ a ∈ u, a ∈ Cat.letters)
    (hv : ∀ a ∈ v, a ∈ Cat.letters) (hin : P.R.signature.input k = u.map Xe.letterOf)
    (hout : P.R.signature.output k = v.map Xe.letterOf) {F : List ℕ → List ℕ → P.L.K}
    (hF : ExpValue P.R.letterDim mat (Expr.coupon k) F) :
    ∃ (E : OExpr P.R.signature (u.map Xe.letterOf) (v.map Xe.letterOf)) (ps : List ℕ),
      CExpr.expandVars Xe (Cat.plusProgram ws) (Cat.wrapOcc ws (Cat.idLegs ws) k u v) = some (⟨_, _, E⟩, ps) ∧
        ExpValue P.R.letterDim mat E F := by
  obtain ⟨E₁, hE₁, hv₁⟩ := readsAt_idLegs_value Cat ws Xe mat 0 u hu
  obtain ⟨E₂, hE₂, hv₂⟩ := readsAt_idLegs_value Cat ws Xe mat u.length v hv
  refine ⟨Expr.comp E₁ (castSource hin (Expr.comp (Expr.coupon k) (castSource hout.symm E₂))),
    [1 + (1 + Expr.arity E₁)], ?_, ?_⟩
  · simp only [PlusCatalogue.wrapOcc, CExpr.expandVars, hE₁, hE₂, dif_pos hout.symm, dif_pos hin]
    simp
  · rw [expValue_comp_one_left _ mat _ _ hv₁, expValue_castSource,
      expValue_comp_castSource_one _ mat _ _ _ hv₂]
    exact hF

end Legs

/-! ## The entries of the keys of COPY and of the equality tensor of two legs -/

section Keys

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (κ : RouteKeyData (K := K))

theorem plusTable_eqCap (a : Letter) :
    plusTable T κ (.eqCap a) = fun o i => if o = [] ∧ i.headD 0 = i.getD 1 0 then 1 else 0 := rfl

theorem routeKeyTable_one (a : Letter) : κ.table (T := T) (.one a) = fun _ _ => 1 := rfl

theorem routeKeyTable_dup (a b : Letter) : κ.table (T := T) (.dup a b) = fun o i => if o = i ++ i then 1 else 0 := rfl

end Keys

/-! ## The coupons of the route and the added coupons, read in the field of the letters -/

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

set_option hygiene false in
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
local notation "𝐜" => starRingEnd (routeLetters X).K.K

/-- **A coupon of the route catalogue has the entries of its key.** -/
theorem oldAt_expValue {key : CouponKey} {u v : Word} {k : Fin (plusRD X R ex).signature.coupons}
    (h : oldAt X R ex key u v = some k) :
    ExpValue (plusRD X R ex).letterDim (plusRD X R ex).signatureMat (Expr.coupon k)
      ((routeKeyData X R).table (T := routeTable X R) key) := by
  unfold oldAt at h
  split_ifs at h with hk
  obtain rfl := Option.some.inj h
  have hm := (plusCore X R ex).mapRep_tableCoupon (conj := 𝐜) (RingHom.id _)
    (fun _ => rfl) (plusCore_rangeSection X R ex) (plusOldIdx X R ex ((routeCouponsAt X R).idx key hk.1))
  have ht : (plusCore X R ex).couponTable (plusOldIdx X R ex ((routeCouponsAt X R).idx key hk.1)) =
      (routeKeyData X R).table (T := routeTable X R) key :=
    (EvenDatumCore'.oldIdx_table _ _ _ _ _).trans ((routeCouponsAt X R).idx_table key hk.1)
  rw [ht] at hm
  exact hm

/-- **An added coupon has the entries of its key.** -/
theorem keyAt_expValue {key : PlusKey} {u v : Word} {k : Fin (plusRD X R ex).signature.coupons}
    (h : keyAt X R ex key u v = some k) :
    ExpValue (plusRD X R ex).letterDim (plusRD X R ex).signatureMat (Expr.coupon k)
      (plusTable (routeTable X R) (routeKeyData X R) key) := by
  unfold keyAt at h
  split_ifs at h with hk
  obtain rfl := Option.some.inj h
  have hm := (plusCore X R ex).mapRep_tableCoupon (conj := 𝐜) (RingHom.id _)
    (fun _ => rfl) (plusCore_rangeSection X R ex) (plusKeyIdx X R ex key hk.1)
  rw [plusKeyIdx_table] at hm
  exact hm

end Route

/-! ## The equality tensors at the kit -/

section Kit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B)

set_option hygiene false in
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
local notation "𝐜" => starRingEnd (routeLetters X).K.K

theorem plusCatalogue_eqOne_eq (s : Bool) : (plusCatalogue X B V).eqOne s =
    oldAt X (routeTyping X) (kitExtra X B V) (.one (kitColour X s)) [] [kitColour X s] := rfl

theorem plusCatalogue_eqTwo_eq (s : Bool) : (plusCatalogue X B V).eqTwo s =
    keyAt X (routeTyping X) (kitExtra X B V) (.eqCap (kitColour X s)) [colourAt X (routeTyping X) s true, kitColour X s]
      [] := by
  unfold plusCatalogue
  rfl

/-- **The equality tensor of one leg of the colour wire of a side has the entry `1`.** -/
theorem kit_eqOne_value (s : Bool) {k : Fin (plusRD X (routeTyping X) (kitExtra X B V)).signature.coupons}
    (h : (plusCatalogue X B V).eqOne s = some k) :
    ExpValue (plusRD X (routeTyping X) (kitExtra X B V)).letterDim
      (plusRD X (routeTyping X) (kitExtra X B V)).signatureMat (Expr.coupon k) (fun _ _ => 1) := by
  rw [plusCatalogue_eqOne_eq] at h
  exact oldAt_expValue X (routeTyping X) (kitExtra X B V) h

/-- **The equality tensor of three legs of the colour wire of a side**, `A → A A`, has the entry `1` on equal legs. -/
theorem kit_eqDup_value (s : Bool) {k : Fin (plusRD X (routeTyping X) (kitExtra X B V)).signature.coupons}
    (h : (plusCatalogue X B V).eqDup s = some k) :
    ExpValue (plusRD X (routeTyping X) (kitExtra X B V)).letterDim
      (plusRD X (routeTyping X) (kitExtra X B V)).signatureMat (Expr.coupon k)
      (fun o i => if o = i ++ i then 1 else 0) := by
  have h' : oldAt X (routeTyping X) (kitExtra X B V) (.dup (kitColour X s) (kitColour X s)) [kitColour X s]
      [kitColour X s, kitColour X s] = some k := h
  have hm := oldAt_expValue X (routeTyping X) (kitExtra X B V) h'
  exact hm

/-- **The equality tensor of two legs of the colour wire of a side**, `Aᵛ A → []`, is the identity pairing. -/
theorem kit_eqTwo_value (s : Bool) {k : Fin (plusRD X (routeTyping X) (kitExtra X B V)).signature.coupons}
    (h : (plusCatalogue X B V).eqTwo s = some k) :
    ExpValue (plusRD X (routeTyping X) (kitExtra X B V)).letterDim
      (plusRD X (routeTyping X) (kitExtra X B V)).signatureMat (Expr.coupon k)
      (fun o i => if o = [] ∧ i.headD 0 = i.getD 1 0 then 1 else 0) := by
  have h' : keyAt X (routeTyping X) (kitExtra X B V) (.eqCap (kitColour X s))
      [colourAt X (routeTyping X) s true, kitColour X s] [] = some k :=
    (plusCatalogue_eqTwo_eq X B V s).symm.trans h
  have hm := keyAt_expValue X (routeTyping X) (kitExtra X B V) h'
  rw [plusTable_eqCap] at hm
  exact hm

end Kit

end SymPlGH.Paper.Section14Record
