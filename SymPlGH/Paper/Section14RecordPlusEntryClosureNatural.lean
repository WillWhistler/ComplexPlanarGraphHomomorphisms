module

public import SymPlGH.Paper.Section14RecordPlusEntryForcedNatural
public import SymPlGH.Paper.Section14RecordPlusEntryEvalClosure

/-!
# The inclusion of a bank wire is natural at every lift (Section 14.10)

The closure of the orthonormal chart of the vacuum of a bank wire (`closureKey`), from the string `[(M, true)]` of the
bank wire to the two legs `[Aᵛ, A]` of the colour wire, has the entries of the orthonormal chart, the conjugate
coordinates of the current (`routeClosureChart_entry`); its typed coupons are natural for every code
(`plusTD_codeNatural_tabClose`, the closure square at scale `1`), and it is untwisted, so it is natural at the typed
datum at every lift (`plusClosure_liftNatural`, `plusInclusion_liftNatural`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Decision.Even.Exist
  SymPlGH.Paper.Section14RecordKit
open SymPlGH.Record.Direct.EvenTableLetters

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

section Typing

variable (R : RouteTyping) (ex : List PlusKey)

set_option hygiene false in
local notation "𝐬" => tablePerm D DL DR C X.fixed X.finite
set_option hygiene false in
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
local notation "𝐜" => starRingEnd (routeLetters X).K.K
set_option hygiene false in
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
  (routePerm X) (plusCore X R ex)
set_option hygiene false in
local notation "𝐋𝐍" => RouteLiftNat (plusCore X R ex) (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusTD_laws X R ex) (plusTwist X R ex)

/-- **The entries of the closure of the orthonormal chart of a current**: the chart bent to the
dual letter, `conj M_t(x, z)` at the rails `[z, x]` and the dual current at `t`. -/
theorem routeClosureChart_entry (s : Bool) (M : TableBank DL DR s) (tt z x : ℕ) (hz : z < q) (hx : x < q) :
    (routeTable X R).alphabet.coupon ((routeTable X R).islandLabel (.cl ((routeTable X R).L.strand s) 0
        (EvenTableInputs.labelNumber
          (.chart s M : TableLabel (TableBank DL DR) (NormalState D period) (SeedCat D period)))))
      [((routeLetters X).bankN s M, true)] [((routeTable X R).L.strand s, true), ((routeTable X R).L.strand s, false)]
      [z, x] [tt] =
    star ((routeLetters X).bankCoord s M tt ⟨x, hx⟩ ⟨z, hz⟩) := by
  have fit := (routeTableInputs X).replayTable_fit (route_fd X) R
  have hch : EvenTableInputs.labelNumber
      (.chart s M : TableLabel (TableBank DL DR) (NormalState D period) (SeedCat D period)) ∈
        (routeTable X R).charts s := by
    rw [fit.charts s]
    exact EvenTableInputs.chart_mem_chartList s M
  refine ((routeTable X R).enlargedClosureLaw s ((routeLetters X).bankN s M) _ hch tt z x).trans ?_
  obtain ⟨-, hc, hp, hq, hs, -⟩ := (routeTable X R).chartsApart s _ hch
  rw [(routeTable X R).alphabet_coupon_physical (hs false).1 (hs true).1]
  simp only [physicalAlphabet, hc, hp, hq, ↓reduceIte]
  rw [fit.coupon, fit.strand s]
  change (routeTableInputs X).tableCoupon _ [] ((routeLetters X).chartWordOf s M) [tt, z, x] [] = _
  exact (routeTableInputs X).tableCoupon_chart s M tt ⟨x, hx⟩ ⟨z, hz⟩

/-- The dual of a bank current has permutation one. -/
theorem tablePerm_bankN_true (s : Bool) (M : TableBank DL DR s) : 𝐬 ((routeLetters X).bankN s M, true) = 1 := by
  rw [show ((routeLetters X).bankN s M, true) =
      (((routeLetters X).bankN s M, false).1, !((routeLetters X).bankN s M, false).2) from rfl,
    tablePerm_dual, EvenTableLetters.tablePerm_bank X.fixed X.finite s _ ⟨M, rfl⟩, inv_one]

/-- **The words of a typed closure of a current**: the dual current and the two rails of the strand at the right
lift. -/
theorem plusTD_tabClose_words (s : Bool) (M : TableBank DL DR s) {l : ℕ}
    (h : PlusKey.tab l [((routeLetters X).bankN s M, true)] [colourAt X R s true, colourAt X R s false] false ∈
      plusKeysAt X R ex) (ρ : Equiv.Perm (ClassVariant D DL DR C)) :
    (plusTD X R ex).couponWords ((plusTypedCouponsOf X R ex).num
      (.inl (plusKeyIdx X R ex (.tab l [((routeLetters X).bankN s M, true)]
        [colourAt X R s true, colourAt X R s false] false) h, ρ))) =
      ([typedLetter 𝐬 ((routeLetters X).bankN s M, true) ρ],
        [typedLetter 𝐬 ((routeTable X R).L.strand s, true) ρ, typedLetter 𝐬 ((routeTable X R).L.strand s, false) ρ]) := by
  have hNo : (routeLetters X).bankN s M ∈ (routeLetters X).oldLetters := (routeLetters X).bankKey_mem s M
  have hNn : (routeLetters X).bankN s M ∈ (routeKeyData X R).names := routeNames_old X R _ hNo
  have h1 := tablePerm_colourAt X R s true
  have h0 := tablePerm_colourAt X R s false
  have hN := tablePerm_bankN_true X s M
  have hc1 := canonLetter_of_mem X R (y := colourAt X R s true) (routeStrand_names X R s).1
  have hc0 := canonLetter_of_mem X R (y := colourAt X R s false) (routeStrand_names X R s).1
  have hcN := canonLetter_of_mem X R (y := ((routeLetters X).bankN s M, true)) hNn
  rw [((plusTypedCouponsOf X R ex).num_spec _).1]
  simp only [typedCouponWords, plusKeyIdx_words, plusWords, Bool.false_eq_true, ↓reduceIte, List.map_cons,
    List.map_nil, LiftedCodes.walk, typedWord]
  rw [hcN, hc1, hc0, hN, h1, h0]
  simp only [mul_one, inv_one, one_mul]
  rfl

/-- **The closure of a current with the entries of a chart at a scale is natural for every code of the typed datum**: the closure square at the scale `κ` of the conjugate coordinates of the current. -/
theorem plusTD_codeNatural_tabClose (s : Bool) (M : TableBank DL DR s) {l : ℕ}
    (h : PlusKey.tab l [((routeLetters X).bankN s M, true)] [colourAt X R s true, colourAt X R s false] false ∈
      plusKeysAt X R ex) (κ : (routeLetters X).K.K)
    (hG : ∀ y₁ y₂ z (h₁ : y₁ < q) (h₂ : y₂ < q), z < (routeLetters X).dim ((routeLetters X).bankN s M) →
      (routeTable X R).alphabet.coupon l [((routeLetters X).bankN s M, true)]
        [colourAt X R s true, colourAt X R s false] [y₁, y₂] [z] =
        κ * star ((routeLetters X).bankCoord s M z ⟨y₂, h₂⟩ ⟨y₁, h₁⟩))
    (ρ : Equiv.Perm (ClassVariant D DL DR C)) :
    (plusTD X R ex).CodeNatural ((plusTypedCouponsOf X R ex).num
      (.inl (plusKeyIdx X R ex (.tab l [((routeLetters X).bankN s M, true)]
        [colourAt X R s true, colourAt X R s false] false) h, ρ))) := by
  have e : (plusTD X R ex).couponTable ((plusTypedCouponsOf X R ex).num
      (.inl (plusKeyIdx X R ex (.tab l [((routeLetters X).bankN s M, true)]
        [colourAt X R s true, colourAt X R s false] false) h, ρ))) =
      (routeTable X R).alphabet.coupon l [((routeLetters X).bankN s M, true)]
        [colourAt X R s true, colourAt X R s false] := by
    funext o i
    rw [plusTD_cross_table, plusKeyIdx_table]
    rfl
  refine (plusTD X R ex).codeNatural_close _ (plusTD_tabClose_words X R ex s M h ρ) fun t => ?_
  rw [e]
  exact plusTD_closeGateData X R ex s M ρ t κ
    ((routeTable X R).alphabet.coupon l [((routeLetters X).bankN s M, true)]
      [colourAt X R s true, colourAt X R s false]) fun y₁ y₂ z h₁ h₂ hz => by rw [hG y₁ y₂ z h₁ h₂ hz]

/-- **The closure of a current is untwisted**: the dual current and the colours have permutation
one. -/
theorem plusUntwisted_tabClose (s : Bool) (M : TableBank DL DR s) {l : ℕ}
    (h : PlusKey.tab l [((routeLetters X).bankN s M, true)] [colourAt X R s true, colourAt X R s false] false ∈
      plusKeysAt X R ex) :
    RouteUntwisted (plusTD X R ex) (plusCore X R ex) 𝐟 𝐜 (routePerm X)
      (keyCoupon X R ex (.tab l [((routeLetters X).bankN s M, true)]
        [colourAt X R s true, colourAt X R s false] false) h) := by
  have hNo : (routeLetters X).bankN s M ∈ (routeLetters X).oldLetters := (routeLetters X).bankKey_mem s M
  have hNn : (routeLetters X).bankN s M ∈ (routeKeyData X R).names := routeNames_old X R _ hNo
  have hσN : (𝐓𝐋𝐔).σ (plusLo X R ex ((routeLetters X).bankN s M, true)) = 1 := by
    rw [routeLifted_σ_lo_canon (plusTD X R ex) 𝐟 𝐜 (routePerm X) (plusCore X R ex),
      canonLetter_of_mem X R (y := ((routeLetters X).bankN s M, true)) hNn]
    exact tablePerm_bankN_true X s M
  unfold RouteUntwisted
  rw [keyCoupon_input, keyCoupon_output]
  have h1 := plusSigma_colour X R ex s true
  have h0 := plusSigma_colour X R ex s false
  have hw : plusWords (routeTable X R) (routeKeyData X R) (.tab l [((routeLetters X).bankN s M, true)]
      [colourAt X R s true, colourAt X R s false] false) =
      ([((routeLetters X).bankN s M, true)], [colourAt X R s true, colourAt X R s false]) := rfl
  rw [hw]
  simp only [List.map_cons, List.map_nil, wordPerm] at hσN h1 h0 ⊢
  rw [hσN, h1, h0]
  simp

attribute [local irreducible] plusCore plusTD in
/-- **The closure of a current with the entries of a chart at a scale is natural at the typed datum at every lift**. -/
theorem plusTabClose_liftNatural (s : Bool) (M : TableBank DL DR s) {l : ℕ}
    (h : PlusKey.tab l [((routeLetters X).bankN s M, true)] [colourAt X R s true, colourAt X R s false] false ∈
      plusKeysAt X R ex) (κ : (routeLetters X).K.K)
    (hG : ∀ y₁ y₂ z (h₁ : y₁ < q) (h₂ : y₂ < q), z < (routeLetters X).dim ((routeLetters X).bankN s M) →
      (routeTable X R).alphabet.coupon l [((routeLetters X).bankN s M, true)]
        [colourAt X R s true, colourAt X R s false] [y₁, y₂] [z] =
        κ * star ((routeLetters X).bankCoord s M z ⟨y₂, h₂⟩ ⟨y₁, h₁⟩)) :
    (𝐋𝐍) (keyCoupon X R ex (.tab l [((routeLetters X).bankN s M, true)]
        [colourAt X R s true, colourAt X R s false] false) h) := by
  refine (routeLiftNatural_iff_naturalCoupon (plusTypedImage X R ex) (plusTwist_unit X R ex) _
    (plusUntwisted_tabClose X R ex s M h)).mpr fun ρ => ?_
  change (plusTDatum X R ex).NaturalCoupon (plusTD_laws X R ex) (routeTypedCoupon (plusTypedCouponsOf X R ex) ρ
    ((plusCore X R ex).tableCoupon 𝐟 𝐜 (plusKeyIdx X R ex _ h)))
  rw [routeTypedCoupon_table]
  exact (plusTD X R ex).naturalCoupon_tableCoupon (plusTD_rangeSection X R ex) (plusTD_laws X R ex) _
    (plusTD_codeNatural_tabClose X R ex s M h κ hG ρ)

end Typing

section Kit

variable (B : KitBlocks X) (V : KitBanks B)

set_option hygiene false in
local notation "𝐋𝐍𝐤" => RouteLiftNat (plusCore X (routeTyping X) (kitExtra X B V))
  (plusTD X (routeTyping X) (kitExtra X B V)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusTD_laws X (routeTyping X) (kitExtra X B V))
  (plusTwist X (routeTyping X) (kitExtra X B V))

/-- **The closure of the orthonormal chart of the vacuum of a bank wire is natural at the typed datum at every lift**: the string of the bank wire is the dual of the current of its vacuum, and the
entries are the conjugate coordinates of that current (scale `1`). -/
theorem plusClosure_liftNatural (s : Bool) {b : ℕ} (hb : b ∈ V.banks s)
    (h : closureKey X B V s b false ∈ plusKeysAt X (routeTyping X) (kitExtra X B V)) :
    (𝐋𝐍𝐤) (keyCoupon X (routeTyping X) (kitExtra X B V) (closureKey X B V s b false) h) := by
  have fit := (routeTableInputs X).replayTable_fit (route_fd X) (routeTyping X)
  obtain ⟨M, hM⟩ := EvenTableInputs.mem_vacua (St := NormalState D period) (Cat := SeedCat D period) fit s
    (V.vacOf b) (V.bankVac s b hb)
  have hw : B.wl b = [((routeLetters X).bankN s M, true)] := by
    rw [V.bankWord s b hb, hM, routeExtraction_vacLetter X s M]
  have hch : (routeIslands X s).chart (V.vacOf b) = EvenTableInputs.labelNumber
      (.chart s M : TableLabel (TableBank DL DR) (NormalState D period) (SeedCat D period)) := by
    rw [hM]
    exact EvenTableInputs.atVacuum_number (St := NormalState D period) (Cat := SeedCat D period) s
      (fun M => EvenTableInputs.labelNumber
        (.chart s M : TableLabel (TableBank DL DR) (NormalState D period) (SeedCat D period))) 0 M
  have key : closureKey X B V s b false = .tab ((routeTable X (routeTyping X)).islandLabel
      (.cl ((routeTable X (routeTyping X)).L.strand s) 0 (EvenTableInputs.labelNumber
        (.chart s M : TableLabel (TableBank DL DR) (NormalState D period) (SeedCat D period)))))
      [((routeLetters X).bankN s M, true)]
      [colourAt X (routeTyping X) s true, colourAt X (routeTyping X) s false] false := by
    unfold closureKey
    rw [hw, hch]
  have h' := key ▸ h
  have e : keyCoupon X (routeTyping X) (kitExtra X B V) (closureKey X B V s b false) h =
      keyCoupon X (routeTyping X) (kitExtra X B V) _ h' := by
    congr 1
  rw [e]
  refine plusTabClose_liftNatural X (routeTyping X) (kitExtra X B V) s M h' 1 fun y₁ y₂ z h₁ h₂ _ => ?_
  rw [one_mul]
  exact routeClosureChart_entry X (routeTyping X) s M z y₁ y₂ h₁ h₂

/-- **The inclusion of a bank wire in its own orientation is natural at the typed datum at every lift**. -/
theorem plusInclusion_liftNatural (s : Bool) (b : ℕ)
    {k : Fin (plusRD X (routeTyping X) (kitExtra X B V)).signature.coupons}
    (h : (plusCatalogue X B V).inclusion s (b, false) = some k) : (𝐋𝐍𝐤) k := by
  have h0 : (if b ∈ V.banks s then keyAt X (routeTyping X) (kitExtra X B V) (closureKey X B V s b false)
      (flatLetter B.wl (b, false)) [colourAt X (routeTyping X) s true, kitColour X s] else none) = some k := h
  by_cases hb : b ∈ V.banks s
  · rw [if_pos hb] at h0
    unfold keyAt at h0
    split_ifs at h0 with hk
    obtain rfl := Option.some.inj h0
    exact plusClosure_liftNatural X B V s hb hk.1
  · rw [if_neg hb] at h0
    cases h0

end Kit

end SymPlGH.Paper.Section14Record
