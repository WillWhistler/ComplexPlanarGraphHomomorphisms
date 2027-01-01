module

public import SymPlGH.Paper.Section14RecordPlusEntryClosureNatural
public import SymPlGH.Paper.Section14RecordPlusEntryEvalAdjoint
public import SymPlGH.Paper.Section14RecordPlusEntryInclusionKit

/-!
# The adjoint of the inclusion of a bank wire is natural at every lift (Section 14.10)

The adjoint of the closure of the orthonormal chart of the vacuum of a bank wire (`closureKey` with `adj = true`),
from the two legs `[Aᵛ, A]` of the colour wire to the string `[(M, true)]` of the bank wire, has the conjugate entries
of the closure read across. The passages of a code through a word of one letter have self-adjoint blocks, so the
adjoint of a coupon from one letter to two letters that is natural for every code is natural for every code
(`codeNatural_adjoint_one_two`). The adjoint of the closure is untwisted, hence natural at the typed datum at every
lift (`plusTabCloseAdj_liftNatural`, `plusClosureAdj_liftNatural`, `plusInclusionAdj_liftNatural`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Decision.Even.Exist
  SymPlGH.Paper.Section14RecordKit
open SymPlGH.Record.Direct.EvenTableLetters
open scoped Matrix Kronecker

section Words

variable {n : ℕ} {dim : Fin n → ℕ} {X : Type} [Fintype X] [DecidableEq X]

/-- **The passage through a word of one letter has self-adjoint blocks** when the passage through the letter does. -/
theorem passageBlock_wordC_single_conjTranspose (c : ∀ j, Matrix (Fin (dim j) × X) (X × Fin (dim j)) ℂ)
    (hc : ∀ j l' l, (passageBlock (c j) l' l)ᴴ = passageBlock (c j) l' l) (a : Fin n) (l' l : X) :
    (passageBlock (wordC c [a]) l' l)ᴴ = passageBlock (wordC c [a]) l' l := by
  rw [passageBlock_wordC_single, Matrix.conjTranspose_kronecker, hc, Matrix.conjTranspose_one]

end Words

section Datum

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e names dimOf)

/-- **A coupon from two letters to one letter whose words are those of a natural coupon exchanged, with the
conjugate entries read across, is natural for every code**: its matrix is the adjoint of the matrix of the
natural coupon. -/
theorem codeNatural_adjoint_one_two {k k' : Fin C.coupons} {a a' b' : Letter}
    (hk : C.couponWords k = ([a], [a', b'])) (hk' : C.couponWords k' = ([a', b'], [a]))
    (ht : ∀ o i, e (C.couponTable k' o i) = star (e (C.couponTable k i o))) (h : C.CodeNatural k) :
    C.CodeNatural k' := by
  intro s
  have hs := h s
  unfold SymPlGH.Record.Direct.EvenDatumCore.couponMatrixC at hs ⊢
  rw [hk] at hs
  rw [hk']
  have hA := wordIntertwines_conjTranspose
    (fun l' l => passageBlock_wordC_single_conjTranspose _ (fun j => passageBlock_letter_conjTranspose C s j) _ l' l)
    (fun l' l => passageBlock_wordC_pair_conjTranspose _ (fun j => passageBlock_letter_conjTranspose C s j) _ _ l' l)
    hs
  have hm : (fun o i => e (C.couponTable k' (idxList C.dim [C.lo a] o)
        (idxList C.dim [C.lo a', C.lo b'] i)) : Matrix (WordIdx C.dim [C.lo a])
          (WordIdx C.dim [C.lo a', C.lo b']) ℂ) =
      (fun o i => e (C.couponTable k (idxList C.dim [C.lo a', C.lo b'] o) (idxList C.dim [C.lo a] i)) :
        Matrix (WordIdx C.dim [C.lo a', C.lo b']) (WordIdx C.dim [C.lo a]) ℂ)ᴴ := by
    funext o i
    exact ht _ _
  have key : WordIntertwines (wordC (fun j => (C.letterCarrier j).pass s) [C.lo a', C.lo b'])
      (wordC (fun j => (C.letterCarrier j).pass s) [C.lo a])
      (fun o i => e (C.couponTable k' (idxList C.dim [C.lo a] o) (idxList C.dim [C.lo a', C.lo b'] i)) :
        Matrix (WordIdx C.dim [C.lo a]) (WordIdx C.dim [C.lo a', C.lo b']) ℂ) := by
    rw [hm]
    exact hA
  exact key

end Datum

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

/-- **The words of a typed adjoint of the closure of a current**: the two rails of the strand and the dual current at
the right lift. -/
theorem plusTD_tabCloseAdj_words (s : Bool) (M : TableBank DL DR s) {l : ℕ}
    (h : PlusKey.tab l [((routeLetters X).bankN s M, true)] [colourAt X R s true, colourAt X R s false] true ∈
      plusKeysAt X R ex) (ρ : Equiv.Perm (ClassVariant D DL DR C)) :
    (plusTD X R ex).couponWords ((plusTypedCouponsOf X R ex).num
      (.inl (plusKeyIdx X R ex (.tab l [((routeLetters X).bankN s M, true)]
        [colourAt X R s true, colourAt X R s false] true) h, ρ))) =
      ([typedLetter 𝐬 ((routeTable X R).L.strand s, true) ρ, typedLetter 𝐬 ((routeTable X R).L.strand s, false) ρ],
        [typedLetter 𝐬 ((routeLetters X).bankN s M, true) ρ]) := by
  have hNo : (routeLetters X).bankN s M ∈ (routeLetters X).oldLetters := (routeLetters X).bankKey_mem s M
  have hNn : (routeLetters X).bankN s M ∈ (routeKeyData X R).names := routeNames_old X R _ hNo
  have h1 := tablePerm_colourAt X R s true
  have h0 := tablePerm_colourAt X R s false
  have hN := tablePerm_bankN_true X s M
  have hc1 := canonLetter_of_mem X R (y := colourAt X R s true) (routeStrand_names X R s).1
  have hc0 := canonLetter_of_mem X R (y := colourAt X R s false) (routeStrand_names X R s).1
  have hcN := canonLetter_of_mem X R (y := ((routeLetters X).bankN s M, true)) hNn
  rw [((plusTypedCouponsOf X R ex).num_spec _).1]
  simp only [typedCouponWords, plusKeyIdx_words, plusWords, ↓reduceIte, List.map_cons,
    List.map_nil, LiftedCodes.walk, typedWord]
  rw [hcN, hc1, hc0, hN, h1, h0]
  simp only [mul_one, inv_one, one_mul]
  rfl

/-- **The adjoint of the closure of a current is natural for every code of the typed datum**:
its matrix is the adjoint of that of the closure. -/
theorem plusTD_codeNatural_tabCloseAdj (s : Bool) (M : TableBank DL DR s) {l : ℕ}
    (h : PlusKey.tab l [((routeLetters X).bankN s M, true)] [colourAt X R s true, colourAt X R s false] false ∈
      plusKeysAt X R ex)
    (h' : PlusKey.tab l [((routeLetters X).bankN s M, true)] [colourAt X R s true, colourAt X R s false] true ∈
      plusKeysAt X R ex) (κ : (routeLetters X).K.K)
    (hG : ∀ y₁ y₂ z (h₁ : y₁ < q) (h₂ : y₂ < q), z < (routeLetters X).dim ((routeLetters X).bankN s M) →
      (routeTable X R).alphabet.coupon l [((routeLetters X).bankN s M, true)]
        [colourAt X R s true, colourAt X R s false] [y₁, y₂] [z] =
        κ * star ((routeLetters X).bankCoord s M z ⟨y₂, h₂⟩ ⟨y₁, h₁⟩))
    (ρ : Equiv.Perm (ClassVariant D DL DR C)) :
    (plusTD X R ex).CodeNatural ((plusTypedCouponsOf X R ex).num
      (.inl (plusKeyIdx X R ex (.tab l [((routeLetters X).bankN s M, true)]
        [colourAt X R s true, colourAt X R s false] true) h', ρ))) := by
  refine codeNatural_adjoint_one_two (plusTD X R ex) (plusTD_tabClose_words X R ex s M h ρ)
    (plusTD_tabCloseAdj_words X R ex s M h' ρ) (fun o i => ?_)
    (plusTD_codeNatural_tabClose X R ex s M h κ hG ρ)
  rw [plusTD_cross_table, plusTD_cross_table, plusKeyIdx_table, plusKeyIdx_table, ← (routeLetters X).star_emb]
  rfl

/-- **The adjoint of the closure of a current is untwisted**: the colours and the dual current have
permutation one. -/
theorem plusUntwisted_tabCloseAdj (s : Bool) (M : TableBank DL DR s) {l : ℕ}
    (h : PlusKey.tab l [((routeLetters X).bankN s M, true)] [colourAt X R s true, colourAt X R s false] true ∈
      plusKeysAt X R ex) :
    RouteUntwisted (plusTD X R ex) (plusCore X R ex) 𝐟 𝐜 (routePerm X)
      (keyCoupon X R ex (.tab l [((routeLetters X).bankN s M, true)]
        [colourAt X R s true, colourAt X R s false] true) h) := by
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
      [colourAt X R s true, colourAt X R s false] true) =
      ([colourAt X R s true, colourAt X R s false], [((routeLetters X).bankN s M, true)]) := rfl
  rw [hw]
  simp only [List.map_cons, List.map_nil, wordPerm] at hσN h1 h0 ⊢
  rw [hσN, h1, h0]
  simp

attribute [local irreducible] plusCore plusTD in
/-- **The adjoint of the closure of a current with the entries of a chart at a scale is natural at the typed datum at
every lift**. -/
theorem plusTabCloseAdj_liftNatural (s : Bool) (M : TableBank DL DR s) {l : ℕ}
    (h : PlusKey.tab l [((routeLetters X).bankN s M, true)] [colourAt X R s true, colourAt X R s false] false ∈
      plusKeysAt X R ex)
    (h' : PlusKey.tab l [((routeLetters X).bankN s M, true)] [colourAt X R s true, colourAt X R s false] true ∈
      plusKeysAt X R ex) (κ : (routeLetters X).K.K)
    (hG : ∀ y₁ y₂ z (h₁ : y₁ < q) (h₂ : y₂ < q), z < (routeLetters X).dim ((routeLetters X).bankN s M) →
      (routeTable X R).alphabet.coupon l [((routeLetters X).bankN s M, true)]
        [colourAt X R s true, colourAt X R s false] [y₁, y₂] [z] =
        κ * star ((routeLetters X).bankCoord s M z ⟨y₂, h₂⟩ ⟨y₁, h₁⟩)) :
    (𝐋𝐍) (keyCoupon X R ex (.tab l [((routeLetters X).bankN s M, true)]
        [colourAt X R s true, colourAt X R s false] true) h') := by
  refine (routeLiftNatural_iff_naturalCoupon (plusTypedImage X R ex) (plusTwist_unit X R ex) _
    (plusUntwisted_tabCloseAdj X R ex s M h')).mpr fun ρ => ?_
  change (plusTDatum X R ex).NaturalCoupon (plusTD_laws X R ex) (routeTypedCoupon (plusTypedCouponsOf X R ex) ρ
    ((plusCore X R ex).tableCoupon 𝐟 𝐜 (plusKeyIdx X R ex _ h')))
  rw [routeTypedCoupon_table]
  exact (plusTD X R ex).naturalCoupon_tableCoupon (plusTD_rangeSection X R ex) (plusTD_laws X R ex) _
    (plusTD_codeNatural_tabCloseAdj X R ex s M h h' κ hG ρ)

end Typing

section Kit

variable (B : KitBlocks X) (V : KitBanks B)

set_option hygiene false in
local notation "𝐋𝐍𝐤" => RouteLiftNat (plusCore X (routeTyping X) (kitExtra X B V))
  (plusTD X (routeTyping X) (kitExtra X B V)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusTD_laws X (routeTyping X) (kitExtra X B V))
  (plusTwist X (routeTyping X) (kitExtra X B V))

/-- **The adjoint of the closure of the orthonormal chart of the vacuum of a bank wire is natural at the typed datum
at every lift**, when the closure itself is in the catalogue. -/
theorem plusClosureAdj_liftNatural (s : Bool) {b : ℕ} (hb : b ∈ V.banks s)
    (h : closureKey X B V s b false ∈ plusKeysAt X (routeTyping X) (kitExtra X B V))
    (h' : closureKey X B V s b true ∈ plusKeysAt X (routeTyping X) (kitExtra X B V)) :
    (𝐋𝐍𝐤) (keyCoupon X (routeTyping X) (kitExtra X B V) (closureKey X B V s b true) h') := by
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
  have key : ∀ adj, closureKey X B V s b adj = .tab ((routeTable X (routeTyping X)).islandLabel
      (.cl ((routeTable X (routeTyping X)).L.strand s) 0 (EvenTableInputs.labelNumber
        (.chart s M : TableLabel (TableBank DL DR) (NormalState D period) (SeedCat D period)))))
      [((routeLetters X).bankN s M, true)]
      [colourAt X (routeTyping X) s true, colourAt X (routeTyping X) s false] adj := by
    intro adj
    unfold closureKey
    rw [hw, hch]
  have h0 := key false ▸ h
  have h1 := key true ▸ h'
  have e : keyCoupon X (routeTyping X) (kitExtra X B V) (closureKey X B V s b true) h' =
      keyCoupon X (routeTyping X) (kitExtra X B V) _ h1 := by
    congr 1
    exact key true
  rw [e]
  refine plusTabCloseAdj_liftNatural X (routeTyping X) (kitExtra X B V) s M h0 h1 1 fun y₁ y₂ z h₁ h₂ _ => ?_
  rw [one_mul]
  exact routeClosureChart_entry X (routeTyping X) s M z y₁ y₂ h₁ h₂

/-- **The adjoint of the inclusion of a bank wire in its own orientation is natural at the typed datum at every lift**, where the inclusion is in the catalogue. -/
theorem plusInclusionAdj_liftNatural (s : Bool) (b : ℕ)
    {k₀ : Fin (plusRD X (routeTyping X) (kitExtra X B V)).signature.coupons}
    (h₀ : (plusCatalogue X B V).inclusion s (b, false) = some k₀)
    {k : Fin (plusRD X (routeTyping X) (kitExtra X B V)).signature.coupons}
    (h : (plusCatalogue X B V).inclusionAdj s (b, false) = some k) : (𝐋𝐍𝐤) k := by
  have g0 : (if b ∈ V.banks s then keyAt X (routeTyping X) (kitExtra X B V) (closureKey X B V s b false)
      (flatLetter B.wl (b, false)) [colourAt X (routeTyping X) s true, kitColour X s] else none) = some k₀ := h₀
  have g1 : (if b ∈ V.banks s then keyAt X (routeTyping X) (kitExtra X B V) (closureKey X B V s b true)
      [colourAt X (routeTyping X) s true, kitColour X s] (flatLetter B.wl (b, false)) else none) = some k := h
  by_cases hb : b ∈ V.banks s
  · simp only [hb, ↓reduceIte] at g0 g1
    unfold keyAt at g0 g1
    split_ifs at g0 with hk0
    split_ifs at g1 with hk1
    obtain rfl := Option.some.inj g1
    exact plusClosureAdj_liftNatural X B V s hb hk0.1 hk1.1
  · simp only [hb, ↓reduceIte] at g1
    cases g1

set_option hygiene false in
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
local notation "𝐜" => starRingEnd (routeLetters X).K.K

/-- **The coupon of the adjoint of the inclusion of a bank wire has the zero term at every label but `1`**, at every
lift of the typed datum of `D⁺`, with the twisted resolutions. -/
theorem plusInclusionAdj_liftTerm_eq_zero (s : Bool) (b : ℕ)
    {k₀ : Fin (plusRD X (routeTyping X) (kitExtra X B V)).signature.coupons}
    (h₀ : (plusCatalogue X B V).inclusion s (b, false) = some k₀)
    {k : Fin (plusRD X (routeTyping X) (kitExtra X B V)).signature.coupons}
    (h : (plusCatalogue X B V).inclusionAdj s (b, false) = some k)
    (readers : Fin (plusRD X (routeTyping X) (kitExtra X B V)).letters → ℕ)
    (Θ : Equiv.Perm (ClassVariant D DL DR C) → ∀ a, Fin (readers a) →
      Matrix ((plusTDatum X (routeTyping X) (kitExtra X B V)).Reg ×
        WordIdx (routeLifted (plusTD X (routeTyping X) (kitExtra X B V)) 𝐟 𝐜 (routePerm X)).dim [a])
        ((plusTDatum X (routeTyping X) (kitExtra X B V)).Reg ×
        WordIdx (routeLifted (plusTD X (routeTyping X) (kitExtra X B V)) 𝐟 𝐜 (routePerm X)).dim [a])
        (routeLetters X).K.K)
    (ρ : Equiv.Perm (ClassVariant D DL DR C)) (g : (plusTDatum X (routeTyping X) (kitExtra X B V)).Perms)
    (hg : g ≠ 1) :
    Expr.liftTerm ((plusTDatum X (routeTyping X) (kitExtra X B V)).regAlgebra
        (plusTD_laws X (routeTyping X) (kitExtra X B V)))
      (routeLifted (plusTD X (routeTyping X) (kitExtra X B V)) 𝐟 𝐜 (routePerm X)).dim
      (routeLifted (plusTD X (routeTyping X) (kitExtra X B V)) 𝐟 𝐜 (routePerm X)).σ
      ((routeLifted (plusTD X (routeTyping X) (kitExtra X B V)) 𝐟 𝐜 (routePerm X)).passage
        (plusTD_laws X (routeTyping X) (kitExtra X B V)))
      (routeMat (plusCore X (routeTyping X) (kitExtra X B V)) 𝐟 𝐜)
      (twistedResolution (plusTDatum X (routeTyping X) (kitExtra X B V))
        (plusTwist X (routeTyping X) (kitExtra X B V))) readers Θ ρ (Expr.coupon k) g = 0 :=
  liftTerm_coupon_eq_zero_of_liftNatural (plusTD_laws X (routeTyping X) (kitExtra X B V)) _ _ _ _
    (plusTwist X (routeTyping X) (kitExtra X B V)) readers Θ
    (fun t => (plusTwist_laws X (routeTyping X) (kitExtra X B V)).mul_adj t) ρ k
    (plusInclusionAdj_liftNatural X B V s b h₀ h ρ) g hg

end Kit

end SymPlGH.Paper.Section14Record
