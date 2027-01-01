module

public import SymPlGH.Paper.Section14RecordPlusDatumCatalogue
public import SymPlGH.Paper.Section14RecordPlusValueDatum

/-!
# The local tensors of the expansion read in `ℂ`

The coupons of the datum of the expansion, read in `ℂ` on strings of letters of the table (`couponVal`), are the
tensors they are named by (Section 14.10, 'The expansion of the closed diagram'):

* a coupon of the route catalogue, or an added coupon, has the entries of its key read through the complex embedding
  of the field of the letters (`oldAt_mapRep`, `keyAt_mapRep`);
* the equality tensor of the colour of a side with three legs is COPY (`reading_eqDup`);
* a listed readout is the decoder of the table on the string of its wire type and the colour wire, read from the colour
  wire to the string (`reading_readoutF`).

`catalogueDims` gives the dimensions of the letters of the catalogue (those of the table), the letters of the spelled
wire types, and the genuine cups and pairings of the expansion read in `ℂ`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit

/-! ## Readings of a plane expression -/

/-- **A plane expression with the entries `G` reads as `G`** on valid index lists of words that fit its letters. -/
theorem datumFun_eq_of_mapRep {n : ℕ} {S : CouponSignature n} {K₀ : Type} [CommRing K₀] {dim : Fin n → ℕ}
    {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) K₀} {lo : Letter → Fin n} {D : ℕ → ℕ}
    {u v : List (Fin n)} (e : OExpr S u v) {U V : Word} (hu : u = U.map lo) (hv : v = V.map lo)
    (hfU : Fits dim lo D U) (hfV : Fits dim lo D V) {G : List ℕ → List ℕ → K₀} (hG : MapRep dim mat e G)
    (o i : List ℕ) (ho : Valid D V o) (hi : Valid D U i) : datumFun dim mat e o i = G o i := by
  subst hu hv
  obtain ⟨y, rfl⟩ := exists_idxList V hfV o ho
  obtain ⟨x, rfl⟩ := exists_idxList U hfU i hi
  rw [← hG y x]
  exact (mapRep_datumFun dim mat e y x).symm

/-- **The genuine cups and pairings read in `ℂ`.** -/
theorem genuineTurns_matC (P : PlusData) {D : ℕ → ℕ} (h : GenuineTurns P.R.letterDim P.R.signatureMat P.X D) :
    GenuineTurns P.R.letterDim P.matC P.X D where
  cup W hW := by
    obtain ⟨e, he, hm⟩ := h.cup W hW
    refine ⟨e, he, fun y x => ?_⟩
    rw [value_matC, Matrix.map_apply, hm]
    unfold cupRep
    split_ifs <;> simp
  cap W hW := by
    obtain ⟨e, he, hm⟩ := h.cap W hW
    refine ⟨e, he, fun y x => ?_⟩
    rw [value_matC, Matrix.map_apply, hm]
    unfold capRep
    split_ifs <;> simp

/-- **A coupon with the entries `G` has the entries `ι ∘ G` read in `ℂ`.** -/
theorem mapRep_coupon_matC (P : PlusData) (k : Fin P.R.signature.coupons) {G : List ℕ → List ℕ → P.L.K}
    (h : MapRep P.R.letterDim P.R.signatureMat (SymPlGH.Evaluation.Odd.Record.Expr.coupon k) G) :
    MapRep P.R.letterDim P.matC (SymPlGH.Evaluation.Odd.Record.Expr.coupon k) (fun o i => P.ι (G o i)) :=
  fun y x => by
    show P.ι (P.R.signatureMat k y x) = P.ι (G _ _)
    rw [← h y x]
    rfl

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

/-! ## The coupons of the datum -/

/-- **A coupon of the route catalogue has the entries of its key**, read in `ℂ`. -/
theorem oldAt_mapRep {key : CouponKey} {u v : Word} {k : Fin (plusRD X R ex).signature.coupons}
    (h : oldAt X R ex key u v = some k) :
    MapRep (plusDataAt X R ex).R.letterDim (plusDataAt X R ex).matC (SymPlGH.Evaluation.Odd.Record.Expr.coupon k)
      (fun o i => (routeLetters X).K.complexEmbedding ((routeKeyData X R).table (T := routeTable X R) key o i)) := by
  unfold oldAt at h
  split_ifs at h with hk
  obtain rfl := Option.some.inj h
  have hm := (plusCore X R ex).mapRep_tableCoupon (conj := starRingEnd (routeLetters X).K.K) (RingHom.id _)
    (fun _ => rfl) (plusCore_rangeSection X R ex) (plusOldIdx X R ex ((routeCouponsAt X R).idx key hk.1))
  have ht : (plusCore X R ex).couponTable (plusOldIdx X R ex ((routeCouponsAt X R).idx key hk.1)) =
      (routeKeyData X R).table (T := routeTable X R) key :=
    (EvenDatumCore'.oldIdx_table _ _ _ _ _).trans ((routeCouponsAt X R).idx_table key hk.1)
  rw [ht] at hm
  exact mapRep_coupon_matC (plusDataAt X R ex) _ hm

/-- **An added coupon has the entries of its key**, read in `ℂ`. -/
theorem keyAt_mapRep {key : PlusKey} {u v : Word} {k : Fin (plusRD X R ex).signature.coupons}
    (h : keyAt X R ex key u v = some k) :
    MapRep (plusDataAt X R ex).R.letterDim (plusDataAt X R ex).matC (SymPlGH.Evaluation.Odd.Record.Expr.coupon k)
      (fun o i => (routeLetters X).K.complexEmbedding (plusTable (routeTable X R) (routeKeyData X R) key o i)) := by
  unfold keyAt at h
  split_ifs at h with hk
  obtain rfl := Option.some.inj h
  have hm := (plusCore X R ex).mapRep_tableCoupon (conj := starRingEnd (routeLetters X).K.K) (RingHom.id _)
    (fun _ => rfl) (plusCore_rangeSection X R ex) (plusKeyIdx X R ex key hk.1)
  rw [plusKeyIdx_table] at hm
  exact mapRep_coupon_matC (plusDataAt X R ex) _ hm

/-- **The letters of the names fit the dimensions of the table.** -/
theorem plus_fits {W : Word} (hW : ∀ a ∈ W, a.1 ∈ (routeKeyData X R).names) :
    Fits (plusDataAt X R ex).R.letterDim (plusDataAt X R ex).X.letterOf (routeTable X R).alphabet.dim W :=
  fun a ha => plus_letterDim_lo X R ex (hW a ha)

/-! ## The readings at the kit -/

section Kit

variable (B : KitBlocks X) (V : KitBanks B)

local notation "𝕋" => routeTable X (routeTyping X)
local notation "κR" => routeKeyData X (routeTyping X)

theorem plusCatalogue_eqDup_eq (s : Bool) : (plusCatalogue X B V).eqDup s =
    oldAt X (routeTyping X) (kitExtra X B V) (.dup (kitColour X s) (kitColour X s)) [kitColour X s]
      [kitColour X s, kitColour X s] := rfl

theorem plusCatalogue_wl_eq (a : Letter) : (plusCatalogue X B V).wl a = flatLetter B.wl a := rfl

theorem plusCatalogue_letters_eq : (plusCatalogue X B V).letters = nameLetters (κR).names := rfl

theorem kitColour_name (s : Bool) : (kitColour X s).1 ∈ (κR).names := by
  obtain ⟨hL, hR, -⟩ := routeNames_phys X (routeTyping X)
  cases s <;> assumption

/-- **The equality tensor of the colour of a side with three legs is COPY.** -/
theorem reading_eqDup (s : Bool) {k : Fin (plusRD X (routeTyping X) (kitExtra X B V)).signature.coupons}
    (h : oldAt X (routeTyping X) (kitExtra X B V) (.dup (kitColour X s) (kitColour X s)) [kitColour X s]
      [kitColour X s, kitColour X s] = some k) :
    NVal.EqOn (𝕋).alphabet.dim (couponVal (P := plusDataAt X (routeTyping X) (kitExtra X B V)) k [kitColour X s]
      [kitColour X s, kitColour X s])
      ⟨[kitColour X s], [kitColour X s, kitColour X s], fun o i => if o = i ++ i then 1 else 0⟩ := by
  have hw := oldAt_words X (routeTyping X) (kitExtra X B V) h
  have hm := oldAt_mapRep X (routeTyping X) (kitExtra X B V) h
  have hn := kitColour_name X s
  have h1 : ∀ a ∈ [kitColour X s], a.1 ∈ (κR).names := fun a ha => by
    rw [List.mem_singleton.mp ha]; exact hn
  have h2 : ∀ a ∈ [kitColour X s, kitColour X s], a.1 ∈ (κR).names := fun a ha => by
    rcases List.mem_pair.mp ha with rfl | rfl <;> exact hn
  refine ⟨rfl, rfl, fun o i ho hi => ?_⟩
  have e1 := datumFun_eq_of_mapRep (lo := plusLo X (routeTyping X) (kitExtra X B V)) (D := (𝕋).alphabet.dim) _ hw.1 hw.2
    (plus_fits X (routeTyping X) (kitExtra X B V) h1) (plus_fits X (routeTyping X) (kitExtra X B V) h2) hm o i ho hi
  simp only [couponVal]
  erw [e1]
  show (routeLetters X).K.complexEmbedding (if o = i ++ i then 1 else 0) = _
  split_ifs <;> simp

set_option maxHeartbeats 1600000 in
/-- **A listed readout is the decoder of the table read from the colour wire to its string**: from the colour wire
`A` of the side to the string `W` of its wire type, the entry at `(o, i)` is the decoder on `W A` at `o` followed by
`i`. -/
theorem reading_readoutF (s : Bool) (d : ℕ)
    {k : Fin (plusRD X (routeTyping X) (kitExtra X B V)).signature.coupons}
    (h : (plusCatalogue X B V).readout s d = some k) :
    NVal.EqOn (𝕋).alphabet.dim (couponVal (P := plusDataAt X (routeTyping X) (kitExtra X B V)) k [kitColour X s]
      (flatLetter B.wl (B.block s d, false)))
      ⟨[kitColour X s], flatLetter B.wl (B.block s d, false), fun o i =>
        (routeLetters X).K.complexEmbedding ((𝕋).alphabet.coupon (B.label s d) []
          (B.wl (B.block s d) ++ [kitColour X s]) (o ++ i) [])⟩ := by
  have h' : keyAt X (routeTyping X) (kitExtra X B V) (readoutKey X B s d) [kitColour X s]
      (flatLetter B.wl (B.block s d, false)) = some k := h
  have hw := keyAt_words X (routeTyping X) (kitExtra X B V) h'
  have hm := keyAt_mapRep X (routeTyping X) (kitExtra X B V) h'
  have hn := kitColour_name X s
  have h1 : ∀ a ∈ [kitColour X s], a.1 ∈ (κR).names := fun a ha => by
    rw [List.mem_singleton.mp ha]; exact hn
  have h2 : ∀ a ∈ flatLetter B.wl (B.block s d, false), a.1 ∈ (κR).names := fun a ha =>
    routeNames_old X (routeTyping X) _ (flatLetter_old X B _ a ha)
  refine ⟨rfl, rfl, fun o i ho hi => ?_⟩
  have e1 := datumFun_eq_of_mapRep (lo := plusLo X (routeTyping X) (kitExtra X B V)) (D := (𝕋).alphabet.dim) _
    hw.1 hw.2 (plus_fits X (routeTyping X) (kitExtra X B V) h1) (plus_fits X (routeTyping X) (kitExtra X B V) h2)
    hm o i ho hi
  simp only [couponVal]
  erw [e1]
  rfl

/-- **The equality tensor of the colour of a side with two legs** on `A^∨ A`: the identity pairing. -/
theorem reading_eqTwo (s : Bool) {k : Fin (plusRD X (routeTyping X) (kitExtra X B V)).signature.coupons}
    (h : keyAt X (routeTyping X) (kitExtra X B V) (.eqCap (kitColour X s))
      [colourAt X (routeTyping X) s true, kitColour X s] [] = some k) :
    NVal.EqOn (𝕋).alphabet.dim (couponVal (P := plusDataAt X (routeTyping X) (kitExtra X B V)) k
      [colourAt X (routeTyping X) s true, kitColour X s] [])
      ⟨[colourAt X (routeTyping X) s true, kitColour X s], [], fun o i =>
        if o = [] ∧ i.headD 0 = i.getD 1 0 then 1 else 0⟩ := by
  have hw := keyAt_words X (routeTyping X) (kitExtra X B V) h
  have hm := keyAt_mapRep X (routeTyping X) (kitExtra X B V) h
  have hn := kitColour_name X s
  have h1 : ∀ a ∈ [colourAt X (routeTyping X) s true, kitColour X s], a.1 ∈ (κR).names := fun a ha => by
    rcases List.mem_pair.mp ha with rfl | rfl <;> exact hn
  refine ⟨rfl, rfl, fun o i ho hi => ?_⟩
  have e1 := datumFun_eq_of_mapRep (lo := plusLo X (routeTyping X) (kitExtra X B V)) (D := (𝕋).alphabet.dim) _
    hw.1 hw.2 (plus_fits X (routeTyping X) (kitExtra X B V) h1)
    (plus_fits X (routeTyping X) (kitExtra X B V) (W := []) (fun a ha => absurd ha List.not_mem_nil)) hm o i ho hi
  simp only [couponVal]
  erw [e1]
  show (routeLetters X).K.complexEmbedding (if o = [] ∧ i.headD 0 = i.getD 1 0 then 1 else 0) = _
  split_ifs <;> simp

set_option maxHeartbeats 1600000 in
/-- **The inclusion of a bank wire is the closure of the chart of its vacuum**: from the string of the bank wire, at
the dual current, to the two legs `[A^∨, A]` of the colour wire, the entry at `(o, i)` is the
entry of the closure. -/
theorem reading_inclusion (s : Bool) (b : ℕ)
    {k : Fin (plusRD X (routeTyping X) (kitExtra X B V)).signature.coupons}
    (h : (plusCatalogue X B V).inclusion s (b, false) = some k) :
    NVal.EqOn (𝕋).alphabet.dim (couponVal (P := plusDataAt X (routeTyping X) (kitExtra X B V)) k
      (flatLetter B.wl (b, false)) [colourAt X (routeTyping X) s true, kitColour X s])
      ⟨flatLetter B.wl (b, false), [colourAt X (routeTyping X) s true, kitColour X s], fun o i =>
        (routeLetters X).K.complexEmbedding ((𝕋).alphabet.coupon
          ((𝕋).islandLabel (.cl ((𝕋).L.strand s) 0 ((routeIslands X s).chart (V.vacOf b)))) (B.wl b)
          [colourAt X (routeTyping X) s true, colourAt X (routeTyping X) s false] o i)⟩ := by
  have h' : keyAt X (routeTyping X) (kitExtra X B V)
      (closureKey X B V s b false)
      (flatLetter B.wl (b, false)) [colourAt X (routeTyping X) s true, kitColour X s] = some k := by
    have h0 : (if b ∈ V.banks s then keyAt X (routeTyping X) (kitExtra X B V)
      (if false then closureKeyU X B V s b false else closureKey X B V s b false)
      (flatLetter B.wl (b, false)) [colourAt X (routeTyping X) s true, kitColour X s] else none) = some k := h
    have hb : b ∈ V.banks s := by
      by_contra hb
      simp only [hb, ↓reduceIte, reduceCtorEq] at h0
    simpa [hb] using h0
  have hw := keyAt_words X (routeTyping X) (kitExtra X B V) h'
  have hm := keyAt_mapRep X (routeTyping X) (kitExtra X B V) h'
  have hn := kitColour_name X s
  have h1 : ∀ a ∈ flatLetter B.wl (b, false), a.1 ∈ (κR).names := fun a ha =>
    routeNames_old X (routeTyping X) _ (flatLetter_old X B _ a ha)
  have h2 : ∀ a ∈ [colourAt X (routeTyping X) s true, kitColour X s], a.1 ∈ (κR).names := fun a ha => by
    rcases List.mem_pair.mp ha with rfl | rfl <;> exact hn
  refine ⟨rfl, rfl, fun o i ho hi => ?_⟩
  have e1 := datumFun_eq_of_mapRep (lo := plusLo X (routeTyping X) (kitExtra X B V)) (D := (𝕋).alphabet.dim) _
    hw.1 hw.2 (plus_fits X (routeTyping X) (kitExtra X B V) h1) (plus_fits X (routeTyping X) (kitExtra X B V) h2)
    hm o i ho hi
  simp only [couponVal]
  erw [e1]
  rfl

set_option maxHeartbeats 1600000 in
/-- **The adjoint of the inclusion of a bank wire is the adjoint of the closure of the chart of its vacuum**: from
`[A^∨, A]` to the string of the bank wire, at the dual current, the entry at `(o, i)` is the
conjugate of the entry of the closure at `(i, o)`. -/
theorem reading_inclusionAdj (s : Bool) (b : ℕ)
    {k : Fin (plusRD X (routeTyping X) (kitExtra X B V)).signature.coupons}
    (h : (plusCatalogue X B V).inclusionAdj s (b, false) = some k) :
    NVal.EqOn (𝕋).alphabet.dim (couponVal (P := plusDataAt X (routeTyping X) (kitExtra X B V)) k
      [colourAt X (routeTyping X) s true, kitColour X s] (flatLetter B.wl (b, false)))
      ⟨[colourAt X (routeTyping X) s true, kitColour X s], flatLetter B.wl (b, false), fun o i =>
        starRingEnd ℂ ((routeLetters X).K.complexEmbedding ((𝕋).alphabet.coupon
          ((𝕋).islandLabel (.cl ((𝕋).L.strand s) 0 ((routeIslands X s).chart (V.vacOf b)))) (B.wl b)
          [colourAt X (routeTyping X) s true, colourAt X (routeTyping X) s false] i o))⟩ := by
  have h' : keyAt X (routeTyping X) (kitExtra X B V)
      (closureKey X B V s b true)
      [colourAt X (routeTyping X) s true, kitColour X s] (flatLetter B.wl (b, false)) = some k := by
    have h0 : (if b ∈ V.banks s then keyAt X (routeTyping X) (kitExtra X B V)
      (if false then closureKeyU X B V s b true else closureKey X B V s b true)
      [colourAt X (routeTyping X) s true, kitColour X s] (flatLetter B.wl (b, false)) else none) = some k := h
    have hb : b ∈ V.banks s := by
      by_contra hb
      simp only [hb, ↓reduceIte, reduceCtorEq] at h0
    simpa [hb] using h0
  have hw := keyAt_words X (routeTyping X) (kitExtra X B V) h'
  have hm := keyAt_mapRep X (routeTyping X) (kitExtra X B V) h'
  have hn := kitColour_name X s
  have h1 : ∀ a ∈ [colourAt X (routeTyping X) s true, kitColour X s], a.1 ∈ (κR).names := fun a ha => by
    rcases List.mem_pair.mp ha with rfl | rfl <;> exact hn
  have h2 : ∀ a ∈ flatLetter B.wl (b, false), a.1 ∈ (κR).names := fun a ha =>
    routeNames_old X (routeTyping X) _ (flatLetter_old X B _ a ha)
  refine ⟨rfl, rfl, fun o i ho hi => ?_⟩
  have e1 := datumFun_eq_of_mapRep (lo := plusLo X (routeTyping X) (kitExtra X B V)) (D := (𝕋).alphabet.dim) _
    hw.1 hw.2 (plus_fits X (routeTyping X) (kitExtra X B V) h1) (plus_fits X (routeTyping X) (kitExtra X B V) h2)
    hm o i ho hi
  simp only [couponVal]
  erw [e1]
  show (routeLetters X).K.complexEmbedding (star _) = _
  rw [(routeLetters X).star_emb]
  rfl

/-- **The dimensions of the catalogue**: the letters of the catalogue and their duals have the dimensions of the
table, the spelled wire types are words of letters of the catalogue, and the cups and pairings of the expansion are
genuine, read in `ℂ`. -/
theorem catalogueDims :
    (∀ a ∈ nameLetters (κR).names,
      (plusDataAt X (routeTyping X) (kitExtra X B V)).R.letterDim
          ((plusDataAt X (routeTyping X) (kitExtra X B V)).X.letterOf a) = (𝕋).alphabet.dim a.1 ∧
        (plusDataAt X (routeTyping X) (kitExtra X B V)).R.letterDim
          ((plusDataAt X (routeTyping X) (kitExtra X B V)).X.letterOf (a.1, !a.2)) = (𝕋).alphabet.dim a.1) ∧
    (∀ a, ∀ x ∈ flatLetter B.wl a, x ∈ nameLetters (κR).names) ∧
    GenuineTurns (plusDataAt X (routeTyping X) (kitExtra X B V)).R.letterDim
      (plusDataAt X (routeTyping X) (kitExtra X B V)).matC (plusDataAt X (routeTyping X) (kitExtra X B V)).X
      (𝕋).alphabet.dim := by
  refine ⟨fun a ha => ?_, fun a x hx => ?_, ?_⟩
  · have hn : a.1 ∈ (κR).names := mem_nameLetters.mp ha
    exact ⟨plus_letterDim_lo X (routeTyping X) (kitExtra X B V) hn,
      plus_letterDim_lo X (routeTyping X) (kitExtra X B V) (a := (a.1, !a.2)) hn⟩
  · exact mem_nameLetters.mpr (routeNames_old X (routeTyping X) _ (flatLetter_old X B a x hx))
  · exact genuineTurns_matC (plusDataAt X (routeTyping X) (kitExtra X B V))
      (genuineTurns_datumExpansionAt (plusLo X (routeTyping X) (kitExtra X B V))
        ((plusCore X (routeTyping X) (kitExtra X B V)).lo_dual_datum (f := rangeSection (routeLetters X).K)
          (conj := starRingEnd (routeLetters X).K.K)) (fun _ => false)
        (plusTableT X (routeTyping X) (kitExtra X B V))
        ((plusCore X (routeTyping X) (kitExtra X B V)).cupsGenuine (plusCore_rangeSection X (routeTyping X) _))
        ((plusCore X (routeTyping X) (kitExtra X B V)).capsGenuine (plusCore_rangeSection X (routeTyping X) _))
        (𝕋).alphabet.dim)

end Kit

end SymPlGH.Paper.Section14Record
