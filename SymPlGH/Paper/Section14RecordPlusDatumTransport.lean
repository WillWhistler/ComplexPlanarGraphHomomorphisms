module

public import SymPlGH.Paper.Section14RecordPlusDatumReadings
public import SymPlGH.Paper.Section14RecordPlusValueLaws
public import SymPlGH.Even.Direct.Route.RouteTableReps
public import SymPlGH.Even.Direct.Route.RouteDatumFacts

/-!
# The transports of the expansion have the entries of the transports of the table

At a source ending in a bank current the table of the expansion has the transport entry of the route
(`transTable`): a current passing a word of old letters by the letter transports of the route, read at its new current.
Its entries are the fold of the entries of the letter transports, which is the transport coupon of the table at the word
(`transTable_mapRep`); read in `ℂ`, the transport of the catalogue is that coupon (`reading_transV`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit

/-! ## Transports with given letter entries -/

section Fold

variable {n : ℕ} {S : CouponSignature n} {K₀ : Type} [CommRing K₀] {dim : Fin n → ℕ}
  {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) K₀}
  (lo : Letter → Fin n) (cl : ℕ → Fin n) (tr : Letter → ℕ → ℕ) (tp : Letter → ℕ → Fin S.coupons)
  (tin : ∀ x M, S.input (tp x M) = [lo x, cl M]) (tout : ∀ x M, S.output (tp x M) = [cl (tr x M), lo x])
  (leafE : Letter → ℕ → List ℕ → List ℕ → K₀)

/-- **A letter transport has the entries of its coupon.** -/
theorem mapRep_transportLeaf_of
    (h : ∀ x M, MapRep dim mat (SymPlGH.Evaluation.Odd.Record.Expr.coupon (tp x M)) (leafE x M)) (x : Letter)
    (M : ℕ) : MapRep dim mat (transportLeaf lo cl tr tp tin tout x M) (leafE x M) :=
  (mapRep_castTarget (tout x M) _ _).mpr ((mapRep_castSource (tin x M) _ _).mpr (h x M))

/-- **The transport read has the entries of the fold of its letter entries.** -/
theorem mapRep_transportRead_of
    (h : ∀ x M, MapRep dim mat (SymPlGH.Evaluation.Odd.Record.Expr.coupon (tp x M)) (leafE x M)) (Y : Word)
    (M : ℕ) : MapRep dim mat (transportRead lo cl tr tp tin tout Y M) (transportEntry cl tr dim leafE Y M) :=
  fun y x => (congrFun (congrFun (value_transportRead dim mat Y M) y) x).trans
    (mapRep_transportFold lo cl tr tp tin tout mat leafE (mapRep_transportLeaf_of lo cl tr tp tin tout leafE h) Y M y x)

end Fold

/-- **The entries of a transport depend on the dimensions of its running currents only.** -/
theorem transportEntry_congr {n₁ n₂ : ℕ} {K₀ : Type} [CommRing K₀] (cl₁ : ℕ → Fin n₁) (cl₂ : ℕ → Fin n₂)
    (tr : Letter → ℕ → ℕ) (dim₁ : Fin n₁ → ℕ) (dim₂ : Fin n₂ → ℕ) (leafE : Letter → ℕ → List ℕ → List ℕ → K₀)
    (M : ℕ) : ∀ (Y : Word), (∀ Z : Word, Z <:+ Y → dim₁ (cl₁ (trW tr Z M)) = dim₂ (cl₂ (trW tr Z M))) →
      ∀ o i, transportEntry cl₁ tr dim₁ leafE Y M o i = transportEntry cl₂ tr dim₂ leafE Y M o i
  | [], _, o, i => rfl
  | x :: Z, h, o, i => by
      have hd := h Z (List.suffix_cons x Z)
      have ih := transportEntry_congr cl₁ cl₂ tr dim₁ dim₂ leafE M Z
        (fun Z' hZ' => h Z' (hZ'.trans (List.suffix_cons x Z)))
      rcases o with _ | ⟨c, _ | ⟨a', o'⟩⟩ <;> rcases i with _ | ⟨a, i'⟩ <;> simp only [transportEntry]
      rw [Fin.sum_univ_eq_sum_range (fun m => leafE x (trW tr Z M) [c, a'] [a, m] *
          transportEntry cl₁ tr dim₁ leafE Z M (m :: o') i'),
        Fin.sum_univ_eq_sum_range (fun m => leafE x (trW tr Z M) [c, a'] [a, m] *
          transportEntry cl₂ tr dim₂ leafE Z M (m :: o') i'), hd]
      exact Finset.sum_congr rfl fun m _ => by rw [ih]

/-- **A table value at an entry of the table** is the reading of the entry. -/
theorem tableVal_f_of (P : PlusData) {l : ℕ} {U V : Word} {e : OExpr P.R.signature (U.map P.X.letterOf) (V.map P.X.letterOf)}
    (h : P.X.table l U V = some e) : (tableVal (P := P) l U V).f = datumFun P.R.letterDim P.matC e := by
  simp only [tableVal, h]

/-- **An expression with the entries `G` has the entries `ι ∘ G` read in `ℂ`.** -/
theorem mapRep_matC (P : PlusData) {u v : List (Fin P.R.letters)} {e : OExpr P.R.signature u v}
    {G : List ℕ → List ℕ → P.L.K} (h : MapRep P.R.letterDim P.R.signatureMat e G) :
    MapRep P.R.letterDim P.matC e (fun o i => P.ι (G o i)) :=
  fun y x => by rw [value_matC, Matrix.map_apply, h y x]

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

/-- The letter entries of the route at the transports of the expansion. -/
theorem plus_mapRep_trCoupon (x : Letter) (M : ℕ) :
    MapRep (plusRD X R ex).letterDim (plusRD X R ex).signatureMat
      (SymPlGH.Evaluation.Odd.Record.Expr.coupon (plusTrCoupon X R ex x M))
      (RouteCoupons.leafE (κ := routeKeyData X R) x M) := by
  have hm := (plusCore X R ex).mapRep_tableCoupon (conj := starRingEnd (routeLetters X).K.K) (RingHom.id _)
    (fun _ => rfl) (plusCore_rangeSection X R ex) (plusOldIdxD X R ex ((routeCouponsAt X R).transIdx x M))
  have ht : (plusCore X R ex).couponTable (plusOldIdxD X R ex ((routeCouponsAt X R).transIdx x M)) =
      RouteCoupons.leafE (κ := routeKeyData X R) x M :=
    (EvenDatumCore'.oldIdx_table _ _ _ _ _).trans ((routeCouponsAt X R).transIdx_table x M)
  rw [ht] at hm
  exact hm

/-- A bank current is a name of the route. -/
theorem bank_name {M : ℕ} (hM : M ∈ (routeLetters X).bankLetterList) : M ∈ (routeKeyData X R).names := by
  obtain ⟨s, A, rfl⟩ := (routeLetters X).mem_bankLetterList.mp hM
  exact routeNames_old X R _ ((routeLetters X).bankKey_mem s A)

set_option maxHeartbeats 1600000 in
/-- **A transport entry of the expansion has the entries of the transport coupon of the table** at a word of old
letters and a bank current. -/
theorem transTable_mapRep {u v : Word}
    {e : OExpr (plusRD X R ex).signature (u.map (plusLo X R ex)) (v.map (plusLo X R ex))}
    (he : transTable X R ex u v = some e)
    (hold : ∀ a ∈ u.dropLast, a.1 ∈ (routeTable X R).oldLetters)
    (hcur : ∀ (Y : Word) (N : ℕ), u = Y ++ [(N, false)] → N ∈ (routeLetters X).bankLetterList) :
    MapRep (plusRD X R ex).letterDim (plusRD X R ex).signatureMat e
      ((routeTable X R).alphabet.coupon (routeTable X R).transportLabel u v) := by
  unfold transTable at he
  obtain ⟨Y, N, rfl, rfl, hE⟩ := transportTableAt_shape _ _ _ _ _ _ _ he
  have hY : ∀ a ∈ Y, a.1 ∈ (routeTable X R).oldLetters := fun a ha =>
    hold a (by rw [List.dropLast_concat]; exact ha)
  have hN := hcur Y N rfl
  have hent := routeTransportEntries X R (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) Y N
    hY hN
  have hc := transportEntry_congr (fun M => (routeDatumAt X R).lo (M, false)) (fun M => plusLo X R ex (M, false))
    (routeTr (routeKeyData X R))
    ((routeDatumAt X R).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)).letterDim
    (plusRD X R ex).letterDim (RouteCoupons.leafE (κ := routeKeyData X R)) N Y (fun Z hZ => by
      have hZ' : ∀ a ∈ Z, a.1 ∈ (routeTable X R).oldLetters := fun a ha => hY a (hZ.subset ha)
      have hT := routeTrW X R Z hZ' N hN
      have hb : trW (routeTr (routeKeyData X R)) Z N ∈ (routeKeyData X R).names := bank_name X R (hT.1 ▸ hT.2)
      exact ((routeDatumAt X R).letterDim_lo (a := (_, false)) hb).trans (plus_letterDim_lo X R ex hb).symm)
  have key : ∀ {u' v' : List (Fin (plusRD X R ex).letters)} (hu : u' = Y.map (plusLo X R ex) ++ [plusLo X R ex (N, false)])
      (hv : v' = plusLo X R ex (trW (routeTr (routeKeyData X R)) Y N, false) :: Y.map (plusLo X R ex))
      (e' : OExpr (plusRD X R ex).signature u' v'),
      HEq e' (transportRead (plusLo X R ex) (fun M => plusLo X R ex (M, false)) (routeTr (routeKeyData X R))
        (plusTrCoupon X R ex) (plusTrCoupon_input X R ex) (plusTrCoupon_output X R ex) Y N) →
      MapRep (plusRD X R ex).letterDim (plusRD X R ex).signatureMat e'
        (transportEntry (fun M => plusLo X R ex (M, false)) (routeTr (routeKeyData X R)) (plusRD X R ex).letterDim
          (RouteCoupons.leafE (κ := routeKeyData X R)) Y N) := by
    intro u' v' hu hv e' h'
    subst hu hv
    cases h'
    exact mapRep_transportRead_of (plusLo X R ex) (fun M => plusLo X R ex (M, false)) (routeTr (routeKeyData X R))
      (plusTrCoupon X R ex) (plusTrCoupon_input X R ex) (plusTrCoupon_output X R ex)
      (RouteCoupons.leafE (κ := routeKeyData X R)) (plus_mapRep_trCoupon X R ex) Y N
  intro y x
  rw [hent, hc]
  exact key (by exact List.map_append) rfl e hE y x

/-! ## The transport of the catalogue -/

section Kit

variable (B : KitBlocks X) (V : KitBanks B)

local notation "𝕋" => routeTable X (routeTyping X)
local notation "κR" => routeKeyData X (routeTyping X)

set_option maxHeartbeats 1600000 in
/-- **The transport of the catalogue is the transport coupon of the table** (Section 14.10): past a word `Y` of old
letters, from `Y (M, false)` to `(N, false) Y`, `N` the transported bank current `M`, the entry at `(o, i)` is the
entry of the transport coupon of the table, read in `ℂ`. -/
theorem reading_transV (Y : Word) (M : ℕ) (hY : ∀ a ∈ Y, a.1 ∈ (𝕋).oldLetters)
    (hM : M ∈ (routeLetters X).bankLetterList) :
    NVal.EqOn (𝕋).alphabet.dim ((plusCatalogue X B V).transV Y M)
      ⟨Y ++ [(M, false)], (trW (routeTr κR) Y M, false) :: Y, fun o i =>
        (routeLetters X).K.complexEmbedding
          ((𝕋).alphabet.coupon (𝕋).transportLabel (Y ++ [(M, false)]) ((trW (routeTr κR) Y M, false) :: Y) o i)⟩ := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp
    (plusX_transLabel_some X (routeTyping X) (kitExtra X B V) Y M hY hM)
  have he' : transTable X (routeTyping X) (kitExtra X B V) (Y ++ [(M, false)])
      ((trW (routeTr κR) Y M, false) :: Y) = some e := by
    have h0 : plusTableT X (routeTyping X) (kitExtra X B V) (plusTrLabel X (routeTyping X)) (Y ++ [(M, false)])
        ((trW (routeTr κR) Y M, false) :: Y) = some e := he
    rwa [plusTableT, if_pos rfl, crossTable_transport X (routeTyping X) (kitExtra X B V) Y M hM,
      Option.orElse_none] at h0
  have hold : ∀ a ∈ (Y ++ [(M, false)]).dropLast, a.1 ∈ (𝕋).oldLetters := by
    rw [List.dropLast_concat]; exact hY
  have hcur : ∀ (Y' : Word) (N : ℕ), Y ++ [(M, false)] = Y' ++ [(N, false)] → N ∈ (routeLetters X).bankLetterList := by
    intro Y' N h
    obtain ⟨-, h2⟩ := List.append_inj' h rfl
    cases h2
    exact hM
  have hm := transTable_mapRep X (routeTyping X) (kitExtra X B V) he' hold hcur
  have hT := routeTrW X (routeTyping X) Y hY M hM
  have hN : trW (routeTr κR) Y M ∈ (κR).names := bank_name X (routeTyping X) (hT.1 ▸ hT.2)
  have h1 : ∀ a ∈ Y ++ [(M, false)], a.1 ∈ (κR).names := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact routeNames_old X (routeTyping X) _ (hY a ha)
    · rw [List.mem_singleton.mp ha]; exact bank_name X (routeTyping X) hM
  have h2 : ∀ a ∈ (trW (routeTr κR) Y M, false) :: Y, a.1 ∈ (κR).names := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hN
    · exact routeNames_old X (routeTyping X) _ (hY a ha)
  refine ⟨rfl, rfl, fun o i ho hi => ?_⟩
  show (tableVal (P := plusDataKit X B V) (plusTransLabel X (routeTyping X)) (Y ++ [(M, false)])
    ((trW (routeTr κR) Y M, false) :: Y)).f o i = _
  rw [tableVal_f_of (plusDataKit X B V) he]
  exact datumFun_eq_of_mapRep (lo := plusLo X (routeTyping X) (kitExtra X B V)) (D := (𝕋).alphabet.dim) e rfl rfl
    (plus_fits X (routeTyping X) (kitExtra X B V) h1) (plus_fits X (routeTyping X) (kitExtra X B V) h2)
    (mapRep_matC (plusDataKit X B V) hm) o i ho hi

end Kit

end SymPlGH.Paper.Section14Record
