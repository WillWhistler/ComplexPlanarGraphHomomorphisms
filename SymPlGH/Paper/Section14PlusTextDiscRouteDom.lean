module

public import SymPlGH.Paper.Section14PlusC3RootRouteDom
public import SymPlGH.Paper.Section14PlusTextDiscHrel
public import SymPlGH.Paper.Section14PlusNaturalNames

/-!
# The route domain at the tuple of the disc of the root (Lemma 14.36)

The consistency of the labelling of the root at the closed text of the disc of the root uses of a tuple only its route
domain (`PlusRouteDomAt`): the codes decode at the kinds of the variables, and at every occurrence whose coupon is
natural at its lift the code is the code of `1`. At the tuple of the disc read through the keys off a tuple of `Inv` of
the expansion this holds when the keyed local tensors of the disc carry the coupon of the local tensor of the expansion
with the same key, at the same lift or at a coupon natural at every lift, and the local tensors of the disc with no key
of the expansion decode to the code of `1`:

* `routeDom_decodes_of_decodes`: the codes named by a tuple decode at the kinds of the variables;
* `occLifts_of_coordCoupon`: the occurrence at the coordinate of a variable carrying a coupon is that coupon at the
  lift of its node;
* `keyBridgeL_routeDom`: **the route domain at the tuple of the disc** read through the keys, at a tuple of `Inv`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Summation (Decodes)

section Decodes

attribute [local instance] Classical.propDecidable

variable {L : ExactFieldPresentation} {R R' : RecordDatum L} {laws : R'.Laws} {H : Type} [Group H]
  (T : LiftedLetters R' R.letters H) (X : CompressedExpansion R.signature) (ws : WordProgram)
  {c : CExpr R.signature} {e : OExpr R.signature [] []} {ps : List ℕ}
  (hE : CExpr.expandVars X ws c = some (⟨[], [], e⟩, ps)) (readers : Fin R.letters → ℕ)
  (hreaders : ∀ l a, R'.readerCount (T.lo l a) = readers a) {q : ℕ} (hq : R'.slotWidth ≤ q) {d : ℕ}
  (code : R'.Perms ↪ Fin d)

include hreaders in
/-- **The codes named by a tuple decode at the kinds of the variables**: one code per variable, the code of a list at
an occurrence, the number of a reader of the letter at a reader. -/
theorem routeDom_decodes_of_decodes {z : Fin (∑ j, T.textWidth laws hq e (CExpr.selectOf X ws hE) j) → Fin q}
    {cz : Fin ps.length → Fin d}
    (hcz : Decodes (T.textWidth laws hq e (CExpr.selectOf X ws hE))
      (fun j => (RecordCodeLegs.ofSlots R' hq laws).kindBlocks code
        (T.liftKindAt 1 e (CExpr.selectOf X ws hE j)).kindIndex) cz z) :
    (List.ofFn cz).length = (CExpr.varKinds c).length ∧
      ∀ (j : ℕ) (k : Option (Fin R.letters)) (t : Fin d), (CExpr.varKinds c)[j]? = some k → (List.ofFn cz)[j]? = some t →
        LabelDecodesL readers code k t := by
  have hlk : (CExpr.varKinds c).length = ps.length := CExpr.length_varKinds X ws c hE
  have hshape : ∀ j, Expr.kindShape (T.liftKindAt 1 e (CExpr.selectOf X ws hE j)).kindIndex =
      T.liftKindAt 1 e (CExpr.selectOf X ws hE j) := fun j => T.kindShape_kindIndex_liftKindAt 1 e _
  refine ⟨by rw [List.length_ofFn, hlk], fun j k t hk ht => ?_⟩
  have hj : j < ps.length := by
    have := (List.getElem?_eq_some_iff.mp ht).1
    rwa [List.length_ofFn] at this
  have htj : t = cz ⟨j, hj⟩ := by
    rw [List.getElem?_ofFn] at ht
    simp only [dite_eq_left hj, Option.some.injEq] at ht
    exact ht.symm
  subst htj
  have hkv := getElem?_liftVarKinds_selectOf T X ws hE 1 ⟨j, hj⟩
  cases k with
  | none =>
      have hp : (CExpr.liftVarKinds T X ws c 1)[j]? = some .perm :=
        (liftVarKinds_getElem?_eq_perm_iff T X ws c 1 j).mpr hk
      rw [hp] at hkv
      have hκ : Expr.kindShape (T.liftKindAt 1 e (CExpr.selectOf X ws hE ⟨j, hj⟩)).kindIndex = .perm := by
        rw [hshape, ← Option.some.inj hkv]
      have hd := hcz ⟨j, hj⟩
      have key : ∀ (σ : LabShape R'.letters), σ = .perm →
          ∀ b, (RecordCodeLegs.ofSlots R' hq laws).atomBlock code σ (cz ⟨j, hj⟩) = some b →
            ∃ g, code g = cz ⟨j, hj⟩ := by
        intro σ hσ b hb
        subst hσ
        change (Expr.decodePerm code (cz ⟨j, hj⟩)).map (RecordCodeLegs.ofSlots R' hq laws).resBlock = some b at hb
        cases hg : Expr.decodePerm code (cz ⟨j, hj⟩) with
        | none => rw [hg] at hb; exact absurd hb (by simp)
        | some g => exact ⟨g, Expr.eq_of_decodePerm code hg⟩
      exact key _ hκ _ hd
  | some a =>
      have hfst := map_fst_liftOffsets T X ws c
      have hoff : ∃ π', (CExpr.liftOffsets T X ws c)[j]? = some (some a, π') := by
        have h1 : ((CExpr.liftOffsets T X ws c).map Prod.fst)[j]? = some (some a) := by rw [hfst]; exact hk
        rw [List.getElem?_map] at h1
        obtain ⟨⟨o, π'⟩, h2, h3⟩ := Option.map_eq_some_iff.mp h1
        simp only at h3
        subst h3
        exact ⟨π', h2⟩
      obtain ⟨π', hπ'⟩ := hoff
      have hr : (CExpr.liftVarKinds T X ws c 1)[j]? = some (.reader (T.lo (π' * 1) a)) := by
        rw [liftVarKinds_eq_offsets T X ws c 1, List.getElem?_map, hπ']
        rfl
      rw [hr] at hkv
      have hκ : Expr.kindShape (T.liftKindAt 1 e (CExpr.selectOf X ws hE ⟨j, hj⟩)).kindIndex =
          .reader (T.lo (π' * 1) a) := by
        rw [hshape, ← Option.some.inj hkv]
      have hd := hcz ⟨j, hj⟩
      have key : ∀ (σ : LabShape R'.letters), σ = .reader (T.lo (π' * 1) a) →
          ∀ b, (RecordCodeLegs.ofSlots R' hq laws).atomBlock code σ (cz ⟨j, hj⟩) = some b →
            (cz ⟨j, hj⟩).val < readers a := by
        intro σ hσ b hb
        subst hσ
        change (if h : (cz ⟨j, hj⟩).val < R'.readerCount (T.lo (π' * 1) a) then
          some ((RecordCodeLegs.ofSlots R' hq laws).rdBlock (T.lo (π' * 1) a) ⟨_, h⟩) else none) = some b at hb
        split_ifs at hb with hlt
        rw [← hreaders (π' * 1) a]
        exact hlt
      exact key _ hκ _ hd

end Decodes

section Occ

open SymPlGH.Paper.Section14Record (coordLift)

variable {L : ExactFieldPresentation} {R R' : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters R' R.letters H) (X : CompressedExpansion R.signature) (ws : WordProgram)
  (outP : CExpr R.signature → H)
  (houtP : ∀ (g : CExpr R.signature) {E : Σ u v, OExpr R.signature u v} {qs : List ℕ},
    CExpr.expandVars X ws g = some (E, qs) → outP g = wordPerm T.σ E.2.1)
  {c : CExpr R.signature} {e : OExpr R.signature [] []} {ps : List ℕ}
  (hE : CExpr.expandVars X ws c = some (⟨[], [], e⟩, ps))

include houtP hE in
/-- **The occurrence at the coordinate of a variable carrying a coupon is that coupon at the lift of its node.** -/
theorem occLifts_of_coordCoupon (v : Fin ps.length) {k : Fin R.signature.coupons}
    (hk : Expr.coordCoupon e (ps.get v) = some k) :
    (CExpr.occLifts outP 1 c)[v.val]? = some (some (k, coordLift T.σ 1 e (ps.get v))) := by
  have hmem : (ps.get v, k, coordLift T.σ 1 e (ps.get v)) ∈ Expr.couponLifts T.σ 1 e :=
    SymPlGH.Paper.Section14Record.mem_couponLifts_of_coordCoupon T.σ 1 e _ k hk
  have hsp := Expr.couponLifts_spec T.σ 1 e _ hmem
  have hlen : v.val < (CExpr.occLifts outP 1 c).length := by
    rw [CExpr.length_occLifts, CExpr.length_varKinds X ws c hE]
    exact v.isLt
  obtain ⟨o, ho⟩ : ∃ o, (CExpr.occLifts outP 1 c)[v.val]? = some o := ⟨_, List.getElem?_eq_getElem hlen⟩
  have hkind : T.kindAt 1 e (ps.get v) = .perm := by
    rw [SymPlGH.Paper.Section14Record.kindAt_of_kindIdx T hsp.2]
    rfl
  have hlk : T.liftKindAt 1 e (CExpr.selectOf X ws hE v) = .perm := by
    rw [← kindAt_val_eq_liftKindAt T 1 e _, CExpr.selectOf_apply X ws hE v]
    exact hkind
  have hkv := getElem?_liftVarKinds_selectOf T X ws hE 1 v
  rw [hlk] at hkv
  have hvk : (CExpr.varKinds c)[v.val]? = some none := (liftVarKinds_getElem?_eq_perm_iff T X ws c 1 v).mp hkv
  have hsome := (CExpr.occLifts_isSome outP 1 c v.val o ho).mp hvk
  obtain ⟨⟨k', ρ'⟩, rfl⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨p, hp, hmem'⟩ := occLifts_couponLifts T.σ X ws outP houtP c hE 1 v.val k' ρ' ho
  have hpv : p = ps.get v := by
    rw [List.get_eq_getElem]
    exact (Option.some.inj ((List.getElem?_eq_getElem v.isLt).symm.trans hp)).symm
  subst hpv
  have he := Expr.couponLifts_unique T.σ 1 e _ hmem _ hmem' rfl
  rw [ho]
  simp only [Prod.mk.injEq] at he
  rw [he.2.1, he.2.2]

end Occ

end SymPlGH.Record.Direct

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames
open SymPlGH.Evaluation.Summation (Decodes)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit
  SymPlGH.Paper.WireSystemRoute

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {R : RouteTyping} {ex : List PlusKey}

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The readers of the untyped letters. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The code of the labels of the text. -/
local notation "𝐜𝐨𝐝𝐞" => textLabelCode (plusTDatum X R ex)
/-- The codes of the labels. -/
local notation "𝐂𝐨" => Fin (textLabelCount (plusTDatum X R ex))
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex 𝐟 𝐜 (routePerm X) l a
/-- The code legs of the typed datum of the expansion on its slots. -/
local notation "𝐂𝐋" => RecordCodeLegs.ofSlots (plusTDatum X R ex) (le_refl _) (plusTD_laws X R ex)
/-- A coupon natural at a lift. -/
local notation "𝐍𝐚𝐭" => fun (k : Fin (plusRD X R ex).signature.coupons) (ρ : Equiv.Perm (ClassVariant D DL DR C)) =>
  (plusTDatum X R ex).LiftNatural (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (plusTD_laws X R ex))
    (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) ρ k

variable {wsT wsD : WordProgram} {cT cD : CExpr (plusRD X R ex).signature}
  {ET ED : Expr (plusRD X R ex).signature [] []} {psT psD : List ℕ}
  {hT : CExpr.expandVars (plusX X R ex) wsT cT = some (⟨[], [], ET⟩, psT)}
  {hD : CExpr.expandVars (plusX X R ex) wsD cD = some (⟨[], [], ED⟩, psD)}
  {keysT keysD : List PlusVarKey}

set_option maxHeartbeats 4000000 in
/-- **The route domain at the tuple of the disc read through the keys** (Lemma 14.36): at a tuple of `Inv` of `T`, the
codes named by its tuple of `D` decode at the kinds of the variables, and at every occurrence of `D` whose coupon is
natural at its lift they are the code of `1`, when a keyed pair has the same kind index or is a pair of corresponding
readers, a keyed local tensor of `D` carries the coupon of the local tensor of `T` with its key, at the same lift or at
a coupon natural at every lift, the block of `fill z` at every variable of `D` with no key of `T` decodes to the code
`fc ℓ v`, and that code is the code of `1` at the local tensors. -/
theorem keyBridgeL_routeDom (fill : plusTextTupleOf hT → plusTextTupleOf hD) (ok : plusTextTupleOf hT → Prop)
    (fc : (Fin psT.length → 𝐂𝐨) → Fin psD.length → 𝐂𝐨)
    (hpair : ∀ v v', keyVarMap (psT := psT) keysT keysD v = some v' →
      (Expr.kindIdx ED)[psD.get v]? = (Expr.kindIdx ET)[psT.get v']? ∨ ReaderPairOK hT hD keysT keysD v v')
    (hfc : ∀ (z : plusTextTupleOf hT) (ℓ : Fin psT.length → 𝐂𝐨), plusLab wsT hT z = some ℓ →
      ∀ v : Fin psD.length, keyVarMap (psT := psT) keysT keysD v = none →
        (𝐂𝐋).kindBlocks (𝐜𝐨𝐝𝐞)
          ((𝐓𝐋𝐔).liftKindAt 1 ED (CExpr.selectOf (plusX X R ex) wsD hD v)).kindIndex (fc ℓ v) =
            some (SymPlGH.Evaluation.Summation.blocksOf (plusVarWidth hD) (fill z) v))
    (hone : ∀ (ℓ : Fin psT.length → 𝐂𝐨) (v : Fin psD.length), keyVarMap (psT := psT) keysT keysD v = none →
      (Expr.coordCoupon ED (psD.get v)).isSome → fc ℓ v = 𝐜𝐨𝐝𝐞 1)
    (hcoupon : ∀ v v' k, keyVarMap (psT := psT) keysT keysD v = some v' → Expr.coordCoupon ED (psD.get v) = some k →
      Expr.coordCoupon ET (psT.get v') = some k ∧
        (coordLift (𝐓𝐋𝐔).σ 1 ED (psD.get v) = coordLift (𝐓𝐋𝐔).σ 1 ET (psT.get v') ∨ ∀ ρ, (𝐍𝐚𝐭) k ρ))
    {words : List GroupWordNode} {z : plusTextTupleOf hT}
    (hz : plusInv (le_refl _) (plusX X R ex) wsT hT words z) :
    PlusRouteDomAt wsD hD ((keyBridgeL hT hD keysT keysD fill ok).tuple z) := by
  have hnT : PlusNames wsT hT z (plusCodes wsT hT z) := plusCodes_names hz
  have hlabT : plusLab wsT hT z = some (plusCodes wsT hT z) := (plusLab_eq_some_iff wsT hT z _).mpr hnT
  have hlabD := keyBridgeL_plusLab_relabel fill ok fc hpair hfc hlabT
  have hcodes : plusCodes wsD hD ((keyBridgeL hT hD keysT keysD fill ok).tuple z) =
      keyRelabel keysT keysD fc (plusCodes wsT hT z) := by
    unfold plusCodes
    rw [hlabD]
    rfl
  have hnD : PlusNames wsD hD ((keyBridgeL hT hD keysT keysD fill ok).tuple z)
      (keyRelabel keysT keysD fc (plusCodes wsT hT z)) := (plusLab_eq_some_iff wsD hD _ _).mp hlabD
  have hdomT : PlusRouteDomAt wsT hT z := plusRouteDomAt_of_inv hz
  have houtP : ∀ (g : CExpr (plusRD X R ex).signature) {E : Σ u v, OExpr (plusRD X R ex).signature u v} {qs : List ℕ},
      CExpr.expandVars (plusX X R ex) wsD g = some (E, qs) →
        EvenProg.outPC (𝐓𝐋𝐔) (plusX X R ex) wsD g = wordPerm (𝐓𝐋𝐔).σ E.2.1 :=
    fun g _ _ hg => outPC_expandVars (𝐓𝐋𝐔) (plusX X R ex) wsD g hg
  have houtPT : ∀ (g : CExpr (plusRD X R ex).signature) {E : Σ u v, OExpr (plusRD X R ex).signature u v}
      {qs : List ℕ}, CExpr.expandVars (plusX X R ex) wsT g = some (E, qs) →
        EvenProg.outPC (𝐓𝐋𝐔) (plusX X R ex) wsT g = wordPerm (𝐓𝐋𝐔).σ E.2.1 :=
    fun g _ _ hg => outPC_expandVars (𝐓𝐋𝐔) (plusX X R ex) wsT g hg
  obtain ⟨hlen, hdec⟩ := routeDom_decodes_of_decodes (𝐓𝐋𝐔) (plusX X R ex) wsD hD (𝐫𝐝) (𝐡𝐫) (le_refl _) (𝐜𝐨𝐝𝐞) hnD
  unfold PlusRouteDomAt
  rw [hcodes]
  refine ⟨hlen, hdec, fun j k ρ hocc hnat => ?_⟩
  have hlk : (CExpr.varKinds cD).length = psD.length := CExpr.length_varKinds (plusX X R ex) wsD cD hD
  have hvk : (CExpr.varKinds cD)[j]? = some none :=
    (CExpr.occLifts_isSome (EvenProg.outPC (𝐓𝐋𝐔) (plusX X R ex) wsD) 1 cD j _ hocc).mpr rfl
  have hj : j < psD.length := by
    rw [← hlk]
    exact (List.getElem?_eq_some_iff.mp hvk).1
  obtain ⟨p, hp, hmem⟩ := occLifts_couponLifts (𝐓𝐋𝐔).σ (plusX X R ex) wsD (EvenProg.outPC (𝐓𝐋𝐔) (plusX X R ex) wsD)
    houtP cD hD 1 j k ρ hocc
  have hpv : p = psD.get ⟨j, hj⟩ := by
    rw [List.get_eq_getElem]
    exact (Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans hp)).symm
  subst hpv
  have hcD : Expr.coordCoupon ED (psD.get ⟨j, hj⟩) = some k :=
    Expr.coordCoupon_of_mem_couponLifts (𝐓𝐋𝐔).σ 1 ED _ hmem
  have hocc' := occLifts_of_coordCoupon (𝐓𝐋𝐔) (plusX X R ex) wsD (EvenProg.outPC (𝐓𝐋𝐔) (plusX X R ex) wsD) houtP hD
    ⟨j, hj⟩ hcD
  have hocc'' := hocc.symm.trans hocc'
  have hρ : ρ = coordLift (𝐓𝐋𝐔).σ 1 ED (psD.get ⟨j, hj⟩) := by
    have h3 : some (some (k, ρ)) = some (some (k, coordLift (𝐓𝐋𝐔).σ 1 ED (psD.get ⟨j, hj⟩))) := hocc''
    simp only [Option.some.injEq, Prod.mk.injEq] at h3
    exact h3.2
  rw [List.getElem?_ofFn]
  simp only [dite_eq_left hj, Option.some.injEq]
  cases hv : keyVarMap (psT := psT) keysT keysD ⟨j, hj⟩ with
  | none =>
      rw [keyRelabel_of_none hv]
      exact hone _ _ hv (by rw [hcD]; rfl)
  | some v' =>
      rw [keyRelabel_of_some hv]
      obtain ⟨hcT, hl⟩ := hcoupon _ v' k hv hcD
      have hoccT := occLifts_of_coordCoupon (𝐓𝐋𝐔) (plusX X R ex) wsT (EvenProg.outPC (𝐓𝐋𝐔) (plusX X R ex) wsT)
        houtPT hT v' hcT
      have hnatT : (𝐍𝐚𝐭) k (coordLift (𝐓𝐋𝐔).σ 1 ET (psT.get v')) := by
        rcases hl with hl | hl
        · rw [← hl, ← hρ]
          exact hnat
        · exact hl _
      have h3 := hdomT.2.2 v'.val k _ hoccT hnatT
      rw [List.getElem?_ofFn] at h3
      simpa only [dite_eq_left v'.isLt, Option.some.injEq] using h3

end SymPlGH.Paper.Section14Record
