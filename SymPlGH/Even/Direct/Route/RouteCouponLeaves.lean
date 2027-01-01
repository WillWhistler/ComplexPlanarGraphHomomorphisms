module

public import SymPlGH.Even.Direct.Route.RouteTextOccs
public import SymPlGH.Even.Direct.Route.RouteTableTransCurrent
public import SymPlGH.Even.Direct.StripPositions
public import SymPlGH.Even.Direct.NodeTurnsState
public import SymPlGH.Even.Direct.LiftCover
public import SymPlGH.Even.Direct.NodesLiveRoute

/-!
# The coupons at the leaves of the texts of the route transport bank currents

Lemmas 14.13, 14.34 and 14.37: every coupon written at a leaf of a compiled text
of the route, as an occurrence or inside the expansion of a leaf, is a coupon whose transports move bank currents
(`RouteTransCurrent`):

* the expansion of a leaf over the datum reads the entries of the table, the genuine cups and caps of the letters and
  readers (`couponsAll_expandVars_datum`), and every entry of the table of the route reads coupons transporting bank
  currents (`routeTable_couponsAll_transCurrent`);
* the occurrences of the node tables of the route are coupons of occurrence keys (`routeNodeTables_occOf_transCurrent`,
  `routeNodeTables_occNode_transCurrent`), and the compiled caps hold no occurrence (`occsAll_cutCap`), so every
  occurrence of the compressed expression of a state with the readers at the cuts transports bank currents
  (`routeCompressReplayC_occsAll`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The coupons of the expansions of the leaves over a datum -/

section Leaves

variable {L : ExactFieldPresentation} {R : RecordDatum L} (lo : Letter → Fin R.letters)
  (hd : ∀ a, lo (dualLetter a) = R.dual (lo a)) (rail : Letter → Bool)
  (table : ℕ → (u v : Word) → Option (OExpr R.signature (u.map lo) (v.map lo))) {good : Fin R.signature.coupons → Prop}

/-- The genuine cups and caps of the letters are forced by a law that their datum coupons satisfy. -/
theorem forcedBy_letterCupOf (hcup : ∀ b, good (datumCup R b)) (a : Letter) :
    ForcedBy good (letterCupOf (R := R) lo hd a) :=
  (forcedBy_castTarget _ _).mpr ((forcedBy_castSource _ _).mpr (hcup (lo a)))

/-- The letter cap is forced by `good` when the datum caps are. -/
theorem forcedBy_letterCapOf (hcap : ∀ b, good (datumCap R b)) (a : Letter) :
    ForcedBy good (letterCapOf (R := R) lo hd a) :=
  (forcedBy_castTarget _ _).mpr ((forcedBy_castSource _ _).mpr (hcap (lo a)))

/-- **The coupons of the expansion of a leaf over the datum** (Lemma 14.34): the entries of the table, the genuine
cups and caps of the letters and readers, when the entries read coupons satisfying `good` and so do the datum cups and
caps. -/
theorem couponsAll_expandVars_datum (htab : ∀ l u v e, table l u v = some e → CouponsAll good e)
    (hcup : ∀ b, good (datumCup R b)) (hcap : ∀ b, good (datumCap R b)) (ws : WordProgram) :
    ∀ (s : CExpr R.signature) {E : Σ u v, OExpr R.signature u v} {ps : List ℕ}, (∀ k, s ≠ .occ k) →
      (∀ f g, s ≠ .comp f g) → (∀ f g, s ≠ .tensor f g) →
      CExpr.expandVars (datumExpansionAt lo hd rail table) ws s = some (E, ps) → CouponsAll good E.2.2
  | .occ k, _, _, h, _, _, _ => absurd rfl (h k)
  | .comp f g, _, _, _, h, _, _ => absurd rfl (h f g)
  | .tensor f g, _, _, _, _, h, _ => absurd rfl (h f g)
  | .read _, _, _, _, _, _, he => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, -⟩ := he
      trivial
  | .table l s t, _, _, _, _, _, he => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at he
      obtain ⟨e, he', rfl, -⟩ := he
      exact htab l _ _ e he'
  | .identity _, _, _, _, _, _, he => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, -⟩ := he
      trivial
  | .cup w, _, _, _, _, _, he => by
      simp only [CExpr.expandVars, datumExpansionAt, Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, -⟩ := he
      exact ⟨couponsAll_of_forcedBy _ (forcedBy_wordCup_of (forcedBy_letterCupOf lo hd hcup) _),
        couponsAll_of_isReadLayer _ (isReadLayer_readsOn _)⟩
  | .cap w, _, _, _, _, _, he => by
      simp only [CExpr.expandVars, datumExpansionAt, Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, -⟩ := he
      show CouponsAll good (wordCapAt lo (letterCapOf (R := R) lo hd) rail (portWordAt ws w))
      unfold wordCapAt
      split_ifs
      · exact couponsAll_of_forcedBy _ (forcedBy_wordCap_of (forcedBy_letterCapOf lo hd hcap) _)
      · exact ⟨couponsAll_of_isReadLayer _ (isReadLayer_readsOn _),
          couponsAll_of_forcedBy _ (forcedBy_wordCap_of (forcedBy_letterCapOf lo hd hcap) _)⟩
  | .select _, _, _, _, _, _, he => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, -⟩ := he
      exact couponsAll_of_isReadLayer _ (isReadLayer_readsOn _)

end Leaves

/-! ## The compiled caps hold no occurrence -/

section Caps

variable {n : ℕ} {S : CouponSignature n} {P : Fin S.coupons → Prop}

/-- **A compiled cap with the readers of its cuts holds no occurrence.** -/
theorem occsAll_cutCap (letter : ℕ × Bool → Fin n) (A : ℕ) :
    ∀ ts : List (ℕ × ℕ × ℕ), (cutCap (S := S) letter A ts).OccsAll P
  | [] => trivial
  | _ :: ts => ⟨⟨trivial, occsAll_readPiece _ _⟩, occsAll_cutCap letter A ts⟩

end Caps

/-! ## The route -/

section Route

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted
  SymPlGH.Decision.Even.Exist FieldReaderCycle

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option hygiene false in
/-- The law of the coupons at the route. -/
local notation "𝔊" => RouteTransCurrent X (routeTyping X) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)

/-- **The coupon of an occurrence key transports nothing.** -/
theorem routeCatalogue_occ_transCurrent {i : Fin (routeCatalogue (routeKeyData X (routeTyping X))
      (T := routeTable X (routeTyping X))).coupons} {l : ℕ} {u v : Word}
    (hi : (routeCatalogue (routeKeyData X (routeTyping X)) (T := routeTable X (routeTyping X))).keys[i] =
      CouponKey.occ l u v) :
    𝔊 ((routeDatumAt X (routeTyping X)).tableCoupon (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (Fin.cast (routeCouponsAt X (routeTyping X)).coupons i)) := by
  refine routeTransCurrent_table X _ _ _ _ fun x M hx => ?_
  unfold RouteCoupons.idxKey at hx
  simp only [Fin.cast_cast, Fin.cast_eq_self] at hx
  rw [hi] at hx
  cases hx

/-- **The occurrences of the node tables of the route at the coupons of recipes transport nothing.** -/
theorem routeNodeTables_occOf_transCurrent {l : ℕ} {u v : Word}
    {k : Fin ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).signature.coupons}
    (h : (routeTableSide X).NT.occOf l u v = some k) : 𝔊 k := by
  obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp h
  exact routeCatalogue_occ_transCurrent X (Catalogue.occOf_eq_some _ hi)

/-- **The occurrences of the node tables of the route at the coupon nodes transport nothing.** -/
theorem routeNodeTables_occNode_transCurrent {l : ℕ} {w : Word}
    {k : Fin ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).signature.coupons}
    (h : (routeTableSide X).NT.occNode l w = some k) : 𝔊 k := by
  obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp h
  exact routeCatalogue_occ_transCurrent X (Catalogue.occOf_eq_some _ hi)

/-- **Every occurrence of the compressed expression of a state of the route with the readers at the cuts transports
bank currents** (Lemma 14.34): the occurrences are those of the node tables, which are coupons of occurrence
keys, the coupons of list `1` of the node tables write no occurrence, and the compiled caps hold none. -/
theorem routeCompressReplayC_occsAll (Dd : ReplayDeco) (p : MacroState) :
    (compressReplayC (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) Dd.progOf Dd.addrOf Dd.raOf
      (decoCapOf (routeTableSide X).NT Dd) p).OccsAll 𝔊 :=
  occsAll_compressReplayC _ _ _ _ _ _ _ p (fun _ _ _ _ => trivial)
    (fun _ _ _ h => routeNodeTables_occNode_transCurrent X h) (fun _ _ _ _ h => routeNodeTables_occOf_transCurrent X h)
    (fun _ => occsAll_cutCap _ _ _)

/-- **The coupons of the expansion of a leaf of a text of the route transport bank currents** (Lemmas 14.13 and 14.34):
the entries of the table and the genuine cups and caps, off the table. -/
theorem routeExpansion_leaf_couponsAll (ws : WordProgram)
    (s : CExpr ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).signature)
    {E : Σ u v, OExpr ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).signature u v} {ps : List ℕ}
    (ho : ∀ k, s ≠ .occ k) (hc : ∀ f g, s ≠ .comp f g) (ht : ∀ f g, s ≠ .tensor f g)
    (he : CExpr.expandVars (routeEx X) ws s = some (E, ps)) : CouponsAll 𝔊 E.2.2 :=
  couponsAll_expandVars_datum _ _ (routeRail X) (routeTableSide X).table
    (fun _ _ _ _ h => routeTable_couponsAll_transCurrent X h)
    (fun _ => routeTransCurrent_of_not_table X _ _ _ _ (Nat.le_add_right _ _))
    (fun _ => routeTransCurrent_of_not_table X _ _ _ _ (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
    ws s ho hc ht he

end Route

end SymPlGH.Record.Direct
