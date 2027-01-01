module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandsProbeFacts
public import SymPlGH.Paper.Section14RecordPlusEntryPrivCoreFactsKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivEvalShapeKit
public import SymPlGH.Even.Direct.Route.RouteCouponLeaves
public import SymPlGH.Even.Direct.Route.RouteVisitPositions

/-!
# The coupons of the island cores reached by the private walk at the kit (Lemma 14.43)

Every coupon of the expansion of an island core reached by the walk of the evaluation expression of a covered record at
the kit has the same matrix in the coupon matrix of the islands and in the matrix of `D⁺`
(`kit_islandCouponsIn`, the premise of the island coupons of the probe hypotheses at an auxiliary coupon matrix):
* an expansion over a datum reads the entries of its table at the labels of its table nodes, the genuine cups and caps
  and the coupons of its occurrences (`couponsAll_expandVars_of`);
* the occurrences of an island core are its decoders and its tables carry the labels of the island (`islandBody_occs`);
* at the kit the decoders are coupons of the route (`kitDec_eq_some`), the closures are the closures of the charts of
  the bank currents, and the entries of the route are read through the coupons of the route, all coupons read at the
  islands (`PlusIslandIdx`), whose matrices the coupon matrix of the islands keeps (`plusMatP_keeps`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Decision.Even.Exist (SeedCat)

section Generic

variable {n : ℕ} {S : CouponSignature n}

/-- A law weaker than a law forcing an expression up to read layers forces it up to read layers. -/
theorem forcedRBy_imp {good good' : Fin S.coupons → Prop} (h : ∀ k, good k → good' k) :
    ∀ {u v : List (Fin n)} (e : OExpr S u v), ForcedRBy good e → ForcedRBy good' e
  | _, _, .coupon k, hk => h k hk
  | _, _, .id _, _ => trivial
  | _, _, .read _, hf => hf.elim
  | _, _, .comp f g, hf => by
      rcases hf with ⟨hf, hg⟩ | ⟨hf, hg⟩ | ⟨hf, hg⟩
      · exact Or.inl ⟨forcedRBy_imp h f hf, forcedRBy_imp h g hg⟩
      · exact Or.inr (Or.inl ⟨forcedBy_mono h f hf, hg⟩)
      · exact Or.inr (Or.inr ⟨hf, forcedBy_mono h g hg⟩)
  | _, _, .tensor f g, hf => ⟨forcedRBy_imp h f hf.1, forcedRBy_imp h g hf.2⟩

/-- Every coupon of an expression satisfying a law: the two forms of the statement. -/
theorem couponsIn_of_couponsAll {good : Fin S.coupons → Prop} :
    ∀ {u v : List (Fin n)} (e : OExpr S u v), CouponsAll good e → Bend.CouponsIn good e
  | _, _, .coupon _, h => h
  | _, _, .id _, _ => trivial
  | _, _, .read _, _ => trivial
  | _, _, .comp f g, h => ⟨couponsIn_of_couponsAll f h.1, couponsIn_of_couponsAll g h.2⟩
  | _, _, .tensor f g, h => ⟨couponsIn_of_couponsAll f h.1, couponsIn_of_couponsAll g h.2⟩

end Generic

section Expansion

variable {L : ExactFieldPresentation} {R : RecordDatum L} (lo : Letter → Fin R.letters)
  (hd : ∀ a, lo (dualLetter a) = R.dual (lo a)) (rail : Letter → Bool)
  (table : ℕ → (u v : Word) → Option (OExpr R.signature (u.map lo) (v.map lo))) {good : Fin R.signature.coupons → Prop}
  (tabOK : ℕ → Prop)

/-- **Every coupon of an expansion over a datum satisfies a law** when the coupons of its occurrences
do, the entries of the table at the labels of its table nodes do, and so do the genuine cups and caps. -/
theorem couponsAll_expandVars_of (htab : ∀ l u v e, tabOK l → table l u v = some e → CouponsAll good e)
    (hcup : ∀ b, good (datumCup R b)) (hcap : ∀ b, good (datumCap R b)) (ws : WordProgram) :
    ∀ (c : CExpr R.signature) {E : Σ u v, OExpr R.signature u v} {ps : List ℕ}, c.OccsAll good →
      c.TablesAll (fun l _ _ => tabOK l) →
      CExpr.expandVars (datumExpansionAt lo hd rail table) ws c = some (E, ps) → CouponsAll good E.2.2
  | .occ k, _, _, ho, _, he => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, -⟩ := he
      exact ho
  | .table l s t, _, _, _, ht, he => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at he
      obtain ⟨e, he', rfl, -⟩ := he
      exact htab l _ _ e ht he'
  | .comp f g, E, ps, ho, ht, he => by
      cases hf : CExpr.expandVars (datumExpansionAt lo hd rail table) ws f with
      | none => simp [CExpr.expandVars, hf] at he
      | some pf =>
          obtain ⟨⟨u, v, ef⟩, qf⟩ := pf
          cases hg : CExpr.expandVars (datumExpansionAt lo hd rail table) ws g with
          | none => simp [CExpr.expandVars, hf, hg] at he
          | some pg =>
              obtain ⟨⟨v', w, eg⟩, qg⟩ := pg
              simp only [CExpr.expandVars, hf, hg] at he
              split_ifs at he with hv
              · subst hv
                simp only [Option.some.injEq, Prod.mk.injEq] at he
                obtain ⟨rfl, -⟩ := he
                exact ⟨couponsAll_expandVars_of htab hcup hcap ws f ho.1 ht.1 hf,
                  couponsAll_expandVars_of htab hcup hcap ws g ho.2 ht.2 hg⟩
  | .tensor f g, E, ps, ho, ht, he => by
      cases hf : CExpr.expandVars (datumExpansionAt lo hd rail table) ws f with
      | none => simp [CExpr.expandVars, hf] at he
      | some pf =>
          obtain ⟨⟨u, v, ef⟩, qf⟩ := pf
          cases hg : CExpr.expandVars (datumExpansionAt lo hd rail table) ws g with
          | none => simp [CExpr.expandVars, hf, hg] at he
          | some pg =>
              obtain ⟨⟨u', v', eg⟩, qg⟩ := pg
              simp only [CExpr.expandVars, hf, hg, Option.some.injEq, Prod.mk.injEq] at he
              obtain ⟨rfl, -⟩ := he
              exact ⟨couponsAll_expandVars_of htab hcup hcap ws f ho.1 ht.1 hf,
                couponsAll_expandVars_of htab hcup hcap ws g ho.2 ht.2 hg⟩
  | .read a, _, _, _, _, he =>
      couponsAll_expandVars_datum lo hd rail (fun _ _ _ => none) (fun _ _ _ _ h => by cases h) hcup hcap ws (.read a)
        (fun _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h) (by exact he)
  | .identity w, _, _, _, _, he =>
      couponsAll_expandVars_datum lo hd rail (fun _ _ _ => none) (fun _ _ _ _ h => by cases h) hcup hcap ws (.identity w)
        (fun _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h) (by exact he)
  | .cup w, _, _, _, _, he =>
      couponsAll_expandVars_datum lo hd rail (fun _ _ _ => none) (fun _ _ _ _ h => by cases h) hcup hcap ws (.cup w)
        (fun _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h) (by exact he)
  | .cap w, _, _, _, _, he =>
      couponsAll_expandVars_datum lo hd rail (fun _ _ _ => none) (fun _ _ _ _ h => by cases h) hcup hcap ws (.cap w)
        (fun _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h) (by exact he)
  | .select ls, _, _, _, _, he =>
      couponsAll_expandVars_datum lo hd rail (fun _ _ _ => none) (fun _ _ _ _ h => by cases h) hcup hcap ws (.select ls)
        (fun _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h) (by exact he)

end Expansion

section Island

variable {n : ℕ} {S : CouponSignature n} (I : IslandPorts S) (P : Fin S.coupons → Prop) (tabOK : ℕ → Prop)

/-- **The occurrences of the enlarged recursion of a tree are its decoders, and its tables carry the labels of the
island**: every occurrence is the coupon of a decoder of the ports, every table node is at the label of a
split, strip or leaf. -/
theorem islandBody_occs (hdec : ∀ l d, I.dec l = some d → P d) (hDp : tabOK I.labDp) (hSl : ∀ Y, tabOK (I.labSl Y))
    (hDl : ∀ Z, tabOK (I.labDl Z)) :
    ∀ (g : GTree) (k : ℕ) (e : CExpr S), islandBody I g k = some e →
      e.OccsAll P ∧ e.TablesAll (fun l _ _ => tabOK l)
  | .unit, _, _, h => by simp [islandBody] at h
  | .prod a b, k, e, h => by
      unfold islandBody at h
      cases ha : islandBody I a k with
      | none =>
          cases hb : islandBody I b (k + a.islandWords) with
          | none => rw [ha, hb] at h; simp at h
          | some eb =>
              rw [ha, hb] at h
              cases h
              exact islandBody_occs hdec hDp hSl hDl b _ _ hb
      | some ea =>
          cases hb : islandBody I b (k + a.islandWords) with
          | none =>
              rw [ha, hb] at h
              cases h
              exact islandBody_occs hdec hDp hSl hDl a _ _ ha
          | some eb =>
              rw [ha, hb] at h
              cases h
              have h1 := islandBody_occs hdec hDp hSl hDl a _ _ ha
              have h2 := islandBody_occs hdec hDp hSl hDl b _ _ hb
              exact ⟨⟨trivial, h1.1, h2.1⟩, ⟨hDp, h1.2, h2.2⟩⟩
  | .strip Y c, k, e, h => by
      unfold islandBody at h
      obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp h
      have h1 := islandBody_occs hdec hDp hSl hDl c _ _ he'
      exact ⟨⟨trivial, trivial, h1.1, trivial⟩, ⟨hSl Y, trivial, h1.2, trivial⟩⟩
  | .dec l Z, k, e, h => by
      unfold islandBody at h
      obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨⟨⟨trivial, ⟨⟨⟨trivial, hdec l d hd, trivial, trivial⟩, trivial⟩, trivial, trivial, trivial⟩, trivial⟩,
        trivial⟩, ⟨⟨trivial, ⟨⟨⟨trivial, trivial, trivial, trivial⟩, trivial⟩, trivial, trivial, trivial⟩, trivial⟩,
        hDl Z⟩⟩

/-- **The occurrences of an island core are its decoders, and its tables carry the labels of the island.** -/
theorem islandCore_occs (hdec : ∀ l d, I.dec l = some d → P d) (hCl : tabOK I.labCl) (hCu : tabOK I.labCu)
    (hDp : tabOK I.labDp) (hSl : ∀ Y, tabOK (I.labSl Y)) (hDl : ∀ Z, tabOK (I.labDl Z)) {pN : ℕ × Bool} {g : GTree}
    {c : CExpr S} (h : islandCore I pN g = some c) : c.OccsAll P ∧ c.TablesAll (fun l _ _ => tabOK l) := by
  obtain ⟨e, he, rfl⟩ := islandCore_eq I h
  have h1 := islandBody_occs I P tabOK hdec hDp hSl hDl g 0 e he
  exact ⟨⟨trivial, trivial, h1.1⟩, ⟨hCl, hCu, h1.2⟩⟩

end Island

section Kit

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Paper.Section14RecordKit SymPlGH.Evaluation.Summation
  SymPlGH.UnitEquation SymPlGH.Record SymPlGH.Core SymPlGH.Bridge
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tok WEnvL wenvLBits WFrame wgFrBits LiftSt liftStBits colBits
  permsBits swBits occKeyLBits slotLBits idColLetterBits TDBase tdBaseBits)
open scoped BigOperators

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B)
  {mG : ℕ} (Gx : Fin mG → Σ u v, OExpr (plusTDatum X (routeTyping X) (kitExtra X B V)).signature u v)
  (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
  (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ)
  (hval : ∀ c ∈ plusEntryF X (routeTyping X) (kitExtra X B V) Gx,
    ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c)
  {Ctx : Type} (cb : BitEncoding Ctx) (wsOf : Ctx → WordProgram)
  (cOf : Ctx → CExpr (plusRD X (routeTyping X) (kitExtra X B V)).signature)
  (exprDecoP : Program Ctx (CExpr (plusRD X (routeTyping X) (kitExtra X B V)).signature × DecoProgram) cb
    (prodBitEncoding compressBits decoProgramBits))
  (letterP : Program (ℕ × Bool) ℕ PB NB)
  (letter_run : ∀ x, letterP.run x = ((datumExpansionAt (plusLo X (routeTyping X) (kitExtra X B V))
    ((plusCore X (routeTyping X) (kitExtra X B V)).lo_dual_datum (f := rangeSection (routeLetters X).K)
      (conj := starRingEnd (routeLetters X).K.K)) (routeRail X) (plusIslandTableI X B V)).letterOf x).val)

set_option quotPrecheck false
set_option hygiene false

/-- The typing of the route. -/
local notation "𝐑" => routeTyping X
/-- The keys of the kit. -/
local notation "𝐱" => kitExtra X B V
/-- The core kinds of the island labels of the route. -/
local notation "𝐤" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel




/-- The lift group. -/
local notation "𝐇" => Equiv.Perm (ClassVariant D DL DR C)
/-- The typed datum of the expansion. -/
local notation "𝐑𝐓" => plusTDatum X 𝐑 𝐱
/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X 𝐑 𝐱) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X 𝐑 𝐱)
/-- The readers of the letters of the datum of the expansion. -/
local notation "𝐫𝐝" => fun a => (plusRD X 𝐑 𝐱).readerCount a
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X 𝐑 𝐱 (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
/-- The matrices of the coupons of the datum of the expansion. -/
local notation "𝐦𝐚𝐭" => routeMat (plusCore X 𝐑 𝐱) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
/-- The number of labels. -/
local notation "𝐝" => textLabelCount (plusTDatum X 𝐑 𝐱)
/-- The code of the lists by the labels. -/
local notation "𝐜𝐨𝐝𝐞" => textLabelCode (plusTDatum X 𝐑 𝐱)
/-- The datum letters of the expansion are dual to their duals. -/
local notation "𝐡𝐝₀" => (plusCore X 𝐑 𝐱).lo_dual_datum (f := rangeSection (routeLetters X).K)
  (conj := starRingEnd (routeLetters X).K.K)
local notation "𝐗" => datumExpansionAt (plusLo X 𝐑 𝐱) ((plusCore X 𝐑 𝐱).lo_dual_datum
  (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) (routeRail X)
  (plusIslandTableI X B V)
/-- The chosen tables. -/
local notation "𝐓𝐛" => plusTabsAt X 𝐑 𝐱 Gx val hval
/-- The chosen probe tables. -/
local notation "𝐏𝐭" => plusPtAt X 𝐑 𝐱 Gx val hval
/-- The chosen read tables. -/
local notation "𝐑𝐝" => plusRdAt X 𝐑 𝐱 Gx val hval
/-- The action of the twists on the slot permutations. -/
local notation "𝐚𝐜𝐭" => copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))
/-- The program of the domain of an entry. -/
local notation "𝐝𝐨𝐦" => plusDomP (𝐓𝐋𝐔) (datumExpansionAt (plusLo X 𝐑 𝐱) 𝐡𝐝₀ (routeRail X) (plusIslandTableI X B V))
      letterP letter_run (𝐫𝐝) (𝐜𝐨𝐝𝐞)
  (fun k ρ => (𝐑𝐓).LiftNatural (plusTD_laws X 𝐑 𝐱) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (plusTD_laws X 𝐑 𝐱)) (𝐦𝐚𝐭)
    (plusTwist X 𝐑 𝐱) ρ k) exprDecoP

/-- The table of the route. -/
local notation "𝕋" => routeTable X (routeTyping X)

variable (NT : NodeTables (plusRD X 𝐑 𝐱).signature)

/-- The island data of the kit. -/
local notation "𝐃𝐩" => plusIslandC X B V NT


/-- The catalogue of the kit. -/
local notation "𝐂𝐚𝐭" => plusCatalogue X B V
/-- The evaluation data of the kit. -/
local notation "𝐄𝐯" => kitEvalData X B V
/-- The law of the coupons kept by the coupon matrix of the islands. -/
local notation "𝐈𝐆" => fun k => plusMatP X 𝐑 𝐱 k = routeMat (plusCore X 𝐑 𝐱) 𝐟 𝐜 k

/-- The genuine cup of a letter keeps its matrix in the coupon matrix of the islands. -/
theorem plusMatP_cup (b : Fin (plusRD X 𝐑 𝐱).letters) :
    plusMatP X 𝐑 𝐱 (datumCup (plusRD X 𝐑 𝐱) b) = routeMat (plusCore X 𝐑 𝐱) 𝐟 𝐜 (datumCup (plusRD X 𝐑 𝐱) b) :=
  plusMatP_keeps X 𝐑 𝐱 _ fun h => absurd h (by
    show ¬ (plusRD X 𝐑 𝐱).coupons + b.val < (plusRD X 𝐑 𝐱).coupons
    omega)

/-- The genuine cap of a letter keeps its matrix in the coupon matrix of the islands. -/
theorem plusMatP_cap (b : Fin (plusRD X 𝐑 𝐱).letters) :
    plusMatP X 𝐑 𝐱 (datumCap (plusRD X 𝐑 𝐱) b) = routeMat (plusCore X 𝐑 𝐱) 𝐟 𝐜 (datumCap (plusRD X 𝐑 𝐱) b) :=
  plusMatP_keeps X 𝐑 𝐱 _ fun h => absurd h (by
    show ¬ (plusRD X 𝐑 𝐱).coupons + (plusRD X 𝐑 𝐱).letters + b.val < (plusRD X 𝐑 𝐱).coupons
    omega)

/-- **A coupon of the route read in `D⁺` keeps its matrix in the coupon matrix of the islands**: a coupon of the
route is read by the transports (`PlusProbeIdx`), a genuine cup or cap is kept. -/
theorem plusMatP_oldSig (k : Fin ((routeDatumAt X 𝐑).datum 𝐟 𝐜).signature.coupons) :
    plusMatP X 𝐑 𝐱 (EvenDatumCore'.oldSig (routeDatumAt X 𝐑) (plusKeysAt X 𝐑 𝐱) (plusWords 𝕋 (routeKeyData X 𝐑))
      (plusTable 𝕋 (routeKeyData X 𝐑)) 𝐟 𝐜 k) =
    routeMat (plusCore X 𝐑 𝐱) 𝐟 𝐜 (EvenDatumCore'.oldSig (routeDatumAt X 𝐑) (plusKeysAt X 𝐑 𝐱)
      (plusWords 𝕋 (routeKeyData X 𝐑)) (plusTable 𝕋 (routeKeyData X 𝐑)) 𝐟 𝐜 k) := by
  refine plusMatP_keeps X 𝐑 𝐱 _ fun h => ?_
  by_cases hk : k.val < (routeDatumAt X 𝐑).coupons
  · refine Or.inl (Or.inl ⟨⟨k.val, hk⟩, ?_⟩)
    apply Fin.ext
    show (EvenDatumCore'.oldSig (routeDatumAt X 𝐑) (plusKeysAt X 𝐑 𝐱) (plusWords 𝕋 (routeKeyData X 𝐑))
      (plusTable 𝕋 (routeKeyData X 𝐑)) 𝐟 𝐜 k).val = k.val
    unfold EvenDatumCore'.oldSig
    rw [dif_pos hk]
  · exfalso
    have e : (EvenDatumCore'.oldSig (routeDatumAt X 𝐑) (plusKeysAt X 𝐑 𝐱) (plusWords 𝕋 (routeKeyData X 𝐑))
        (plusTable 𝕋 (routeKeyData X 𝐑)) 𝐟 𝐜 k).val = k.val + (plusKeysAt X 𝐑 𝐱).length := by
      unfold EvenDatumCore'.oldSig
      rw [dif_neg hk]
    have hc : (plusCore X 𝐑 𝐱).coupons = (routeDatumAt X 𝐑).coupons + (plusKeysAt X 𝐑 𝐱).length := rfl
    rw [e, hc] at h
    omega

/-- **A decoder coupon of the kit keeps its matrix in the coupon matrix of the islands**: it is a coupon of the
route (`kitDec_eq_some`), read by the transports. -/
theorem plusMatP_kitDec {l : ℕ} {k : Fin (plusRD X 𝐑 𝐱).signature.coupons} (hk : kitDec X B V l = some k) :
    plusMatP X 𝐑 𝐱 k = routeMat (plusCore X 𝐑 𝐱) 𝐟 𝐜 k := by
  obtain ⟨v, -, hv⟩ := kitDec_eq_some X B V hk
  unfold oldAt at hv
  split_ifs at hv with hh
  cases hv
  refine plusMatP_keeps X 𝐑 𝐱 _ fun h => Or.inl (Or.inl ⟨(routeCouponsAt X 𝐑).idx _ hh.1, ?_⟩)
  apply Fin.ext
  rfl

/-- **The closure key of a bank wire is the closure of the orthonormal chart of a bank current**, so its coupon is read
at the islands (`PlusCloseIdx`): the vacuum of the wire is the vacuum of a bank, its chart the chart of the bank and
its string the bank current. -/
theorem kitClose_islandIdx (s : Bool) {b : ℕ} (hb : b ∈ V.banks s)
    (h : closureKey X B V s b false ∈ plusKeysAt X 𝐑 𝐱) :
    PlusIslandIdx X 𝐑 𝐱 (plusKeyIdx X 𝐑 𝐱 (closureKey X B V s b false) h) := by
  obtain ⟨M, hM⟩ := EvenTableInputs.mem_vacua ((routeTableInputs X).replayTable_fit (route_fd X) (routeTyping X)) s
    (V.vacOf b) (V.bankVac s b hb)
  have hch : (routeIslands X s).chart (V.vacOf b) = EvenTableInputs.labelNumber
      (.chart s M : TableLabel (TableBank DL DR) (NormalState D period) (SeedCat D period)) := by
    rw [hM]
    exact EvenTableInputs.atVacuum_number (St := NormalState D period) (Cat := SeedCat D period) s
      (fun M => EvenTableInputs.labelNumber (.chart s M : TableLabel (TableBank DL DR) (NormalState D period)
        (SeedCat D period))) 0 M
  have hw : B.wl b = [((routeLetters X).bankN s M, true)] := by
    rw [V.bankWord s b hb, hM, routeExtraction_vacLetter X s M]
  have hkey : closureKey X B V s b false = PlusKey.tab ((routeTable X 𝐑).islandLabel (.cl ((routeTable X 𝐑).L.strand s) 0
      (EvenTableInputs.labelNumber (.chart s M : TableLabel (TableBank DL DR) (NormalState D period)
        (SeedCat D period))))) [((routeLetters X).bankN s M, true)] [colourAt X 𝐑 s true, colourAt X 𝐑 s false]
      false := by
    unfold closureKey
    rw [hch, hw]
  have key_eq : ∀ (k₁ k₂ : PlusKey) (e : k₁ = k₂) (h₁ : k₁ ∈ plusKeysAt X 𝐑 𝐱),
      plusKeyIdx X 𝐑 𝐱 k₁ h₁ = plusKeyIdx X 𝐑 𝐱 k₂ (e ▸ h₁) := by
    intro k₁ k₂ e h₁
    subst e
    rfl
  exact Or.inr ⟨s, M, hkey ▸ h, key_eq _ _ hkey h⟩

/-- **The closure coupon of a bank wire keeps its matrix in the coupon matrix of the islands.** -/
theorem plusMatP_close (s : Bool) {b : ℕ} (hb : b ∈ V.banks s) (h : closureKey X B V s b false ∈ plusKeysAt X 𝐑 𝐱) :
    plusMatP X 𝐑 𝐱 (keyCoupon X 𝐑 𝐱 (closureKey X B V s b false) h) =
      routeMat (plusCore X 𝐑 𝐱) 𝐟 𝐜 (keyCoupon X 𝐑 𝐱 (closureKey X B V s b false) h) :=
  plusMatP_keeps X 𝐑 𝐱 _ fun h' => by
    have e : (⟨(keyCoupon X 𝐑 𝐱 (closureKey X B V s b false) h).val, h'⟩ : Fin (plusCore X 𝐑 𝐱).coupons) =
        plusKeyIdx X 𝐑 𝐱 (closureKey X B V s b false) h := Fin.ext rfl
    rw [e]
    exact kitClose_islandIdx X B V s hb h

/-- **Every entry of the island table of the probes reads coupons kept by the coupon matrix of the islands**
(`kitIslandTableI_forcedRBy`): the closures of the bank wires (`plusMatP_close`) and the entries of the route read
through the coupons of the route (`plusMatP_oldSig`). -/
theorem kitIslandTableI_couponsAll {l : ℕ} {u v : Word}
    {e' : OExpr (plusRD X 𝐑 𝐱).signature (u.map (plusLo X 𝐑 𝐱)) (v.map (plusLo X 𝐑 𝐱))}
    (he : kitIslandTableI X B V l u v = some e') : CouponsAll (𝐈𝐆) e' :=
  couponsAll_of_forcedRBy _ (kitIslandTableI_forcedRBy X B V (𝐈𝐆) (fun s _ hb h => plusMatP_close X B V s hb h)
    (fun l u v e₀ h₀ => forcedRBy_imp (fun k _ => plusMatP_oldSig X B V k) e₀ (routeTableSide_forcedOld X B V l u v e₀ h₀))
    he)

/-- The evaluation expression of the record. -/
local notation "𝐜𝐄" => (Record.evalWithG 𝐂𝐚𝐭 𝐄𝐯 K ((𝐂𝐚𝐭).stdLegS r.program sel starts) r).2

attribute [local irreducible] plusCore plusTD in
set_option maxHeartbeats 1000000 in
/-- **Every coupon of the expansion of an island core reached by the private walk at the kit keeps its matrix in the
coupon matrix of the islands**: at the evaluation expression of a covered record with old
flattened words and legs in its program, over a word program extending the program of the evaluation, the outermost
island cores have their occurrences among the decoders of the kit (`plusMatP_kitDec`) and their tables off the
transport label (`islandCore_occs`), whose entries read coupons kept by the coupon matrix of the islands
(`kitIslandTableI_couponsAll`), and so do their expansions (`couponsAll_expandVars_of`). -/
theorem kit_islandCouponsIn (NT : NodeTables (plusRD X 𝐑 𝐱).signature) (K : RecordKit) (r : Record)
    (hcov : r.Covered 𝐂𝐚𝐭 K) (hold : PlusCatalogue.OldWords 𝐂𝐚𝐭 r.program)
    (hin : ∀ j l, r.exprLegs K j = some l → ∀ it ∈ l.1 ++ l.2, it.InProgram r.program)
    (sel starts : ℕ → ℕ → ℕ → Bool) (ws' : WordProgram) (hws : ∃ m, ws' = Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r ++ m) :
    ∀ c', RouteWalkNode (fun _ => false) (isIslandC (coreCloseL 𝐤)) 𝐜𝐄 c' →
      IsEvalLeaf (fun _ => false) (isIslandC (coreCloseL 𝐤)) c' → isIslandC (coreCloseL 𝐤) c' = true →
        ∀ {E : Σ u v, OExpr (plusRD X 𝐑 𝐱).signature u v} {ps : List ℕ}, CExpr.expandVars 𝐗 ws' c' = some (E, ps) →
          Bend.CouponsIn (𝐈𝐆) E.2.2 := by
  have hpre := kit_portWord_pre X B V K r ws' hws
  have hne : ∀ {l : ℕ} {k : CoreKind}, (𝐤) l = some k → l ≠ plusTrLabel X 𝐑 := fun hk => ne_plusTrLabel_of_coreOf X hk
  have hCu : ∀ s, (𝐤) ((𝐄𝐯).labCu s) = some (.cu s) := fun s => by
    show (𝐤) (coreLabel (𝕋) (𝕋).islandLabel (.cu s)) = some (.cu s)
    exact routeCoreOf_coreLabel (routeCoreNodup X (routeTyping X)) (by cases s <;> simp [coreKinds])
  have hDp : ∀ s, (𝐤) ((𝐄𝐯).labDp s) = some (.dp s) := fun s => by
    show (𝐤) (coreLabel (𝕋) (𝕋).islandLabel (.dp s)) = some (.dp s)
    exact routeCoreOf_coreLabel (routeCoreNodup X (routeTyping X)) (by cases s <;> simp [coreKinds])
  have hSl : ∀ s, (𝐤) ((𝐄𝐯).labSl s) = some (.sl s) := fun s => by
    show (𝐤) (coreLabel (𝕋) (𝕋).islandLabel (.sl s)) = some (.sl s)
    exact routeCoreOf_coreLabel (routeCoreNodup X (routeTyping X)) (by cases s <;> simp [coreKinds])
  have hDl : ∀ s, (𝐤) ((𝐄𝐯).labDl s) = some (.dl s) := fun s => by
    show (𝐤) (coreLabel (𝕋) (𝕋).islandLabel (.dl s)) = some (.dl s)
    exact routeCoreOf_coreLabel (routeCoreNodup X (routeTyping X)) (by cases s <;> simp [coreKinds])
  have hclTr : coreCloseL 𝐤 (plusTrLabel X 𝐑) = false := by
    unfold coreCloseL
    rw [plusTrLabel_coreOf X]
  have hLO := leavesOut_privOutMem 𝐄𝐯 K r hcov ws' hpre (routeRail X) (routeRail_oldName X B V) hold
    (kitWiresOld X B V) hin (fun g => privTransLine
      ((plusCore X 𝐑 𝐱).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
      ws' (plusTrLabel X 𝐑) (plusIslandC X B V NT) g)
    (fun a M N ha hM => privTransLine_transAddr X B V (plusIslandC X B V NT)
      (plusEvalTableT_htr X 𝐑 𝐱 (kitIslandTableI X B V)) r ws' hpre a M N ha hM)
    _ (one_le_couponArity_kit X B V) (kit_fixed_le X B V r.program) sel starts
    (island := isIslandC (coreCloseL 𝐤))
    (Core := fun J => J.OccsAll (𝐈𝐆) ∧ J.TablesAll (fun l _ _ => l ≠ plusTrLabel X 𝐑))
    (fun i t w sg core hi hsg hcr => by
      have hb := kitDetached_bank X B V K r hcov (List.mem_of_getElem? hi) hsg
      have hCl : coreCloseL 𝐤 ((𝐄𝐯).labCl sg.1 sg.2.1) = true :=
        kitDetached_closeL X B V NT K r hcov t w sg (List.mem_of_getElem? hi) hsg
      refine ⟨isIslandC_islandCore _ (coreCloseL 𝐤) hCl hcr, islandCore_occs _ (𝐈𝐆) (fun l => l ≠ plusTrLabel X 𝐑)
        (fun l d hd => plusMatP_kitDec X B V hd) (hne (kitCloseLabel_coreOf X B V sg.1 hb)) (hne (hCu sg.1))
        (hne (hDp sg.1)) (fun _ => hne (hSl sg.1)) (fun _ => hne (hDl sg.1)) hcr⟩)
  have HI := islandsHold_of_leavesOut (coreCloseL 𝐤) (fun l a b h => by rw [(h.1 l a b rfl).1]; exact hclTr)
    (fun s h => h) _ hLO
  intro c' hw _ hi E ps hE
  have hc := (HI.walk _ hw).at (fun J hJ => by
    cases J with
    | comp f g => exact ⟨f, g, rfl⟩
    | _ => simp [isIslandC] at hJ) hi
  refine couponsIn_of_couponsAll _ (couponsAll_expandVars_of (plusLo X 𝐑 𝐱) 𝐡𝐝₀ (routeRail X)
    (plusIslandTableI X B V) (fun l => l ≠ plusTrLabel X 𝐑) (fun l u v e hl he => ?_)
    (fun b => plusMatP_cup X B V b) (fun b => plusMatP_cap X B V b) ws' c' hc.1 hc.2 hE)
  rw [plusIslandTableI, plusEvalTableT_ne X 𝐑 𝐱 _ hl] at he
  exact kitIslandTableI_couponsAll X B V he

end Kit

end SymPlGH.Paper.Section14Record
