module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoRouteReads
public import SymPlGH.Paper.Section14RecordPlusEntryEvalTableReadsI
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkIslandsLocals

/-!
# The letters read by the entries of the table of the island data of `D⁺` (Section 14.10)

Every entry of the table of the island data of `D⁺` at the kit (`plusIslandTableI`) reads the letters the oracle
table of the evaluation expression names (`islReads`, at the label of the transports, the strip labels and the leaf
labels of the island cores): a transport entry or a read crossing the first letter of its target, a closure, a unit
or a split nothing, a strip `Y Yᵛ` and a leaf `y yᵛ yᵛ y` for every letter of its target
(`plusIslandTableI_islReads`). So the table entries of the evaluation expansion with any rail read so
(`plusIslandX_htab`, the hypothesis `htab` of `hlet_privTurns`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit

section OldExpr

variable {L : ExactFieldPresentation} [StarRing L.K] {T : ReplayTable L.K} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ} {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (H : RouteCoupons κ (T := T) C)
  (f : ℂ → L.K) (conj : L.K →+* L.K) (nodup : κ.names.Nodup) (rotIdx : Bool → Letter → Fin C.coupons)
  (rotIn : ∀ s z, (C.couponWords (rotIdx s z)).1.map C.lo = [C.lo z, C.lo (T.L.strand s, true)])
  (rotOut : ∀ s z, (C.couponWords (rotIdx s z)).2.map C.lo = [C.lo (T.L.strand s, true), C.lo z])
  (line : Fin (C.datum f conj).letters → Bool) (ℓ₀ : Fin (C.datum f conj).letters)
  (ks : List PlusKey) (words : PlusKey → Word × Word) (table : PlusKey → List ℕ → List ℕ → L.K)

/-- **An island core entry read in the datum with further coupons reads `coreReads`** of its target. -/
theorem readLetters_oldCoreAt (coreOf : ℕ → Option CoreKind) {l : ℕ} {k : CoreKind} (hk : coreOf l = some k)
    {u v : Word} {e₀ : OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)}
    (hat : H.coreAt f conj nodup (slAtOf C f conj nodup T rotIdx rotIn rotOut line ℓ₀)
      (dlAtOf C f conj T rotIdx rotIn rotOut) (H.clAtOf f conj T.islandLabel) k u v = some e₀)
    (hu : u.map C.lo = u.map (EvenDatumCore'.withKeys C ks words table).lo)
    (hv : v.map C.lo = v.map (EvenDatumCore'.withKeys C ks words table).lo) :
    Expr.readLetters (castSource hu (castTarget hv (EvenDatumCore'.oldExpr C ks words table f conj e₀))) =
      coreReads (EvenDatumCore'.withKeys C ks words table).lo coreOf l v := by
  refine (readLetters_castSource _ _).trans ((readLetters_castTarget _ _).trans ?_)
  refine (readLetters_mapSig _ _ _ e₀).trans ?_
  exact coreAt_readLetters H f conj nodup rotIdx rotIn rotOut line ℓ₀ coreOf hk hat

end OldExpr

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
set_option hygiene false in
local notation "𝐑" => routeTyping X
set_option hygiene false in
local notation "𝐱" => kitExtra X B V
set_option hygiene false in
local notation "𝕋" => routeTable X (routeTyping X)
set_option hygiene false in
local notation "𝐤" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel

/-- **An island core entry of the route read in `D⁺` reads `coreReads`** of its target. -/
theorem readLetters_kitCore {l : ℕ} {k : CoreKind} (hk : (𝐤) l = some k) {u v : Word}
    {e₀ : OExpr ((routeDatumAt X 𝐑).datum 𝐟 𝐜).signature (u.map (routeDatumAt X 𝐑).lo) (v.map (routeDatumAt X 𝐑).lo)}
    (hat : kitCoreAt X k u v = some e₀) :
    Expr.readLetters (castSource (congrArg (List.map · u) (routeLo_eq_plusLo X 𝐑 𝐱))
      (castTarget (congrArg (List.map · v) (routeLo_eq_plusLo X 𝐑 𝐱)) (plusOldExpr X 𝐑 𝐱 e₀))) =
      coreReads (plusLo X 𝐑 𝐱) (𝐤) l v := by
  exact readLetters_oldCoreAt (routeCouponsAt X 𝐑) 𝐟 𝐜 (routeNames_nodup X 𝐑) (routeRotIdx X 𝐑) (route_rot_in X 𝐑)
    (route_rot_out X 𝐑) (routeLine X 𝐑) ((routeDatumAt X 𝐑).lo ((𝕋).L.host, false)) (plusKeysAt X 𝐑 𝐱)
    (plusWords (𝕋) (routeKeyData X 𝐑)) (plusTable (𝕋) (routeKeyData X 𝐑)) (𝐤) hk hat _ _

/-- **Every entry of the table of the island data of `D⁺` reads `islReads`** of its target: at the label of the transports the first letter of its target, at a closure, a unit and a split
nothing, at a strip `Y Yᵛ`, at a leaf `y yᵛ yᵛ y` for every letter of its target. -/
theorem plusIslandTableI_islReads {l : ℕ} {u v : Word}
    {e : OExpr (plusRD X 𝐑 𝐱).signature (u.map (plusLo X 𝐑 𝐱)) (v.map (plusLo X 𝐑 𝐱))}
    (he : plusIslandTableI X B V l u v = some e) :
    Expr.readLetters e = islReads (plusTrLabel X 𝐑) (coreStripL (𝐤)) (coreLeafL (𝐤)) (plusLo X 𝐑 𝐱) l v := by
  unfold islReads
  by_cases htr : l = plusTrLabel X 𝐑
  · subst htr
    rw [if_pos rfl]
    have he' : plusTableT X 𝐑 𝐱 (plusTrLabel X 𝐑) u v = some e := by
      rw [← plusEvalTableT_tr X 𝐑 𝐱 (kitIslandTableI X B V) u v]
      exact he
    rw [plusTableT_readLetters X 𝐑 𝐱 _ u v he', if_pos rfl]
  · rw [if_neg htr]
    have he' : kitIslandTableI X B V l u v = some e := by
      rw [← plusEvalTableT_ne X 𝐑 𝐱 (kitIslandTableI X B V) htr u v]
      exact he
    rcases kitIslandTableI_cases X B V he' with ⟨s, b, hb, rfl, -⟩ | ⟨k, e₀, hk, -, hat, heq⟩
    · have hk := kitCloseLabel_coreOf X B V s hb
      have hs : coreStripL (𝐤) (kitCloseLabel X B V s b) = false := by simp [coreStripL, hk]
      have hd : coreLeafL (𝐤) (kitCloseLabel X B V s b) = false := by simp [coreLeafL, hk]
      rw [hs, hd]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hc : kitCloseTableI X B V (kitCloseLabel X B V s b) u v = some e := by
        unfold kitIslandTableI at he'
        cases hc : kitCloseTableI X B V (kitCloseLabel X B V s b) u v with
        | some e' => rw [hc] at he'; exact he'
        | none =>
            rw [hc] at he'
            obtain ⟨e₀, he₀, -⟩ := plusIslandOf_eq_some X B V _ (by simpa using he')
            rw [kitCoreTable_eq_none X (fun k' h' => by rw [hk] at h'; cases h'; exact ⟨_, _, rfl⟩)] at he₀
            cases he₀
      exact readLetters_eq_nil (kitCloseTableI_readSlots X B V hc)
    · exact (congrArg Expr.readLetters heq).trans (readLetters_kitCore X B V hk hat)

/-- **The table entries of the evaluation expansion of the island data read `islReads`** of their targets, at every
rail and every word program (the hypothesis `htab` of `hlet_privTurns`). -/
theorem plusIslandX_htab (rail : Letter → Bool) (ws : WordProgram) :
    ∀ l s t, ∀ (E : Σ u v, OExpr (plusRD X 𝐑 𝐱).signature u v) (ps : List ℕ),
      CExpr.expandVars (datumExpansionAt (plusLo X 𝐑 𝐱) ((plusCore X 𝐑 𝐱).lo_dual_datum (f := 𝐟) (conj := 𝐜)) rail
        (plusIslandTableI X B V)) ws (.table l s t) = some (E, ps) →
        Expr.readLetters E.2.2 = islReads (plusTrLabel X 𝐑) (coreStripL (𝐤)) (coreLeafL (𝐤))
          (datumExpansionAt (plusLo X 𝐑 𝐱) ((plusCore X 𝐑 𝐱).lo_dual_datum (f := 𝐟) (conj := 𝐜)) rail
            (plusIslandTableI X B V)).letterOf l (portWordAt ws t) := by
  intro l s t E ps hE
  simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hE
  obtain ⟨e, he, rfl, -⟩ := hE
  exact plusIslandTableI_islReads X B V he

end Kit

end SymPlGH.Paper.Section14Record
