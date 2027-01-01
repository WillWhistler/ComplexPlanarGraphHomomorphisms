module

public import SymPlGH.Paper.Section14RecordPlusEvalKit
public import SymPlGH.Paper.Section14RecordPlusEntrySlotFlowOracle
public import SymPlGH.Even.Direct.RouteStrip.RouteStripPremises
public import SymPlGH.Even.Direct.Route.RouteTableLifts
public import SymPlGH.Even.Direct.Lifted.LiftedTableLeafValue

/-!
# The readers of the entries of the evaluation table of `D⁺` (Section 14.10)

Every entry of the evaluation table of `D⁺` at the kit (`plusEvalTableT` of `kitIslandTable`) reads, at the lifted
letters of `D⁺`, one run from the left lift of its output when its label is not the label of an enlarged leaf of the
island cores, and the lifts of a leaf on its target word when it is (`kitEvalTable_lifts`):

* a map of coupon types keeps the readers and their lifts (`readLifts_mapSig`), so an entry of the route read as an
  expression of `D⁺` reads as it reads in the route (`readsInRunAt_mapSig`, `leafReads_mapSig`);
* a read crossing and a transport entry read their one reader at the left end of their output
  (`readsInRunAt_crossReadR`, `readsInRunAt_plusTableT`);
* an expression without readers reads one run and the lifts of the empty leaf (`leafReads_nil_of_readSlots`), as the
  closure coupons do.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Maps of coupon types -/

section MapSig

variable {L' : ExactFieldPresentation} {n : ℕ} {S S' : CouponSignature n}

/-- **A map of coupon types keeps the read letters.** -/
theorem readLetters_mapSig (f : Fin S.coupons → Fin S'.coupons) (hin : ∀ k, S'.input (f k) = S.input k)
    (hout : ∀ k, S'.output (f k) = S.output k) :
    ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.readLetters (Expr.mapSig f hin hout e) = Expr.readLetters e
  | _, _, .coupon k => by
      have key : ∀ {a b : List (Fin n)} (e' : Expr S' a b) (ha : a = S.input k) (hb : b = S.output k),
          Expr.readLetters (hb ▸ ha ▸ e') = Expr.readLetters e' := by
        intro a b e' ha hb
        subst ha hb
        rfl
      exact key (.coupon (f k)) (hin k) (hout k)
  | _, _, .id _ => rfl
  | _, _, .read _ => rfl
  | _, _, .comp e e' => by
      simp only [Expr.mapSig, Expr.readLetters, readLetters_mapSig f hin hout e, readLetters_mapSig f hin hout e']
  | _, _, .tensor e e' => by
      simp only [Expr.mapSig, Expr.readLetters, readLetters_mapSig f hin hout e, readLetters_mapSig f hin hout e']

variable {R R' : RecordDatum L'} {H : Type} [Group H]

/-- **A map of coupon types keeps the lifts of the readers**, at two lifted letters with the same permutations. -/
theorem readLifts_mapSig (T : LiftedLetters R n H) (T' : LiftedLetters R' n H) (hσ : T.σ = T'.σ)
    (f : Fin S.coupons → Fin S'.coupons) (hin : ∀ k, S'.input (f k) = S.input k)
    (hout : ∀ k, S'.output (f k) = S.output k) :
    ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v), T.readLifts ρ (Expr.mapSig f hin hout e) = T'.readLifts ρ e
  | ρ, _, _, .coupon k => by
      have key : ∀ {a b : List (Fin n)} (e' : Expr S' a b) (ha : a = S.input k) (hb : b = S.output k),
          T.readLifts ρ (hb ▸ ha ▸ e') = T.readLifts ρ e' := by
        intro a b e' ha hb
        subst ha hb
        rfl
      exact key (.coupon (f k)) (hin k) (hout k)
  | _, _, _, .id _ => rfl
  | ρ, _, _, .read a => by
      change [leftLift T.σ [a] ρ] = [leftLift T'.σ [a] ρ]
      rw [hσ]
  | ρ, _, _, .comp e e' => by
      change T.readLifts ρ (Expr.mapSig f hin hout e) ++ T.readLifts ρ (Expr.mapSig f hin hout e') =
        T'.readLifts ρ e ++ T'.readLifts ρ e'
      rw [readLifts_mapSig T T' hσ f hin hout ρ e, readLifts_mapSig T T' hσ f hin hout ρ e']
  | ρ, _, _, .tensor (v' := v') e e' => by
      change T.readLifts (leftLift T.σ v' ρ) (Expr.mapSig f hin hout e) ++ T.readLifts ρ (Expr.mapSig f hin hout e') =
        T'.readLifts (leftLift T'.σ v' ρ) e ++ T'.readLifts ρ e'
      rw [readLifts_mapSig T T' hσ f hin hout _ e, readLifts_mapSig T T' hσ f hin hout ρ e', hσ]

/-- **An expression read in one run is read in one run along a map of coupon types**, at two lifted letters with the
same permutations. -/
theorem readsInRunAt_mapSig (T : LiftedLetters R n H) (T' : LiftedLetters R' n H) (hσ : T.σ = T'.σ)
    (f : Fin S.coupons → Fin S'.coupons) (hin : ∀ k, S'.input (f k) = S.input k)
    (hout : ∀ k, S'.output (f k) = S.output k) {u v : List (Fin n)} {e : Expr S u v}
    (he : ∀ ρ : H, T'.readLifts ρ e = runLifts (leftLift T'.σ v ρ) ((Expr.readLetters e).map T'.σ)) (ρ : H) :
    T.readLifts ρ (Expr.mapSig f hin hout e) =
      runLifts (leftLift T.σ v ρ) ((Expr.readLetters (Expr.mapSig f hin hout e)).map T.σ) := by
  rw [readLifts_mapSig T T' hσ, readLetters_mapSig, he ρ, hσ]

/-- **An expression reading the lifts of a leaf reads them along a map of coupon types**, at two lifted letters with
the same permutations. -/
theorem leafReads_mapSig {R₀' : RecordDatum L'} (T : LiftedLetters R R₀'.letters H)
    (T' : LiftedLetters R' R₀'.letters H) (hσ : T.σ = T'.σ) {S₀ : CouponSignature R₀'.letters}
    (f : Fin S₀.coupons → Fin R₀'.signature.coupons) (hin : ∀ k, R₀'.signature.input (f k) = S₀.input k)
    (hout : ∀ k, R₀'.signature.output (f k) = S₀.output k) (lo : Letter → Fin R₀'.letters)
    {u v : List (Fin R₀'.letters)} {e : Expr S₀ u v} {Z : Word}
    (he : (∀ ρ : H, T'.readLifts ρ e = leafLiftsL (leftLift T'.σ v ρ) (Z.map fun y => T'.σ (lo y))) ∧
      Expr.readLetters e = Z.flatMap fun y => [lo y, lo (dualLetter y), lo (dualLetter y), lo y]) :
    LeafReads T lo (Expr.mapSig f hin hout e) Z :=
  ⟨fun ρ => by rw [readLifts_mapSig T T' hσ, he.1 ρ, hσ], by rw [readLetters_mapSig, he.2]⟩

end MapSig

/-! ## Expressions without readers -/

section NoReads

variable {L' : ExactFieldPresentation} {R₀ RT : RecordDatum L'} {G : Type} [Group G]
  (TL : LiftedLetters RT R₀.letters G)

/-- **An expression without readers reads the lifts of the empty leaf.** -/
theorem leafReads_nil_of_readSlots (lo : Letter → Fin R₀.letters) {u v : List (Fin R₀.letters)}
    {e : OExpr R₀.signature u v} (h : readSlots e = []) : LeafReads TL lo e [] :=
  ⟨fun ρ => by rw [readLifts_eq_nil TL h]; rfl, by rw [readLetters_eq_nil h]; rfl⟩

/-- **An expression reading no letter has no reader slot.** -/
theorem readSlots_eq_nil_of_readLetters {u v : List (Fin R₀.letters)} {e : OExpr R₀.signature u v}
    (h : Expr.readLetters e = []) : readSlots e = [] :=
  List.eq_nil_of_length_eq_zero (by rw [← length_readLetters_expr, h, List.length_nil])

end NoReads

/-! ## The table of `D⁺` -/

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
  {RT : RecordDatum (routeLetters X).K} {G : Type} [Group G] (TL : LiftedLetters RT (plusRD X R ex).letters G)

/-- **A read crossing reads one run from the left lift of its output**: its one reader, on the colour at the left end
of the output. -/
theorem readsInRunAt_crossReadR (s : Bool) (Y : Word) {e : OExpr (plusRD X R ex).signature _ _}
    (he : crossReadR X R ex s Y = some e) : ReadsInRunAt TL e := by
  obtain ⟨e₀, he₀, rfl⟩ := Option.map_eq_some_iff.mp he
  have h0 : readSlots e₀ = [] :=
    readSlots_eq_nil_of_readLetters (crossWordR_readLetters X R ex s false false Y he₀)
  intro ρ
  change TL.readLifts ρ e₀ ++ (TL.readLifts (leftLift TL.σ (Y.map (plusLo X R ex)) ρ)
      (boundedRead (S := (plusRD X R ex).signature) (plusLo X R ex (colourAt X R s false))) ++
        TL.readLifts ρ (SymPlGH.Evaluation.Odd.Record.Expr.id (S := (plusRD X R ex).signature)
          (Y.map (plusLo X R ex)))) =
    runLifts (leftLift TL.σ (plusLo X R ex (colourAt X R s false) :: Y.map (plusLo X R ex)) ρ)
      ((Expr.readLetters e₀ ++ (Expr.readLetters (boundedRead (S := (plusRD X R ex).signature)
        (plusLo X R ex (colourAt X R s false))) ++ Expr.readLetters (SymPlGH.Evaluation.Odd.Record.Expr.id
          (S := (plusRD X R ex).signature) (Y.map (plusLo X R ex))))).map TL.σ)
  rw [readLifts_eq_nil TL h0, readLetters_eq_nil h0]
  simp only [boundedRead, LiftedLetters.readLifts, Expr.readLetters, List.nil_append, List.append_nil,
    List.map_cons, List.map_nil, runLifts]
  rw [← leftLift_append]
  rfl

/-- **Every entry of the table of the expansion `D⁺` reads one run from the left lift of its output**: a
read crossing its colour, a transport entry its new current. -/
theorem readsInRunAt_plusTableT {l : ℕ} {u v : Word}
    {e : OExpr (plusRD X R ex).signature (u.map (plusLo X R ex)) (v.map (plusLo X R ex))}
    (he : plusTableT X R ex l u v = some e) : ReadsInRunAt TL e := by
  obtain ⟨-, hc | ⟨-, ht⟩⟩ := plusTableT_cases X R ex he
  · obtain ⟨s, Y, hu, hv, -, e', he', hee⟩ := crossTable_shape X R ex hc
    exact readsInRunAt_of_heq TL (by rw [hu]) (by rw [hv]) hee (readsInRunAt_crossReadR X R ex TL s Y he')
  · exact readsInRunAt_transportTableAt TL _ _ _ _ _ _ _ ht

end Route

/-! ## Expressions of a datum read in the datum with further coupons -/

section OldExpr

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e names dimOf) (ks : List PlusKey) (words : PlusKey → Word × Word)
  (table : PlusKey → List ℕ → List ℕ → K') {L' : ExactFieldPresentation} (f : ℂ → L'.K) (conj : L'.K →+* L'.K)
  {V' : Type} [Fintype V'] [DecidableEq V'] (TD TD' : EvenDatumCore K' e (typedNames V' names) (typedDimOf dimOf))
  (s : Letter → Equiv.Perm V')

/-- **An expression of a datum read in one run at the lifted letters reads in one run in the datum with further
coupons**, at lifted letters of any typed datum over the same names. -/
theorem readsInRunAt_oldExpr {u v : List (Fin (2 * names.length))} {x : OExpr (C.datum f conj).signature u v}
    (hx : ReadsInRunAt (routeLiftedU TD f conj s C) x) :
    ReadsInRunAt (routeLiftedU TD' f conj s (EvenDatumCore'.withKeys C ks words table))
      (EvenDatumCore'.oldExpr C ks words table f conj x) :=
  readsInRunAt_mapSig (routeLiftedU TD' f conj s (EvenDatumCore'.withKeys C ks words table))
    (routeLiftedU TD f conj s C) rfl _ _ _ hx

/-- **An expression of a datum reading the lifts of a leaf reads them in the datum with further coupons**, at lifted
letters of any typed datum over the same names. -/
theorem leafReads_oldExpr {u v : List (Fin (2 * names.length))} {x : OExpr (C.datum f conj).signature u v}
    {Z : Word} (hx : LeafReads (routeLiftedU TD f conj s C) C.lo x Z) :
    LeafReads (routeLiftedU TD' f conj s (EvenDatumCore'.withKeys C ks words table))
      (EvenDatumCore'.withKeys C ks words table).lo (EvenDatumCore'.oldExpr C ks words table f conj x) Z :=
  leafReads_mapSig (routeLiftedU TD' f conj s (EvenDatumCore'.withKeys C ks words table))
    (routeLiftedU TD f conj s C) rfl _ _ _ _ hx

end OldExpr

/-! ## The evaluation table at the kit -/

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

theorem leafReads_castTargetK {L' : ExactFieldPresentation} {R₀' RT : RecordDatum L'} {G : Type} [Group G]
    (TL : LiftedLetters RT R₀'.letters G) (lo : Letter → Fin R₀'.letters) {u v v' : List (Fin R₀'.letters)}
    (h : v = v') {e : OExpr R₀'.signature u v} {Z : Word} (he : LeafReads TL lo e Z) :
    LeafReads TL lo (castTarget h e) Z := by
  subst h
  exact he

attribute [local irreducible] routeDatumAt plusCore in
/-- **An entry of the island table of the route read in `D⁺`** is the entry of the route read as an expression of
`D⁺`. -/
theorem plusIslandOf_eq_some {l : ℕ} {u v : Word}
    (rt : ℕ → (u v : Word) → Option (OExpr ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).signature (u.map (routeDatumAt X (routeTyping X)).lo)
      (v.map (routeDatumAt X (routeTyping X)).lo)))
    {e : OExpr (plusRD X (routeTyping X) (kitExtra X B V)).signature (u.map (plusLo X (routeTyping X) (kitExtra X B V)))
      (v.map (plusLo X (routeTyping X) (kitExtra X B V)))}
    (he : plusIslandOf X (routeTyping X) (kitExtra X B V) rt l u v = some e) :
    ∃ e₀, rt l u v = some e₀ ∧ e = castSource (congrArg (List.map · u)
      (routeLo_eq_plusLo X (routeTyping X) (kitExtra X B V))) (castTarget (congrArg (List.map · v)
      (routeLo_eq_plusLo X (routeTyping X) (kitExtra X B V))) (plusOldExpr X (routeTyping X) (kitExtra X B V) e₀)) := by
  cases h : rt l u v with
  | none =>
      have h' : plusIslandOf X (routeTyping X) (kitExtra X B V) rt l u v = none := by
        unfold plusIslandOf
        exact (congrArg (Option.map _) h).trans rfl
      rw [h'] at he
      exact absurd he.symm (Option.some_ne_none e)
  | some e₀ =>
      have h' : plusIslandOf X (routeTyping X) (kitExtra X B V) rt l u v = some (castSource (congrArg (List.map · u)
          (routeLo_eq_plusLo X (routeTyping X) (kitExtra X B V))) (castTarget (congrArg (List.map · v)
          (routeLo_eq_plusLo X (routeTyping X) (kitExtra X B V))) (plusOldExpr X (routeTyping X) (kitExtra X B V)
            e₀))) := by
        unfold plusIslandOf
        exact congrArg (Option.map _) h
      exact ⟨e₀, rfl, (Option.some.inj (h'.symm.trans he)).symm⟩

/-- **An entry of the core table at the kit is an entry of the table of the route.** -/
theorem kitCoreTable_some {l : ℕ} {u v : Word}
    {e₀ : OExpr ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).signature (u.map (routeDatumAt X (routeTyping X)).lo)
      (v.map (routeDatumAt X (routeTyping X)).lo)}
    (h : kitCoreTable X l u v = some e₀) : (routeTableSide X).table l u v = some e₀ := by
  cases hk : routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel l with
  | none =>
      rw [kitCoreTable_eq_none X (fun k h' => by rw [hk] at h'; cases h') u v] at h
      cases h
  | some k =>
      by_cases hcl : ∃ s ch, k = .cl s ch
      · rw [kitCoreTable_eq_none X (fun k' h' => by rw [hk] at h'; cases h'; exact hcl) u v] at h
        cases h
      · push Not at hcl
        rw [← kitCoreTable_of_core X hk hcl u v]
        exact h

/-- **Every entry of the evaluation table of `D⁺` reads, at the lifted letters of `D⁺`, one run from the left lift
of its output off the labels of the enlarged leaves of the island cores, and the lifts of a leaf on its target word at
them**, for an island table every entry of which has no readers or is an entry of the table
of the route read in `D⁺`: a read crossing and a transport entry read their one reader at the left end of their
output, and an entry of the route reads in `D⁺` as it reads in the route (`routeTable_lifts`). -/
theorem plusEvalTable_lifts (ex : List PlusKey)
    (isl : ℕ → (u v : Word) → Option (OExpr (plusRD X (routeTyping X) ex).signature
      (u.map (plusLo X (routeTyping X) ex)) (v.map (plusLo X (routeTyping X) ex))))
    (hisl : ∀ l u v e, isl l u v = some e → readSlots e = [] ∨ ∃ e₀, (routeTableSide X).table l u v = some e₀ ∧
      e = castSource (congrArg (List.map · u) (routeLo_eq_plusLo X (routeTyping X) ex))
        (castTarget (congrArg (List.map · v) (routeLo_eq_plusLo X (routeTyping X) ex))
          (plusOldExpr X (routeTyping X) ex e₀)))
    (l : ℕ) (u v : Word)
    (e : OExpr (plusRD X (routeTyping X) ex).signature (u.map (plusLo X (routeTyping X) ex))
      (v.map (plusLo X (routeTyping X) ex)))
    (he : plusEvalTableT X (routeTyping X) ex isl l u v = some e) :
    (leafOfCore (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) l = false →
      ReadsInRunAt (routeLiftedU (plusTD X (routeTyping X) ex) (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) ex)) e) ∧
    (leafOfCore (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) l = true →
      ∃ Z, LeafReads (routeLiftedU (plusTD X (routeTyping X) ex) (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) ex))
        (plusLo X (routeTyping X) ex) e Z) := by
  set TLp := routeLiftedU (plusTD X (routeTyping X) ex) (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) ex)
  unfold plusEvalTableT at he
  split_ifs at he with htr
  · have hf : leafOfCore (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) l =
        false := by
      rw [htr]
      simp [leafOfCore, routeCoreOf_islandLabel_none (routeTable X (routeTyping X)).transportLabel_not_mem_islandLabels]
    exact ⟨fun _ => readsInRunAt_plusTableT X (routeTyping X) ex TLp he, fun h => by
      rw [hf] at h
      cases h⟩
  · rcases hisl l u v e he with h0 | ⟨e₀, hrt, he'⟩
    · exact ⟨fun _ => readsInRunAt_of_readSlots TLp h0, fun _ => ⟨[], leafReads_nil_of_readSlots TLp _ h0⟩⟩
    · clear he
      subst he'
      obtain ⟨h1, h2⟩ := routeTable_lifts X hrt
      refine ⟨fun hl => ?_, fun hl => ?_⟩
      · have H : ReadsInRunAt TLp (plusOldExpr X (routeTyping X) ex e₀) :=
          readsInRunAt_oldExpr _ _ _ _ _ _ _ _ _ (h1 hl)
        exact readsInRunAt_castSource TLp _ (readsInRunAt_castTarget TLp _ H)
      · obtain ⟨Z, hZ⟩ := h2 hl
        have H : LeafReads TLp (plusLo X (routeTyping X) ex) (plusOldExpr X (routeTyping X) ex e₀) Z :=
          leafReads_oldExpr _ _ _ _ _ _ _ _ _ hZ
        exact ⟨Z, leafReads_castSource TLp _ _ (leafReads_castTargetK TLp _ _ H)⟩

/-- **A closure entry of the island table at the kit has no readers**: it is a coupon read between its words. -/
theorem kitCloseTable_readSlots {l : ℕ} {u v : Word}
    {e : OExpr (plusRD X (routeTyping X) (kitExtra X B V)).signature (u.map (plusLo X (routeTyping X) (kitExtra X B V)))
      (v.map (plusLo X (routeTyping X) (kitExtra X B V)))}
    (hc : kitCloseTable X B V l u v = some e) : readSlots e = [] := by
  obtain ⟨p, -, hp⟩ := List.exists_of_findSome?_eq_some hc
  clear hc
  by_cases hpl : p.1 = l
  · rw [ite_eq_left_iff.mpr (fun h => absurd hpl h)] at hp
    obtain ⟨k', h, -, he⟩ := plusCouponAt_eq_some _ _ _ hp
    rw [he, readSlots_castTarget, readSlots_castSource]
    rfl
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hpl)] at hp
    cases hp

/-- **Every entry of the island table at the kit has no readers or is an entry of the table of the route read in
`D⁺`.** -/
theorem kitIslandTable_cases (l : ℕ) (u v : Word)
    (e : OExpr (plusRD X (routeTyping X) (kitExtra X B V)).signature (u.map (plusLo X (routeTyping X) (kitExtra X B V)))
      (v.map (plusLo X (routeTyping X) (kitExtra X B V))))
    (he : kitIslandTable X B V l u v = some e) :
    readSlots e = [] ∨ ∃ e₀, (routeTableSide X).table l u v = some e₀ ∧
      e = castSource (congrArg (List.map · u) (routeLo_eq_plusLo X (routeTyping X) (kitExtra X B V)))
        (castTarget (congrArg (List.map · v) (routeLo_eq_plusLo X (routeTyping X) (kitExtra X B V)))
          (plusOldExpr X (routeTyping X) (kitExtra X B V) e₀)) := by
  cases hc : kitCloseTable X B V l u v with
  | some e' =>
      rw [(kitIslandTable_closure X B V hc).1] at he
      cases he
      exact Or.inl (kitCloseTable_readSlots X B V hc)
  | none =>
      rw [kitIslandTable_core X B V hc] at he
      obtain ⟨e₀, he₀, rfl⟩ := plusIslandOf_eq_some X B V _ he
      exact Or.inr ⟨e₀, kitCoreTable_some X he₀, rfl⟩

end Kit

end SymPlGH.Paper.Section14Record
