module

public import SymPlGH.Even.Direct.Route.RouteTableTurns
public import SymPlGH.Even.Direct.Route.RouteTableKinds
public import SymPlGH.Even.Direct.Route.RouteTypedLinks
public import SymPlGH.Even.Direct.OwnerStartFacts
public import SymPlGH.Even.Direct.LetterFitRoute
public import SymPlGH.Even.Direct.Table.TableFlowTransport
public import SymPlGH.Even.Direct.NodesLiveRoute
public import SymPlGH.Even.Direct.Route.RouteTableLifts
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkTableOK

/-!
# The turn slots of the coupons of the owners of the route

Lemma 14.37 (a transport reads its new current), Lemma 14.37 (the read gate of a strip),
Lemma 14.37 (the island cores: the unit and the split of the enlarged COPY and the closure read no slot).

An occurrence, a decoder and a coupon read as an identity have no turn slot (`nTurns_couponExpr_of_listOne_false`).
A table without fresh output is its table node (`couponExpr_eq_table_of_headFresh`), whose turn slots are the reader
slots of its entry (`nTurns_table`); the unit, the split and the closure of the island cores have none
(`readSlots_coreAt_cu`, `readSlots_coreAt_dp`, `readSlots_clAtOf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Generic

variable {L : ExactFieldPresentation} {R : RecordDatum L} (NT : NodeTables R.signature) (ws : WordProgram)
  (X : CompressedExpansion R.signature)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])

/-- **A coupon of no list `1` has no turn slot**: it is an occurrence, a decoder or an identity. -/
theorem nTurns_couponExpr_of_listOne_false {l s t : ℕ} (hl : NT.listOne l = false) :
    nTurns X ws letterCup (couponExpr NT ws l s t) = 0 := by
  unfold couponExpr
  simp only [hl, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i k _
    split
    · exact nTurns_decoderExpr (X := X) (ws := ws) (letterCup := letterCup) k _
    · exact nTurns_occExpr (X := X) (ws := ws) (letterCup := letterCup) k
  · rfl

/-- **The turn slots of a table node are the reader slots of its entry.** -/
theorem nTurns_table (l : ℕ) (s t : ℕ × Bool) :
    nTurns X ws letterCup (CExpr.table (S := R.signature) l s t) =
      match X.table l (portWordAt ws s) (portWordAt ws t) with
      | some e => (readSlots e).length
      | none => 0 := by
  simp only [nTurns, wordCoords, turnCoords]
  split <;> simp_all

/-- **A table of list `1` whose first output is not fresh is its table node.** -/
theorem couponExpr_eq_table_of_headFresh {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind} {chartL : ℕ → Bool}
    (hNT : NT.freshFlags = routeFreshFlags transportLabel coreOf chartL) {l s t : ℕ} (hl : NT.listOne l = true)
    (hh : headFresh transportLabel coreOf chartL l = false) :
    couponExpr NT ws l s t = .table l (s, false) (t, false) := by
  refine couponExpr_of_none hl (freshReadOf_eq_none fun ns nt b hb => ?_)
  rw [hNT, routeFreshFlags_eq] at hb
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hb
  simp [hh]

end Generic

section Cores

variable {L : ExactFieldPresentation} [StarRing L.K] {T : ReplayTable L.K} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ} {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (H : RouteCoupons κ (T := T) C)
  {f : ℂ → L.K} {conj : L.K →+* L.K} {nodup : κ.names.Nodup}
  {slAt : ∀ (s : Bool) (Y : Word), Option (OExpr (C.datum f conj).signature
    ((enlargedLegWord (T.L.strand s)).map C.lo)
    ((Y ++ (enlargedLegWord (T.L.strand s) ++ WordNode.dualWord Y)).map C.lo))}
  {dlAt : ∀ (s : Bool) (Z : Word), Option (OExpr (C.datum f conj).signature
    (([(T.L.strand s, true)] ++ (Z ++ [(T.L.strand s, false)])).map C.lo) (Z.map C.lo))}

/-- **The unit, the split and the closure of the island cores read no slot** (Lemma 14.37): the unit and the split
of the enlarged COPY are coupons of the datum beside identities and a cup of the datum, the closure one coupon. -/
theorem readSlots_coreAt_noRead (lab : IslandShape → ℕ) {k : CoreKind} (hk : (∃ s, k = .cu s) ∨ (∃ s, k = .dp s) ∨
      ∃ s ch, k = .cl s ch) {u v : Word} {e : OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)}
    (he : H.coreAt f conj nodup slAt dlAt (H.clAtOf f conj lab) k u v = some e) : readSlots e = [] := by
  rcases hk with ⟨s, rfl⟩ | ⟨s, rfl⟩ | ⟨s, ch, rfl⟩
  · simp only [RouteCoupons.coreAt] at he
    split_ifs at he with h1 h2
    cases he
    refine (readSlots_castSource _ _).trans ((readSlots_castTarget _ _).trans ?_)
    have hl : readSlots (H.legOne f conj nodup (T.L.strand s) h2) = [] :=
      (readSlots_castTarget _ _).trans ((readSlots_castSource _ _).trans rfl)
    simp [RouteCoupons.cuEntry, readSlots, hl]
  · simp only [RouteCoupons.coreAt] at he
    split_ifs at he with h1 h2
    cases he
    refine (readSlots_castSource _ _).trans ((readSlots_castTarget _ _).trans ?_)
    have hl : readSlots (H.legDup f conj nodup (T.L.strand s) h2) = [] :=
      (readSlots_castTarget _ _).trans ((readSlots_castSource _ _).trans rfl)
    have hc : readSlots (letterCupOf (R := C.datum f conj) C.lo (C.lo_dualLetter (f := f) (conj := conj))
        (T.L.strand s, false)) = [] := readSlots_letterCupOf _ _ _
    simp [RouteCoupons.dpEntry, readSlots, hl, hc]
  · exact H.readSlots_clAtOf he

end Cores

section Transport

variable {L : ExactFieldPresentation} {R : RecordDatum L} (NT : NodeTables R.signature) (ws : WordProgram)
  (X : CompressedExpansion R.signature)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (carries : Fin R.signature.coupons → Bool)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)) (free : List ℕ)

/-- A piece of the readers of the fresh outputs has no turn slot. -/
theorem nTurns_freshPiece (rl : Letter → Fin R.letters) (b : Bool) (c : ℕ) :
    nTurns X ws letterCup (freshPiece (S := R.signature) rl ws b c) = 0 := by
  cases b <;> rfl

/-- Expressions without turn slots side by side have no turn slot. -/
theorem nTurns_tensorList : ∀ (es : List (CExpr R.signature)), (∀ e ∈ es, nTurns X ws letterCup e = 0) →
    ∀ e, tensorList es = some e → nTurns X ws letterCup e = 0
  | [], _, _, h => by simp [tensorList] at h
  | [c], hs, e, h => by
      simp only [tensorList, Option.some.injEq] at h
      subst h
      exact hs c List.mem_cons_self
  | c :: d :: cs, hs, e, h => by
      simp only [tensorList] at h
      obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp h
      have h1 := hs c List.mem_cons_self
      have h2 := nTurns_tensorList (d :: cs) (fun x hx => hs x (List.mem_cons_of_mem _ hx)) e' he'
      simp only [nTurns, wordCoords, List.length_append, List.length_map] at h1 h2 ⊢
      omega

/-- A member of the pieces of the readers of a table is a reader piece. -/
theorem mem_zipWith_freshPiece (rl : Letter → Fin R.letters) :
    ∀ (flags : List Bool) (cs : List ℕ) (x : CExpr R.signature),
      x ∈ List.zipWith (freshPiece (S := R.signature) rl ws) flags cs → ∃ b c, x = freshPiece rl ws b c
  | [], _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | b :: bs, c :: cs, x, h => by
      rw [List.zipWith_cons_cons, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨b, c, rfl⟩
      · exact mem_zipWith_freshPiece rl bs cs x h

/-- The readers of the fresh or read pieces of a table have no turn slot. -/
theorem nTurns_freshPieces (rl : Letter → Fin R.letters) (flags : List Bool) (cs : List ℕ) (e : CExpr R.signature)
    (h : tensorList (List.zipWith (freshPiece (S := R.signature) rl ws) flags cs) = some e) :
    nTurns X ws letterCup e = 0 :=
  nTurns_tensorList ws X letterCup _ (fun x hx => by
    obtain ⟨b, c, rfl⟩ := mem_zipWith_freshPiece ws rl flags cs x hx
    exact nTurns_freshPiece ws X letterCup rl b c) e h

/-- **The reader of a fresh first output links its variable to the origin of that output**: in the readers of the
fresh outputs of a table whose first piece is fresh and one letter, the first variable reads the first input. -/
theorem readStep_freshRead (rl : Letter → Fin R.letters) (c : ℕ) (cs : List ℕ) (hc : (ws.word c).length = 1)
    (flags : List Bool) {e : CExpr R.signature}
    (h : tensorList (List.zipWith (freshPiece (S := R.signature) rl ws) (true :: flags) (c :: cs)) = some e)
    (vb tb : ℕ) :
    (PosSrc.var vb, PosSrc.inp 0) ∈ strandStepsF X ws letterCup carries tabOrig tabSteps free e vb tb := by
  have hp : (PosSrc.var vb, PosSrc.inp 0) ∈ strandStepsF X ws letterCup carries tabOrig tabSteps free
      (freshPiece (S := R.signature) rl ws true c) vb tb := by
    simp [freshPiece, strandStepsF, occReadNode, outOrigins, PosSrc.through, portWordAt, hc, nVars, CExpr.varKinds]
  cases flags with
  | nil =>
      cases cs with
      | nil =>
          simp only [List.zipWith_cons_cons, List.zipWith_nil_left, tensorList, Option.some.injEq] at h
          subst h
          exact hp
      | cons _ _ =>
          simp only [List.zipWith_cons_cons, List.zipWith_nil_left, tensorList, Option.some.injEq] at h
          subst h
          exact hp
  | cons b bs =>
      cases cs with
      | nil =>
          simp only [List.zipWith_cons_cons, List.zipWith_nil_right, tensorList, Option.some.injEq] at h
          subst h
          exact hp
      | cons d ds =>
          simp only [List.zipWith_cons_cons, tensorList] at h
          obtain ⟨e', -, rfl⟩ := Option.map_eq_some_iff.mp h
          exact List.mem_append_left _ hp

/-- An expression that is no occurrence reads no occurrence. -/
theorem occReadNode_of_ne_occ {f : CExpr R.signature} (hf : ∀ k, f ≠ .occ k) (g : CExpr R.signature) :
    occReadNode carries f g = false := by
  unfold occReadNode
  split
  · rename_i k _
    exact absurd rfl (hf k)
  · rfl

/-- **The turn slot of the head of a table read at its first output is linked to the variable of its reader**: a
table of list `1` whose first origin is its turn slot `0`, whose fresh readers link their first variable to their
first input, and whose input readers have no turn slot and are no occurrence. -/
theorem turnVar_couponExpr {l s t : ℕ} (hL : NT.listOne l = true) {fr : CExpr R.signature}
    (hfr : freshReadOf NT ws l s t = some fr)
    (hstep : ∀ vb tb,
      (PosSrc.var vb, PosSrc.inp 0) ∈ strandStepsF X ws letterCup carries tabOrig tabSteps free fr vb tb)
    (horig : (tabOrig l (s, false) (t, false)).getD 0 .occOut = .turn 0)
    (hri : ∀ ri, inReadOf NT ws l s t = some ri → nTurns X ws letterCup ri = 0 ∧ ∀ k, ri ≠ .occ k) (vb tb : ℕ) :
    ∃ v, (PosSrc.var v, PosSrc.turn tb) ∈
      strandStepsF X ws letterCup carries tabOrig tabSteps free (couponExpr NT ws l s t) vb tb := by
  have hT : ∀ vb' tb', ∃ v, (PosSrc.var v, PosSrc.turn tb') ∈
      strandStepsF X ws letterCup carries tabOrig tabSteps free (tableExpr NT ws l s t) vb' tb' := by
    intro vb' tb'
    rw [tableExpr_of_some hfr]
    have hthr : PosSrc.through (outOrigins X ws letterCup tabOrig (CExpr.table (S := R.signature) l (s, false)
        (t, false)) vb' tb') (PosSrc.inp 0) = PosSrc.turn tb' := by
      simp only [PosSrc.through, outOrigins]
      rw [getD_map_occOut _ rfl, horig]
      rfl
    refine ⟨vb' + nVars (CExpr.table (S := R.signature) l (s, false) (t, false)), ?_⟩
    simp only [strandStepsF, occReadNode, Bool.false_eq_true, ↓reduceIte]
    refine List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_, hstep _ _, ?_⟩, ?_⟩)
    · rw [hthr]
      rfl
    · simp
  unfold couponExpr
  simp only [hL, ↓reduceIte]
  split
  · rename_i ri hri'
    obtain ⟨h0, hocc⟩ := hri ri hri'
    obtain ⟨v, hv⟩ := hT (vb + nVars ri) (tb + nTurns X ws letterCup ri)
    refine ⟨v, ?_⟩
    have hmem : (PosSrc.var v, PosSrc.turn (tb + nTurns X ws letterCup ri)) ∈
        strandStepsF X ws letterCup carries tabOrig tabSteps free (.comp ri (tableExpr NT ws l s t)) vb tb := by
      simp only [strandStepsF, occReadNode_of_ne_occ carries hocc, Bool.false_eq_true, ↓reduceIte]
      refine List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_, hv, by simp [PosSrc.through]⟩, ?_⟩)
      simp
    rw [h0, Nat.add_zero] at hmem
    exact hmem
  · exact hT vb tb

/-- The turn slots of a composite are those of its arms. -/
theorem nTurns_comp (f g : CExpr R.signature) :
    nTurns X ws letterCup (.comp f g) = nTurns X ws letterCup f + nTurns X ws letterCup g := by
  simp [nTurns, wordCoords]

/-- The readers of the fresh outputs of a table have no turn slot. -/
theorem nTurns_freshReadOf {l s t : ℕ} {r : CExpr R.signature} (h : freshReadOf NT ws l s t = some r) :
    nTurns X ws letterCup r = 0 := by
  unfold freshReadOf at h
  split at h
  · exact nTurns_freshPieces ws X letterCup _ _ _ r h
  · cases h

/-- The readers of the read inputs of a table have no turn slot. -/
theorem nTurns_inReadOf {l s t : ℕ} {r : CExpr R.signature} (h : inReadOf NT ws l s t = some r) :
    nTurns X ws letterCup r = 0 := by
  unfold inReadOf at h
  split at h
  · cases h
  · split at h
    · exact nTurns_freshPieces ws X letterCup _ _ _ r h
    · cases h

/-- **A compiled table of list `1` has the turn slots of its table node.** -/
theorem nTurns_couponExpr_of_listOne {l s t : ℕ} (hL : NT.listOne l = true) :
    nTurns X ws letterCup (couponExpr NT ws l s t) =
      nTurns X ws letterCup (CExpr.table (S := R.signature) l (s, false) (t, false)) := by
  have hT : nTurns X ws letterCup (tableExpr NT ws l s t) =
      nTurns X ws letterCup (CExpr.table (S := R.signature) l (s, false) (t, false)) := by
    unfold tableExpr
    split
    · rename_i r hr
      rw [nTurns_comp, nTurns_freshReadOf NT ws X letterCup hr, Nat.add_zero]
    · rfl
  unfold couponExpr
  simp only [hL, ↓reduceIte]
  split
  · rename_i r hr
    rw [nTurns_comp, nTurns_inReadOf NT ws X letterCup hr, Nat.zero_add, hT]
  · exact hT

/-- Expressions equal across equalities of their words have the same reader slots. -/
theorem readSlots_eq_of_heq {u₁ v₁ u₂ v₂ : List (Fin R.letters)} (e₁ : OExpr R.signature u₁ v₁)
    (e₂ : OExpr R.signature u₂ v₂) (hu : u₁ = u₂) (hv : v₁ = v₂) (h : HEq e₁ e₂) : readSlots e₁ = readSlots e₂ := by
  subst hu hv
  rw [eq_of_heq h]

end Transport

section TurnVar

variable {L : ExactFieldPresentation} {R : RecordDatum L} (NT : NodeTables R.signature) (ws : WordProgram)
  (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)) (segs : ℕ → List (ℕ × Bool × Bool × ℕ))
  (X : CompressedExpansion R.signature)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (carries : Fin R.signature.coupons → Bool)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)) (ws0 : WordProgram) (S : ℕ × ℕ → Prop)

/-- **A compiled coupon with at most one turn slot, linked to a text variable, has its turn slots read by the text.** -/
theorem tableTurnsAt_of_turnVar {c : ℕ × ℕ × ℕ}
    (h1 : nTurns X ws letterCup (couponExpr NT ws c.1 (ra c.2.1) (ra c.2.2)) ≤ 1)
    (hv : ∀ vb tb, ∃ v, (PosSrc.var v, PosSrc.turn tb) ∈ strandStepsF X ws letterCup carries tabOrig tabSteps []
      (couponExpr NT ws c.1 (ra c.2.1) (ra c.2.2)) vb tb) :
    TableTurnsAt NT ws ra cutsAt segs X letterCup carries tabOrig tabSteps ws0 S c := by
  intro vb tb i hi
  obtain rfl : i = 0 := by omega
  obtain ⟨v, hmem⟩ := hv vb tb
  refine Or.inr ⟨v, ?_⟩
  rw [Nat.add_zero]
  exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨hmem, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩)

/-- **The turn slot of a transport of the route is read by the reader of its new current** (Lemmas 14.24 and 14.37): a
transport of list `1` with fresh first output, its target starting with a piece of one letter, with at most one turn
slot. -/
theorem tableTurnsAt_transport_route {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind} {chartL : ℕ → Bool}
    (hNT : NT.freshFlags = routeFreshFlags transportLabel coreOf chartL) {c : ℕ × ℕ × ℕ}
    (hL : NT.listOne c.1 = true) (hl : c.1 = transportLabel)
    (hhead : ∃ d ds, spinePieces ws (ra c.2.2) = d :: ds ∧ (ws.word d).length = 1)
    (h1 : nTurns X ws letterCup (CExpr.table (S := R.signature) c.1 (ra c.2.1, false) (ra c.2.2, false)) ≤ 1) :
    TableTurnsAt NT ws ra cutsAt segs X letterCup carries (routeTabOrig transportLabel coreOf ws) tabSteps ws0 S c := by
  obtain ⟨d, ds, hsp, hd⟩ := hhead
  have hhf : headFresh transportLabel coreOf chartL c.1 = true := by
    simp [headFresh, tableSrcAt, lineOut, hl]
  have hflags : pieceFlags NT ws c.1 (ra c.2.1) (ra c.2.2) = true :: List.replicate ds.length false := by
    unfold pieceFlags
    rw [hNT, routeFreshFlags_eq, hsp]
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, hhf]
    simp [Function.comp_def, List.map_const']
  obtain ⟨fr, hfr⟩ : ∃ fr, freshReadOf NT ws c.1 (ra c.2.1) (ra c.2.2) = some fr := by
    unfold freshReadOf
    rw [hflags, hsp]
    simp only [List.any_cons, id_eq, Bool.true_or, ↓reduceIte, List.zipWith_cons_cons]
    cases hz : List.zipWith (freshPiece (S := R.signature) NT.readLetter ws) (List.replicate ds.length false) ds with
    | nil => exact ⟨_, rfl⟩
    | cons x xs =>
        obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.mp (show (tensorList (x :: xs)).isSome = true from by
          clear hz
          induction xs generalizing x with
          | nil => rfl
          | cons y ys ih => simp [tensorList, ih y])
        exact ⟨.tensor (freshPiece NT.readLetter ws true d) r', by simp [tensorList, hr']⟩
  have hfr' := hfr
  unfold freshReadOf at hfr'
  rw [hflags, hsp] at hfr'
  simp only [List.any_cons, id_eq, Bool.true_or, ↓reduceIte] at hfr'
  refine tableTurnsAt_of_turnVar NT ws ra cutsAt segs X letterCup carries _ tabSteps ws0 S ?_ ?_
  · rw [nTurns_couponExpr_of_listOne NT ws X letterCup hL]
    exact h1
  · intro vb tb
    refine turnVar_couponExpr NT ws X letterCup carries _ tabSteps [] hL hfr
      (fun vb' tb' => readStep_freshRead ws X letterCup carries _ tabSteps [] NT.readLetter d ds hd _ hfr' vb' tb')
      ?_ (fun ri hri => ⟨nTurns_inReadOf NT ws X letterCup hri, ?_⟩) vb tb
    · rw [routeTabOrig_transport hl]
      rfl
    · unfold inReadOf at hri
      rw [hfr] at hri
      simp only at hri
      split at hri
      · intro k
        refine tensorList_ne_occ _ (fun e he k' => ?_) ri hri k
        obtain ⟨b, x, rfl⟩ := mem_zipWith_freshPiece ws NT.readLetter _ _ e he
        cases b <;> simp [freshPiece]
      · cases hri

end TurnVar

section Route

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **A strip entry of the route is the read gate of an old far word** (Lemma 14.37): its target is the far
word, the leg and the dual of the far word, the far letters are old, and it has two reader slots per far letter: its
gates read no slot. -/
theorem route_slEntry {l : ℕ} {s : Bool} {u v : Word}
    (hk : routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel l = some (.sl s))
    {e : OExpr (routeRd X).signature (u.map (routeEx X).letterOf) (v.map (routeEx X).letterOf)}
    (he : (routeTableSide X).table l u v = some e) :
    v = RouteCoupons.farWordOf v ++ (enlargedLegWord ((routeTable X (routeTyping X)).L.strand s) ++
        WordNode.dualWord (RouteCoupons.farWordOf v)) ∧
      (∀ y ∈ RouteCoupons.farWordOf v, y.1 ∈ (routeTable X (routeTyping X)).oldLetters) ∧
      (readSlots e).length = (RouteCoupons.farWordOf v).length + (RouteCoupons.farWordOf v).length := by
  rw [routeTableSide_table, RouteCoupons.routeCoreTable_of_some (h := hk)] at he
  simp only [RouteCoupons.coreAt] at he
  by_cases h : u = enlargedLegWord ((routeTable X (routeTyping X)).L.strand s) ∧
      v = RouteCoupons.farWordOf v ++ (enlargedLegWord ((routeTable X (routeTyping X)).L.strand s) ++
        WordNode.dualWord (RouteCoupons.farWordOf v))
  · rw [dite_eq_left h] at he
    obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp he
    unfold slAtOf at he'
    split_ifs at he' with hY
    cases he'
    refine ⟨h.2, hY.1, ?_⟩
    refine (congrArg List.length ((readSlots_castSource _ _).trans ((readSlots_castTarget _ _).trans
      (readSlots_castTarget _ _)))).trans
      ((length_readSlots_readFold _ _ _ _ (fun a Q => readSlots_of_forcedBy _
        (forcedBy_stripGate (good := fun _ => True) (fun _ => trivial) (fun _ => trivial) (fun _ _ => trivial) a Q))
        _ _).trans ?_)
    simp only [List.length_map]
    omega
  · rw [dite_eq_right h] at he
    cases he

/-- **A leaf entry of the route has four reader slots per letter of its word** (Lemma 14.37): the read cup and the read
cap of every letter, beside rail coupons and a genuine cap. -/
theorem route_dlEntry {l : ℕ} {s : Bool} {u v : Word}
    (hk : routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel l = some (.dl s))
    {e : OExpr (routeRd X).signature (u.map (routeEx X).letterOf) (v.map (routeEx X).letterOf)}
    (he : (routeTableSide X).table l u v = some e) : (readSlots e).length = 4 * v.length := by
  rw [routeTableSide_table] at he
  obtain ⟨hu, rfl⟩ := routeCoreTable_leaf (routeCouponsAt X (routeTyping X)) _ _ _ _ _ _ _ hk u v e he
  refine (congrArg List.length (readSlots_castSource _ _)).trans ?_
  exact length_readSlots_leafFold (fun b => readSlots_letterCupOf _ _ b) (fun b => readSlots_letterCapOf _ _ b)
    (fun z => (readSlots_castTarget _ _).trans ((readSlots_castSource _ _).trans rfl)) _
    (readSlots_letterCapOf _ _ _) v

/-- **The transport label of the route is no label of an island core.** -/
theorem routeCoreOf_transportLabel :
    routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
      (routeTable X (routeTyping X)).transportLabel = none := by
  rcases hk : routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
      (routeTable X (routeTyping X)).transportLabel with _ | k
  · rfl
  · obtain ⟨hl, -⟩ := routeCoreOf_mem hk
    exfalso
    cases k <;> simp only [coreLabel] at hl <;>
      exact (routeTable X (routeTyping X)).islandLabel_ne_transportLabel _ hl.symm

/-- **A transport entry of the route has one reader slot** (Lemma 14.37): it is the transport read
of a current through a
word, whose fold of letter transports reads no slot. -/
theorem route_transportReads (l : ℕ) (u w : Word)
    (e : OExpr (routeRd X).signature (u.map (routeEx X).letterOf) (w.map (routeEx X).letterOf))
    (hl : l = (routeTable X (routeTyping X)).transportLabel) (he : (routeEx X).table l u w = some e) :
    (readSlots e).length ≤ 1 := by
  subst hl
  have hT := RouteCoupons.routeCoreTable_transportTable (H := routeCouponsAt X (routeTyping X))
    (nodup := routeNames_nodup X (routeTyping X))
    (chartAt := routeChartAt X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))
    (slAt := slAtOf (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routeNames_nodup X (routeTyping X)) (routeTable X (routeTyping X))
      (routeRotIdx X (routeTyping X)) (route_rot_in X (routeTyping X)) (route_rot_out X (routeTyping X))
      (routeLine X (routeTyping X))
      ((routeDatumAt X (routeTyping X)).lo ((routeTable X (routeTyping X)).L.host, false)))
    (dlAt := dlAtOf (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routeTable X (routeTyping X)) (routeRotIdx X (routeTyping X))
      (route_rot_in X (routeTyping X)) (route_rot_out X (routeTyping X)))
    (clAt := (routeCouponsAt X (routeTyping X)).clAtOf (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routeTable X (routeTyping X)).islandLabel)
    (rail := routeRail X) (transportLabel := (routeTable X (routeTyping X)).transportLabel)
    (coreOf := routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
    (stripAt := routeStripAt X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))
    (tNot := fun s h => ((routeTable X (routeTyping X)).chartsApart s _ h).2.2.2.2.2 rfl)
    (hco := routeCoreOf_transportLabel X)
  obtain ⟨Y, N, rfl, rfl, hHE⟩ := hT u w e he
  rw [readSlots_eq_of_heq e _ (by simp only [List.map_append, List.map_cons, List.map_nil]; rfl) rfl hHE]
  show (readSlots (transportRead _ _ _ _ _ _ Y N)).length ≤ 1
  unfold transportRead
  rw [readSlots]
  erw [SymPlGH.Evaluation.Odd.Record.EvenProg.readSlots_transportFold]
  simp [boundedRead, readSlots]

end Route

end SymPlGH.Record.Direct
