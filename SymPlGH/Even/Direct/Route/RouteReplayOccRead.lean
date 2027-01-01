module

public import SymPlGH.Even.Direct.Route.RouteTextOccs
public import SymPlGH.Even.Direct.Route.RouteCouponLeaves
public import SymPlGH.Even.Direct.AnchoredMapAddr
public import SymPlGH.Even.Direct.Route.RouteCutReps
public import SymPlGH.Even.Direct.Route.RouteFamMarks

/-!
# Every occurrence of the compiled replay is read or carries positions

Lemmas 14.36 and 14.37: every occurrence of the compressed expression of a state with the
readers at the cuts carries positions or is read at its output (`CExpr.OccReadS`; `occReadS_compressReplayC`, at the
route `routeCompressReplayC_occReadS`), and so is every expression with its ports moved (`occReadS_mapAddr`).

An occurrence is written only inside the expression of its coupon, `occExpr` (the occurrence followed by the readers of
its output word) or `decoderExpr` (followed by the readers of its output word but the leg, beside the identity of the
leg); both are read at their output, whatever coupons carry. The elimination, the closing product, the readers and the
recipes assemble expressions by products and compositions, which keep the property
(`CExpr.CompClosed`, the recursion of `occsAll_compressReplayC`). So is the expression of an entry of the walk of the
route, the compiled replay with its ports moved by the renaming table (`routeExpr_occReadS`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Closed

variable {n : ℕ} {S : CouponSignature n}

/-- **A property of compressed expressions closed under products and compositions**, holding at every node but the
occurrences. -/
structure CExpr.CompClosed (Q : CExpr S → Prop) : Prop where
  comp : ∀ {f g : CExpr S}, Q f → Q g → Q (.comp f g)
  tensor : ∀ {f g : CExpr S}, Q f → Q g → Q (.tensor f g)
  identity : ∀ q, Q (.identity q)
  cup : ∀ q, Q (.cup q)
  cap : ∀ q, Q (.cap q)
  select : ∀ ls, Q (.select ls)
  read : ∀ a, Q (.read a)
  table : ∀ l s t, Q (.table l s t)

variable {Q : CExpr S → Prop} (hQ : CExpr.CompClosed Q)
include hQ

/-- An identity row satisfies the closed property. -/
theorem compClosed_idRow (e0 : ℕ) (addr : ℕ → ℕ) : ∀ row : List (ℕ × Bool), Q (idRow (S := S) e0 addr row)
  | [] => hQ.identity _
  | _ :: row => hQ.tensor (hQ.identity _) (compClosed_idRow e0 addr row)

/-- Rotating an expression keeps the closed property. -/
theorem compClosed_rotateExpr (w : ℕ × Bool) {c idRest : CExpr S} (hc : Q c) (hi : Q idRest) :
    Q (rotateExpr w c idRest) :=
  hQ.comp (hQ.comp (hQ.cup _) (hQ.tensor (hQ.tensor (hQ.identity _) hc) (hQ.identity _)))
    (hQ.tensor (hQ.tensor (hQ.cap _) hi) (hQ.identity _))

/-- Capping keeps the closed property. -/
theorem compClosed_capNode (e0 : ℕ) (addr : ℕ → ℕ) (p' : ℕ × Bool) (row : List (ℕ × Bool)) {c : CExpr S}
    (hc : Q c) : Q (capNode e0 addr p' row c) :=
  hQ.comp hc (hQ.tensor (hQ.cap _) (compClosed_idRow hQ e0 addr row))

/-- Iterated rotation keeps the closed property. -/
theorem compClosed_rotK (e0 : ℕ) (addr : ℕ → ℕ) :
    ∀ (k : ℕ) (x : List (ℕ × Bool) × CExpr S), Q x.2 → Q (rotK e0 addr k x).2
  | 0, _, h => h
  | _ + 1, ([], _), h => h
  | k + 1, (p :: row, c), h => by
      rw [rotK]
      exact compClosed_rotK e0 addr k _ (compClosed_rotateExpr hQ _ h (compClosed_idRow hQ e0 addr row))

/-- Fusion keeps the closed property. -/
theorem compClosed_fuseNodes (e0 : ℕ) (addr : ℕ → ℕ) (e : ℕ) (b : Bool) {x y : List (ℕ × Bool) × CExpr S}
    (hx : Q x.2) (hy : Q y.2) : Q (fuseNodes e0 addr e b x y).2 :=
  compClosed_capNode hQ e0 addr _ _ (compClosed_rotK hQ e0 addr _ _
    (hQ.tensor (compClosed_rotK hQ e0 addr _ x hx) (compClosed_rotK hQ e0 addr _ y hy)))

/-- Capping a loop keeps the closed property. -/
theorem compClosed_capLoop (e0 : ℕ) (addr : ℕ → ℕ) (e : ℕ) (b : Bool) {x : List (ℕ × Bool) × CExpr S}
    (hx : Q x.2) : Q (capLoop e0 addr e b x).2 :=
  compClosed_capNode hQ e0 addr _ _ (compClosed_rotK hQ e0 addr _ x hx)

/-- An elimination step keeps the closed property. -/
theorem compClosed_elimStep (e0 : ℕ) (addr : ℕ → ℕ) {nodes : List (List (ℕ × Bool) × CExpr S)}
    (h : ∀ x ∈ nodes, Q x.2) : ∀ x ∈ elimStep e0 addr nodes, Q x.2 := by
  unfold elimStep
  cases hf : fuseSplit nodes with
  | some q =>
      obtain ⟨p, x, y, rest⟩ := q
      obtain ⟨perm, -, -⟩ := fuseSplit_spec hf
      have hx := h x (perm.symm.subset List.mem_cons_self)
      have hy := h y (perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self))
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact compClosed_fuseNodes hQ e0 addr _ _ hx hy
      · exact h z (perm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))
  | none =>
      cases hc : capSplit nodes with
      | some q =>
          obtain ⟨p, x, rest⟩ := q
          obtain ⟨perm, -, -⟩ := capSplit_spec hc
          have hx := h x (perm.symm.subset List.mem_cons_self)
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact compClosed_capLoop hQ e0 addr _ _ hx
          · exact h z (perm.symm.subset (List.mem_cons_of_mem _ hz))
      | none => exact h

/-- Elimination keeps the closed property. -/
theorem compClosed_eliminate (e0 : ℕ) (addr : ℕ → ℕ) :
    ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × CExpr S)), (∀ x ∈ nodes, Q x.2) →
      ∀ x ∈ eliminate e0 addr k nodes, Q x.2
  | 0, _, h => h
  | k + 1, _, h => compClosed_eliminate e0 addr k _ (compClosed_elimStep hQ e0 addr h)

/-- Closing the nodes keeps the closed property. -/
theorem compClosed_closeNodes (e0 : ℕ) :
    ∀ nodes : List (List (ℕ × Bool) × CExpr S), (∀ x ∈ nodes, Q x.2) → Q (closeNodes e0 nodes)
  | [], _ => hQ.identity _
  | x :: rest, h => hQ.tensor (h x List.mem_cons_self)
      (compClosed_closeNodes e0 rest fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- A read layer over a piece with the closed property has it. -/
theorem compClosed_readLayer (e0 : ℕ) (addr : ℕ → ℕ) (q0 : ℕ × Bool) {piece : CExpr S} (hp : Q piece) :
    ∀ row : List (ℕ × Bool), Q (readLayer e0 addr q0 piece row)
  | [] => hQ.identity _
  | q :: row => by
      refine hQ.tensor ?_ (compClosed_readLayer e0 addr q0 hp row)
      split
      · exact hp
      · exact hQ.identity _

/-- A read piece has the closed property. -/
theorem compClosed_readPiece (a : Fin n) (u : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool)) : Q (readPiece (S := S) a u) :=
  hQ.tensor (hQ.identity _) (hQ.tensor (hQ.comp (hQ.identity _) (hQ.read _)) (hQ.identity _))

/-- Adding reads keeps the closed property. -/
theorem compClosed_withReads (letter : ℕ × Bool → Fin n) (endOf : ℕ → Bool) (e0 : ℕ) (addr : ℕ → ℕ)
    (row : List (ℕ × Bool)) :
    ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr S), Q c →
      Q (withReads letter endOf e0 addr row pieces c)
  | [], _, h => h
  | st :: pieces, c, h => by
      have h' : Q (if readPort endOf st ∈ row then
          CExpr.comp c (readLayer e0 addr (readPort endOf st) (readPieceOf letter endOf st) row) else c) := by
        split
        · exact hQ.comp h (compClosed_readLayer hQ e0 addr _ (compClosed_readPiece hQ _ _) row)
        · exact h
      exact compClosed_withReads letter endOf e0 addr row pieces _ h'

/-- A tensor of expressions with the closed property has it. -/
theorem compClosed_tensorList :
    ∀ (cs : List (CExpr S)) (r : CExpr S), (∀ c ∈ cs, Q c) → tensorList cs = some r → Q r
  | [], _, _, h => absurd h (by simp [tensorList])
  | [c], r, hc, h => by
      simp only [tensorList, Option.some.injEq] at h
      subst h
      exact hc _ List.mem_cons_self
  | c :: c' :: cs, r, hc, h => by
      simp only [tensorList, Option.map_eq_some_iff] at h
      obtain ⟨r', hr', rfl⟩ := h
      exact hQ.tensor (hc c List.mem_cons_self) (compClosed_tensorList (c' :: cs) r'
        (fun d hd => hc d (List.mem_cons_of_mem _ hd)) hr')

/-- Fresh pieces have the closed property. -/
theorem compClosed_zipFresh (rl : Letter → Fin n) (ws : WordProgram) :
    ∀ (fs : List Bool) (cs : List ℕ), ∀ c ∈ List.zipWith (freshPiece (S := S) rl ws) fs cs, Q c
  | [], _, c, hc => absurd hc (by simp)
  | _ :: _, [], c, hc => absurd hc (by simp)
  | f :: fs, x :: cs, c, hc => by
      simp only [List.zipWith_cons_cons, List.mem_cons] at hc
      rcases hc with rfl | hc
      · unfold freshPiece
        split
        · exact hQ.comp (hQ.identity _) (hQ.read _)
        · exact hQ.identity _
      · exact compClosed_zipFresh rl ws fs cs c hc

/-- A fresh read has the closed property. -/
theorem compClosed_freshReadOf (NT : NodeTables S) (ws : WordProgram) (l s t : ℕ) {r : CExpr S}
    (h : freshReadOf NT ws l s t = some r) : Q r := by
  unfold freshReadOf at h
  split at h
  · exact compClosed_tensorList hQ _ _ (compClosed_zipFresh hQ NT.readLetter ws _ _) h
  · exact absurd h (by simp)

/-- An input read has the closed property. -/
theorem compClosed_inReadOf (NT : NodeTables S) (ws : WordProgram) (l s t : ℕ) {r : CExpr S}
    (h : inReadOf NT ws l s t = some r) : Q r := by
  unfold inReadOf at h
  split at h
  · exact absurd h (by simp)
  · split at h
    · exact compClosed_tensorList hQ _ _ (compClosed_zipFresh hQ NT.readLetter ws _ _) h
    · exact absurd h (by simp)

/-- A table expression has the closed property. -/
theorem compClosed_tableExpr (NT : NodeTables S) (ws : WordProgram) (l s t : ℕ) : Q (tableExpr NT ws l s t) := by
  unfold tableExpr
  split
  · rename_i r hr
    exact hQ.comp (hQ.table _ _ _) (compClosed_freshReadOf hQ NT ws l s t hr)
  · exact hQ.table _ _ _

/-- A coupon expression has the closed property when occurrences and decoders do. -/
theorem compClosed_couponExpr (hocc : ∀ k, Q (occExpr k)) (hdec : ∀ k r, Q (decoderExpr k r)) (NT : NodeTables S)
    (ws : WordProgram) (l s t : ℕ) : Q (couponExpr NT ws l s t) := by
  unfold couponExpr
  split
  · cases hri : inReadOf NT ws l s t with
    | some ri => exact hQ.comp (compClosed_inReadOf hQ NT ws l s t hri) (compClosed_tableExpr hQ NT ws l s t)
    | none => exact compClosed_tableExpr hQ NT ws l s t
  · split
    · split
      · exact hdec _ _
      · exact hocc _
    · exact hQ.identity _

/-- The translated recipe has the closed property when its coupons and caps do. -/
theorem compClosed_translateRecipeCut (ra : ℕ → ℕ) (couponOf : ℕ → ℕ → ℕ → CExpr S) (capOf : ℕ → CExpr S)
    (hc : ∀ l s t, Q (couponOf l s t)) (hcap : ∀ w, Q (capOf w)) :
    ∀ recipe : SymPlGH.Record.Direct.Expr, Q (translateRecipeCut ra couponOf capOf recipe)
  | .coupon l _ _ => hc l _ _
  | .identity _ => hQ.identity _
  | .cup _ => hQ.cup _
  | .cap w => hcap w
  | .comp f g => hQ.comp (compClosed_translateRecipeCut ra couponOf capOf hc hcap f)
      (compClosed_translateRecipeCut ra couponOf capOf hc hcap g)
  | .tensor f g => hQ.tensor (compClosed_translateRecipeCut ra couponOf capOf hc hcap f)
      (compClosed_translateRecipeCut ra couponOf capOf hc hcap g)

variable {K : Type} [Field K] [StarRing K]

/-- The node expression has the closed property when its parts do. -/
theorem compClosed_nodeExprC (hocc : ∀ k, Q (occExpr k)) (hdec : ∀ k r, Q (decoderExpr k r)) (NT : NodeTables S)
    (T : ReplayTable K) (ws₀ ws : WordProgram) (addr ra : ℕ → ℕ) (capOf : ℕ → CExpr S) (v : MacroVertex)
    (hNT : ∀ ws' addr' l row, Q (NT.listOneNode ws' addr' l row)) (hcap : ∀ w, Q (capOf w)) :
    Q (nodeExprC NT T ws₀ ws addr ra capOf v) := by
  obtain ⟨kind, row⟩ := v
  cases kind with
  | inl l =>
      unfold nodeExprC nodeExpr
      dsimp only
      split
      · exact hNT _ _ _ _
      · split
        · exact hocc _
        · exact hQ.identity _
  | inr recipe =>
      exact compClosed_translateRecipeCut hQ ra _ capOf (compClosed_couponExpr hQ hocc hdec NT ws) hcap recipe

/-- **A property closed under products and compositions holds at the compressed expression of a state with the
readers at the cuts** when it holds at the occurrences of the coupons, at the nodes of list `1` and at the caps. -/
theorem compClosed_compressReplayC (hocc : ∀ k, Q (occExpr k)) (hdec : ∀ k r, Q (decoderExpr k r))
    (X : CompressedExpansion S) (NT : NodeTables S) (T : ReplayTable K)
    (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ) (capOf : MacroState → ℕ → CExpr S)
    (p : MacroState) (hNT : ∀ ws' addr' l row, Q (NT.listOneNode ws' addr' l row)) (hcap : ∀ w, Q (capOf p w)) :
    Q (compressReplayC X NT T progOf addrOf raOf capOf p) := by
  unfold compressReplayC
  refine compClosed_closeNodes hQ _ _ (compClosed_eliminate hQ _ _ _ _ fun x hx => ?_)
  unfold drawingNodes at hx
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
  exact compClosed_withReads hQ _ _ _ _ _ _ _ (compClosed_nodeExprC hQ hocc hdec NT T _ _ _ _ _ v hNT hcap)

end Closed

section Reads

variable {n : ℕ} {S : CouponSignature n} (carries : Fin S.coupons → Bool)

/-- **Being read or carrying at every occurrence is closed under products and compositions.** -/
theorem compClosed_occReadS : CExpr.CompClosed (CExpr.OccReadS (S := S) carries) where
  comp hf hg := Or.inr ⟨hf, hg⟩
  tensor hf hg := ⟨hf, hg⟩
  identity _ := trivial
  cup _ := trivial
  cap _ := trivial
  select _ := trivial
  read _ := trivial
  table _ _ _ := trivial

/-- **The occurrence of a coupon is read at its output** or carries positions. -/
theorem occReadS_occExpr (k : Fin S.coupons) : CExpr.OccReadS carries (occExpr k) := by
  refine Or.inr ⟨trivial, ?_⟩
  cases h : carries k
  · exact Or.inl (by simp [occReadNode, h])
  · exact Or.inr ⟨h, trivial⟩

/-- **A decoder is read at its output but its leg, beside the identity of the leg**, or carries positions. -/
theorem occReadS_decoderExpr (k : Fin S.coupons) (r : ℕ) : CExpr.OccReadS carries (decoderExpr k r) := by
  refine Or.inr ⟨trivial, ?_⟩
  cases h : carries k
  · exact Or.inl (by simp [occReadNode, occReadLeg, h])
  · exact Or.inr ⟨h, ⟨trivial, trivial⟩⟩

/-- **An expression whose occurrences carry positions is read or carries at every occurrence.** -/
theorem occReadS_of_occsAll : ∀ c : CExpr S, c.OccsAll (fun k => carries k = true) → CExpr.OccReadS carries c
  | .occ _, h => h
  | .comp f g, h => Or.inr ⟨occReadS_of_occsAll f h.1, occReadS_of_occsAll g h.2⟩
  | .tensor f g, h => ⟨occReadS_of_occsAll f h.1, occReadS_of_occsAll g h.2⟩
  | .read _, _ => trivial
  | .table _ _ _, _ => trivial
  | .identity _, _ => trivial
  | .cup _, _ => trivial
  | .cap _, _ => trivial
  | .select _, _ => trivial

/-- Moving addresses does not change whether an expression is an occurrence read leg. -/
theorem occReadLeg_mapAddrS (f : ℕ × Bool → ℕ × Bool) (g h : CExpr S) :
    occReadLeg carries (g.mapAddr f) (h.mapAddr f) = occReadLeg carries g h := by
  cases g <;> cases h <;> try rfl
  all_goals (rename_i g1 g2; cases g1 <;> cases g2 <;> rfl)

/-- **Moving the ports keeps the occurrences read or carrying.** -/
theorem occReadS_mapAddr (f : ℕ × Bool → ℕ × Bool) : ∀ c : CExpr S, CExpr.OccReadS carries c →
    CExpr.OccReadS carries (c.mapAddr f)
  | .occ _, h => h
  | .comp g h, hc => by
      show (occReadNode carries (g.mapAddr f) (h.mapAddr f) || occReadLeg carries (g.mapAddr f) (h.mapAddr f)) =
        true ∨ (CExpr.OccReadS carries (g.mapAddr f) ∧ CExpr.OccReadS carries (h.mapAddr f))
      rw [occReadNode_mapAddr, occReadLeg_mapAddrS]
      exact hc.imp id fun h' => ⟨occReadS_mapAddr f g h'.1, occReadS_mapAddr f h h'.2⟩
  | .tensor g h, hc => ⟨occReadS_mapAddr f g hc.1, occReadS_mapAddr f h hc.2⟩
  | .read _, _ => trivial
  | .table _ _ _, _ => trivial
  | .identity _, _ => trivial
  | .cup _, _ => trivial
  | .cap _, _ => trivial
  | .select _, _ => trivial

variable {K : Type} [Field K] [StarRing K]

/-- **Every occurrence of the compressed expression of a state is read at its output or carries positions**
(Lemmas 14.36 and 14.37), whatever coupons carry, when the nodes of list `1` and the caps are. -/
theorem occReadS_compressReplayC (X : CompressedExpansion S) (NT : NodeTables S) (T : ReplayTable K)
    (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ) (capOf : MacroState → ℕ → CExpr S)
    (p : MacroState) (hNT : ∀ ws' addr' l row, CExpr.OccReadS carries (NT.listOneNode ws' addr' l row))
    (hcap : ∀ w, CExpr.OccReadS carries (capOf p w)) :
    CExpr.OccReadS carries (compressReplayC X NT T progOf addrOf raOf capOf p) :=
  compClosed_compressReplayC (compClosed_occReadS carries) (occReadS_occExpr carries) (occReadS_decoderExpr carries)
    X NT T progOf addrOf raOf capOf p hNT hcap

end Reads

section Route

open SymPlGH.CopyPartition SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **Every occurrence of the compiled replay of a state of the route, its ports moved, is read at its output or
carries positions** (Lemmas 14.36 and 14.37), for any carrying test: the nodes of list `1` of the route are
identities and its compiled caps hold no occurrence. -/
theorem routeCompressReplayC_occReadS (carries : Fin (routeRd X).signature.coupons → Bool) (Dd : ReplayDeco)
    (p : MacroState) (f : ℕ × Bool → ℕ × Bool) :
    CExpr.OccReadS carries ((compressReplayC (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
      Dd.progOf Dd.addrOf Dd.raOf (decoCapOf (routeTableSide X).NT Dd) p).mapAddr f) :=
  occReadS_mapAddr carries f _ (occReadS_compressReplayC carries _ _ _ _ _ _ _ p
    (fun ws' addr' l row => by rw [routeTableSide_listOneNode X ws' addr' l row]; trivial)
    (fun _ => occReadS_of_occsAll carries _ (occsAll_cutCap _ _ _)))

/-- **Every occurrence of the expression of an entry of the walk of the route is read at its output or carries
positions** (Lemmas 14.36 and 14.37): the expression is the compiled replay of the respelled state with its ports
moved by the renaming table (`routeExpr_decoFinalW`). -/
theorem routeExpr_occReadS (carries : Fin (routeRd X).signature.coupons → Bool) (p : MacroState)
    (hpos : ∀ a, 0 < (routeRd X).readerCount a) (tab : List (ℕ × ℕ)) :
    CExpr.OccReadS carries (routeExpr (decoFinalW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
      (routeDeco X p) hpos (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
      (respellState p)).1 tab) := by
  rw [routeExpr_decoFinalW X p hpos tab]
  exact routeCompressReplayC_occReadS X carries _ _ _

end Route

end SymPlGH.Record.Direct
