module

public import SymPlGH.Even.Direct.Route.RouteSumBlind
public import SymPlGH.Even.Direct.Route.RouteTablesKeptOld
public import SymPlGH.Even.Direct.Route.RouteFamMarks
public import SymPlGH.Even.Direct.Route.RouteLiftedInputs
public import SymPlGH.Even.Direct.Route.RouteEnvRoute
public import SymPlGH.Even.Direct.CompactPhiW
public import SymPlGH.Even.Direct.Route.RoutePortAddrs
public import SymPlGH.Even.Direct.Route.RouteCutReps

/-!
# The compiled replay of the route is blind to the summed letters

Lemmas 14.36 and 14.37 (the physical rails and the leg of an island core are summed, never selected; the rails are
never selected at a block), Section 14 (the replay keeps only the old letters), Theorem 14.1 and Lemma 14.37.

The expression of an entry of the walk of the route, over the network at the lifts, is blind to the summed letters
(`routeExpr_sumBlindC`, the hypothesis `hbl` of the live labellings of the route). It is the compiled replay of the
respelled final state with its ports moved (`routeExpr_decoFinalW`), and `sumBlindC_of_tables` applies:

* it has no table node at COPY (`routeDecoExpr_noCopy`): every table node of the replay reads a kept entry off COPY
  (`routeReplay_kept`), and moving the ports keeps the labels (`CExpr.noTableAt_mapAddr`);
* it reads no summed letter, with summed legs (`routeDecoExpr_readsUnsummed`): the owners do
  (`routeRecipe_readsUnsummed`), a coupon node is an occurrence read on the words of its ribbons, of old letters, the
  readers of the strand starts read letters of ribbons, and the elimination caps only words of ribbons of the rows
  (`readsUnsummed_compressReplayC`); moving the ports to ports carrying their words keeps it
  (`CExpr.readsUnsummed_mapAddr`);
* every kept entry of the table off COPY is blind to the summed letters (`routeTable_sumBlind`, from the untyped entry
  facts `sumBlind_routeEntry`): the unit and the split read no letter, a closure entry is a coupon, a strip of an island
  core is a read gate, a kept leaf reads the old letters of its word, a transport reads old letters and currents off
  the rails. The route has no strip entry outside the island cores and no chart entry (`routeStripAt`, `routeChartAt`),
  so no label needs to be set apart: the strip test is `fun _ => false`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Moving the ports -/

section Moves

variable {n : ℕ} {S : CouponSignature n}

/-- An expression whose ports moved to an occurrence is that occurrence. -/
theorem CExpr.mapAddr_eq_occ {F : ℕ × Bool → ℕ × Bool} {k : Fin S.coupons} :
    ∀ {c : CExpr S}, c.mapAddr F = .occ k → c = .occ k := by
  intro c h
  cases c <;> first | exact h | cases h

/-- An expression whose ports moved to a selection beside an identity is a selection beside an identity. -/
theorem CExpr.mapAddr_eq_selId {F : ℕ × Bool → ℕ × Bool} {ls : List (Fin n)} {w : ℕ × Bool} :
    ∀ {c : CExpr S}, c.mapAddr F = .tensor (.select ls) (.identity w) →
      ∃ w₀, c = .tensor (.select ls) (.identity w₀) ∧ F w₀ = w := by
  intro c h
  cases c <;> try cases h
  rename_i a b
  cases a <;> cases b <;> try cases h
  exact ⟨_, rfl, rfl⟩

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **Moving the ports keeps the labels of the table nodes.** -/
theorem CExpr.noTableAt_mapAddr (l₀ : ℕ) (F : ℕ × Bool → ℕ × Bool) :
    ∀ c : CExpr R.signature, CExpr.NoTableAt l₀ c → CExpr.NoTableAt l₀ (c.mapAddr F)
  | .occ _, _ => trivial
  | .read _, _ => trivial
  | .select _, _ => trivial
  | .identity _, _ => trivial
  | .table _ _ _, h => h
  | .cup _, _ => trivial
  | .cap _, _ => trivial
  | .comp g h, hc => ⟨CExpr.noTableAt_mapAddr l₀ F g hc.1, CExpr.noTableAt_mapAddr l₀ F h hc.2⟩
  | .tensor g h, hc => ⟨CExpr.noTableAt_mapAddr l₀ F g hc.1, CExpr.noTableAt_mapAddr l₀ F h hc.2⟩

/-- **An expression whose table nodes read labels other than `l₀` has no table node at `l₀`.** -/
theorem CExpr.noTableAt_of_tablesAll (l₀ : ℕ) {P : ℕ → ℕ × Bool → ℕ × Bool → Prop}
    (hP : ∀ l s t, P l s t → l ≠ l₀) : ∀ c : CExpr R.signature, c.TablesAll P → CExpr.NoTableAt l₀ c
  | .occ _, _ => trivial
  | .read _, _ => trivial
  | .select _, _ => trivial
  | .identity _, _ => trivial
  | .table _ _ _, h => hP _ _ _ h
  | .cup _, _ => trivial
  | .cap _, _ => trivial
  | .comp g h, hc => ⟨CExpr.noTableAt_of_tablesAll l₀ hP g hc.1, CExpr.noTableAt_of_tablesAll l₀ hP h hc.2⟩
  | .tensor g h, hc => ⟨CExpr.noTableAt_of_tablesAll l₀ hP g hc.1, CExpr.noTableAt_of_tablesAll l₀ hP h hc.2⟩

variable (X : CompressedExpansion R.signature) (sm : Fin R.letters → Bool)

/-- **Moving the ports to ports carrying their words keeps the reads off the summed letters**: the readers and the
selections keep their letters, a cap and the leg of a decoder keep their words. -/
theorem CExpr.readsUnsummed_mapAddr {ws ws' : WordProgram} (F : ℕ × Bool → ℕ × Bool) :
    ∀ c : CExpr R.signature, c.PortsMoved ws ws' F → CExpr.ReadsUnsummed X ws sm c →
      CExpr.ReadsUnsummed X ws' sm (c.mapAddr F)
  | .occ _, _, h => h
  | .read _, _, h => h
  | .select _, _, h => h
  | .identity _, _, h => h
  | .table _ _ _, _, h => h
  | .cup _, _, h => h
  | .cap q, hm, h => by
      have hq : portWordAt ws' (F q) = portWordAt ws q := hm
      show ∀ e, X.cap (portWordAt ws' (F q)) = some e → _
      rw [hq]
      exact h
  | .comp g₁ g₂, hm, hc => ⟨CExpr.readsUnsummed_mapAddr F g₁ hm.1 hc.1, CExpr.readsUnsummed_mapAddr F g₂ hm.2 hc.2.1,
      by
        intro k ls w hg hh
        obtain rfl := CExpr.mapAddr_eq_occ hg
        obtain ⟨w₀, rfl, rfl⟩ := CExpr.mapAddr_eq_selId hh
        have hw : portWordAt ws' (F w₀) = portWordAt ws w₀ := hm.2.2
        rw [hw]
        exact hc.2.2 k ls w₀ rfl rfl⟩
  | .tensor g₁ g₂, hm, hc =>
      ⟨CExpr.readsUnsummed_mapAddr F g₁ hm.1 hc.1, CExpr.readsUnsummed_mapAddr F g₂ hm.2 hc.2⟩

/-- **The reads off the summed letters do not depend on the table of the expansion**: they read the letters and the
caps alone. -/
theorem CExpr.readsUnsummed_withTable {ws : WordProgram}
    (tab : ℕ → (u v : Word) → Option (OExpr R.signature (u.map X.letterOf) (v.map X.letterOf))) :
    ∀ c : CExpr R.signature, CExpr.ReadsUnsummed X ws sm c → CExpr.ReadsUnsummed { X with table := tab } ws sm c
  | .occ _, h => h
  | .read _, h => h
  | .select _, h => h
  | .identity _, h => h
  | .table _ _ _, h => h
  | .cup _, h => h
  | .cap _, h => h
  | .comp g₁ g₂, h => ⟨CExpr.readsUnsummed_withTable tab g₁ h.1, CExpr.readsUnsummed_withTable tab g₂ h.2.1, h.2.2⟩
  | .tensor g₁ g₂, h => ⟨CExpr.readsUnsummed_withTable tab g₁ h.1, CExpr.readsUnsummed_withTable tab g₂ h.2⟩

end Moves

/-! ## The elimination of the drawing -/

section Elimination

variable {L : ExactFieldPresentation} {R : RecordDatum L} (X : CompressedExpansion R.signature) (ws : WordProgram)
  (sm : Fin R.letters → Bool) (e0 : ℕ) (addr : ℕ → ℕ)

/-- The caps of a ribbon in both orientations read no summed letter when they read slots. -/
def RibUnsummed (e : ℕ) : Prop := ∀ b, CExpr.ReadsUnsummed X ws sm (.cap (addr e, b))

/-- **A node reads no summed letter, at its caps and its ribbons**: its expression reads no summed letter with summed
legs, and the caps of the ribbons of its row read none. -/
def NodeUnsummed (x : List (ℕ × Bool) × CExpr R.signature) : Prop :=
  CExpr.ReadsUnsummed X ws sm x.2 ∧ ∀ q ∈ x.1, RibUnsummed X ws sm addr q.1

/-- The identity of a row reads no letter. -/
theorem readsUnsummed_idRow :
    ∀ row : List (ℕ × Bool), CExpr.ReadsUnsummed X ws sm (idRow (S := R.signature) e0 addr row)
  | [] => trivial
  | _ :: row => ⟨trivial, readsUnsummed_idRow row⟩

/-- **A rotation caps the word of its first port** and has no decoder of its own. -/
theorem readsUnsummed_rotNode {p : ℕ × Bool} (hp : RibUnsummed X ws sm addr p.1) (row : List (ℕ × Bool))
    {c : CExpr R.signature} (hc : CExpr.ReadsUnsummed X ws sm c) :
    CExpr.ReadsUnsummed X ws sm (rotNode e0 addr p row c) :=
  ⟨⟨trivial, ⟨⟨trivial, hc⟩, trivial⟩, fun _ _ _ h => by cases h⟩,
    ⟨⟨hp p.2, readsUnsummed_idRow X ws sm e0 addr row⟩, trivial⟩, fun _ _ _ h => by cases h⟩

/-- **The cap of the two ends of a ribbon caps the word of the ribbon.** -/
theorem readsUnsummed_capNode {p' : ℕ × Bool} (hp : RibUnsummed X ws sm addr p'.1) (row : List (ℕ × Bool))
    {c : CExpr R.signature} (hc : CExpr.ReadsUnsummed X ws sm c) :
    CExpr.ReadsUnsummed X ws sm (capNode e0 addr p' row c) :=
  ⟨hc, ⟨hp p'.2, readsUnsummed_idRow X ws sm e0 addr row⟩, fun _ _ _ _ h => by cases h⟩

/-- Iterated rotation keeps a node blind to the summed letters. -/
theorem nodeUnsummed_rotK : ∀ (k : ℕ) (x : List (ℕ × Bool) × CExpr R.signature), NodeUnsummed X ws sm addr x →
    NodeUnsummed X ws sm addr (rotK e0 addr k x)
  | 0, _, h => h
  | _ + 1, ([], _), h => h
  | k + 1, (p :: row, c), h => by
      show NodeUnsummed X ws sm addr (rotK e0 addr k (row ++ [p], rotNode e0 addr p row c))
      refine nodeUnsummed_rotK k _ ⟨readsUnsummed_rotNode X ws sm e0 addr (h.2 p List.mem_cons_self) row h.1,
        fun q hq => ?_⟩
      rcases List.mem_append.mp hq with hq | hq
      · exact h.2 q (List.mem_cons_of_mem _ hq)
      · rw [List.mem_singleton] at hq
        subst hq
        exact h.2 _ List.mem_cons_self

/-- **The fusion of two nodes caps the word of the ribbon they share.** -/
theorem nodeUnsummed_fuseNodes {e : ℕ} {b : Bool} {x y : List (ℕ × Bool) × CExpr R.signature}
    (hx : NodeUnsummed X ws sm addr x) (hy : NodeUnsummed X ws sm addr y) (he : RibUnsummed X ws sm addr e) :
    NodeUnsummed X ws sm addr (fuseNodes e0 addr e b x y) := by
  have hx' := nodeUnsummed_rotK X ws sm e0 addr (x.1.idxOf (e, b) + 1) x hx
  have hy' := nodeUnsummed_rotK X ws sm e0 addr (y.1.idxOf (e, !b)) y hy
  have ht := nodeUnsummed_rotK X ws sm e0 addr ((rotK e0 addr (x.1.idxOf (e, b) + 1) x).1.length - 1)
    ((rotK e0 addr (x.1.idxOf (e, b) + 1) x).1 ++ (rotK e0 addr (y.1.idxOf (e, !b)) y).1,
      .tensor (rotK e0 addr (x.1.idxOf (e, b) + 1) x).2 (rotK e0 addr (y.1.idxOf (e, !b)) y).2)
    ⟨⟨hx'.1, hy'.1⟩, fun q hq => (List.mem_append.mp hq).elim (hx'.2 q) (hy'.2 q)⟩
  exact ⟨readsUnsummed_capNode X ws sm e0 addr he _ ht.1, fun q hq => ht.2 q (List.mem_of_mem_drop hq)⟩

/-- **The cap of a loop caps the word of its ribbon.** -/
theorem nodeUnsummed_capLoop {e : ℕ} {b : Bool} {x : List (ℕ × Bool) × CExpr R.signature}
    (hx : NodeUnsummed X ws sm addr x) (he : RibUnsummed X ws sm addr e) :
    NodeUnsummed X ws sm addr (capLoop e0 addr e b x) := by
  have hx' := nodeUnsummed_rotK X ws sm e0 addr (x.1.idxOf (e, b)) x hx
  exact ⟨readsUnsummed_capNode X ws sm e0 addr he _ hx'.1, fun q hq => hx'.2 q (List.mem_of_mem_drop hq)⟩

/-- **A step of the elimination keeps the nodes off the summed letters.** -/
theorem nodeUnsummed_elimStep {nodes : List (List (ℕ × Bool) × CExpr R.signature)}
    (h : ∀ x ∈ nodes, NodeUnsummed X ws sm addr x) :
    ∀ x ∈ elimStep e0 addr nodes, NodeUnsummed X ws sm addr x := by
  unfold elimStep
  split
  · rename_i p x y rest hs
    obtain ⟨perm, hp, -⟩ := fuseSplit_spec hs
    have hx := h x (perm.symm.subset List.mem_cons_self)
    have hy := h y (perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self))
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact nodeUnsummed_fuseNodes X ws sm e0 addr hx hy (hx.2 p hp)
    · exact h z (perm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))
  · split
    · rename_i p x rest hs
      obtain ⟨perm, hp, -⟩ := capSplit_spec hs
      have hx := h x (perm.symm.subset List.mem_cons_self)
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact nodeUnsummed_capLoop X ws sm e0 addr hx (hx.2 p hp)
      · exact h z (perm.symm.subset (List.mem_cons_of_mem _ hz))
    · exact h

/-- Elimination keeps the nodes blind to the summed letters. -/
theorem nodeUnsummed_eliminate : ∀ (k : ℕ) {nodes : List (List (ℕ × Bool) × CExpr R.signature)},
    (∀ x ∈ nodes, NodeUnsummed X ws sm addr x) → ∀ x ∈ eliminate e0 addr k nodes, NodeUnsummed X ws sm addr x
  | 0, _, h => h
  | k + 1, _, h => nodeUnsummed_eliminate k (nodeUnsummed_elimStep X ws sm e0 addr h)

/-- The tensor product of the nodes reads no summed letter when every node reads none. -/
theorem readsUnsummed_closeNodes : ∀ {nodes : List (List (ℕ × Bool) × CExpr R.signature)},
    (∀ x ∈ nodes, CExpr.ReadsUnsummed X ws sm x.2) → CExpr.ReadsUnsummed X ws sm (closeNodes e0 nodes)
  | [], _ => trivial
  | x :: _, h => ⟨h x List.mem_cons_self, readsUnsummed_closeNodes fun z hz => h z (List.mem_cons_of_mem _ hz)⟩

/-- A reader piece reads its letter. -/
theorem readsUnsummed_readPiece {a : Fin R.letters} (ha : sm a = false)
    (u : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool)) : CExpr.ReadsUnsummed X ws sm (readPiece (S := R.signature) a u) :=
  ⟨trivial, ⟨⟨trivial, ha, fun _ _ _ h => by cases h⟩, trivial⟩⟩

/-- The read layer of a row reads the letter of its piece. -/
theorem readsUnsummed_readLayer (q0 : ℕ × Bool) {piece : CExpr R.signature}
    (hp : CExpr.ReadsUnsummed X ws sm piece) :
    ∀ row : List (ℕ × Bool), CExpr.ReadsUnsummed X ws sm (readLayer e0 addr q0 piece row)
  | [] => trivial
  | q :: row => ⟨by
      show CExpr.ReadsUnsummed X ws sm (if q = q0 then piece else .identity (portAt addr q))
      split_ifs
      · exact hp
      · trivial, readsUnsummed_readLayer q0 hp row⟩

/-- A read layer is no selection beside an identity. -/
theorem readLayer_ne_selId (q0 : ℕ × Bool) (a : Fin R.letters) (u : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool))
    (ls : List (Fin R.letters)) (w : ℕ × Bool) :
    ∀ row : List (ℕ × Bool), readLayer e0 addr q0 (readPiece (S := R.signature) a u) row ≠
      .tensor (.select ls) (.identity w)
  | [] => fun h => by cases h
  | q :: row => fun h => by
      unfold readLayer at h
      split_ifs at h <;> cases h

/-- **The readers of the strand starts of a node read their letters** and have no decoder. -/
theorem readsUnsummed_withReads (letter : ℕ × Bool → Fin R.letters) (endOf : ℕ → Bool) (row : List (ℕ × Bool)) :
    ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr R.signature),
      (∀ st ∈ pieces, readPort endOf st ∈ row → sm (letter (st.2.2.1, endOf st.2.2.1)) = false) →
      CExpr.ReadsUnsummed X ws sm c → CExpr.ReadsUnsummed X ws sm (withReads letter endOf e0 addr row pieces c)
  | [], _, _, h => h
  | st :: pieces, c, hs, h => by
      unfold withReads
      rw [List.foldl_cons]
      refine readsUnsummed_withReads letter endOf row pieces _
        (fun st' hst' => hs st' (List.mem_cons_of_mem _ hst')) ?_
      split_ifs with hr
      · exact ⟨h, readsUnsummed_readLayer X ws sm e0 addr _
          (readsUnsummed_readPiece X ws sm (hs st List.mem_cons_self hr) _) row,
          fun _ _ _ _ hg => (readLayer_ne_selId e0 addr _ _ _ _ _ row hg).elim⟩
      · exact h

end Elimination

/-! ## The compressed expression of a state -/

section State

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (sm : Fin R.letters → Bool)

/-- **The compressed expression of a state reads no summed letter, with summed legs** (Lemmas 14.36 and 14.37), when
the expressions of its nodes do, the readers of its strand starts read letters off the summed ones and the caps of the
ribbons of the rows read none: the elimination caps only words of such ribbons. -/
theorem readsUnsummed_compressReplayC (X : CompressedExpansion R.signature) (NT : NodeTables R.signature)
    (T : ReplayTable K) (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ)
    (capOf : MacroState → ℕ → CExpr R.signature) (p : MacroState)
    (hnodes : ∀ v ∈ p.1.2.2, CExpr.ReadsUnsummed X (compressWords progOf addrOf p) sm
      (nodeExprC NT T p.1.1 (compressWords progOf addrOf p) (addrOf p) (raOf p) (capOf p) v))
    (hstart : ∀ v ∈ p.1.2.2, ∀ st ∈ startPieces progOf addrOf p,
      readPort (readEnd (compressDeco progOf addrOf p)) st ∈ v.2 →
        sm (X.letterOf ((portWordAt (compressWords progOf addrOf p)
          (st.2.2.1, readEnd (compressDeco progOf addrOf p) st.2.2.1)).headD (0, false))) = false)
    (hrib : ∀ v ∈ p.1.2.2, ∀ q ∈ v.2, RibUnsummed X (compressWords progOf addrOf p) sm (addrOf p) q.1) :
    CExpr.ReadsUnsummed X (compressWords progOf addrOf p) sm (compressReplayC X NT T progOf addrOf raOf capOf p) := by
  unfold compressReplayC
  refine readsUnsummed_closeNodes X _ sm _ fun x hx =>
    (nodeUnsummed_eliminate X _ sm _ (addrOf p) _ ?_ x hx).1
  intro x hx
  unfold drawingNodes at hx
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
  refine ⟨?_, fun q hq => hrib v hv q hq⟩
  exact readsUnsummed_withReads X _ sm _ _ _ _ v.2 _ _ (fun st hst hr => hstart v hv st hst hr) (hnodes v hv)

end State

/-! ## The entries of the core table of the route -/

section Entries

variable {L : ExactFieldPresentation} [StarRing L.K] {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ}
  {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} {f : ℂ → L.K} {conj : L.K →+* L.K}
  {T : ReplayTable L.K} (H : RouteCoupons κ (T := T) C)

/-- **The entries of the core table of the route off COPY are blind to the summed letters** (Lemmas 14.36 and 14.37):
the unit and the split read no letter and take none, their COPY coupons carrying positions; a closure entry is a
coupon; a strip of an island core is a read gate, whose gates read no slot; a leaf reads and takes the letters of its
word and their duals, old letters when the leaf is kept; a transport reads and takes its travelling letters, which are
old, and its running currents, which are off the rails; the charts and the plain strips when they are. -/
theorem sumBlind_routeEntry {nodup : κ.names.Nodup} {rotIdx : Bool → Letter → Fin C.coupons}
    {rotIn : ∀ sh z, (C.couponWords (rotIdx sh z)).1.map C.lo = [C.lo z, C.lo (T.L.strand sh, true)]}
    {rotOut : ∀ sh z, (C.couponWords (rotIdx sh z)).2.map C.lo = [C.lo (T.L.strand sh, true), C.lo z]}
    {line : Fin (C.datum f conj).letters → Bool} {ℓ₀ : Fin (C.datum f conj).letters} {lab : IslandShape → ℕ}
    {chartAt : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
    {rail : Letter → Bool} {transportLabel : ℕ}
    {stripAt : Bool → (u v : Word) →
      Option (SymPlGH.Evaluation.Odd.Record.Expr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
    {coreOf : ℕ → Option CoreKind} {sm : Fin (C.datum f conj).letters → Bool}
    {carries : Fin (C.datum f conj).signature.coupons → Bool}
    (hone : ∀ j (hj : RouteCoupons.IsRail (κ := κ) j), carries (C.tableCoupon f conj (H.oneIdx j hj)) = true)
    (hdup : ∀ j j' (hj : RouteCoupons.IsRail (κ := κ) j) (hj' : RouteCoupons.IsRail (κ := κ) j')
      (hjj : (RouteCoupons.nameLetterOf (κ := κ) j').1 = (RouteCoupons.nameLetterOf (κ := κ) j).1),
      carries (C.tableCoupon f conj (H.dupIdx j j' hj hj' hjj)) = true)
    (hrot : ∀ sh z, carries (C.tableCoupon f conj (rotIdx sh z)) = true)
    (hcap : ∀ b, carries (datumCap (C.datum f conj) b) = true)
    (hsmOld : ∀ x : Letter, x.1 ∈ T.oldLetters → sm (C.lo x) = false)
    (hsmRail : ∀ N : ℕ, rail (N, false) = false → sm (C.lo (N, false)) = false)
    (chartBlind : ∀ l u v e, chartAt l u v = some e → Expr.SumBlind sm carries e)
    (stripBlind : ∀ sh u v e, stripAt sh u v = some e → Expr.SumBlind sm carries e)
    {l : ℕ} (hcopy : l ≠ T.L.copy) {u v : Word} {e : OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)}
    (he : H.routeCoreTable f conj nodup chartAt (slAtOf C f conj nodup T rotIdx rotIn rotOut line ℓ₀)
      (dlAtOf C f conj T rotIdx rotIn rotOut) (H.clAtOf f conj lab) rail transportLabel stripAt coreOf l u v = some e)
    (hZ : ∀ sh, coreOf l = some (.dl sh) → ∀ y ∈ v, y.1 ∈ T.oldLetters) :
    Expr.SumBlind sm carries e := by
  cases hk : coreOf l with
  | some k =>
      rw [H.routeCoreTable_of_some f conj nodup chartAt _ _ _ rail transportLabel stripAt coreOf hk] at he
      cases k with
      | cu sh =>
          obtain ⟨hr, ho⟩ := H.coreAt_cu_letters (carries := carries) hone he
          exact sumBlind_of_letters carries e (by simp [hr]) (by simp [ho])
      | dp sh =>
          obtain ⟨hr, ho⟩ := H.coreAt_dp_letters (carries := carries) hdup he
          exact sumBlind_of_letters carries e (by simp [hr]) (by simp [ho])
      | cl sh ch =>
          change H.clAtOf f conj lab sh ch u v = some e at he
          unfold RouteCoupons.clAtOf at he
          split_ifs at he with hc
          cases he
          exact (sumBlind_castTarget carries _ _).mpr ((sumBlind_castSource carries _ _).mpr trivial)
      | sl sh =>
          obtain ⟨-, hv, rfl⟩ := coreAt_sl_readFold H rotIn rotOut he
          have hR : ∀ {u' v' : List (Fin (C.datum f conj).letters)} (e' : OExpr (C.datum f conj).signature u' v'),
              ForcedBy (fun _ => True) e' → readSlots e' = [] := by
            intro u' v' e' he'
            induction e' with
            | coupon _ => rfl
            | id _ => rfl
            | read _ => exact he'.elim
            | comp a b iha ihb => simp [readSlots, iha he'.1, ihb he'.2]
            | tensor a b iha ihb => simp [readSlots, iha he'.1, ihb he'.2]
          exact (sumBlind_castTarget carries hv _).mpr (sumBlind_readFold sm carries _ _ _ _
            (fun a Q => hR _ (forcedBy_stripGate (good := fun _ => True) (fun _ => trivial) (fun _ => trivial)
              (fun _ _ => trivial) a Q)) _ _)
      | dl sh =>
          simp only [RouteCoupons.coreAt] at he
          by_cases hu : u = [(T.L.strand sh, true)] ++ (v ++ [(T.L.strand sh, false)])
          · rw [dite_eq_left hu] at he
            obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp he
            exact (sumBlind_castSource carries _ _).mpr (dlAtOf_sumBlind hrot hcap sh v
              (fun y hy => ⟨hsmOld y (hZ sh hk y hy), hsmOld (dualLetter y) (hZ sh hk y hy)⟩) e' he')
          · rw [dite_eq_right hu] at he
            cases he
  | none =>
      rw [H.routeCoreTable_of_none f conj nodup chartAt _ _ _ rail transportLabel stripAt coreOf hk] at he
      by_cases hch : l ∈ T.charts false ∨ l ∈ T.charts true
      · rw [H.routeChartTable_chart f conj nodup rail transportLabel stripAt chartAt hch] at he
        exact chartBlind l u v e he
      · rw [H.routeChartTable_of_not f conj nodup rail transportLabel stripAt chartAt hch] at he
        by_cases ht : l = transportLabel
        · subst ht
          obtain ⟨Y, N, rfl, rfl, hg, hE⟩ := H.routeTable_transportGuard f conj nodup rail l stripAt he
          have key : ∀ {u' v' : List (Fin (C.datum f conj).letters)} (hu : u' = Y.map C.lo ++ [C.lo (N, false)])
              (hv : v' = C.lo (trW (routeTr κ) Y N, false) :: Y.map C.lo)
              (e' : SymPlGH.Evaluation.Odd.Record.Expr (C.datum f conj).signature u' v'),
              HEq e' (H.trRead f conj Y N) → Expr.SumBlind sm carries e' := by
            intro u' v' hu hv e' h'
            subst hu hv
            cases h'
            exact sumBlind_transportRead C.lo (fun M => C.lo (M, false)) (routeTr κ) (H.tp f conj)
              (H.tp_input f conj) (H.tp_output f conj) sm carries Y N (fun x hx => hsmOld x (hg.1 x hx))
              (fun Y₁ Y₂ hY => hsmRail _ (RouteKeyData.rail_eq_false_of_transportRail (hg.2 Y₁ Y₂ hY)))
          exact key (by exact List.map_append) rfl e hE
        · simp only [RouteCoupons.routeTable, ht, hcopy, ↓reduceIte] at he
          split_ifs at he
          · exact stripBlind false u v e he
          · exact stripBlind true u v e he

end Entries

/-! ## The route -/

section Route

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Record.Direct.KeyRuns

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option hygiene false in
/-- The typing of the route. -/
local notation "𝐑" => routeTyping X
set_option hygiene false in
/-- The section of the field of the letters of the route. -/
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
/-- The conjugation of the field of the letters of the route. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
set_option hygiene false in
/-- The datum of the typed names of the route. -/
local notation "𝐓" => (routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
set_option hygiene false in
/-- The carrying coupons pulled back from the typed datum of the route. -/
local notation "𝐩𝐜" => pullCarries (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeCouponsAt X (routeTyping X)) (routeTypedCouponsOf X (routeTyping X))
set_option hygiene false in
/-- The key data of the route. -/
local notation "𝛋" => routeKeyData X (routeTyping X)
set_option hygiene false in
/-- The label of COPY of the table of the route. -/
local notation "𝐜𝐩" => (routeTable X (routeTyping X)).L.copy
set_option hygiene false in
/-- The core kinds of the labels of the route. -/
local notation "𝐂𝐎" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel

set_option hygiene false in
/-- The table of the table side of the route in the form of the table with the island cores. -/
local notation "𝐭𝐚𝐛" => (routeCouponsAt X (routeTyping X)).routeCoreTable (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeNames_nodup X (routeTyping X))
  (routeChartAt X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))
  (slAtOf (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
    (routeNames_nodup X (routeTyping X)) (routeTable X (routeTyping X)) (routeRotIdx X (routeTyping X))
    (route_rot_in X (routeTyping X)) (route_rot_out X (routeTyping X)) (routeLine X (routeTyping X))
    ((routeDatumAt X (routeTyping X)).lo ((routeTable X (routeTyping X)).L.host, false)))
  (dlAtOf (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
    (routeTable X (routeTyping X)) (routeRotIdx X (routeTyping X)) (route_rot_in X (routeTyping X))
    (route_rot_out X (routeTyping X)))
  ((routeCouponsAt X (routeTyping X)).clAtOf (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
    (routeTable X (routeTyping X)).islandLabel)
  (routeRail X) (routeTable X (routeTyping X)).transportLabel
  (routeStripAt X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)

/-- **The entries of the table of the route off COPY, kept at the leaves on old words, are blind to the summed
letters** (Theorem 14.1 and Lemmas 14.36 and 14.37): `sumBlind_routeEntry` at the coupons of the
route, whose COPY coupons and
passages of the dual rails carry positions, whose old letters and currents off the rails are not summed, with no chart
and no strip entry. -/
theorem routeTable_sumBlind {l : ℕ} {u v : Word}
    {e : OExpr (routeRd X).signature (u.map (routeDatumAt X 𝐑).lo) (v.map (routeDatumAt X 𝐑).lo)}
    (he : 𝐭𝐚𝐛 l u v = some e) (hcopy : l ≠ 𝐜𝐩)
    (hZ : coreLeafL 𝐂𝐎 l = true → ∀ y ∈ v, y.1 ∈ (routeTable X 𝐑).oldLetters) :
    Expr.SumBlind (routeSum X) 𝐩𝐜 e :=
  sumBlind_routeEntry (routeCouponsAt X 𝐑)
    (pullCarries_one (routeTD X 𝐑) 𝐟 𝐜 (routeCouponsAt X 𝐑) (routeTypedCouponsOf X 𝐑))
    (pullCarries_dup (routeTD X 𝐑) 𝐟 𝐜 (routeCouponsAt X 𝐑) (routeTypedCouponsOf X 𝐑))
    (fun sh z => by
      rw [pullCarries_table, routeRotIdx, (routeCouponsAt X 𝐑).idxKey_idx]
      rfl)
    (pullCarries_cap (routeTD X 𝐑) 𝐟 𝐜 (routeCouponsAt X 𝐑) (routeTypedCouponsOf X 𝐑))
    (routeSm_lo_old X 𝐑) (fun N h => routeSm_lo_of_rail X 𝐑 (N, false) h)
    (fun _ _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h) hcopy he
    (fun _ hk => hZ (by unfold coreLeafL; rw [hk]))

/-- **The words of the ribbons of a port carry the property of the names of the letters of its word**, in both
orientations and with their duals. -/
theorem fst_mem_portWordAt_of {P : ℕ → Prop} {ws : WordProgram} {a : ℕ} {c : Bool}
    (h : ∀ x ∈ portWordAt ws (a, c), P x.1) (b : Bool) :
    ∀ y ∈ WordNode.dualWord (portWordAt ws (a, b)) ++ portWordAt ws (a, b), P y.1 := by
  have hdual : ∀ W : Word, (∀ x ∈ W, P x.1) → ∀ y ∈ WordNode.dualWord W, P y.1 := fun W hW y hy => by
    obtain ⟨z, hz, e⟩ := mem_dualWord_fst hy
    exact e ▸ hW z hz
  have hw : ∀ x ∈ ws.word a, P x.1 := by
    cases c
    · exact h
    · intro x hx
      have hm : ∃ y ∈ WordNode.dualWord (ws.word a), y.1 = x.1 := by
        simp only [WordNode.dualWord, List.mem_reverse, List.mem_map]
        exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      obtain ⟨y, hy, e⟩ := hm
      exact e ▸ h y hy
  have hp : ∀ x ∈ portWordAt ws (a, b), P x.1 := by
    cases b
    · exact hw
    · exact hdual _ hw
  intro y hy
  rcases List.mem_append.mp hy with hy | hy
  · exact hdual _ hp y hy
  · exact hp y hy

/-- **A coupon occurrence reading no summed letter at its input and its output reads none.** -/
theorem readsUnsummed_occExpr {Rd : RecordDatum (routeLetters X).K} (Xe : CompressedExpansion Rd.signature)
    (ws : WordProgram) (sm : Fin Rd.letters → Bool) (k : Fin Rd.signature.coupons)
    (hin : ∀ a ∈ Rd.signature.input k, sm a = false) (hout : ∀ a ∈ Rd.signature.output k, sm a = false) :
    CExpr.ReadsUnsummed Xe ws sm (occExpr k) :=
  ⟨hin, ⟨trivial, hout, fun _ _ _ _ h => by cases h⟩, fun _ _ _ h => by cases h⟩

/-- **The compiled replay of a terminal state of the route reads no summed letter, with summed
legs** (Lemmas 14.36 and 14.37): its owners do (`routeRecipe_readsUnsummed`), its coupon nodes are
occurrences of empty input read on the
words of their ribbons (`routeDeco_couponNodes`), its strand starts read letters of the words of the ribbons and its
elimination caps words of ribbons, of old letters (`routeDeco_portsOld`, `routeDeco_readCuts`). -/
theorem routeDecoExpr_readsUnsummed {p : MacroState} (hT : TerminalState (routeTable X 𝐑) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped (routeTable X 𝐑) 𝐑)
    (hs : routeShapes X p) :
    CExpr.ReadsUnsummed (routeEx X) ((routeDeco X p).words (respellState p)) (routeSum X) (routeDecoExpr X p) := by
  have hold : ∀ v ∈ (respellState p).1.2.2, ∀ q ∈ v.2,
      ∀ x ∈ portWordAt ((routeDeco X p).words (respellState p)) (portAt ((routeDeco X p).addrOf (respellState p)) q),
        x.1 ∈ (routeTable X 𝐑).oldLetters :=
    routeDeco_portsOld X hT hprobes
  refine readsUnsummed_compressReplayC (routeSum X) (routeEx X) _ _ _ _ _ _ (respellState p) ?_ ?_ ?_
  · intro v hv
    obtain ⟨kind, row⟩ := v
    cases kind with
    | inl l =>
        obtain ⟨hl1, k, hk, hin, hout, -⟩ := routeDeco_couponNodes X hT hprobes typed _ hv l rfl
        unfold nodeExprC nodeExpr
        dsimp only
        simp only [hl1, Bool.false_eq_true, ↓reduceIte]
        rw [hk]
        refine readsUnsummed_occExpr X (routeEx X) _ (routeSum X) k (by simp [hin]) ?_
        rw [hout]
        intro a ha
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
        unfold rowWord at hy
        obtain ⟨q', hq', hy'⟩ := List.mem_flatMap.mp hy
        exact routeSm_lo_old X 𝐑 y (hold _ hv q' hq' y hy')
    | inr r => exact routeRecipe_readsUnsummed X hT hprobes typed hs _ hv r rfl
  · intro v hv st hst hr
    obtain ⟨y, -, hy, hW⟩ := routeDeco_readCuts X hT hprobes st hst
    refine (congrArg (routeSum X) hy).trans ?_
    have hmem : y ∈ portWordAt ((routeDeco X p).words (respellState p))
        (portAt ((routeDeco X p).addrOf (respellState p))
          (readPort (readEnd ((routeDeco X p).prog (respellState p))) st)) := by
      rw [← hW]
      simp
    exact routeSm_lo_old X 𝐑 y (hold v hv _ hr y hmem)
  · intro v hv q hq b e _ _ a ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
    exact routeSm_lo_old X 𝐑 y (fst_mem_portWordAt_of (hold v hv q hq) b y hy)

set_option hygiene false in
/-- The island data of the route at the final states. -/
local notation "𝐃𝐈" => routeIslandCReplayOld X (routeTwist_laws X (routeTyping X)).one M hlineOld final hwf typed shapes
set_option hygiene false in
/-- The words of the compiled replay of the final state. -/
local notation "𝐰𝐑" => compressWords (routeDeco X (final x)).progOf (routeDeco X (final x)).addrOf
  (respellState (final x))
set_option hygiene false in
/-- The compiled replay of the final state. -/
local notation "𝐫𝐑" => compressReplayC (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
  (routeDeco X (final x)).progOf (routeDeco X (final x)).addrOf (routeDeco X (final x)).raOf
  (decoCapOf (routeTableSide X).NT (routeDeco X (final x))) (respellState (final x))
set_option hygiene false in
/-- The labels of the owner lists of the route. -/
local notation "𝐋𝐎" => (routeTableSide X).NT.listOne
set_option hygiene false in
/-- The sources of the letters of the route. -/
local notation "𝐓𝐒" => letterSrcAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
set_option hygiene false in
/-- The word program of the compact program of the final state. -/
local notation "𝐰𝐬" => eraseDecorated (compactProg Sh (compactDecoW (respellState (final x))
  (slpChains (respellState (final x)) S) (routeRecipeDatum X (final x)).cuts))
set_option hygiene false in
/-- The renaming table of the compact program of the final state. -/
local notation "𝐭𝐛" => phiTableW (fun _ => routeRecipeDatum X (final x)) (respellState (final x))
  (slpChains (respellState (final x)) S) (routeRecipeDatum X (final x)).cuts
set_option hygiene false in
/-- The expression of the entry of the final state over the compact program. -/
local notation "𝐜𝐅" => routeExpr (decoFinalW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X))
  (routeDeco X (final x)) hpos₀ (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
  (respellState (final x))).1 𝐭𝐛

/-- **The expression of the entry of a final state of the route over its compact program is blind to the summed
letters over the network at the lifts** (Lemmas 14.36 and 14.37; the hypothesis `hbl` of
`liveAgrees_routeFamR`), with no strip label set apart: `sumBlindC_of_tables` at COPY. The expression is the compiled
replay of the respelled state with its ports moved by the renaming table (`routeExpr_decoFinalW`), to ports carrying
their words (`portsMoved_compressDeco_compactProg`, `routePhiOfW_ports`); the replay has no table node at COPY
(`routeReplay_kept`) and reads no summed letter, with summed legs (`routeDecoExpr_readsUnsummed`); the entries of the
network at the lifts are kept entries of the table off COPY (`RouteIslandC.liftTable_some`), blind to the summed
letters (`routeTable_sumBlind`), the kept leaves lying on old words (`routeOldLeafWords_old`). -/
theorem routeExpr_sumBlindC (M : MoritaLines (𝐓) (routeTD_laws X 𝐑))
    (hlineOld : ∀ l (a : Fin (2 * (𝛋).names.length)), coreGood (routeTable X 𝐑) a →
      lineTest M ((routeLifted (routeTD X 𝐑) 𝐟 𝐜 (tablePerm D DL DR C X.fixed X.finite)).lo l a) = true)
    {ι : Type} (final : ι → MacroState) {decoder : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}
    {rail : Letter → Bool} {tl : ℕ}
    (hwf : ∀ x, ∀ v ∈ (final x).1.2.2, ∀ r, v.1 = .inr r → r.Within (final x).1.1.length)
    (typed : ∀ x, (final x).RouteTyped (routeTable X 𝐑) 𝐑)
    (shapes : ∀ x, RouteOwnerShapes (routeTable X 𝐑)
      ((routeTableInputs X).tableFoldedExtraction X.fixed X.finite (route_fd X) 𝐑 rfl)
      (routeTableSide X).NT.listOne decoder tsrc rail tl (final x))
    (x : ι) (hT : TerminalState (routeTable X 𝐑) (final x))
    (hpos₀ : ∀ a, 0 < (routeRd X).readerCount a) (hprobes : ∀ q ∈ (final x).probes, q.Within (final x).1.1.length)
    (hlabels : OwnerLabels 𝐋𝐎 𝐓𝐒 (final x)) (hLCr : LabelComponents (routeTable X 𝐑) 𝐋𝐎 𝐓𝐒 (final x)) {S : KeySLP}
    (hS : KeySLPOK (respellState (final x)) (termKey 𝐋𝐎 𝐓𝐒 (respellState (final x))) S)
    (Sh : SharedPositions (routeRd X)) (hshapes : routeShapes X (final x)) :
    CExpr.SumBlindC ((𝐃𝐈).liftX 𝐜𝐩) 𝐰𝐬 𝐩𝐜 (fun _ => false) (RouteCoupons.routeSm 𝛋) 𝐜𝐅 := by
  have hc0 := portsMoved_compressDeco_compactProg (fun _ => routeRecipeDatum X (final x)) (respellState (final x)) Sh
    (fun a ha => routePhiOfW_ports X hT hprobes (typed x) hlabels hLCr hS a ha) _
    (addrsIn_decoFinalW_derived (routeTableSide X).NT (fun _ => routeRecipeDatum X (final x)) (respellState (final x))
      (routeEx X) (routeTable X 𝐑) hpos₀ (routeTable X 𝐑).transportLabel
      (routeCoreOf (routeTable X 𝐑) (routeTable X 𝐑).islandLabel) (routeRail X) (routeTableSide_listOneNode X))
  have hc : (𝐫𝐑).PortsMoved 𝐰𝐑 𝐰𝐬 (fun q => (phiOf 𝐭𝐛 q.1, q.2)) :=
    cast (congrArg (fun c : CExpr (routeRd X).signature => c.PortsMoved 𝐰𝐑 𝐰𝐬 (fun q => (phiOf 𝐭𝐛 q.1, q.2)))
      (decoFinalW_fst_route X (final x) hpos₀)) hc0
  have hno : CExpr.NoTableAt 𝐜𝐩 (𝐫𝐑) :=
    CExpr.noTableAt_of_tablesAll 𝐜𝐩 (fun _ _ _ h => h.2) _
      (routeReplay_kept X (routeTwist_laws X 𝐑).one M hlineOld final hwf typed shapes x hT)
  have hru : CExpr.ReadsUnsummed (routeEx X) 𝐰𝐬 (routeSum X) ((𝐫𝐑).mapAddr fun q => (phiOf 𝐭𝐛 q.1, q.2)) :=
    CExpr.readsUnsummed_mapAddr (routeEx X) (routeSum X) _ _ hc
      (routeDecoExpr_readsUnsummed X hT hprobes (typed x) hshapes)
  rw [routeExpr_decoFinalW X (final x) hpos₀ 𝐭𝐛]
  refine sumBlindC_of_tables ((𝐃𝐈).liftX 𝐜𝐩) 𝐰𝐬 𝐩𝐜 (fun _ => false) (RouteCoupons.routeSm 𝛋) 𝐜𝐩
    (fun l u v e _ hl he => ?_) _ (CExpr.noTableAt_mapAddr 𝐜𝐩 _ _ hno)
    (CExpr.readsUnsummed_withTable (routeEx X) (routeSum X) ((𝐃𝐈).liftTable 𝐜𝐩) _ hru)
  obtain ⟨he', hk, -⟩ := (𝐃𝐈).liftTable_some 𝐜𝐩 he
  exact routeTable_sumBlind X he' hl fun hleaf => routeOldLeafWords_old X v (hk hleaf)

end Route

end SymPlGH.Record.Direct
