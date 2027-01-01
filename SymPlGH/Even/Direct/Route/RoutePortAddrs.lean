module

public import SymPlGH.Even.Direct.MapAddrWords
public import SymPlGH.Even.Direct.DerivedExprTablesEq
public import SymPlGH.Even.Direct.CompactPhi
public import SymPlGH.Even.Direct.StripPositions
public import SymPlGH.Even.Direct.CompactOracle

/-!
# The ports of the compiled expression of the decorated replay

Section 14 (every stored word has an
immutable address, and the compilation reads the words only at the ports of its expression).

The compiled expression of the decorated replay has its ports at the addresses the expressions read
(`TrackW.derivedWinAddrs`: the wrappers of the ribbons, the copies of the recipe words, their legs and the pieces of
their spines, the letter pieces), at the three pieces of every cut and of every strand start, at the end address and in
the ribbon program (`RoutePortAddr`, `addrsIn_compressReplayC_derived`, `addrsIn_decoFinalW_derived`): the elimination,
the closure and the read layers read the wrappers and the end address, the strand readers the pieces of the starts, the
owner recipes the copies of their words, the legs of their decoders and the pieces of the spines of their read inputs
and fresh reads, and the compiled caps the copies of their words and the pieces of their cuts. So every port moves to a
program carrying the words of these addresses at their images, placed before the same standalone nodes
(`portsMoved_of_routePortAddr`, `portsMoved_decoFinalW_derived`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The addresses of the ports -/

section Addrs

variable {n : ℕ} {S : CouponSignature n}

/-- **The addresses of the ports of a compressed expression lie in a set**: at every identity, table entry, cup and
cap. -/
def CExpr.AddrsIn (B : ℕ → Prop) : CExpr S → Prop
  | .identity q => B q.1
  | .table _ s t => B s.1 ∧ B t.1
  | .cup q => B q.1
  | .cap q => B q.1
  | .comp f g => CExpr.AddrsIn B f ∧ CExpr.AddrsIn B g
  | .tensor f g => CExpr.AddrsIn B f ∧ CExpr.AddrsIn B g
  | _ => True

/-- **The ports at addresses whose words move move the words of the expression.** -/
theorem portsMoved_of_addrsIn {B : ℕ → Prop} {ws ws' : WordProgram} {f : ℕ × Bool → ℕ × Bool}
    (hB : ∀ q : ℕ × Bool, B q.1 → portWordAt ws' (f q) = portWordAt ws q) :
    ∀ c : CExpr S, c.AddrsIn B → c.PortsMoved ws ws' f
  | .occ _, _ => trivial
  | .read _, _ => trivial
  | .table _ s t, hc => ⟨hB s hc.1, hB t hc.2⟩
  | .identity q, hc => hB q hc
  | .cup q, hc => hB q hc
  | .cap q, hc => hB q hc
  | .select _, _ => trivial
  | .comp g h, hc => ⟨portsMoved_of_addrsIn hB g hc.1, portsMoved_of_addrsIn hB h hc.2⟩
  | .tensor g h, hc => ⟨portsMoved_of_addrsIn hB g hc.1, portsMoved_of_addrsIn hB h hc.2⟩

variable {B : ℕ → Prop}

/-- The identities of a row read the addresses of its ribbons and the end address. -/
theorem addrsIn_idRow (e0 : ℕ) (addr : ℕ → ℕ) (he0 : B e0) :
    ∀ row : List (ℕ × Bool), (∀ q ∈ row, B (addr q.1)) → (idRow (S := S) e0 addr row).AddrsIn B
  | [], _ => he0
  | q :: row, h => ⟨h q List.mem_cons_self,
      addrsIn_idRow e0 addr he0 row fun q' hq' => h q' (List.mem_cons_of_mem _ hq')⟩

/-- A rotation reads the rotated port and the ports of its two parts. -/
theorem addrsIn_rotateExpr {w : ℕ × Bool} {c idRest : CExpr S} (hw : B w.1) (hc : c.AddrsIn B)
    (hid : idRest.AddrsIn B) : (rotateExpr w c idRest).AddrsIn B :=
  ⟨⟨hw, ⟨hw, hc⟩, hw⟩, ⟨hw, hid⟩, hw⟩

/-- **A node of the elimination with its ports in a set**: its expression has its ports there, and its row reads
ribbons at addresses there. -/
def NodeAddrsIn (B : ℕ → Prop) (addr : ℕ → ℕ) (x : List (ℕ × Bool) × CExpr S) : Prop :=
  x.2.AddrsIn B ∧ ∀ q ∈ x.1, B (addr q.1)

/-- The rotations of a node keep its ports in the set. -/
theorem nodeAddrsIn_rotK (e0 : ℕ) (addr : ℕ → ℕ) (he0 : B e0) :
    ∀ (k : ℕ) (x : List (ℕ × Bool) × CExpr S), NodeAddrsIn B addr x → NodeAddrsIn B addr (rotK e0 addr k x)
  | 0, _, h => h
  | _ + 1, ([], _), h => h
  | k + 1, (p :: row, c), h => by
      refine nodeAddrsIn_rotK e0 addr he0 k _ ⟨?_, ?_⟩
      · exact addrsIn_rotateExpr (h.2 p List.mem_cons_self) h.1
          (addrsIn_idRow e0 addr he0 row fun q hq => h.2 q (List.mem_cons_of_mem _ hq))
      · intro q hq
        rcases List.mem_append.mp hq with hq | hq
        · exact h.2 q (List.mem_cons_of_mem _ hq)
        · rw [List.mem_singleton] at hq
          subst hq
          exact h.2 _ List.mem_cons_self

/-- The fusion of two nodes along a ribbon at an address of the set keeps the ports in the set. -/
theorem nodeAddrsIn_fuseNodes (e0 : ℕ) (addr : ℕ → ℕ) (he0 : B e0) (e : ℕ) (b : Bool)
    {x y : List (ℕ × Bool) × CExpr S} (hx : NodeAddrsIn B addr x) (hy : NodeAddrsIn B addr y) (he : B (addr e)) :
    NodeAddrsIn B addr (fuseNodes e0 addr e b x y) := by
  have hx' := nodeAddrsIn_rotK e0 addr he0 (x.1.idxOf (e, b) + 1) x hx
  have hy' := nodeAddrsIn_rotK e0 addr he0 (y.1.idxOf (e, !b)) y hy
  have ht := nodeAddrsIn_rotK e0 addr he0 ((rotK e0 addr (x.1.idxOf (e, b) + 1) x).1.length - 1)
    ((rotK e0 addr (x.1.idxOf (e, b) + 1) x).1 ++ (rotK e0 addr (y.1.idxOf (e, !b)) y).1,
      .tensor (rotK e0 addr (x.1.idxOf (e, b) + 1) x).2 (rotK e0 addr (y.1.idxOf (e, !b)) y).2)
    ⟨⟨hx'.1, hy'.1⟩, fun q hq => (List.mem_append.mp hq).elim (hx'.2 q) (hy'.2 q)⟩
  dsimp only [fuseNodes]
  exact ⟨⟨ht.1, he, addrsIn_idRow e0 addr he0 _ fun q hq => ht.2 q (List.mem_of_mem_drop hq)⟩,
    fun q hq => ht.2 q (List.mem_of_mem_drop hq)⟩

/-- The cap of a ribbon at an address of the set keeps the ports in the set. -/
theorem nodeAddrsIn_capLoop (e0 : ℕ) (addr : ℕ → ℕ) (he0 : B e0) (e : ℕ) (b : Bool)
    {x : List (ℕ × Bool) × CExpr S} (hx : NodeAddrsIn B addr x) (he : B (addr e)) :
    NodeAddrsIn B addr (capLoop e0 addr e b x) := by
  have hx' := nodeAddrsIn_rotK e0 addr he0 (x.1.idxOf (e, b)) x hx
  dsimp only [capLoop]
  exact ⟨⟨hx'.1, he, addrsIn_idRow e0 addr he0 _ fun q hq => hx'.2 q (List.mem_of_mem_drop hq)⟩,
    fun q hq => hx'.2 q (List.mem_of_mem_drop hq)⟩

/-- One step of the elimination keeps the ports of the nodes in the set. -/
theorem nodesAddrsIn_elimStep (e0 : ℕ) (addr : ℕ → ℕ) (he0 : B e0) (nodes : List (List (ℕ × Bool) × CExpr S))
    (h : ∀ x ∈ nodes, NodeAddrsIn B addr x) : ∀ x ∈ elimStep e0 addr nodes, NodeAddrsIn B addr x := by
  unfold elimStep
  split
  · rename_i p x y rest hs
    obtain ⟨hperm, hp, -⟩ := fuseSplit_spec hs
    have hmem : ∀ z, z ∈ x :: y :: rest → z ∈ nodes := fun z hz => hperm.symm.subset hz
    have hx := h x (hmem x List.mem_cons_self)
    have hy := h y (hmem y (List.mem_cons_of_mem _ List.mem_cons_self))
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact nodeAddrsIn_fuseNodes e0 addr he0 p.1 p.2 hx hy (hx.2 p hp)
    · exact h z (hmem z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))
  · split
    · rename_i p x rest hs
      obtain ⟨hperm, hp, -⟩ := capSplit_spec hs
      have hmem : ∀ z, z ∈ x :: rest → z ∈ nodes := fun z hz => hperm.symm.subset hz
      have hx := h x (hmem x List.mem_cons_self)
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact nodeAddrsIn_capLoop e0 addr he0 p.1 p.2 hx (hx.2 p hp)
      · exact h z (hmem z (List.mem_cons_of_mem _ hz))
    · exact h

/-- The elimination keeps the ports of the nodes in the set. -/
theorem nodesAddrsIn_eliminate (e0 : ℕ) (addr : ℕ → ℕ) (he0 : B e0) :
    ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × CExpr S)), (∀ x ∈ nodes, NodeAddrsIn B addr x) →
      ∀ x ∈ eliminate e0 addr k nodes, NodeAddrsIn B addr x
  | 0, _, h => h
  | k + 1, nodes, h => nodesAddrsIn_eliminate e0 addr he0 k _ (nodesAddrsIn_elimStep e0 addr he0 nodes h)

/-- The closure of the nodes reads their ports and the end address. -/
theorem addrsIn_closeNodes (e0 : ℕ) (he0 : B e0) :
    ∀ nodes : List (List (ℕ × Bool) × CExpr S), (∀ x ∈ nodes, x.2.AddrsIn B) → (closeNodes e0 nodes).AddrsIn B
  | [], _ => he0
  | x :: rest, h => ⟨h x List.mem_cons_self,
      addrsIn_closeNodes e0 he0 rest fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

/-- The reader of a strand start reads the three pieces of the start. -/
theorem addrsIn_readPiece (a : Fin n) {u : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool)} (h1 : B u.1.1) (h2 : B u.2.1.1)
    (h3 : B u.2.2.1) : (readPiece (S := S) a u).AddrsIn B :=
  ⟨h1, ⟨h2, trivial⟩, h3⟩

/-- A read layer reads the ribbons of its row, the end address and the ports of its piece. -/
theorem addrsIn_readLayer (e0 : ℕ) (addr : ℕ → ℕ) (he0 : B e0) (q0 : ℕ × Bool) {piece : CExpr S}
    (hp : piece.AddrsIn B) : ∀ row : List (ℕ × Bool), (∀ q ∈ row, B (addr q.1)) →
      (readLayer e0 addr q0 piece row).AddrsIn B
  | [], _ => he0
  | q :: row, h => by
      refine ⟨?_, addrsIn_readLayer e0 addr he0 q0 hp row fun q' hq' => h q' (List.mem_cons_of_mem _ hq')⟩
      split
      · exact hp
      · exact h q List.mem_cons_self

/-- The reader of a strand start at its port reads the three pieces of the start. -/
theorem addrsIn_readPieceOf (letter : ℕ × Bool → Fin n) (endOf : ℕ → Bool) {st : StrandStart × (ℕ × ℕ × ℕ)}
    (h1 : B st.2.1) (h2 : B st.2.2.1) (h3 : B st.2.2.2) : (readPieceOf (S := S) letter endOf st).AddrsIn B := by
  unfold readPieceOf readPorts
  split
  · exact addrsIn_readPiece _ h3 h2 h1
  · exact addrsIn_readPiece _ h1 h2 h3

/-- **The reads of a node read the ribbons of its row, the end address and the pieces of the strand starts.** -/
theorem addrsIn_withReads (letter : ℕ × Bool → Fin n) (endOf : ℕ → Bool) (e0 : ℕ) (addr : ℕ → ℕ) (he0 : B e0)
    (row : List (ℕ × Bool)) (hrow : ∀ q ∈ row, B (addr q.1)) :
    ∀ pieces : List (StrandStart × (ℕ × ℕ × ℕ)), (∀ st ∈ pieces, B st.2.1 ∧ B st.2.2.1 ∧ B st.2.2.2) →
      ∀ c : CExpr S, c.AddrsIn B → (withReads letter endOf e0 addr row pieces c).AddrsIn B
  | [], _, _, hc => hc
  | st :: rest, hp, c, hc => by
      have hW : withReads letter endOf e0 addr row (st :: rest) c = withReads letter endOf e0 addr row rest
          (if readPort endOf st ∈ row then
            .comp c (readLayer e0 addr (readPort endOf st) (readPieceOf letter endOf st) row) else c) := by
        simp only [withReads, List.foldl_cons]
      rw [hW]
      obtain ⟨h1, h2, h3⟩ := hp st List.mem_cons_self
      refine addrsIn_withReads letter endOf e0 addr he0 row hrow rest
        (fun st' hst' => hp st' (List.mem_cons_of_mem _ hst')) _ ?_
      split
      · exact ⟨hc, addrsIn_readLayer e0 addr he0 _ (addrsIn_readPieceOf letter endOf h1 h2 h3) row hrow⟩
      · exact hc

/-- **A compiled cap reads the copy of its word and the pieces of its cuts.** -/
theorem addrsIn_cutCap (letter : ℕ × Bool → Fin n) {A : ℕ} (hA : B A) :
    ∀ ts : List (ℕ × ℕ × ℕ), (∀ t ∈ ts, B t.1 ∧ B t.2.1 ∧ B t.2.2) → (cutCap (S := S) letter A ts).AddrsIn B
  | [], _ => hA
  | t :: ts, h => by
      obtain ⟨h1, h2, h3⟩ := h t List.mem_cons_self
      exact ⟨⟨hA, addrsIn_readPiece _ h1 h2 h3⟩,
        addrsIn_cutCap letter hA ts fun t' ht' => h t' (List.mem_cons_of_mem _ ht')⟩

/-- **An owner recipe translated with compiled caps reads the images of its addresses**, the ports of its coupons and
of its compiled caps. -/
theorem addrsIn_translateRecipeCut (ra : ℕ → ℕ) (couponOf : ℕ → ℕ → ℕ → CExpr S) (capOf : ℕ → CExpr S) :
    ∀ r : SymPlGH.Record.Direct.Expr, (∀ w ∈ r.addresses, B (ra w)) →
      (∀ l s t, s ∈ r.addresses → t ∈ r.addresses → (couponOf l (ra s) (ra t)).AddrsIn B) →
      (∀ w ∈ r.addresses, (capOf w).AddrsIn B) → (translateRecipeCut ra couponOf capOf r).AddrsIn B
  | .coupon l s t, _, hc, _ => hc l s t (by simp [Expr.addresses]) (by simp [Expr.addresses])
  | .identity w, hw, _, _ => hw w (by simp [Expr.addresses])
  | .cup w, hw, _, _ => hw w (by simp [Expr.addresses])
  | .cap w, _, _, hk => hk w (by simp [Expr.addresses])
  | .comp f g, hw, hc, hk =>
      ⟨addrsIn_translateRecipeCut ra couponOf capOf f (fun w h => hw w (by simp [Expr.addresses, h]))
          (fun l s t hs ht => hc l s t (by simp [Expr.addresses, hs]) (by simp [Expr.addresses, ht]))
          (fun w h => hk w (by simp [Expr.addresses, h])),
        addrsIn_translateRecipeCut ra couponOf capOf g (fun w h => hw w (by simp [Expr.addresses, h]))
          (fun l s t hs ht => hc l s t (by simp [Expr.addresses, hs]) (by simp [Expr.addresses, ht]))
          (fun w h => hk w (by simp [Expr.addresses, h]))⟩
  | .tensor f g, hw, hc, hk =>
      ⟨addrsIn_translateRecipeCut ra couponOf capOf f (fun w h => hw w (by simp [Expr.addresses, h]))
          (fun l s t hs ht => hc l s t (by simp [Expr.addresses, hs]) (by simp [Expr.addresses, ht]))
          (fun w h => hk w (by simp [Expr.addresses, h])),
        addrsIn_translateRecipeCut ra couponOf capOf g (fun w h => hw w (by simp [Expr.addresses, h]))
          (fun l s t hs ht => hc l s t (by simp [Expr.addresses, hs]) (by simp [Expr.addresses, ht]))
          (fun w h => hk w (by simp [Expr.addresses, h]))⟩

/-- Expressions side by side read the ports of the expressions. -/
theorem addrsIn_tensorList : ∀ {cs : List (CExpr S)} {r : CExpr S}, tensorList cs = some r →
    (∀ c ∈ cs, c.AddrsIn B) → r.AddrsIn B
  | [], _, h, _ => by simp [tensorList] at h
  | [c], r, h, hc => by
      simp only [tensorList, Option.some.injEq] at h
      subst h
      exact hc c List.mem_cons_self
  | c :: c' :: cs, r, h, hc => by
      simp only [tensorList, Option.map_eq_some_iff] at h
      obtain ⟨r', hr', rfl⟩ := h
      exact ⟨hc c List.mem_cons_self, addrsIn_tensorList hr' fun x hx => hc x (List.mem_cons_of_mem _ hx)⟩

/-- The pieces of the target of a table read the pieces. -/
theorem addrsIn_zipWith_freshPiece (rl : Letter → Fin n) (ws : WordProgram) :
    ∀ (flags : List Bool) (pieces : List ℕ), (∀ c ∈ pieces, B c) →
      ∀ x ∈ List.zipWith (freshPiece (S := S) rl ws) flags pieces, x.AddrsIn B
  | [], _, _, x, hx => by simp at hx
  | _ :: _, [], _, x, hx => by simp at hx
  | b :: flags, c :: pieces, h, x, hx => by
      rw [List.zipWith_cons_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · unfold freshPiece
        split
        · exact ⟨h c List.mem_cons_self, trivial⟩
        · exact h c List.mem_cons_self
      · exact addrsIn_zipWith_freshPiece rl ws flags pieces (fun c' hc' => h c' (List.mem_cons_of_mem _ hc')) x hx

/-- The leg of a decoder is the right child of the concatenation at its target. -/
theorem getD_of_decoderLeg {NT : NodeTables S} {ws : WordProgram} {l t : ℕ} {k : Fin S.coupons} {r : ℕ}
    (h : decoderLeg NT ws l t k = some r) : ∃ c, ws.getD t .empty = .cat c r := by
  unfold decoderLeg at h
  by_cases hd : NT.decoder l = true
  · rw [ite_eq_left hd] at h
    split at h
    · rename_i c r' x hn hx
      by_cases hc : c < t ∧ r' < t ∧ (ws.word r').map NT.readLetter = [x]
      · rw [ite_eq_left hc, Option.some.injEq] at h
        subst h
        exact ⟨c, hn⟩
      · rw [ite_eq_right hc] at h
        exact absurd h (by simp)
    · exact absurd h (by simp)
  · rw [ite_eq_right hd] at h
    exact absurd h (by simp)

/-- **A table of list `1` reads its two words and the pieces of the spine of its target.** -/
theorem addrsIn_tableExpr (NT : NodeTables S) (ws : WordProgram) (l s t : ℕ) (hs : B s) (ht : B t)
    (hspine : ∀ c ∈ spinePieces ws t, B c) : (tableExpr NT ws l s t).AddrsIn B := by
  cases hf : freshReadOf NT ws l s t with
  | none => rw [tableExpr_of_none hf]; exact ⟨hs, ht⟩
  | some r =>
      rw [tableExpr_of_some hf]
      obtain ⟨-, hr⟩ := freshReadOf_some hf
      exact ⟨⟨hs, ht⟩, addrsIn_tensorList hr (addrsIn_zipWith_freshPiece NT.readLetter ws _ _ hspine)⟩

/-- **A coupon of a recipe reads its two words, the leg of its decoder and the pieces of the spines of its source and
its target.** -/
theorem addrsIn_couponExpr (NT : NodeTables S) (ws : WordProgram) (l s t : ℕ) (hs : B s) (ht : B t)
    (hleg : ∀ c r, ws.getD t .empty = .cat c r → B r) (hspineS : ∀ c ∈ spinePieces ws s, B c)
    (hspine : ∀ c ∈ spinePieces ws t, B c) : (couponExpr NT ws l s t).AddrsIn B := by
  by_cases hl : NT.listOne l = true
  · cases hi : inReadOf NT ws l s t with
    | none => rw [couponExpr_of_noIn hl hi]; exact addrsIn_tableExpr NT ws l s t hs ht hspine
    | some ri =>
        rw [couponExpr_of_in hl hi]
        obtain ⟨-, -, hr⟩ := inReadOf_some hi
        exact ⟨addrsIn_tensorList hr (addrsIn_zipWith_freshPiece NT.readLetter ws _ _ hspineS),
          addrsIn_tableExpr NT ws l s t hs ht hspine⟩
  · unfold couponExpr
    rw [ite_eq_right hl]
    cases ho : NT.occOf l (ws.word s) (ws.word t) with
    | none => exact hs
    | some k =>
        dsimp only
        cases hd : decoderLeg NT ws l t k with
        | none => exact ⟨trivial, trivial, trivial⟩
        | some r =>
            obtain ⟨c, hc⟩ := getD_of_decoderLeg hd
            exact ⟨trivial, trivial, trivial, hleg c r hc⟩

/-- **The expression of a node reads its coupon node or the images of the addresses of its recipe.** -/
theorem addrsIn_nodeExprC {K : Type} [Field K] [StarRing K] (NT : NodeTables S) (T : ReplayTable K)
    (ws₀ ws : WordProgram) (addr ra : ℕ → ℕ) (capOf : ℕ → CExpr S) (v : MacroVertex)
    (hL : ∀ l, (NT.listOneNode ws addr l v.2).AddrsIn B) (h0 : B 0)
    (hrec : ∀ r, v.1 = .inr r → (translateRecipeCut ra (couponExpr NT ws) capOf r).AddrsIn B) :
    (nodeExprC NT T ws₀ ws addr ra capOf v).AddrsIn B := by
  obtain ⟨kind, row⟩ := v
  cases kind with
  | inl l =>
      show (nodeExpr NT T ws₀ ws addr ra (.inl l, row)).AddrsIn B
      unfold nodeExpr
      dsimp only
      split_ifs
      · exact hL l
      · cases NT.occNode l (rowWord ws addr row) with
        | none => exact h0
        | some k => exact ⟨trivial, trivial, trivial⟩
  | inr r => exact hrec r rfl

end Addrs

/-! ## The ports of the compiled expression of the decorated replay -/

section Route

variable {L : ExactFieldPresentation} {R : RecordDatum L} (NT : NodeTables R.signature)
  (dd : MacroState → RecipeDatum) (p : MacroState)

/-- **The addresses of the ports of the compiled expression of the decorated replay** (Lemma 14.34): the addresses read
by the expressions, the three pieces of every cut and of every strand start, the end address, and the ribbon program. -/
def RoutePortAddr (dd : MacroState → RecipeDatum) (p : MacroState) (a : ℕ) : Prop :=
  a ∈ TrackW.derivedWinAddrs dd p ∨ a ∈ (KeyRuns.derivedCutTriples dd p).flatMap (fun t => [t.1, t.2.1, t.2.2]) ∨
    a ∈ (KeyRuns.derivedStartTriples dd p).flatMap (fun t => [t.1, t.2.1, t.2.2]) ∨ a = (derivedProg dd p).length ∨
    a < (ribbonProgram p).length

/-- A wrapper of a ribbon is a port address. -/
theorem routePortAddr_wrapper (e : ℕ) : RoutePortAddr dd p (wrapperAddr p e) :=
  Or.inr (Or.inr (Or.inr (Or.inr (wrapperAddr_lt p e))))

/-- The empty word at address `0` is a port address. -/
theorem routePortAddr_zero : RoutePortAddr dd p 0 :=
  Or.inr (Or.inr (Or.inr (Or.inr (lt_of_le_of_lt (Nat.zero_le _) (wrapperAddr_lt p 0)))))

/-- The end address is a port address. -/
theorem routePortAddr_end : RoutePortAddr dd p (derivedProg dd p).length :=
  Or.inr (Or.inr (Or.inr (Or.inl rfl)))

/-- The copy of a recipe word is a port address. -/
theorem routePortAddr_root {w : ℕ} (hw : w ∈ recipeAddrs p) : RoutePortAddr dd p (derivedRa dd p w) := by
  left
  unfold TrackW.derivedWinAddrs
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (List.mem_map.mpr ⟨w, hw, rfl⟩)))))

/-- **The right child of the concatenation at the copy of a recipe word is a port address**: the leg of the copy, or
the copy itself. -/
theorem routePortAddr_leg {t c r : ℕ} (ht : t ∈ recipeAddrs p)
    (hcr : (TrackW.derivedWords dd p).getD (derivedRa dd p t) .empty = .cat c r) : RoutePortAddr dd p r := by
  rw [TrackW.getD_derived_root dd p ht] at hcr
  unfold copyRootNode at hcr
  cases hn : p.1.1.getD t .empty with
  | cat c0 r0 =>
      rw [hn] at hcr
      simp only [WordNode.cat.injEq] at hcr
      rw [← hcr.2]
      by_cases hr0 : r0 < t
      · rw [ite_eq_left hr0]
        left
        unfold TrackW.derivedWinAddrs
        simp only [List.mem_append]
        refine Or.inl (Or.inl (Or.inl (Or.inr ?_)))
        unfold TrackW.derivedLegAddrs
        exact List.mem_filterMap.mpr ⟨t, ht, by rw [hn]; simp [hr0]⟩
      · rw [ite_eq_right hr0]
        exact routePortAddr_root dd p ht
  | empty => rw [hn] at hcr; exact absurd hcr (by simp)
  | letter x d => rw [hn] at hcr; exact absurd hcr (by simp)
  | dual x => rw [hn] at hcr; exact absurd hcr (by simp)

/-- A piece of the spine of the copy of a recipe word is a port address. -/
theorem routePortAddr_spine {t c : ℕ} (ht : t ∈ recipeAddrs p)
    (hc : c ∈ spinePieces (TrackW.derivedWords dd p) (derivedRa dd p t)) : RoutePortAddr dd p c := by
  left
  unfold TrackW.derivedWinAddrs
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inr (List.mem_flatMap.mpr ⟨t, ht, hc⟩)))

/-- The three pieces of a cut are port addresses. -/
theorem routePortAddr_cut {t : ℕ × ℕ × ℕ} (ht : t ∈ KeyRuns.derivedCutTriples dd p) :
    RoutePortAddr dd p t.1 ∧ RoutePortAddr dd p t.2.1 ∧ RoutePortAddr dd p t.2.2 :=
  ⟨Or.inr (Or.inl (List.mem_flatMap.mpr ⟨t, ht, by simp⟩)),
    Or.inr (Or.inl (List.mem_flatMap.mpr ⟨t, ht, by simp⟩)),
    Or.inr (Or.inl (List.mem_flatMap.mpr ⟨t, ht, by simp⟩))⟩

/-- The three pieces of a strand start are port addresses. -/
theorem routePortAddr_start {t : ℕ × ℕ × ℕ} (ht : t ∈ KeyRuns.derivedStartTriples dd p) :
    RoutePortAddr dd p t.1 ∧ RoutePortAddr dd p t.2.1 ∧ RoutePortAddr dd p t.2.2 :=
  ⟨Or.inr (Or.inr (Or.inl (List.mem_flatMap.mpr ⟨t, ht, by simp⟩))),
    Or.inr (Or.inr (Or.inl (List.mem_flatMap.mpr ⟨t, ht, by simp⟩))),
    Or.inr (Or.inr (Or.inl (List.mem_flatMap.mpr ⟨t, ht, by simp⟩)))⟩

/-- **Every port of the compiled expression of the decorated replay is at a port address** (Lemma 14.34), when the
coupon nodes of list `1` read port addresses. -/
theorem addrsIn_compressReplayC_derived {K : Type} [Field K] [StarRing K] (X : CompressedExpansion R.signature)
    (T : ReplayTable K) (hL : ∀ ws addr l row, (NT.listOneNode ws addr l row).AddrsIn (RoutePortAddr dd p)) :
    (compressReplayC X NT T (derivedProg dd) wrapperAddr (derivedRa dd) (decoCapOf NT (derivedDeco NT dd)) p).AddrsIn
      (RoutePortAddr dd p) := by
  unfold compressReplayC
  refine addrsIn_closeNodes _ (routePortAddr_end dd p) _ fun x hx =>
    (nodesAddrsIn_eliminate _ (wrapperAddr p) (routePortAddr_end dd p) _ _ ?_ x hx).1
  intro y hy
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
  refine ⟨?_, fun q _ => routePortAddr_wrapper dd p q.1⟩
  unfold nodeExprReadsC
  refine addrsIn_withReads _ _ _ _ (routePortAddr_end dd p) v.2 (fun q _ => routePortAddr_wrapper dd p q.1) _
    (fun st hst => routePortAddr_start dd p (List.of_mem_zip hst).2) _ ?_
  refine addrsIn_nodeExprC NT T _ _ _ _ _ v (fun l => hL _ _ l v.2) (routePortAddr_zero dd p) fun r hr => ?_
  have hrec := TrackW.mem_recipeAddrs_of_vertex p hv hr
  refine addrsIn_translateRecipeCut _ _ _ r (fun w hw => routePortAddr_root dd p (hrec w hw))
    (fun l s t hs ht => ?_) (fun w hw => ?_)
  · exact addrsIn_couponExpr NT _ l _ _ (routePortAddr_root dd p (hrec s hs)) (routePortAddr_root dd p (hrec t ht))
      (fun c r hcr => routePortAddr_leg dd p (hrec t ht) hcr)
      (fun c hc => routePortAddr_spine dd p (hrec s hs) hc) (fun c hc => routePortAddr_spine dd p (hrec t ht) hc)
  · refine addrsIn_cutCap _ (routePortAddr_root dd p (hrec w hw)) _ fun t ht => ?_
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht
    obtain ⟨x, hx, hxe⟩ := List.mem_filterMap.mp hc
    split_ifs at hxe with hxw
    simp only [Option.some.injEq] at hxe
    subst hxe
    exact routePortAddr_cut dd p (List.of_mem_zip hx).2

/-- **Every port of the instrumented compiled expression of the decorated replay is at a port address** (Lemma 14.34),
when the coupon nodes of list `1` are the identity of the empty word. -/
theorem addrsIn_decoFinalW_derived {K : Type} [Field K] [StarRing K] (X : CompressedExpansion R.signature)
    (T : ReplayTable K) (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind)
    (rail : Letter → Bool) (hL : ∀ ws addr l row, NT.listOneNode ws addr l row = .identity (0, false)) :
    (decoFinalW X NT T (derivedDeco NT dd) hpos transportLabel coreOf rail p).1.AddrsIn (RoutePortAddr dd p) := by
  unfold decoFinalW
  rw [finalW_fst]
  refine addrsIn_compressReplayC_derived NT dd p X T fun ws addr l row => ?_
  rw [hL]
  exact routePortAddr_zero dd p

end Route

end SymPlGH.Record.Direct
