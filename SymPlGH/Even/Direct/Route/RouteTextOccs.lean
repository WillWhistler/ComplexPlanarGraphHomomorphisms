module

public import SymPlGH.Even.Direct.Compile.CompileCutCaps
public import SymPlGH.Even.Direct.Route.RouteIslandLeafWords
public import SymPlGH.Even.Direct.Leaf.LeafUnivProgram

/-!
# The occurrences of the compiled expression of a state

Lemmas 14.34 and 14.37: the occurrence nodes of the compressed expression of a state with the readers at
the cuts are those of its nodes (`CExpr.OccsAll`; `occsAll_compressReplayC`): the elimination, the closing product and
the readers add no occurrence; a coupon node writes the occurrence of its node tables, an owner the occurrences of its
coupons of list `0` read at their words, and the caps those of their expressions.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Occs

variable {n : ℕ} {S : CouponSignature n} (P : Fin S.coupons → Prop)

/-- **Every occurrence node of a compressed expression satisfies `P`.** -/
def CExpr.OccsAll : CExpr S → Prop
  | .occ k => P k
  | .comp f g => f.OccsAll ∧ g.OccsAll
  | .tensor f g => f.OccsAll ∧ g.OccsAll
  | _ => True

variable {P}

/-- An identity row has all its occurrences in `P`. -/
theorem occsAll_idRow (e0 : ℕ) (addr : ℕ → ℕ) :
    ∀ row : List (ℕ × Bool), (idRow (S := S) e0 addr row).OccsAll P
  | [] => trivial
  | _ :: row => ⟨trivial, occsAll_idRow e0 addr row⟩

/-- Rotating keeps all occurrences in `P`. -/
theorem occsAll_rotateExpr (w : ℕ × Bool) {c idRest : CExpr S} (hc : c.OccsAll P) (hi : idRest.OccsAll P) :
    (rotateExpr w c idRest).OccsAll P :=
  ⟨⟨trivial, ⟨⟨trivial, hc⟩, trivial⟩⟩, ⟨⟨trivial, hi⟩, trivial⟩⟩

/-- Capping keeps all occurrences in `P`. -/
theorem occsAll_capNode (e0 : ℕ) (addr : ℕ → ℕ) (p' : ℕ × Bool) (row : List (ℕ × Bool)) {c : CExpr S}
    (hc : c.OccsAll P) : (capNode e0 addr p' row c).OccsAll P :=
  ⟨hc, ⟨trivial, occsAll_idRow e0 addr row⟩⟩

/-- Iterated rotation keeps all occurrences in `P`. -/
theorem occsAll_rotK (e0 : ℕ) (addr : ℕ → ℕ) :
    ∀ (k : ℕ) (x : List (ℕ × Bool) × CExpr S), x.2.OccsAll P → (rotK e0 addr k x).2.OccsAll P
  | 0, _, h => h
  | _ + 1, ([], _), h => h
  | k + 1, (p :: row, c), h => by
      rw [rotK]
      exact occsAll_rotK e0 addr k _ (occsAll_rotateExpr _ h (occsAll_idRow e0 addr row))

/-- Fusion keeps all occurrences in `P`. -/
theorem occsAll_fuseNodes (e0 : ℕ) (addr : ℕ → ℕ) (e : ℕ) (b : Bool) {x y : List (ℕ × Bool) × CExpr S}
    (hx : x.2.OccsAll P) (hy : y.2.OccsAll P) : (fuseNodes e0 addr e b x y).2.OccsAll P :=
  occsAll_capNode e0 addr _ _ (occsAll_rotK e0 addr _ _
    ⟨occsAll_rotK e0 addr _ x hx, occsAll_rotK e0 addr _ y hy⟩)

/-- Capping a loop keeps all occurrences in `P`. -/
theorem occsAll_capLoop (e0 : ℕ) (addr : ℕ → ℕ) (e : ℕ) (b : Bool) {x : List (ℕ × Bool) × CExpr S}
    (hx : x.2.OccsAll P) : (capLoop e0 addr e b x).2.OccsAll P :=
  occsAll_capNode e0 addr _ _ (occsAll_rotK e0 addr _ x hx)

/-- **One step of the elimination keeps the occurrences.** -/
theorem occsAll_elimStep (e0 : ℕ) (addr : ℕ → ℕ) {nodes : List (List (ℕ × Bool) × CExpr S)}
    (h : ∀ x ∈ nodes, x.2.OccsAll P) : ∀ x ∈ elimStep e0 addr nodes, x.2.OccsAll P := by
  unfold elimStep
  cases hf : fuseSplit nodes with
  | some q =>
      obtain ⟨p, x, y, rest⟩ := q
      obtain ⟨perm, -, -⟩ := fuseSplit_spec hf
      have hx := h x (perm.symm.subset List.mem_cons_self)
      have hy := h y (perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self))
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact occsAll_fuseNodes e0 addr _ _ hx hy
      · exact h z (perm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))
  | none =>
      cases hc : capSplit nodes with
      | some q =>
          obtain ⟨p, x, rest⟩ := q
          obtain ⟨perm, -, -⟩ := capSplit_spec hc
          have hx := h x (perm.symm.subset List.mem_cons_self)
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact occsAll_capLoop e0 addr _ _ hx
          · exact h z (perm.symm.subset (List.mem_cons_of_mem _ hz))
      | none => exact h

/-- **The elimination keeps the occurrences.** -/
theorem occsAll_eliminate (e0 : ℕ) (addr : ℕ → ℕ) :
    ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × CExpr S)), (∀ x ∈ nodes, x.2.OccsAll P) →
      ∀ x ∈ eliminate e0 addr k nodes, x.2.OccsAll P
  | 0, _, h => h
  | k + 1, _, h => occsAll_eliminate e0 addr k _ (occsAll_elimStep e0 addr h)

/-- **The closing product keeps the occurrences.** -/
theorem occsAll_closeNodes (e0 : ℕ) :
    ∀ nodes : List (List (ℕ × Bool) × CExpr S), (∀ x ∈ nodes, x.2.OccsAll P) → (closeNodes e0 nodes).OccsAll P
  | [], _ => trivial
  | x :: rest, h => ⟨h x List.mem_cons_self, occsAll_closeNodes e0 rest fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

/-- A read piece has all its occurrences in `P`. -/
theorem occsAll_readPiece (a : Fin n) (u : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool)) :
    (readPiece (S := S) a u).OccsAll P :=
  ⟨trivial, ⟨⟨trivial, trivial⟩, trivial⟩⟩

/-- A read layer over a piece with occurrences in `P` has them in `P`. -/
theorem occsAll_readLayer (e0 : ℕ) (addr : ℕ → ℕ) (q0 : ℕ × Bool) {piece : CExpr S} (hp : piece.OccsAll P) :
    ∀ row : List (ℕ × Bool), (readLayer e0 addr q0 piece row).OccsAll P
  | [] => trivial
  | q :: row => by
      refine ⟨?_, occsAll_readLayer e0 addr q0 hp row⟩
      split
      · exact hp
      · trivial

/-- **The readers of the strand starts of a node keep its occurrences.** -/
theorem occsAll_withReads (letter : ℕ × Bool → Fin n) (endOf : ℕ → Bool) (e0 : ℕ) (addr : ℕ → ℕ)
    (row : List (ℕ × Bool)) :
    ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr S), c.OccsAll P →
      (withReads letter endOf e0 addr row pieces c).OccsAll P
  | [], _, h => h
  | st :: pieces, c, h => by
      have h' : (if readPort endOf st ∈ row then
          CExpr.comp c (readLayer e0 addr (readPort endOf st) (readPieceOf letter endOf st) row) else c).OccsAll
            P := by
        split
        · exact ⟨h, occsAll_readLayer e0 addr _ (occsAll_readPiece _ _) row⟩
        · exact h
      exact occsAll_withReads letter endOf e0 addr row pieces _ h'

/-! ### The node expressions -/

/-- A tensor of expressions with occurrences in `P` has them in `P`. -/
theorem occsAll_tensorList :
    ∀ (cs : List (CExpr S)) (r : CExpr S), (∀ c ∈ cs, c.OccsAll P) → tensorList cs = some r → r.OccsAll P
  | [], _, _, h => absurd h (by simp [tensorList])
  | [c], r, hc, h => by
      simp only [tensorList, Option.some.injEq] at h
      subst h
      exact hc _ List.mem_cons_self
  | c :: c' :: cs, r, hc, h => by
      simp only [tensorList, Option.map_eq_some_iff] at h
      obtain ⟨r', hr', rfl⟩ := h
      exact ⟨hc c List.mem_cons_self, occsAll_tensorList (c' :: cs) r'
        (fun d hd => hc d (List.mem_cons_of_mem _ hd)) hr'⟩

/-- Fresh pieces have all their occurrences in `P`. -/
theorem occsAll_zipFresh (rl : Letter → Fin n) (ws : WordProgram) :
    ∀ (fs : List Bool) (cs : List ℕ), ∀ c ∈ List.zipWith (freshPiece (S := S) rl ws) fs cs, c.OccsAll P
  | [], _, c, hc => absurd hc (by simp)
  | _ :: _, [], c, hc => absurd hc (by simp)
  | f :: fs, x :: cs, c, hc => by
      simp only [List.zipWith_cons_cons, List.mem_cons] at hc
      rcases hc with rfl | hc
      · unfold freshPiece
        split
        · exact ⟨trivial, trivial⟩
        · trivial
      · exact occsAll_zipFresh rl ws fs cs c hc

/-- **The readers of the fresh outputs of a table hold no occurrence.** -/
theorem occsAll_freshReadOf (NT : NodeTables S) (ws : WordProgram) (l s t : ℕ) {r : CExpr S}
    (h : freshReadOf NT ws l s t = some r) : r.OccsAll P := by
  unfold freshReadOf at h
  split at h
  · exact occsAll_tensorList _ _ (occsAll_zipFresh NT.readLetter ws _ _) h
  · exact absurd h (by simp)

/-- **The readers of the read inputs of a table hold no occurrence.** -/
theorem occsAll_inReadOf (NT : NodeTables S) (ws : WordProgram) (l s t : ℕ) {r : CExpr S}
    (h : inReadOf NT ws l s t = some r) : r.OccsAll P := by
  unfold inReadOf at h
  split at h
  · exact absurd h (by simp)
  · split at h
    · exact occsAll_tensorList _ _ (occsAll_zipFresh NT.readLetter ws _ _) h
    · exact absurd h (by simp)

/-- **A table of list `1` with the readers of its fresh outputs has no occurrence.** -/
theorem occsAll_tableExpr (NT : NodeTables S) (ws : WordProgram) (l s t : ℕ) : (tableExpr NT ws l s t).OccsAll P := by
  unfold tableExpr
  split
  · rename_i r hr
    exact ⟨trivial, occsAll_freshReadOf NT ws l s t hr⟩
  · trivial

/-- **A coupon of a recipe writes the occurrence of its node tables.** -/
theorem occsAll_couponExpr (NT : NodeTables S) (ws : WordProgram) (l s t : ℕ)
    (hocc : ∀ k, NT.occOf l (ws.word s) (ws.word t) = some k → P k) : (couponExpr NT ws l s t).OccsAll P := by
  unfold couponExpr
  split
  · cases hri : inReadOf NT ws l s t with
    | some ri => exact ⟨occsAll_inReadOf NT ws l s t hri, occsAll_tableExpr NT ws l s t⟩
    | none => exact occsAll_tableExpr NT ws l s t
  · split
    · rename_i k hk
      split
      · exact ⟨trivial, ⟨hocc k hk, ⟨trivial, trivial⟩⟩⟩
      · exact ⟨trivial, ⟨hocc k hk, trivial⟩⟩
    · trivial

/-- **A translated recipe with its caps writes the occurrences of its coupons and caps.** -/
theorem occsAll_translateRecipeCut (ra : ℕ → ℕ) (couponOf : ℕ → ℕ → ℕ → CExpr S) (capOf : ℕ → CExpr S)
    (hc : ∀ l s t, (couponOf l s t).OccsAll P) (hcap : ∀ w, (capOf w).OccsAll P) :
    ∀ recipe : SymPlGH.Record.Direct.Expr, (translateRecipeCut ra couponOf capOf recipe).OccsAll P
  | .coupon l _ _ => hc l _ _
  | .identity _ => trivial
  | .cup _ => trivial
  | .cap w => hcap w
  | .comp f g => ⟨occsAll_translateRecipeCut ra couponOf capOf hc hcap f,
      occsAll_translateRecipeCut ra couponOf capOf hc hcap g⟩
  | .tensor f g => ⟨occsAll_translateRecipeCut ra couponOf capOf hc hcap f,
      occsAll_translateRecipeCut ra couponOf capOf hc hcap g⟩

variable {K : Type} [Field K] [StarRing K]

/-- **The expression of a node with compiled caps writes the occurrences of its node tables, of its recipe and of its
caps.** -/
theorem occsAll_nodeExprC (NT : NodeTables S) (T : ReplayTable K) (ws₀ ws : WordProgram) (addr ra : ℕ → ℕ)
    (capOf : ℕ → CExpr S) (v : MacroVertex) (hNT : ∀ ws' addr' l row, (NT.listOneNode ws' addr' l row).OccsAll P)
    (hnode : ∀ l w k, NT.occNode l w = some k → P k)
    (hocc : ∀ l u w k, NT.occOf l u w = some k → P k) (hcap : ∀ w, (capOf w).OccsAll P) :
    (nodeExprC NT T ws₀ ws addr ra capOf v).OccsAll P := by
  obtain ⟨kind, row⟩ := v
  cases kind with
  | inl l =>
      unfold nodeExprC nodeExpr
      dsimp only
      split
      · exact hNT _ _ _ _
      · split
        · rename_i k hk
          exact ⟨trivial, ⟨hnode _ _ k hk, trivial⟩⟩
        · trivial
  | inr recipe =>
      exact occsAll_translateRecipeCut ra _ capOf
        (fun l s t => occsAll_couponExpr NT ws l s t fun k hk => hocc _ _ _ k hk) hcap recipe

/-- **The occurrences of the compressed expression of a state with the readers at the cuts are those of its nodes**
(Lemma 14.34): the readers, the elimination and the closing product keep them. -/
theorem occsAll_compressReplayC (X : CompressedExpansion S) (NT : NodeTables S) (T : ReplayTable K)
    (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ) (capOf : MacroState → ℕ → CExpr S)
    (p : MacroState) (hNT : ∀ ws' addr' l row, (NT.listOneNode ws' addr' l row).OccsAll P)
    (hnode : ∀ l w k, NT.occNode l w = some k → P k)
    (hocc : ∀ l u w k, NT.occOf l u w = some k → P k) (hcap : ∀ w, (capOf p w).OccsAll P) :
    (compressReplayC X NT T progOf addrOf raOf capOf p).OccsAll P := by
  unfold compressReplayC
  refine occsAll_closeNodes _ _ (occsAll_eliminate _ _ _ _ fun x hx => ?_)
  unfold drawingNodes at hx
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
  exact occsAll_withReads _ _ _ _ _ _ _ (occsAll_nodeExprC NT T _ _ _ _ _ v hNT hnode hocc hcap)

/-- **Moving the ports keeps the occurrences.** -/
theorem occsAll_mapAddr (f : ℕ × Bool → ℕ × Bool) : ∀ c : CExpr S, c.OccsAll P → (c.mapAddr f).OccsAll P
  | .occ _, h => h
  | .comp f' g, h => ⟨occsAll_mapAddr f f' h.1, occsAll_mapAddr f g h.2⟩
  | .tensor f' g, h => ⟨occsAll_mapAddr f f' h.1, occsAll_mapAddr f g h.2⟩
  | .table _ _ _, _ => trivial
  | .read _, _ => trivial
  | .identity _, _ => trivial
  | .cup _, _ => trivial
  | .cap _, _ => trivial
  | .select _, _ => trivial

end Occs

end SymPlGH.Record.Direct
