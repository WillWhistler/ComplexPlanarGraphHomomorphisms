module

public import SymPlGH.Even.Direct.Replay.ReplayOracleStrip
public import SymPlGH.Even.Direct.NodeTurnsState

/-!
# The strip entries of the nodes of a state read their table values

Lemmas 14.23 and 14.37. The reads of a node, the occurrences, the decoders and the readers of fresh outputs hold no
table (`CExpr.TableFree`), so a strip entry of a node is a strip of list `1` of its recipe, read at the key of its table
value among the oracle values of the node (`stripAt_recipeC`). Hence the keys and the strip entries of the nodes of a
state read their values (`hbase_of_tabV`, the hypothesis of `shapesAt_strips_compressReplay`) when every strip of an
owner recipe has a table value with the property `Q` and the coupon nodes are occurrences.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

/-! ## Expressions without tables -/

/-- **An expression without tables.** -/
def CExpr.TableFree {n : ℕ} {S : CouponSignature n} : CExpr S → Prop
  | .table _ _ _ => False
  | .comp f g => f.TableFree ∧ g.TableFree
  | .tensor f g => f.TableFree ∧ g.TableFree
  | .occ _ => True
  | .read _ => True
  | .identity _ => True
  | .cup _ => True
  | .cap _ => True
  | .select _ => True

section Free

variable {n : ℕ} {S : CouponSignature n}

/-- A read layer over a table-free piece is table free. -/
theorem tableFree_readLayer (e0 : ℕ) (addr : ℕ → ℕ) (q0 : ℕ × Bool) {piece : CExpr S} (hp : piece.TableFree) :
    ∀ row, (readLayer e0 addr q0 piece row).TableFree
  | [] => trivial
  | q :: row => ⟨by split; exacts [hp, trivial], tableFree_readLayer e0 addr q0 hp row⟩

/-- **A compiled cap has no table.** -/
theorem tableFree_cutCap (letter : ℕ × Bool → Fin n) (A : ℕ) :
    ∀ ts : List (ℕ × ℕ × ℕ), (cutCap (S := S) letter A ts).TableFree
  | [] => trivial
  | _ :: ts => ⟨⟨trivial, trivial, ⟨trivial, trivial⟩, trivial⟩, tableFree_cutCap letter A ts⟩

/-- A tensor of table-free expressions is table free. -/
theorem tableFree_tensorList : ∀ (cs : List (CExpr S)), (∀ c ∈ cs, c.TableFree) →
    ∀ r, tensorList cs = some r → r.TableFree
  | [], _, r, h => by simp [tensorList] at h
  | [c], hc, r, h => by
      simp only [tensorList, Option.some.injEq] at h
      exact h ▸ hc c List.mem_cons_self
  | c :: c' :: cs, hc, r, h => by
      change (tensorList (c' :: cs)).map (CExpr.tensor c) = some r at h
      obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨hc c List.mem_cons_self,
        tableFree_tensorList (c' :: cs) (fun x hx => hc x (List.mem_cons_of_mem _ hx)) r' hr'⟩

/-- Fresh pieces are table free. -/
theorem tableFree_zipWith_freshPiece (rl : Letter → Fin n) (ws : WordProgram) :
    ∀ (bs : List Bool) (xs : List ℕ), ∀ c ∈ List.zipWith (freshPiece (S := S) rl ws) bs xs, c.TableFree
  | [], _, c, hc => by simp at hc
  | _ :: _, [], c, hc => by simp at hc
  | b :: bs, x :: xs, c, hc => by
      rw [List.zipWith_cons_cons] at hc
      rcases List.mem_cons.mp hc with rfl | hc
      · cases b <;> simp [freshPiece, CExpr.TableFree]
      · exact tableFree_zipWith_freshPiece rl ws bs xs c hc

/-- A fresh read is table free. -/
theorem tableFree_freshReadOf {NT : NodeTables S} {ws : WordProgram} {l s t : ℕ} {r : CExpr S}
    (h : freshReadOf NT ws l s t = some r) : r.TableFree := by
  unfold freshReadOf at h
  split_ifs at h
  exact tableFree_tensorList _ (tableFree_zipWith_freshPiece _ ws _ _) r h

/-- The readers of the read inputs of a table hold no table. -/
theorem tableFree_inReadOf {NT : NodeTables S} {ws : WordProgram} {l s t : ℕ} {ri : CExpr S}
    (h : inReadOf NT ws l s t = some ri) : ri.TableFree :=
  tableFree_tensorList _ (tableFree_zipWith_freshPiece _ ws _ _) ri (inReadOf_some h).2.2

/-- The coupon expression of a label not of list one is table free. -/
theorem tableFree_couponExpr_of_not (NT : NodeTables S) (ws : WordProgram) {l s t : ℕ} (h : NT.listOne l = false) :
    (couponExpr NT ws l s t).TableFree := by
  simp only [couponExpr, h, Bool.false_eq_true, ↓reduceIte]
  split
  · split
    · exact ⟨trivial, trivial, trivial, trivial⟩
    · exact ⟨trivial, trivial, trivial⟩
  · trivial

/-- The node expression of a coupon not of list one is table free. -/
theorem tableFree_nodeExpr_coupon {K : Type} [Field K] [StarRing K] (NT : NodeTables S) (T : ReplayTable K)
    (ws₀ ws : WordProgram) (addr ra : ℕ → ℕ) {l : ℕ} (row : List (ℕ × Bool)) (h : NT.listOne l = false) :
    (nodeExpr NT T ws₀ ws addr ra (.inl l, row)).TableFree := by
  simp only [nodeExpr, h, Bool.false_eq_true, ↓reduceIte]
  split
  · exact ⟨trivial, trivial, trivial⟩
  · trivial

end Free

/-! ## The strip entries of a node -/

variable {L : ExactFieldPresentation} {R : RecordDatum L} (isStrip : ℕ → Bool)

/-- A table-free expression has no strip positions. -/
theorem not_stripAt_of_tableFree : ∀ (c : CExpr R.signature), c.TableFree → ∀ off l s t,
    ¬ StripAt isStrip c off l s t
  | .table _ _ _, h, _, _, _, _, _ => h.elim
  | .comp f g, h, _, _, _, _, hs => by
      rcases hs with hs | ⟨-, hs⟩
      · exact not_stripAt_of_tableFree f h.1 _ _ _ _ hs
      · exact not_stripAt_of_tableFree g h.2 _ _ _ _ hs
  | .tensor f g, h, _, _, _, _, hs => by
      rcases hs with hs | ⟨-, hs⟩
      · exact not_stripAt_of_tableFree f h.1 _ _ _ _ hs
      · exact not_stripAt_of_tableFree g h.2 _ _ _ _ hs
  | .occ _, _, _, _, _, _, hs => hs.elim
  | .read _, _, _, _, _, _, hs => hs.elim
  | .identity _, _, _, _, _, _, hs => hs.elim
  | .cup _, _, _, _, _, _, hs => hs.elim
  | .cap _, _, _, _, _, _, hs => hs.elim
  | .select _, _, _, _, _, _, hs => hs.elim

/-- **A strip entry of a coupon of list `1` is its table**, after the word nodes of the readers of its read inputs: the
readers of its read inputs and of its fresh outputs hold no table. -/
theorem stripAt_couponExpr_listOne {NT : NodeTables R.signature} {ws : WordProgram} {l0 a b : ℕ}
    (hL : NT.listOne l0 = true) {off l : ℕ} {s t : ℕ × Bool}
    (hs : StripAt isStrip (couponExpr NT ws l0 a b) off l s t) :
    inWords NT ws l0 a b ≤ off ∧
      StripAt (R := R) isStrip (.table l0 (a, false) (b, false)) (off - inWords NT ws l0 a b) l s t := by
  have hT : ∀ off', StripAt isStrip (tableExpr NT ws l0 a b) off' l s t →
      StripAt (R := R) isStrip (.table l0 (a, false) (b, false)) off' l s t := by
    intro off' hs'
    unfold tableExpr at hs'
    split at hs'
    · rcases hs' with hs' | ⟨-, hs'⟩
      · exact hs'
      · exact absurd hs' (not_stripAt_of_tableFree isStrip _ (tableFree_freshReadOf ‹_›) _ l s t)
    · exact hs'
  cases hi : inReadOf NT ws l0 a b with
  | none =>
      rw [couponExpr_of_noIn hL hi] at hs
      rw [inWords_of_none hi, Nat.sub_zero]
      exact ⟨Nat.zero_le _, hT off hs⟩
  | some ri =>
      rw [couponExpr_of_in hL hi] at hs
      have hiw : inWords NT ws l0 a b = wordCount ri := by simp [inWords, hi]
      rw [hiw]
      rcases hs with hs | ⟨hle, hs⟩
      · exact absurd hs (not_stripAt_of_tableFree isStrip _ (tableFree_inReadOf hi) _ l s t)
      · exact ⟨hle, hT _ hs⟩

/-- **The reads of a node add no strip entry.** -/
theorem stripAt_withReads (letter : ℕ × Bool → Fin R.letters) (endOf : ℕ → Bool) (e0 : ℕ) (addr : ℕ → ℕ)
    (row : List (ℕ × Bool)) :
    ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr R.signature) {off l : ℕ} {s t : ℕ × Bool},
      StripAt isStrip (withReads letter endOf e0 addr row pieces c) off l s t → StripAt isStrip c off l s t
  | [], _, _, _, _, _, h => h
  | st :: rest, c, off, l, s, t, h => by
      have hW : withReads letter endOf e0 addr row (st :: rest) c = withReads letter endOf e0 addr row rest
          (if readPort endOf st ∈ row then
            .comp c (readLayer e0 addr (readPort endOf st) (readPieceOf letter endOf st) row) else c) := by
        simp only [withReads, List.foldl_cons]
      rw [hW] at h
      have h' := stripAt_withReads letter endOf e0 addr row rest _ h
      split_ifs at h'
      · rcases h' with h' | ⟨-, h'⟩
        · exact h'
        · exact absurd h' (not_stripAt_of_tableFree isStrip _ (tableFree_readLayer e0 addr (readPort endOf st)
            (piece := readPieceOf letter endOf st) ⟨trivial, ⟨trivial, trivial⟩, trivial⟩ row) _ _ _ _)
      · exact h'

section Compiled

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ))
  (cw cv : ℕ → List AccTerm) (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm))
  (rail : Letter → Bool)

end Compiled

section Base

variable {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ)
  (cutsAtOf : MacroState → ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segsAt : MacroState → ℕ → List (ℕ × Bool × Bool × ℕ)) (cwOf cvOf : MacroState → MacroVertex → ℕ → List AccTerm)
  (tabVOf : MacroState → MacroVertex → ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm))
  (rail : Letter → Bool)
  (nodePorts : MacroState → MacroVertex → List (List AccTerm))
  (nodeCarried : MacroState → MacroVertex → List (AccTerm × (ℕ × ℕ × Bool) × ℕ))

end Base

end SymPlGH.Record.Direct
