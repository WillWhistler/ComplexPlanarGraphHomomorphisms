module

public import SymPlGH.Paper.Section14PlusC1CapRows
public import SymPlGH.Paper.Section14PlusC1CupKeys

/-!
# The rows of the parts of the pairings as keys (Lemma 14.36)

The rows of a node whose expansion stands at the leaf `u + o` are those at the leaf `o` with their leaves in `D⁺` moved
by `u` (`Record.capRows_add`). On the path of a part of a pairing, the path moved by the cups of the blocks is the path
moved by the traces of the insertions (`capInsTChain_eq_traces`). A row is written as a key of the key printer
(`capEncR`): its path, and the occurrence key carrying the kind (`0` at a closing, `2` at nested caps), the ports of the
nested caps and the leaf in `D⁺`; the operations on rows are the operations on keys (`shiftK_capEnc`, `prefK_capEnc`,
`keyTr_capEnc`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

/-- Rows whose leaves in `D⁺` move by `u`. -/
def capShiftR (u : ℕ) (cs : List CapRow) : List CapRow := cs.map fun c => (c.1, u + c.2.1, c.2.2)

/-- The two lists of rows of a node, their leaves in `D⁺` moved by `u`. -/
def capShift2 (u : ℕ) (R : List CapRow × List CapRow) : List CapRow × List CapRow := (capShiftR u R.1, capShiftR u R.2)

section Traces

variable {W A : Type} (K : Kinds W A)

/-- **On the path of a part of a pairing the path moved by the cups of the blocks is moved by the traces.** -/
theorem capInsTChain_eq_traces : ∀ (d : Disc W A) (n : ℕ) (Xs : List (List W)) {Q : List Step} {pp : A},
    PCap d Q pp → insTChain K d n Xs Q = tracesApply (cupTraces K d n Xs) Q
  | _, _, [], _, _, _ => rfl
  | d, n, X :: Xs, Q, _, h => by
      obtain ⟨h1, h2, -⟩ := PCap.insertCup (K := K) h n X
      simp only [insTChain, cupTraces, tracesApply, List.foldl_cons]
      show _ = List.foldl _ _ _
      rw [capInsTChain_eq_traces (d.insertCup K n X) (n + X.length) Xs h1, h2]
      rfl

end Traces

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)

set_option maxHeartbeats 1600000 in
/-- **The rows of a node standing at the leaf `u + o`** are those at the leaf `o` with their leaves moved by `u`. -/
theorem Record.capRows_add : ∀ (i u o : ℕ),
    Record.capRows Cat K r leg cands i (u + o) = capShift2 u (Record.capRows Cat K r leg cands i o) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro u o
  by_cases hi : i < r.exprs.length
  swap
  · rw [Record.capRows, dite_eq_right hi, Record.capRows, dite_eq_right hi]; rfl
  have hsub : ∀ (a : ℕ) (p : List Step),
      (if h : a < i then Record.capRows Cat K r leg cands a (Record.childOff Cat K r i p (u + o)) else ([], [])) =
        capShift2 u (if h : a < i then Record.capRows Cat K r leg cands a (Record.childOff Cat K r i p o)
          else ([], [])) := by
    intro a p
    by_cases ha : a < i
    · simp only [dite_eq_left ha]; rw [Record.childOff_add, ih a ha]
    · simp only [dite_eq_right ha]; rfl
  rw [Record.capRows, dite_eq_left hi, Record.capRows, dite_eq_left hi]
  simp only [hsub]
  cases r.exprs[i] with
  | juxt a b => simp [capShift2, capShiftR, capPrefR, capInsR, Function.comp_def]
  | mtensor a b => simp [capShift2, capShiftR, capPrefR, capInsR, Function.comp_def]
  | placeCup p a n =>
      simp only [capShift2]
      refine Prod.ext ?_ ?_
      · dsimp only; split <;> simp [capShift2, capShiftR, capPrefR, capInsR, Function.comp_def]
      · dsimp only; split <;> simp [capShift2, capShiftR, capPrefR, capInsR, Function.comp_def]
  | apply m a => simp [capShift2, capShiftR, capPrefR, capInsR, Function.comp_def]
  | mcomp a b =>
      simp only [capShift2]
      refine Prod.ext ?_ ?_
      · dsimp only; split
        · split_ifs <;> simp [capShift2, capShiftR, capPrefR, capInsR, Function.comp_def]
        · simp [capShift2, capShiftR, capPrefR, capInsR, Function.comp_def]
      · dsimp only; split
        · split_ifs <;> simp [capShift2, capShiftR, capPrefR, capInsR, Function.comp_def]
        · simp [capShift2, capShiftR, capPrefR, capInsR, Function.comp_def]
  | scalar c a => rfl
  | rotate a k =>
      simp only [capShift2]; split <;>
        simp [capShift2, capShiftR, capPrefR, capInsR, Function.comp_def, Record.childOff_add]
  | close a n p =>
      simp only [capShift2]; split <;>
        simp [capShift2, capShiftR, capPrefR, capInsR, Function.comp_def, Record.childOff_add]
  | rotMap tR tL j k =>
      simp only [capShift2]
      repeat' split
      all_goals simp [capShift2, capShiftR, capPrefR, capInsR, Function.comp_def, Record.childOff_add]
  | _ => rfl

/-! ## Rows as keys -/

/-- The kind of a row: `0` at a closing, `2` at nested caps. -/
def capKind : Option (List (ℕ × Bool)) → ℕ
  | none => 0
  | some _ => 2

/-- The ports of the nested caps of a row, as pairs of numbers. -/
def capPortsEnc : Option (List (ℕ × Bool)) → List (ℕ × ℕ)
  | none => []
  | some ps => ps.map fun q => (q.1, q.2.toNat)

/-- **A row as a key.** -/
def capEncR (c : CapRow) : List Step × OccKey := (c.1, (capKind c.2.2, capPortsEnc c.2.2, Nat.pair c.2.1 0))

/-- **The rows of a node as keys**: those of its disc and those of its construction (C1). -/
def capKK (R : List CapRow × List CapRow) : KK := (R.1.map capEncR, R.2.map capEncR)

theorem shiftK_capEnc (u : ℕ) (cs : List CapRow) : shiftK u (cs.map capEncR) = (capShiftR u cs).map capEncR := by
  simp [shiftK, capShiftR, capEncR, shiftWrapKey]

theorem prefK_capEnc (pre : List Step) (cs : List CapRow) :
    prefK pre (cs.map capEncR) = (capPrefR pre cs).map capEncR := by
  simp [prefK, capPrefR, capEncR]

theorem keyTr_capEnc (ts : List (List Step × ℕ)) (cs : List CapRow) :
    keyTr ts (cs.map capEncR) = (cs.map fun c => (applyTs ts c.1, c.2)).map capEncR := by
  simp [keyTr, capEncR]

theorem capKK_shift (u : ℕ) (R : List CapRow × List CapRow) :
    capKK (capShift2 u R) = (shiftK u (capKK R).1, shiftK u (capKK R).2) := by
  simp only [capKK, capShift2, shiftK_capEnc]

/-- The ports of a key of nested caps, decoded. -/
def capPortsDec (l : List (ℕ × ℕ)) : List (ℕ × Bool) := l.map fun q => (q.1, decide (q.2 = 1))

theorem capPortsDec_enc (ps : List (ℕ × Bool)) : capPortsDec (capPortsEnc (some ps)) = ps := by
  simp only [capPortsDec, capPortsEnc, List.map_map]
  conv_rhs => rw [← List.map_id ps]
  apply List.map_congr_left
  intro q _
  rcases q with ⟨a, b⟩
  cases b <;> simp

/-- **A key decoded as a row.** -/
def capDecK (k : List Step × OccKey) : CapRow :=
  (k.1, (Nat.unpair k.2.2.2).1, if k.2.1 = 2 then some (capPortsDec k.2.2.1) else none)

theorem capDecK_enc (c : CapRow) : capDecK (capEncR c) = c := by
  obtain ⟨Q, o, ops⟩ := c
  cases ops with
  | none => simp [capDecK, capEncR, capKind]
  | some ps => simp [capDecK, capEncR, capKind, capPortsDec_enc]

end SymPlGH.Paper.Section14Composite
