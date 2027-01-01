module

public import SymPlGH.Paper.Section14PlusC1CupLook
public import SymPlGH.Paper.Section14PlusWrapShift

/-!
# The rows of a node standing at a leaf, from the rows at the leaf zero (Lemma 14.36)

The rows of a node whose expansion stands at the leaf `u + o` are those at the leaf `o` with their leaves in `D⁺` moved
by `u` (`Record.cupRows_add`). On a path into a local tensor, the path moved by the cups of the blocks is the path
moved by the traces of the insertions (`insTChain_eq_traces`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

/-- Rows whose leaves in `D⁺` move by `u`. -/
def cupShiftR (u : ℕ) (cs : List CupRow) : List CupRow := cs.map fun c => (c.1, c.2.1, u + c.2.2.1, c.2.2.2)

/-- The three lists of rows of a node, their leaves in `D⁺` moved by `u`. -/
def cupShift3 (u : ℕ) (R : List CupRow × List CupRow × List CupRow) : List CupRow × List CupRow × List CupRow :=
  (cupShiftR u R.1, cupShiftR u R.2.1, cupShiftR u R.2.2)

@[simp] theorem cupShiftR_nil (u : ℕ) : cupShiftR u [] = [] := rfl

theorem cupShiftR_append (u : ℕ) (a b : List CupRow) : cupShiftR u (a ++ b) = cupShiftR u a ++ cupShiftR u b := by
  simp [cupShiftR]

theorem cupShiftR_pref (u : ℕ) (pre : List Step) (a : List CupRow) :
    cupShiftR u (cupPrefR pre a) = cupPrefR pre (cupShiftR u a) := by
  simp [cupShiftR, cupPrefR]

theorem cupShiftR_loff (u v : ℕ) (a : List CupRow) : cupShiftR u (cupLoffR v a) = cupLoffR v (cupShiftR u a) := by
  simp [cupShiftR, cupLoffR]

theorem cupShiftR_lam (u : ℕ) (a : List CupRow) : cupShiftR u (cupLamR a) = cupLamR (cupShiftR u a) := by
  simp [cupShiftR, cupLamR]

theorem cupShiftR_ins {W A : Type} (K : Kinds W A) (u : ℕ) (d : Disc W A) (n : ℕ) (Xs : List (List W))
    (a : List CupRow) : cupShiftR u (cupInsR K d n Xs a) = cupInsR K d n Xs (cupShiftR u a) := by
  simp [cupShiftR, cupInsR]

/-- A path moved by a list of traces, one after the other. -/
def tracesApply (ts : List (List Step × ℕ)) (Q : List Step) : List Step := ts.foldl (fun q t => traceApply t q) Q

section Traces

variable {W A : Type} (K : Kinds W A)

/-- **On a path into a local tensor the path moved by the cups of the blocks is moved by the traces.** -/
theorem insTChain_eq_traces : ∀ (d : Disc W A) (n : ℕ) (Xs : List (List W)) {Q : List Step} {l : Term W A}
    {s : List Step}, LamIn d Q l s → insTChain K d n Xs Q = tracesApply (cupTraces K d n Xs) Q
  | _, _, [], _, _, _, _ => rfl
  | d, n, X :: Xs, Q, _, _, h => by
      obtain ⟨h1, h2⟩ := LamIn.insertCup (K := K) h n X
      simp only [insTChain, cupTraces, tracesApply, List.foldl_cons]
      show _ = List.foldl _ _ _
      rw [insTChain_eq_traces (d.insertCup K n X) (n + X.length) Xs h1, h2, Disc.insPos_eq_trace]
      rfl

end Traces

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)

set_option maxHeartbeats 1600000 in
/-- **The rows of a node standing at the leaf `u + o`** are those at the leaf `o` with their leaves moved by `u`. -/
theorem Record.cupRows_add : ∀ (i u o : ℕ),
    Record.cupRows Cat K r leg cands i (u + o) = cupShift3 u (Record.cupRows Cat K r leg cands i o) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro u o
  by_cases hi : i < r.exprs.length
  swap
  · rw [Record.cupRows, dif_neg hi, Record.cupRows, dif_neg hi]; rfl
  have hsub : ∀ (a : ℕ) (p : List Step),
      (if h : a < i then Record.cupRows Cat K r leg cands a (Record.childOff Cat K r i p (u + o)) else ([], [], [])) =
        cupShift3 u (if h : a < i then Record.cupRows Cat K r leg cands a (Record.childOff Cat K r i p o)
          else ([], [], [])) := by
    intro a p
    by_cases ha : a < i
    · simp only [dif_pos ha]; rw [Record.childOff_add, ih a ha]
    · simp only [dif_neg ha]; rfl
  rw [Record.cupRows, dif_pos hi, Record.cupRows, dif_pos hi]
  simp only [hsub]
  cases r.exprs[i] with
  | cup p => simp [cupShift3, cupShiftR, cupPrefR, cupLoffR, cupLamR, cupInsR, Function.comp_def]
  | juxt a b => simp [cupShift3, cupShiftR, cupPrefR, cupLoffR, cupLamR, cupInsR, Function.comp_def]
  | mtensor a b => simp [cupShift3, cupShiftR, cupPrefR, cupLoffR, cupLamR, cupInsR, Function.comp_def]
  | placeCup p a n =>
      simp only [cupShift3, Record.childOff_add]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · dsimp only; split <;> simp [cupShift3, cupShiftR, cupPrefR, cupLoffR, cupLamR, cupInsR, Function.comp_def]
      · dsimp only; split <;> simp [cupShift3, cupShiftR, cupPrefR, cupLoffR, cupLamR, cupInsR, Function.comp_def]
      · dsimp only; split <;> simp [cupShift3, cupShiftR, cupPrefR, cupLoffR, cupLamR, cupInsR, Function.comp_def]
  | bend a k =>
      simp only [cupShift3, Record.childOff_add]
      split <;> simp [cupShift3, cupShiftR, cupPrefR, cupLoffR, cupLamR, cupInsR, Function.comp_def]
  | apply m a => simp [cupShift3, cupShiftR, cupPrefR, cupLoffR, cupLamR, cupInsR, Function.comp_def]
  | mcomp a b =>
      simp only [cupShift3]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · dsimp only; split
        · split_ifs <;> simp [cupShift3, cupShiftR, cupPrefR, cupLoffR, cupLamR, cupInsR, Function.comp_def]
        · simp [cupShift3, cupShiftR, cupPrefR, cupLoffR, cupLamR, cupInsR, Function.comp_def]
      · dsimp only; split
        · split_ifs <;> simp [cupShift3, cupShiftR, cupPrefR, cupLoffR, cupLamR, cupInsR, Function.comp_def]
        · simp [cupShift3, cupShiftR, cupPrefR, cupLoffR, cupLamR, cupInsR, Function.comp_def]
      · rfl
  | scalar c a => rfl
  | rotate a k => simp only [cupShift3]; split <;> simp [cupShift3, cupShiftR, cupPrefR, cupLoffR, cupLamR, cupInsR, Function.comp_def]
  | close a n p => simp only [cupShift3]; split <;> simp [cupShift3, cupShiftR, cupPrefR, cupLoffR, cupLamR, cupInsR, Function.comp_def]
  | rotMap tR tL j k =>
      simp only [cupShift3]
      repeat' split
      all_goals simp [cupShift3, cupShiftR, cupPrefR, cupLoffR, cupLamR, cupInsR, Function.comp_def]
  | _ => rfl

end SymPlGH.Paper.Section14Composite
