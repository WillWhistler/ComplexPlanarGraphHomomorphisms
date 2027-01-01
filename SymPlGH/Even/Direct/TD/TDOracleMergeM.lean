module

public import SymPlGH.Even.Direct.TD.TDOracleMergeW
public import SymPlGH.Evaluation.Odd.Record.Even.EvenTermRefProgram
public import SymPlGH.Even.Direct.Cut.CutBuildMembers
public import SymPlGH.Even.Direct.Core.CoreListOps

/-!
# The stretches with group-word members as descents

Lemmas 14.34 and 14.37, at the typed
datum of Lemmas 14.24 and 14.37. The first letters of a node with its member an address of a group word
(`refTakeV`) and all but the first letters (`refDropV`) descend one path of the decorated program, each decoration
passed appending one group word after the words already there: their postfix tokens are the references kept on the
way, the piece at the end of the path and one concatenation per kept reference, and their appended words are the
products met on the way. Each is a loop over the program with a state of the current node, member, orientation,
number of letters, kept references, final piece and appended words (`takeStepW`, `dropStepW`), finished after at most
one step per node (`takeW_iterate`, `dropW_iterate`). The letters between two places (`refSliceV`) descend one path
until the stretch is a prefix, a suffix, or splits between the two children of a concatenation (`sliceStepW`), whence
one descent of a suffix and one of a prefix finish it (`sliceResultV`, `sliceW_iterate`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (lensOf lensOf_getD)
open SymPlGH.Evaluation.Odd.Record.EvenProg (DecoTok len_pos_lt)

/-! ## Tokens with members as addresses -/

section Tokens

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- The token of a reference with its member an address. -/
def refTokW (i x : ℕ) (b : Bool) : DecoTok R ℕ := (1, [], i, x, b)

/-- The token of the empty word. -/
def nilTokW : DecoTok R ℕ := (0, [], 0, 0, false)

/-- The token of a concatenation. -/
def catTokW : DecoTok R ℕ := (2, [], 0, 0, false)

/-- A reference has the single token `refTokW i x b`. -/
@[simp] theorem tokens_ref_W (i x : ℕ) (b : Bool) : (DecoSel.ref i x b : DecoSel R ℕ).tokens = [refTokW i x b] := rfl

/-- The empty literal has the single token `nilTokW`. -/
@[simp] theorem tokens_nil_W : (DecoSel.lit [] : DecoSel R ℕ).tokens = [nilTokW] := rfl

/-- The tokens of a concatenation are the tokens of the parts followed by a concatenation token. -/
@[simp] theorem tokens_cat_W (x y : DecoSel R ℕ) :
    (DecoSel.cat x y).tokens = x.tokens ++ y.tokens ++ [catTokW] := rfl

/-- **The tokens of a concatenation of terms**: the tokens of the terms in order, the empty word, then one
concatenation per term. -/
theorem tokens_catTerms : ∀ ts : List (DecoSel R ℕ),
    (catTerms ts).tokens = (ts.map DecoSel.tokens).flatten ++ [nilTokW] ++ List.replicate ts.length catTokW
  | [] => rfl
  | t :: ts => by
      simp only [catTerms, tokens_cat_W, tokens_catTerms ts, List.map_cons, List.flatten_cons, List.length_cons,
        List.replicate_succ', List.append_assoc]

end Tokens

/-! ## The descents of a prefix and of a suffix -/

section Descents

variable {L : ExactFieldPresentation} {R : RecordDatum L}

variable (R) in
/-- The state of a descent with group-word members: finished, node, member, orientation, number of letters, kept
tokens, final piece, appended words. -/
abbrev WDSt := Bool × ℕ × ℕ × Bool × ℕ × List (DecoTok R ℕ) × List (DecoTok R ℕ) × List GroupWordNode

/-- The context of the descents: the program, the lengths of its nodes, the shared words and the number of words
before the appended ones. -/
abbrev WDCtx := DecoProgram × List ℕ × List GroupWordNode × ℕ

variable (C : WDCtx)

/-- **One step of the descent of a prefix with group-word members.** -/
def takeStepW (st : WDSt R) : WDSt R :=
  if st.1 then st else
  let i := st.2.1; let x := st.2.2.1; let b := st.2.2.2.1; let m := st.2.2.2.2.1; let acc := st.2.2.2.2.2.1
  let fin := st.2.2.2.2.2.2.1; let nw := st.2.2.2.2.2.2.2
  if C.2.1.getD i 0 ≤ m then (true, i, x, b, m, acc, [refTokW i x b], nw) else
  match C.1.getD i .empty with
  | .cat l r =>
      if l < i then
        if r < i then
          if b then
            if m ≤ C.2.1.getD l 0 then (false, l, x, true, m, acc, fin, nw)
            else (false, r, x, true, m - C.2.1.getD l 0, acc ++ [refTokW l x true], fin, nw)
          else
            if m ≤ C.2.1.getD r 0 then (false, r, x, false, m, acc, fin, nw)
            else (false, l, x, false, m - C.2.1.getD r 0, acc ++ [refTokW r x false], fin, nw)
        else (false, l, x, b, m, acc, fin, nw)
      else if r < i then (false, r, x, b, m, acc, fin, nw) else (true, i, x, b, m, acc, [nilTokW], nw)
  | .dual j => if j < i then (false, j, x, !b, m, acc, fin, nw) else (true, i, x, b, m, acc, [nilTokW], nw)
  | .deco h j =>
      if j < i then (false, j, C.2.2.2 + nw.length, b, m, acc, fin, nw ++ [.mul x (guardAddr C.2.2.1 h)])
      else (true, i, x, b, m, acc, [nilTokW], nw)
  | _ => (true, i, x, b, m, acc, [nilTokW], nw)

/-- **One step of the descent of a suffix with group-word members**: the kept field holds the tokens that follow the
final piece. -/
def dropStepW (st : WDSt R) : WDSt R :=
  if st.1 then st else
  let i := st.2.1; let x := st.2.2.1; let b := st.2.2.2.1; let m := st.2.2.2.2.1; let acc := st.2.2.2.2.2.1
  let fin := st.2.2.2.2.2.2.1; let nw := st.2.2.2.2.2.2.2
  if m = 0 then (true, i, x, b, m, acc, [refTokW i x b], nw) else
  if C.2.1.getD i 0 ≤ m then (true, i, x, b, m, acc, [nilTokW], nw) else
  match C.1.getD i .empty with
  | .cat l r =>
      if l < i then
        if r < i then
          if b then
            if C.2.1.getD l 0 ≤ m then (false, r, x, true, m - C.2.1.getD l 0, acc, fin, nw)
            else (false, l, x, true, m, refTokW r x true :: catTokW :: acc, fin, nw)
          else
            if C.2.1.getD r 0 ≤ m then (false, l, x, false, m - C.2.1.getD r 0, acc, fin, nw)
            else (false, r, x, false, m, refTokW l x false :: catTokW :: acc, fin, nw)
        else (false, l, x, b, m, acc, fin, nw)
      else if r < i then (false, r, x, b, m, acc, fin, nw) else (true, i, x, b, m, acc, [nilTokW], nw)
  | .dual j => if j < i then (false, j, x, !b, m, acc, fin, nw) else (true, i, x, b, m, acc, [nilTokW], nw)
  | .deco h j =>
      if j < i then (false, j, C.2.2.2 + nw.length, b, m, acc, fin, nw ++ [.mul x (guardAddr C.2.2.1 h)])
      else (true, i, x, b, m, acc, [nilTokW], nw)
  | _ => (true, i, x, b, m, acc, [nilTokW], nw)

/-- The tokens of a finished descent of a prefix: the kept references, the final piece, one concatenation per kept
reference. -/
def takeOutW (st : WDSt R) : List (DecoTok R ℕ) :=
  st.2.2.2.2.2.1 ++ st.2.2.2.2.2.2.1 ++ List.replicate st.2.2.2.2.2.1.length catTokW

/-- The tokens of a finished descent of a suffix: the final piece, then the kept tokens. -/
def dropOutW (st : WDSt R) : List (DecoTok R ℕ) := st.2.2.2.2.2.2.1 ++ st.2.2.2.2.2.1

/-- The take step leaves a finished state unchanged. -/
theorem takeStepW_done (st : WDSt R) (h : st.1 = true) : takeStepW C st = st := by
  simp [takeStepW, h]

/-- The drop step leaves a finished state unchanged. -/
theorem dropStepW_done (st : WDSt R) (h : st.1 = true) : dropStepW C st = st := by
  simp [dropStepW, h]

/-- A finished descent of a prefix with the tokens of a term after the kept tokens `acc`, and its words appended
after `nw`. -/
def TakeEnd (acc : List (DecoTok R ℕ)) (σ : DecoSel R ℕ × List GroupWordNode) (nw : List GroupWordNode)
    (st : WDSt R) : Prop :=
  st.1 = true ∧ takeOutW st = acc ++ σ.1.tokens ++ List.replicate acc.length catTokW ∧
    st.2.2.2.2.2.2.2 = nw ++ σ.2

/-- A finished descent of a suffix with the tokens of a term before the kept tokens `acc`, and its words appended
after `nw`. -/
def DropEnd (acc : List (DecoTok R ℕ)) (σ : DecoSel R ℕ × List GroupWordNode) (nw : List GroupWordNode)
    (st : WDSt R) : Prop :=
  st.1 = true ∧ dropOutW st = σ.1.tokens ++ acc ∧ st.2.2.2.2.2.2.2 = nw ++ σ.2

variable {C}

/-- **The descent of a prefix gives the tokens and the appended words of `refTakeV`**, after one step per node of
its path. -/
theorem takeW_iterate (P : DecoProgram) (ws₀ : List GroupWordNode) (N₀ : ℕ) :
    ∀ (i x : ℕ) (b : Bool) (m : ℕ) (acc fin : List (DecoTok R ℕ)) (nw : List GroupWordNode) (k : ℕ),
      min i P.length + 1 ≤ k →
      TakeEnd acc (refTakeV (R := R) P ws₀ i x b m (N₀ + nw.length)) nw
        ((takeStepW (P, lensOf P, ws₀, N₀))^[k] (false, i, x, b, m, acc, fin, nw)) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro x b m acc fin nw k hk
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [Function.iterate_succ_apply]
  have hL : ∀ j, (lensOf P)[j]?.getD 0 = P.len j := fun j => by
    rw [← List.getD_eq_getElem?_getD]; exact lensOf_getD P j
  have stop : ∀ (t : DecoSel R ℕ), refTakeV (R := R) P ws₀ i x b m (N₀ + nw.length) = (t, []) →
      takeStepW (P, lensOf P, ws₀, N₀) (false, i, x, b, m, acc, fin, nw) = (true, i, x, b, m, acc, t.tokens, nw) →
      TakeEnd acc (refTakeV (R := R) P ws₀ i x b m (N₀ + nw.length)) nw
        ((takeStepW (P, lensOf P, ws₀, N₀))^[k]
          (takeStepW (P, lensOf P, ws₀, N₀) (false, i, x, b, m, acc, fin, nw))) := by
    intro t he hs
    rw [hs, Function.iterate_fixed (takeStepW_done _ (true, i, x, b, m, acc, t.tokens, nw) rfl), he]
    exact ⟨rfl, rfl, by simp⟩
  have child : ∀ (j x' : ℕ) (b' : Bool), j < i → 0 < P.len i →
      refTakeV (R := R) P ws₀ i x b m (N₀ + nw.length) = refTakeV P ws₀ j x' b' m (N₀ + nw.length) →
      takeStepW (P, lensOf P, ws₀, N₀) (false, i, x, b, m, acc, fin, nw) = (false, j, x', b', m, acc, fin, nw) →
      TakeEnd acc (refTakeV (R := R) P ws₀ i x b m (N₀ + nw.length)) nw
        ((takeStepW (P, lensOf P, ws₀, N₀))^[k]
          (takeStepW (P, lensOf P, ws₀, N₀) (false, i, x, b, m, acc, fin, nw))) := by
    intro j x' b' hj hpos he hs
    rw [hs, he]
    have hi := len_pos_lt hpos
    exact ih j hj x' b' m acc fin nw k (by omega)
  have childDeco : ∀ (j : ℕ) (g : GroupWordNode), j < i → 0 < P.len i →
      refTakeV (R := R) P ws₀ i x b m (N₀ + nw.length) =
        ((refTakeV P ws₀ j (N₀ + nw.length) b m (N₀ + nw.length + 1)).1,
          g :: (refTakeV (R := R) P ws₀ j (N₀ + nw.length) b m (N₀ + nw.length + 1)).2) →
      takeStepW (P, lensOf P, ws₀, N₀) (false, i, x, b, m, acc, fin, nw) =
        (false, j, N₀ + nw.length, b, m, acc, fin, nw ++ [g]) →
      TakeEnd acc (refTakeV (R := R) P ws₀ i x b m (N₀ + nw.length)) nw
        ((takeStepW (P, lensOf P, ws₀, N₀))^[k]
          (takeStepW (P, lensOf P, ws₀, N₀) (false, i, x, b, m, acc, fin, nw))) := by
    intro j g hj hpos he hs
    rw [hs, he]
    have hi := len_pos_lt hpos
    have hl : N₀ + (nw ++ [g]).length = N₀ + nw.length + 1 := by
      rw [List.length_append, List.length_singleton, Nat.add_assoc]
    obtain ⟨h1, h2, h3⟩ := ih j hj (N₀ + nw.length) b m acc fin (nw ++ [g]) k (by omega)
    rw [hl] at h2 h3
    exact ⟨h1, h2, by rw [h3]; simp⟩
  have keep : ∀ (j y : ℕ) (b' : Bool) (m' : ℕ), j < i → 0 < P.len i →
      refTakeV (R := R) P ws₀ i x b m (N₀ + nw.length) =
        (.cat (.ref y x b') (refTakeV P ws₀ j x b' m' (N₀ + nw.length)).1,
          (refTakeV (R := R) P ws₀ j x b' m' (N₀ + nw.length)).2) →
      takeStepW (P, lensOf P, ws₀, N₀) (false, i, x, b, m, acc, fin, nw) =
        (false, j, x, b', m', acc ++ [refTokW y x b'], fin, nw) →
      TakeEnd acc (refTakeV (R := R) P ws₀ i x b m (N₀ + nw.length)) nw
        ((takeStepW (P, lensOf P, ws₀, N₀))^[k]
          (takeStepW (P, lensOf P, ws₀, N₀) (false, i, x, b, m, acc, fin, nw))) := by
    intro j y b' m' hj hpos he hs
    rw [hs, he]
    have hi := len_pos_lt hpos
    obtain ⟨h1, h2, h3⟩ := ih j hj x b' m' (acc ++ [refTokW y x b']) fin nw k (by omega)
    refine ⟨h1, ?_, h3⟩
    rw [h2]
    simp [List.replicate_succ]
  by_cases hle : P.len i ≤ m
  · refine stop (.ref i x b) (by rw [refTakeV]; simp [hle]) ?_
    simp [takeStepW, hL, hle]
  have hpos : 0 < P.len i := by omega
  have hnode : P[i]?.getD .empty = P.node i := by rw [← List.getD_eq_getElem?_getD]; rfl
  generalize hn : P.node i = nd at hnode
  cases nd with
  | empty =>
      refine stop (.lit []) (by rw [refTakeV]; simp [hle, hn]) ?_
      simp [takeStepW, hL, hle, hnode]
  | letter p =>
      refine stop (.lit []) (by rw [refTakeV]; simp [hle, hn]) ?_
      simp [takeStepW, hL, hle, hnode]
  | cat l r =>
      by_cases hl : l < i
      · by_cases hr : r < i
        · cases b
          · by_cases hm : m ≤ P.len r
            · exact child r x false hr hpos (by rw [refTakeV]; simp [hle, hn, hl, hr, hm])
                (by simp [takeStepW, hL, hle, hnode, hl, hr, hm])
            · exact keep l r false (m - P.len r) hl hpos (by rw [refTakeV]; simp [hle, hn, hl, hr, hm])
                (by simp [takeStepW, hL, hle, hnode, hl, hr, hm])
          · by_cases hm : m ≤ P.len l
            · exact child l x true hl hpos (by rw [refTakeV]; simp [hle, hn, hl, hr, hm])
                (by simp [takeStepW, hL, hle, hnode, hl, hr, hm])
            · exact keep r l true (m - P.len l) hr hpos (by rw [refTakeV]; simp [hle, hn, hl, hr, hm])
                (by simp [takeStepW, hL, hle, hnode, hl, hr, hm])
        · exact child l x b hl hpos (by rw [refTakeV]; simp [hle, hn, hl, hr])
            (by simp [takeStepW, hL, hle, hnode, hl, hr])
      · by_cases hr : r < i
        · exact child r x b hr hpos (by rw [refTakeV]; simp [hle, hn, hl, hr])
            (by simp [takeStepW, hL, hle, hnode, hl, hr])
        · refine stop (.lit []) (by rw [refTakeV]; simp [hle, hn, hl, hr]) ?_
          simp [takeStepW, hL, hle, hnode, hl, hr]
  | dual j =>
      by_cases hj : j < i
      · exact child j x (!b) hj hpos (by rw [refTakeV]; simp [hle, hn, hj])
          (by simp [takeStepW, hL, hle, hnode, hj])
      · refine stop (.lit []) (by rw [refTakeV]; simp [hle, hn, hj]) ?_
        simp [takeStepW, hL, hle, hnode, hj]
  | deco h j =>
      by_cases hj : j < i
      · exact childDeco j (.mul x (guardAddr ws₀ h)) hj hpos (by rw [refTakeV]; simp [hle, hn, hj])
          (by simp [takeStepW, hL, hle, hnode, hj])
      · refine stop (.lit []) (by rw [refTakeV]; simp [hle, hn, hj]) ?_
        simp [takeStepW, hL, hle, hnode, hj]

/-- **The descent of a suffix gives the tokens and the appended words of `refDropV`**, after one step per node of
its path. -/
theorem dropW_iterate (P : DecoProgram) (ws₀ : List GroupWordNode) (N₀ : ℕ) :
    ∀ (i x : ℕ) (b : Bool) (m : ℕ) (acc fin : List (DecoTok R ℕ)) (nw : List GroupWordNode) (k : ℕ),
      min i P.length + 1 ≤ k →
      DropEnd acc (refDropV (R := R) P ws₀ i x b m (N₀ + nw.length)) nw
        ((dropStepW (P, lensOf P, ws₀, N₀))^[k] (false, i, x, b, m, acc, fin, nw)) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro x b m acc fin nw k hk
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [Function.iterate_succ_apply]
  have hL : ∀ j, (lensOf P)[j]?.getD 0 = P.len j := fun j => by
    rw [← List.getD_eq_getElem?_getD]; exact lensOf_getD P j
  have stop : ∀ (t : DecoSel R ℕ), refDropV (R := R) P ws₀ i x b m (N₀ + nw.length) = (t, []) →
      dropStepW (P, lensOf P, ws₀, N₀) (false, i, x, b, m, acc, fin, nw) = (true, i, x, b, m, acc, t.tokens, nw) →
      DropEnd acc (refDropV (R := R) P ws₀ i x b m (N₀ + nw.length)) nw
        ((dropStepW (P, lensOf P, ws₀, N₀))^[k]
          (dropStepW (P, lensOf P, ws₀, N₀) (false, i, x, b, m, acc, fin, nw))) := by
    intro t he hs
    rw [hs, Function.iterate_fixed (dropStepW_done _ (true, i, x, b, m, acc, t.tokens, nw) rfl), he]
    exact ⟨rfl, rfl, by simp⟩
  have child : ∀ (j x' : ℕ) (b' : Bool) (m' : ℕ), j < i → 0 < P.len i →
      refDropV (R := R) P ws₀ i x b m (N₀ + nw.length) = refDropV P ws₀ j x' b' m' (N₀ + nw.length) →
      dropStepW (P, lensOf P, ws₀, N₀) (false, i, x, b, m, acc, fin, nw) = (false, j, x', b', m', acc, fin, nw) →
      DropEnd acc (refDropV (R := R) P ws₀ i x b m (N₀ + nw.length)) nw
        ((dropStepW (P, lensOf P, ws₀, N₀))^[k]
          (dropStepW (P, lensOf P, ws₀, N₀) (false, i, x, b, m, acc, fin, nw))) := by
    intro j x' b' m' hj hpos he hs
    rw [hs, he]
    have hi := len_pos_lt hpos
    exact ih j hj x' b' m' acc fin nw k (by omega)
  have childDeco : ∀ (j : ℕ) (g : GroupWordNode), j < i → 0 < P.len i →
      refDropV (R := R) P ws₀ i x b m (N₀ + nw.length) =
        ((refDropV P ws₀ j (N₀ + nw.length) b m (N₀ + nw.length + 1)).1,
          g :: (refDropV (R := R) P ws₀ j (N₀ + nw.length) b m (N₀ + nw.length + 1)).2) →
      dropStepW (P, lensOf P, ws₀, N₀) (false, i, x, b, m, acc, fin, nw) =
        (false, j, N₀ + nw.length, b, m, acc, fin, nw ++ [g]) →
      DropEnd acc (refDropV (R := R) P ws₀ i x b m (N₀ + nw.length)) nw
        ((dropStepW (P, lensOf P, ws₀, N₀))^[k]
          (dropStepW (P, lensOf P, ws₀, N₀) (false, i, x, b, m, acc, fin, nw))) := by
    intro j g hj hpos he hs
    rw [hs, he]
    have hi := len_pos_lt hpos
    have hl : N₀ + (nw ++ [g]).length = N₀ + nw.length + 1 := by
      rw [List.length_append, List.length_singleton, Nat.add_assoc]
    obtain ⟨h1, h2, h3⟩ := ih j hj (N₀ + nw.length) b m acc fin (nw ++ [g]) k (by omega)
    rw [hl] at h2 h3
    exact ⟨h1, h2, by rw [h3]; simp⟩
  have keep : ∀ (j y : ℕ) (b' : Bool), j < i → 0 < P.len i →
      refDropV (R := R) P ws₀ i x b m (N₀ + nw.length) =
        (.cat (refDropV P ws₀ j x b' m (N₀ + nw.length)).1 (.ref y x b'),
          (refDropV (R := R) P ws₀ j x b' m (N₀ + nw.length)).2) →
      dropStepW (P, lensOf P, ws₀, N₀) (false, i, x, b, m, acc, fin, nw) =
        (false, j, x, b', m, refTokW y x b' :: catTokW :: acc, fin, nw) →
      DropEnd acc (refDropV (R := R) P ws₀ i x b m (N₀ + nw.length)) nw
        ((dropStepW (P, lensOf P, ws₀, N₀))^[k]
          (dropStepW (P, lensOf P, ws₀, N₀) (false, i, x, b, m, acc, fin, nw))) := by
    intro j y b' hj hpos he hs
    rw [hs, he]
    have hi := len_pos_lt hpos
    obtain ⟨h1, h2, h3⟩ := ih j hj x b' m (refTokW y x b' :: catTokW :: acc) fin nw k (by omega)
    refine ⟨h1, ?_, h3⟩
    rw [h2]
    simp
  by_cases h0 : m = 0
  · refine stop (.ref i x b) (by rw [refDropV]; simp [h0]) ?_
    simp [dropStepW, h0]
  by_cases hle : P.len i ≤ m
  · refine stop (.lit []) (by rw [refDropV]; simp [h0, hle]) ?_
    simp [dropStepW, hL, h0, hle]
  have hpos : 0 < P.len i := by omega
  have hnode : P[i]?.getD .empty = P.node i := by rw [← List.getD_eq_getElem?_getD]; rfl
  generalize hn : P.node i = nd at hnode
  cases nd with
  | empty =>
      refine stop (.lit []) (by rw [refDropV]; simp [h0, hle, hn]) ?_
      simp [dropStepW, hL, h0, hle, hnode]
  | letter p =>
      refine stop (.lit []) (by rw [refDropV]; simp [h0, hle, hn]) ?_
      simp [dropStepW, hL, h0, hle, hnode]
  | cat l r =>
      by_cases hl : l < i
      · by_cases hr : r < i
        · cases b
          · by_cases hm : P.len r ≤ m
            · exact child l x false (m - P.len r) hl hpos (by rw [refDropV]; simp [h0, hle, hn, hl, hr, hm])
                (by simp [dropStepW, hL, h0, hle, hnode, hl, hr, hm])
            · exact keep r l false hr hpos (by rw [refDropV]; simp [h0, hle, hn, hl, hr, hm])
                (by simp [dropStepW, hL, h0, hle, hnode, hl, hr, hm])
          · by_cases hm : P.len l ≤ m
            · exact child r x true (m - P.len l) hr hpos (by rw [refDropV]; simp [h0, hle, hn, hl, hr, hm])
                (by simp [dropStepW, hL, h0, hle, hnode, hl, hr, hm])
            · exact keep l r true hl hpos (by rw [refDropV]; simp [h0, hle, hn, hl, hr, hm])
                (by simp [dropStepW, hL, h0, hle, hnode, hl, hr, hm])
        · exact child l x b m hl hpos (by rw [refDropV]; simp [h0, hle, hn, hl, hr])
            (by simp [dropStepW, hL, h0, hle, hnode, hl, hr])
      · by_cases hr : r < i
        · exact child r x b m hr hpos (by rw [refDropV]; simp [h0, hle, hn, hl, hr])
            (by simp [dropStepW, hL, h0, hle, hnode, hl, hr])
        · refine stop (.lit []) (by rw [refDropV]; simp [h0, hle, hn, hl, hr]) ?_
          simp [dropStepW, hL, h0, hle, hnode, hl, hr]
  | dual j =>
      by_cases hj : j < i
      · exact child j x (!b) m hj hpos (by rw [refDropV]; simp [h0, hle, hn, hj])
          (by simp [dropStepW, hL, h0, hle, hnode, hj])
      · refine stop (.lit []) (by rw [refDropV]; simp [h0, hle, hn, hj]) ?_
        simp [dropStepW, hL, h0, hle, hnode, hj]
  | deco h j =>
      by_cases hj : j < i
      · exact childDeco j (.mul x (guardAddr ws₀ h)) hj hpos (by rw [refDropV]; simp [h0, hle, hn, hj])
          (by simp [dropStepW, hL, h0, hle, hnode, hj])
      · refine stop (.lit []) (by rw [refDropV]; simp [h0, hle, hn, hj]) ?_
        simp [dropStepW, hL, h0, hle, hnode, hj]

end Descents

/-! ## The descent of the letters between two places -/

section Slice

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- The state of the descent of a stretch: finished, its end (`0` a prefix, `1` a suffix, `2` a suffix of the node
followed by a prefix of the second node, `3` the empty word), node, second node, member, orientation, places,
appended words. -/
abbrev SSt := Bool × ℕ × ℕ × ℕ × ℕ × Bool × ℕ × ℕ × List GroupWordNode

variable (C : WDCtx)

/-- **One step of the descent of a stretch**: down one path while the stretch lies in one child. -/
def sliceStepW (st : SSt) : SSt :=
  if st.1 then st else
  let κ := st.2.1; let i := st.2.2.1; let r₀ := st.2.2.2.1; let x := st.2.2.2.2.1; let b := st.2.2.2.2.2.1
  let s := st.2.2.2.2.2.2.1; let e := st.2.2.2.2.2.2.2.1; let nw := st.2.2.2.2.2.2.2.2
  if s = 0 then (true, 0, i, r₀, x, b, s, e, nw) else
  if C.2.1.getD i 0 ≤ e then (true, 1, i, r₀, x, b, s, e, nw) else
  match C.1.getD i .empty with
  | .cat l r =>
      if l < i then
        if r < i then
          if b then
            if e ≤ C.2.1.getD l 0 then (false, κ, l, r₀, x, true, s, e, nw)
            else if C.2.1.getD l 0 ≤ s then
              (false, κ, r, r₀, x, true, s - C.2.1.getD l 0, e - C.2.1.getD l 0, nw)
            else (true, 2, l, r, x, true, s, e - C.2.1.getD l 0, nw)
          else
            if e ≤ C.2.1.getD r 0 then (false, κ, r, r₀, x, false, s, e, nw)
            else if C.2.1.getD r 0 ≤ s then
              (false, κ, l, r₀, x, false, s - C.2.1.getD r 0, e - C.2.1.getD r 0, nw)
            else (true, 2, r, l, x, false, s, e - C.2.1.getD r 0, nw)
        else (false, κ, l, r₀, x, b, s, e, nw)
      else if r < i then (false, κ, r, r₀, x, b, s, e, nw) else (true, 3, i, r₀, x, b, s, e, nw)
  | .dual j => if j < i then (false, κ, j, r₀, x, !b, s, e, nw) else (true, 3, i, r₀, x, b, s, e, nw)
  | .deco h j =>
      if j < i then (false, κ, j, r₀, C.2.2.2 + nw.length, b, s, e, nw ++ [.mul x (guardAddr C.2.2.1 h)])
      else (true, 3, i, r₀, x, b, s, e, nw)
  | _ => (true, 3, i, r₀, x, b, s, e, nw)

/-- The slice step leaves a finished state unchanged. -/
theorem sliceStepW_done (st : SSt) (h : st.1 = true) : sliceStepW C st = st := by
  simp [sliceStepW, h]

/-- **The term and the words appended at the end of the descent of a stretch**, after `N₀` words and those the
descent appended: a prefix, a suffix, a suffix followed by a prefix of the second node, or the empty word. -/
def sliceResultV (P : DecoProgram) (ws₀ : List GroupWordNode) (N₀ : ℕ) (st : SSt) :
    DecoSel R ℕ × List GroupWordNode :=
  let i := st.2.2.1; let r := st.2.2.2.1; let x := st.2.2.2.2.1; let b := st.2.2.2.2.2.1
  let s := st.2.2.2.2.2.2.1; let e := st.2.2.2.2.2.2.2.1; let N := N₀ + st.2.2.2.2.2.2.2.2.length
  if st.2.1 = 0 then refTakeV P ws₀ i x b e N
  else if st.2.1 = 1 then refDropV P ws₀ i x b s N
  else if st.2.1 = 2 then
    (.cat (refDropV P ws₀ i x b s N).1 (refTakeV P ws₀ r x b e (N + (refDropV (R := R) P ws₀ i x b s N).2.length)).1,
      (refDropV (R := R) P ws₀ i x b s N).2 ++
        (refTakeV (R := R) P ws₀ r x b e (N + (refDropV (R := R) P ws₀ i x b s N).2.length)).2)
  else (.lit [], [])

/-- A finished descent of a stretch: the words appended so far follow `nw`, and with the term and the words at its
end they are those of `σ`. -/
def SliceEnd (P : DecoProgram) (ws₀ : List GroupWordNode) (N₀ : ℕ) (nw : List GroupWordNode)
    (σ : DecoSel R ℕ × List GroupWordNode) (st : SSt) : Prop :=
  st.1 = true ∧ ∃ X, st.2.2.2.2.2.2.2.2 = nw ++ X ∧ (sliceResultV P ws₀ N₀ st).1 = σ.1 ∧
    X ++ (sliceResultV (R := R) P ws₀ N₀ st).2 = σ.2

variable {C}

/-- **The descent of a stretch ends where `refSliceV` splits**, after one step per node of its path. -/
theorem sliceW_iterate (P : DecoProgram) (ws₀ : List GroupWordNode) (N₀ : ℕ) :
    ∀ (i κ r₀ x : ℕ) (b : Bool) (s e : ℕ) (nw : List GroupWordNode) (k : ℕ), min i P.length + 1 ≤ k →
      SliceEnd P ws₀ N₀ nw (refSliceV (R := R) P ws₀ i x b s e (N₀ + nw.length))
        ((sliceStepW (P, lensOf P, ws₀, N₀))^[k] (false, κ, i, r₀, x, b, s, e, nw)) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro κ r₀ x b s e nw k hk
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [Function.iterate_succ_apply]
  have hL : ∀ j, (lensOf P)[j]?.getD 0 = P.len j := fun j => by
    rw [← List.getD_eq_getElem?_getD]; exact lensOf_getD P j
  have stop : ∀ st : SSt, st.1 = true → st.2.2.2.2.2.2.2.2 = nw →
      sliceResultV (R := R) P ws₀ N₀ st = refSliceV P ws₀ i x b s e (N₀ + nw.length) →
      sliceStepW (P, lensOf P, ws₀, N₀) (false, κ, i, r₀, x, b, s, e, nw) = st →
      SliceEnd P ws₀ N₀ nw (refSliceV (R := R) P ws₀ i x b s e (N₀ + nw.length))
        ((sliceStepW (P, lensOf P, ws₀, N₀))^[k]
          (sliceStepW (P, lensOf P, ws₀, N₀) (false, κ, i, r₀, x, b, s, e, nw))) := by
    intro st hst hnw he hs
    rw [hs, Function.iterate_fixed (sliceStepW_done _ st hst)]
    exact ⟨hst, [], by rw [hnw, List.append_nil], by rw [he], by rw [he, List.nil_append]⟩
  have child : ∀ (j x' : ℕ) (b' : Bool) (s' e' : ℕ), j < i → 0 < P.len i →
      refSliceV (R := R) P ws₀ i x b s e (N₀ + nw.length) = refSliceV P ws₀ j x' b' s' e' (N₀ + nw.length) →
      sliceStepW (P, lensOf P, ws₀, N₀) (false, κ, i, r₀, x, b, s, e, nw) = (false, κ, j, r₀, x', b', s', e', nw) →
      SliceEnd P ws₀ N₀ nw (refSliceV (R := R) P ws₀ i x b s e (N₀ + nw.length))
        ((sliceStepW (P, lensOf P, ws₀, N₀))^[k]
          (sliceStepW (P, lensOf P, ws₀, N₀) (false, κ, i, r₀, x, b, s, e, nw))) := by
    intro j x' b' s' e' hj hpos he hs
    rw [hs, he]
    have hi := len_pos_lt hpos
    exact ih j hj κ r₀ x' b' s' e' nw k (by omega)
  have childDeco : ∀ (j : ℕ) (g : GroupWordNode), j < i → 0 < P.len i →
      refSliceV (R := R) P ws₀ i x b s e (N₀ + nw.length) =
        ((refSliceV P ws₀ j (N₀ + nw.length) b s e (N₀ + nw.length + 1)).1,
          g :: (refSliceV (R := R) P ws₀ j (N₀ + nw.length) b s e (N₀ + nw.length + 1)).2) →
      sliceStepW (P, lensOf P, ws₀, N₀) (false, κ, i, r₀, x, b, s, e, nw) =
        (false, κ, j, r₀, N₀ + nw.length, b, s, e, nw ++ [g]) →
      SliceEnd P ws₀ N₀ nw (refSliceV (R := R) P ws₀ i x b s e (N₀ + nw.length))
        ((sliceStepW (P, lensOf P, ws₀, N₀))^[k]
          (sliceStepW (P, lensOf P, ws₀, N₀) (false, κ, i, r₀, x, b, s, e, nw))) := by
    intro j g hj hpos he hs
    rw [hs, he]
    have hi := len_pos_lt hpos
    have hl : N₀ + (nw ++ [g]).length = N₀ + nw.length + 1 := by
      rw [List.length_append, List.length_singleton, Nat.add_assoc]
    obtain ⟨h1, X, h2, h3, h4⟩ := ih j hj κ r₀ (N₀ + nw.length) b s e (nw ++ [g]) k (by omega)
    rw [hl] at h3 h4
    exact ⟨h1, g :: X, by rw [h2]; simp, h3, by rw [List.cons_append, h4]⟩
  by_cases hs0 : s = 0
  · refine stop (true, 0, i, r₀, x, b, s, e, nw) rfl rfl ?_ (by simp [sliceStepW, hs0])
    rw [refSliceV]
    simp [sliceResultV, hs0]
  by_cases hle : P.len i ≤ e
  · refine stop (true, 1, i, r₀, x, b, s, e, nw) rfl rfl ?_ (by simp [sliceStepW, hL, hs0, hle])
    rw [refSliceV]
    simp [sliceResultV, hs0, hle]
  have hpos : 0 < P.len i := by omega
  have hnode : P[i]?.getD .empty = P.node i := by rw [← List.getD_eq_getElem?_getD]; rfl
  generalize hn : P.node i = nd at hnode
  cases nd with
  | empty =>
      refine stop (true, 3, i, r₀, x, b, s, e, nw) rfl rfl ?_ (by simp [sliceStepW, hL, hs0, hle, hnode])
      rw [refSliceV]
      simp [sliceResultV, hs0, hle, hn]
  | letter p =>
      refine stop (true, 3, i, r₀, x, b, s, e, nw) rfl rfl ?_ (by simp [sliceStepW, hL, hs0, hle, hnode])
      rw [refSliceV]
      simp [sliceResultV, hs0, hle, hn]
  | cat l r =>
      by_cases hl : l < i
      · by_cases hr : r < i
        · cases b
          · by_cases her : e ≤ P.len r
            · exact child r x false s e hr hpos (by rw [refSliceV]; simp [hs0, hle, hn, hl, hr, her])
                (by simp [sliceStepW, hL, hs0, hle, hnode, hl, hr, her])
            · by_cases hsr : P.len r ≤ s
              · exact child l x false (s - P.len r) (e - P.len r) hl hpos
                  (by rw [refSliceV]; simp [hs0, hle, hn, hl, hr, her, hsr])
                  (by simp [sliceStepW, hL, hs0, hle, hnode, hl, hr, her, hsr])
              · refine stop (true, 2, r, l, x, false, s, e - P.len r, nw) rfl rfl ?_
                  (by simp [sliceStepW, hL, hs0, hle, hnode, hl, hr, her, hsr])
                rw [refSliceV]
                simp [sliceResultV, hs0, hle, hn, hl, hr, her, hsr]
          · by_cases hel : e ≤ P.len l
            · exact child l x true s e hl hpos (by rw [refSliceV]; simp [hs0, hle, hn, hl, hr, hel])
                (by simp [sliceStepW, hL, hs0, hle, hnode, hl, hr, hel])
            · by_cases hsl : P.len l ≤ s
              · exact child r x true (s - P.len l) (e - P.len l) hr hpos
                  (by rw [refSliceV]; simp [hs0, hle, hn, hl, hr, hel, hsl])
                  (by simp [sliceStepW, hL, hs0, hle, hnode, hl, hr, hel, hsl])
              · refine stop (true, 2, l, r, x, true, s, e - P.len l, nw) rfl rfl ?_
                  (by simp [sliceStepW, hL, hs0, hle, hnode, hl, hr, hel, hsl])
                rw [refSliceV]
                simp [sliceResultV, hs0, hle, hn, hl, hr, hel, hsl]
        · exact child l x b s e hl hpos (by rw [refSliceV]; simp [hs0, hle, hn, hl, hr])
            (by simp [sliceStepW, hL, hs0, hle, hnode, hl, hr])
      · by_cases hr : r < i
        · exact child r x b s e hr hpos (by rw [refSliceV]; simp [hs0, hle, hn, hl, hr])
            (by simp [sliceStepW, hL, hs0, hle, hnode, hl, hr])
        · refine stop (true, 3, i, r₀, x, b, s, e, nw) rfl rfl ?_
            (by simp [sliceStepW, hL, hs0, hle, hnode, hl, hr])
          rw [refSliceV]
          simp [sliceResultV, hs0, hle, hn, hl, hr]
  | dual j =>
      by_cases hj : j < i
      · exact child j x (!b) s e hj hpos (by rw [refSliceV]; simp [hs0, hle, hn, hj])
          (by simp [sliceStepW, hL, hs0, hle, hnode, hj])
      · refine stop (true, 3, i, r₀, x, b, s, e, nw) rfl rfl ?_ (by simp [sliceStepW, hL, hs0, hle, hnode, hj])
        rw [refSliceV]
        simp [sliceResultV, hs0, hle, hn, hj]
  | deco h j =>
      by_cases hj : j < i
      · exact childDeco j (.mul x (guardAddr ws₀ h)) hj hpos (by rw [refSliceV]; simp [hs0, hle, hn, hj])
          (by simp [sliceStepW, hL, hs0, hle, hnode, hj])
      · refine stop (true, 3, i, r₀, x, b, s, e, nw) rfl rfl ?_ (by simp [sliceStepW, hL, hs0, hle, hnode, hj])
        rw [refSliceV]
        simp [sliceResultV, hs0, hle, hn, hj]

end Slice

end SymPlGH.Record.Direct
