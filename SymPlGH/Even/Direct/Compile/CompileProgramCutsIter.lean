module

public import SymPlGH.Even.Direct.Compile.CompileProgramCutsCore

/-!
# The descent, the lengths and the pushes of a cut in closed form

See Lemma 14.34. The lengths of the expansions of all nodes of a decorated program come
from one pass (`lensOf_getD`); the descent of a cut is a fold of one step (`dstep`) whose result is
`pieceF` (`dresult_dfold`); the pushes of a cut append the nodes `newNodes` and return `finAddr`
(`finish_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CompileProg

open SymPlGH SymPlGH.Record.Direct SymPlGH.Record.Direct.DecoProgram

/-! ## Lengths -/

/-- The length of the expansion of a node from the lengths of its references. -/
def lenRead (g : ℕ → ℕ) : DecoNode → ℕ
  | .empty => 0
  | .letter _ => 1
  | .cat l r => g l + g r
  | .dual j => g j
  | .deco _ j => g j

/-- Reading a node with the length reader gives the length of its read word. -/
theorem lenRead_read (w : ℕ → DecoWord) (n : DecoNode) : lenRead (fun j => (w j).length) n = (n.read w).length := by
  cases n <;> simp [lenRead, DecoNode.read]

/-- One step of the pass of lengths. -/
def lensStep (acc : List ℕ) (n : DecoNode) : List ℕ := acc ++ [lenRead (fun j => acc.getD j 0) n]

/-- **The lengths of the expansions of all nodes.** -/
def lensOf (ps : DecoProgram) : List ℕ := ps.foldl lensStep []

/-- The length at an index, with default zero, is the length of the entry with default empty. -/
theorem getD_map_length (l : List DecoWord) (i : ℕ) : (l.map List.length).getD i 0 = (l.getD i []).length := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> rfl

/-- Folding the length step computes the lengths of the words of the program. -/
theorem lens_foldl : ∀ (ps : DecoProgram) (acc : List DecoWord),
    ps.foldl lensStep (acc.map List.length) = (wordsFrom acc ps).map List.length
  | [], _ => rfl
  | n :: ps, acc => by
    rw [List.foldl_cons, wordsFrom, ← lens_foldl ps]
    congr 1
    simp only [lensStep, List.map_append, List.map_cons, List.map_nil]
    congr 2
    rw [← lenRead_read]
    congr 1
    funext j
    exact getD_map_length acc j

/-- The length list at an address is the length of its word. -/
theorem lensOf_getD (ps : DecoProgram) (i : ℕ) : (lensOf ps).getD i 0 = len ps i := by
  have h := lens_foldl ps []
  simp only [List.map_nil] at h
  unfold lensOf len word
  rw [h, getD_map_length]

/-! ## The descent as a fold -/

/-- The state of the descent: stopped, the stop data, the current node, the wraps so far. -/
abbrev DState := Bool × (Bool × ℕ) × (ℕ × ℕ × Bool) × List Wrap

/-- **One step of the descent.** -/
def dstep (ps : DecoProgram) (lens : ℕ → ℕ) (st : DState) : DState :=
  if st.1 then st
  else if (stepP ps lens st.2.2.1.1 st.2.2.1.2.1 st.2.2.1.2.2).1 then
    (true,(stepP ps lens st.2.2.1.1 st.2.2.1.2.1 st.2.2.1.2.2).2.1,st.2.2.1,st.2.2.2)
  else (false,st.2.1,(stepP ps lens st.2.2.1.1 st.2.2.1.2.1 st.2.2.1.2.2).2.2.1,
    st.2.2.2 ++ (stepP ps lens st.2.2.1.1 st.2.2.1.2.1 st.2.2.1.2.2).2.2.2.toList)

/-- The outcome of a descent state. -/
def dresult (st : DState) : PRes := if st.1 then (st.2.1.1,st.2.1.2,st.2.2.2) else (false,st.2.2.1.1,st.2.2.2)

/-- `f` steps of the descent. -/
def dfold (ps : DecoProgram) (lens : ℕ → ℕ) (f : ℕ) (st : DState) : DState := Nat.iterate (dstep ps lens) f st

/-- The descent fold leaves a finished state unchanged. -/
theorem dfold_done (ps : DecoProgram) (lens : ℕ → ℕ) : ∀ (f : ℕ) (st : DState), st.1 = true → dfold ps lens f st = st
  | 0, _, _ => rfl
  | f + 1, st, h => by
    unfold dfold
    rw [Function.iterate_succ_apply]
    have : dstep ps lens st = st := by simp [dstep, h]
    rw [this]
    exact dfold_done ps lens f st h

/-- **The descent fold computes `pieceF`.** -/
theorem dresult_dfold (ps : DecoProgram) (lens : ℕ → ℕ) : ∀ (f i k : ℕ) (front : Bool) (x : Bool × ℕ) (acc : List Wrap),
    dresult (dfold ps lens f (false,x,(i,k,front),acc)) =
      ((pieceF ps lens f i k front).1,(pieceF ps lens f i k front).2.1,acc ++ (pieceF ps lens f i k front).2.2)
  | 0, i, k, front, x, acc => by simp [dfold, dresult, pieceF]
  | f + 1, i, k, front, x, acc => by
    unfold dfold
    rw [Function.iterate_succ_apply]
    simp only [pieceF]
    by_cases h : (stepP ps lens i k front).1 = true
    · have e : dstep ps lens (false,x,(i,k,front),acc) = (true,(stepP ps lens i k front).2.1,(i,k,front),acc) := by
        simp [dstep, h]
      rw [e, ← dfold, dfold_done ps lens f _ rfl]
      simp [dresult, h]
    · have e : dstep ps lens (false,x,(i,k,front),acc) = (false,x,(stepP ps lens i k front).2.2.1,
          acc ++ (stepP ps lens i k front).2.2.2.toList) := by
        simp [dstep, h]
      rw [e, ← dfold]
      obtain ⟨⟨i',k',fr'⟩,w⟩ := (stepP ps lens i k front).2.2
      rw [dresult_dfold ps lens f i' k' fr' x]
      simp [h, wrapR]

/-! ## The pushes in closed form -/

/-- The number of nodes pushed at the bottom. -/
def nbot (r : PRes) : ℕ := if r.1 then 1 else 0

/-- The bottom address. -/
def baseAddr (ps : DecoProgram) (r : PRes) : ℕ := if r.1 then ps.length else r.2.1

/-- **The nodes pushed by a cut.** -/
def newNodes (ps : DecoProgram) (r : PRes) : List DecoNode :=
  (if r.1 then [DecoNode.empty] else []) ++
    r.2.2.reverse.mapIdx fun j w => wrapNode w (if j = 0 then baseAddr ps r else ps.length + nbot r + j - 1)

/-- **The address returned by a cut.** -/
def finAddr (ps : DecoProgram) (r : PRes) : ℕ :=
  if r.2.2 = [] then baseAddr ps r else ps.length + nbot r + r.2.2.length - 1

/-- **The pushes of a cut in closed form.** -/
theorem finish_eq (ps : DecoProgram) (e : Bool) (a : ℕ) : ∀ ws : List Wrap,
    finish ps (e,a,ws) = (ps ++ newNodes ps (e,a,ws),finAddr ps (e,a,ws))
  | [] => by cases e <;> simp [finish, newNodes, finAddr, baseAddr, push]
  | w :: ws => by
    have ih := finish_eq ps e a ws
    have hf : finish ps (e,a,w :: ws) = push (finish ps (e,a,ws)).1 (wrapNode w (finish ps (e,a,ws)).2) := rfl
    rw [hf, ih]
    simp only [push, newNodes, finAddr, List.reverse_cons, List.mapIdx_concat, List.length_reverse,
      List.append_assoc, List.length_append, Prod.mk.injEq, reduceCtorEq, ite_false, List.length_cons]
    refine ⟨?_,?_⟩
    · congr 3
      by_cases h0 : ws = []
      · subst h0; simp [baseAddr]
      · have : ws.length ≠ 0 := by simpa using h0
        simp [h0, this, nbot]
    · cases e
      · simp [nbot]
      · simp [nbot]; omega

end SymPlGH.Record.Direct.CompileProg
