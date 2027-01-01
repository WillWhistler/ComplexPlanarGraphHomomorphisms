module

public import SymPlGH.Even.Direct.Compile.CompileReplay
public import SymPlGH.Even.Direct.RecordTextDomain
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalCompressed
public import SymPlGH.Evaluation.Odd.Record.Even.EvenDecoSel

/-!
# The elimination with the accumulated members of its ports

Lemmas 14.23, 14.34 and 14.37. The snake of the
elimination moves the slots of its cup by the top label of the state it rotates. Along the elimination every port of
a node state carries an **accumulated member**, a group term in the variables of the state: `1` at the start,
multiplied by the inverse of the top label at every rotation that moves the port. Every read cup and read cap written
by the elimination gets its **oracle value**, a decorated selection of the word of its port under the accumulated
member (`eliminateW`, `closeNodesW`). The projection to the expressions is the elimination itself (`eliminateW_fst`,
`closeNodesW_fst`).

* `AccTerm`: group terms in the variables, `AccTerm.eval`, `AccTerm.shift`, `rootTerm` (the top label).
* `NodeWG`, `NodeW`: a node state with the accumulated members of its row and the oracle values of its word nodes,
  its expression over a coupon signature and its values over a datum (`NodeW`: both over one datum).
* `rotNodeW`, `rotKW`, `capNodeW`, `fuseNodesW`, `capLoopW`, `elimStepW`, `eliminateW`, `closeNodesW`.

The steps are stated for an expression over any coupon signature with values over any datum, so that the elimination
also runs on a state whose expression is over a typed datum and whose values are over the program of the original
datum (Lemma 14.24).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-- Group terms in the variables of an expression and in the frames (the members, at the far end, of the runs
through which strands enter a node). -/
inductive AccTerm where
  | var (i : ℕ)
  | frame (j : ℕ)
  | one
  | mul (a b : AccTerm)
  | inv (a : AccTerm)
  deriving DecidableEq

namespace AccTerm

variable {G : Type} [Group G]

/-- The value of a term at the lists of the variables and the values of the frames. -/
def eval (leaf fr : ℕ → G) : AccTerm → G
  | var i => leaf i
  | frame j => fr j
  | one => 1
  | mul a b => eval leaf fr a * eval leaf fr b
  | inv a => (eval leaf fr a)⁻¹

/-- The term with its variables shifted by `k` (the state placed after `k` variables). -/
def shift (k : ℕ) : AccTerm → AccTerm
  | var i => var (i + k)
  | frame j => frame j
  | one => one
  | mul a b => mul (shift k a) (shift k b)
  | inv a => inv (shift k a)

/-- Evaluating a shifted term is evaluating at the shifted leaves. -/
theorem eval_shift (leaf fr : ℕ → G) (k : ℕ) :
    ∀ a : AccTerm, (shift k a).eval leaf fr = a.eval (fun i => leaf (i + k)) fr
  | var _ => rfl
  | frame _ => rfl
  | one => rfl
  | mul a b => by simp only [shift, eval, eval_shift leaf fr k a, eval_shift leaf fr k b]
  | inv a => by simp only [shift, eval, eval_shift leaf fr k a]

/-- Shifting by zero leaves a term unchanged. -/
theorem shift_zero : ∀ a : AccTerm, shift 0 a = a
  | var _ => rfl
  | frame _ => rfl
  | one => rfl
  | mul a b => by simp only [shift, shift_zero a, shift_zero b]
  | inv a => by simp only [shift, shift_zero a]

/-- The term with its frames shifted by `k` (the runs of the node placed after `k` runs). -/
def shiftFrame (k : ℕ) : AccTerm → AccTerm
  | var i => var i
  | frame j => frame (j + k)
  | one => one
  | mul a b => mul (shiftFrame k a) (shiftFrame k b)
  | inv a => inv (shiftFrame k a)

/-- Evaluating a frame-shifted term is evaluating at the shifted frames. -/
theorem eval_shiftFrame (leaf fr : ℕ → G) (k : ℕ) :
    ∀ a : AccTerm, (shiftFrame k a).eval leaf fr = a.eval leaf (fun j => fr (j + k))
  | var _ => rfl
  | frame _ => rfl
  | one => rfl
  | mul a b => by simp only [shiftFrame, eval, eval_shiftFrame leaf fr k a, eval_shiftFrame leaf fr k b]
  | inv a => by simp only [shiftFrame, eval, eval_shiftFrame leaf fr k a]

/-- The term with the frame `j` replaced by `M`. -/
def subst (j : ℕ) (M : AccTerm) : AccTerm → AccTerm
  | var i => var i
  | frame k => if k = j then M else frame k
  | one => one
  | mul a b => mul (subst j M a) (subst j M b)
  | inv a => inv (subst j M a)

/-- Evaluating a substituted term is evaluating at the updated frames. -/
theorem eval_subst (leaf fr : ℕ → G) (j : ℕ) (M : AccTerm) :
    ∀ a : AccTerm, (subst j M a).eval leaf fr = a.eval leaf (Function.update fr j (M.eval leaf fr))
  | var _ => rfl
  | frame k => by
      by_cases h : k = j
      · subst h; simp [subst, eval]
      · simp [subst, eval, h]
  | one => rfl
  | mul a b => by simp only [subst, eval, eval_subst leaf fr j M a, eval_subst leaf fr j M b]
  | inv a => by simp only [subst, eval, eval_subst leaf fr j M a]

end AccTerm

/-- **A term as a straight-line program** appended to `P`: the new program and the address of the term. -/
def compileAcc : AccTerm → List GroupWordNode → List GroupWordNode × ℕ
  | .var i, P => (P ++ [.leaf i], P.length)
  | .frame _, P => (P ++ [.one], P.length)
  | .one, P => (P ++ [.one], P.length)
  | .mul a b, P =>
      let r := compileAcc a P
      let s := compileAcc b r.1
      (s.1 ++ [.mul r.2 s.2], s.1.length)
  | .inv a, P =>
      let r := compileAcc a P
      (r.1 ++ [.inv r.2], r.1.length)

/-- Compiling a term extends the program and gives an address whose value is the value of the term. -/
theorem compileAcc_spec {G : Type} [Group G] (leaf : ℕ → G) : ∀ (a : AccTerm) (P : List GroupWordNode),
    (∃ Q, (compileAcc a P).1 = P ++ Q) ∧ (compileAcc a P).2 < (compileAcc a P).1.length ∧
      groupWordValue (compileAcc a P).1 leaf (compileAcc a P).2 = a.eval leaf (fun _ => 1)
  | .var _, P => ⟨⟨_, rfl⟩, by simp [compileAcc], by simp only [compileAcc, groupWordValue_push]; rfl⟩
  | .frame _, P => ⟨⟨_, rfl⟩, by simp [compileAcc], by simp only [compileAcc, groupWordValue_push]; rfl⟩
  | .one, P => ⟨⟨_, rfl⟩, by simp [compileAcc], by simp only [compileAcc, groupWordValue_push]; rfl⟩
  | .mul a b, P => by
      obtain ⟨⟨Q₁, h₁⟩, l₁, v₁⟩ := compileAcc_spec leaf a P
      obtain ⟨⟨Q₂, h₂⟩, l₂, v₂⟩ := compileAcc_spec leaf b (compileAcc a P).1
      refine ⟨?_, ?_, ?_⟩
      · simp only [compileAcc]
        rw [h₂, h₁]
        simp only [List.append_assoc]
        exact ⟨_, rfl⟩
      · simp [compileAcc]
      · simp only [compileAcc, groupWordValue_push, read_mul_eq, AccTerm.eval]
        rw [v₂, h₂, groupWordValue_append _ _ _ l₁, v₁]
  | .inv a, P => by
      obtain ⟨⟨Q₁, h₁⟩, l₁, v₁⟩ := compileAcc_spec leaf a P
      refine ⟨?_, ?_, ?_⟩
      · simp only [compileAcc]
        rw [h₁]
        simp only [List.append_assoc]
        exact ⟨_, rfl⟩
      · simp [compileAcc]
      · simp only [compileAcc, groupWordValue_push, AccTerm.eval]
        show (groupWordValue (compileAcc a P).1 leaf (compileAcc a P).2)⁻¹ = _
        rw [v₁]

/-- **The oracle values as decorated selections over a program**: every member compiled after `P`. -/
def compileSel {L : ExactFieldPresentation} {R : RecordDatum L} :
    DecoSel R AccTerm → List GroupWordNode → DecoSel R ℕ × List GroupWordNode
  | .lit s, P => (.lit s, P)
  | .ref i a b, P => (.ref i (compileAcc a P).2 b, (compileAcc a P).1)
  | .dupRef s i a b, P => (.dupRef s i (compileAcc a P).2 b, (compileAcc a P).1)
  | .cat x y, P =>
      let r := compileSel x P
      let t := compileSel y r.2
      (.cat r.1 t.1, t.2)

/-- **The oracle table as decorated selections over a program**: every value compiled after `P`. -/
def compileTurns {L : ExactFieldPresentation} {R : RecordDatum L} :
    List (ℕ × DecoSel R AccTerm) → List GroupWordNode → List (ℕ × DecoSel R ℕ) × List GroupWordNode
  | [], P => ([], P)
  | t :: ts, P =>
      let r := compileSel t.2 P
      let u := compileTurns ts r.2
      ((t.1, r.1) :: u.1, u.2)

variable {n : ℕ} {S : CouponSignature n}

/-- **The top label of an expression as a term** (the root word, Lemma 14.37), its variables counted from `base`. -/
def rootTerm : CExpr S → ℕ → AccTerm
  | .occ _, base => .var base
  | .comp f g, base => .mul (rootTerm g (base + (CExpr.varKinds f).length)) (rootTerm f base)
  | .tensor f g, base => .mul (rootTerm f base) (rootTerm g (base + (CExpr.varKinds f).length))
  | _, _ => .one

/-- **The number of word nodes** of an expression (tables, identities, read cups and read caps), in the order of
the evaluator: the keys of the oracle advance by it. -/
def wordCount : CExpr S → ℕ
  | .comp f g => wordCount f + wordCount g
  | .tensor f g => wordCount f + wordCount g
  | .table _ _ _ => 1
  | .identity _ => 1
  | .cup _ => 1
  | .cap _ => 1
  | _ => 0

section Instrumented

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- The payload of an instrumented node state, its expression over the coupon signature `S` and its values over the
datum `R`: the expression, the members of the runs of every port of the row (in the order of the row; one member per
segment of the port), the oracle values of its word nodes, keyed by their index among the word nodes, and the carried
positions of its reader layers (member, start variable, piece variable). -/
abbrev NodeWG {m : ℕ} (S : CouponSignature m) (R : RecordDatum L) :=
  CExpr S × List (List AccTerm) × List (ℕ × DecoSel R AccTerm) × List (AccTerm × (ℕ × ℕ × Bool) × ℕ)

/-- The payload of an instrumented node state over one datum: its expression over the signature of the datum. Written
as notation, so that `NodeW R` and the instance of `NodeWG` at the signature of `R` are the same term. -/
notation "NodeW " R:max => NodeWG (RecordDatum.signature R) R

/-- Carried positions placed after `v` variables. -/
def shiftCarried (v : ℕ) (cs : List (AccTerm × (ℕ × ℕ × Bool) × ℕ)) : List (AccTerm × (ℕ × ℕ × Bool) × ℕ) :=
  cs.map fun e => (AccTerm.shift v e.1, e.2.1, e.2.2 + v)

/-- Oracle values placed after `k` word nodes and `v` variables. -/
def shiftTurns (k v : ℕ) (ts : List (ℕ × DecoSel R AccTerm)) : List (ℕ × DecoSel R AccTerm) :=
  ts.map fun t => (t.1 + k, t.2.map (AccTerm.shift v))

/-- A list of selections concatenated. -/
def catSels {G : Type} : List (DecoSel R G) → DecoSel R G
  | [] => .lit []
  | x :: xs => .cat x (catSels xs)

variable (segs : ℕ → List (ℕ × Bool))

/-- The segments of a port: those of its ribbon (`segs e`, in the forward orientation of its stored word) for
the port `(e, false)`, reversed with flipped orientations for `(e, true)`. -/
def portSegsW (q : ℕ × Bool) : List (ℕ × Bool) :=
  if q.2 then ((segs q.1).map fun s => (s.1, !s.2)).reverse else segs q.1

/-- **The decorated word of a port under the members of its runs.** -/
def runSel {G : Type} (q : ℕ × Bool) (ms : List G) : DecoSel R G :=
  catSels (List.zipWith (fun s g => .ref s.1 g s.2) (portSegsW segs q) ms)

/-- A substitution applied to all members of an instrumented state. -/
def substW (f : AccTerm → AccTerm) (x : NodeWG S R) : NodeWG S R :=
  (x.1, x.2.1.map (List.map f), x.2.2.1.map (fun t => (t.1, t.2.map f)), x.2.2.2.map fun e => (f e.1, e.2))

/-- The frame of an entering run under the left factors of the rotations: `P * frame j`. -/
def frameOf : AccTerm → Option (AccTerm × ℕ)
  | .frame j => some (.one, j)
  | .mul P a => (frameOf a).map fun r => (.mul P r.1, r.2)
  | _ => none

/-- **The substitution of a pair of runs at a cap**: the entering run `P * frame j` takes the member of the other,
`frame j := P⁻¹ * b` (`a` the entering run). -/
def pairSubst (a b : AccTerm) : AccTerm → AccTerm :=
  match frameOf a with
  | some (P, j) => AccTerm.subst j (.mul (.inv P) b)
  | none => id

/-- The substitutions of the pairs of runs at a cap, one after the other. -/
def capSubst : List (AccTerm × AccTerm) → AccTerm → AccTerm
  | [] => id
  | (a, b) :: rest =>
      capSubst (rest.map fun r => (pairSubst a b r.1, pairSubst a b r.2)) ∘ pairSubst a b
termination_by l => l.length
decreasing_by simp

variable (e0 : ℕ) (addr : ℕ → ℕ)

/-- **The instrumented rotation** of a node by its first port `p` (the snake, Lemma 14.23): every run of the moved
port gets its member multiplied by the inverse of the top label of the state; the read cup at the dual port reads the
two words under the new members, the read cap at the port under the old ones. -/
def rotNodeW (p : ℕ × Bool) (row : List (ℕ × Bool)) (x : NodeWG S R) : NodeWG S R :=
  let w := portAt addr p
  let ms := x.2.1.headD []
  let Ws := ms.map fun a => AccTerm.mul (.inv (rootTerm x.1 0)) a
  let pre := CExpr.comp (.cup (w.1,!w.2)) (.tensor (.tensor (.identity (w.1,!w.2)) x.1) (.identity w))
  (rotNode e0 addr p row x.1, x.2.1.tail ++ [Ws],
    [(0, .cat (runSel segs (p.1,!p.2) Ws.reverse) (runSel segs p Ws))] ++
      shiftTurns 2 0 x.2.2.1 ++
      [(wordCount pre, .cat (runSel segs (p.1,!p.2) ms.reverse) (runSel segs p ms))], x.2.2.2)

/-- Rotating a node with words rotates its expression. -/
theorem rotNodeW_fst (p : ℕ × Bool) (row : List (ℕ × Bool)) (x : NodeWG S R) :
    (rotNodeW segs e0 addr p row x).1 = rotNode e0 addr p row x.1 := rfl

/-- Rotate an instrumented node by `k` ports. -/
def rotKW : ℕ → List (ℕ × Bool) × NodeWG S R → List (ℕ × Bool) × NodeWG S R
  | 0, x => x
  | _ + 1, ([], c) => ([], c)
  | k + 1, (p :: row, c) => rotKW k (row ++ [p], rotNodeW segs e0 addr p row c)

/-- Iterated rotation with words projects to iterated rotation. -/
theorem rotKW_map : ∀ (k : ℕ) (x : List (ℕ × Bool) × NodeWG S R),
    mapSnd Prod.fst (rotKW segs e0 addr k x) = rotK e0 addr k (mapSnd Prod.fst x)
  | 0, _ => rfl
  | _ + 1, ([], _) => rfl
  | k + 1, (p :: row, c) => by
      rw [rotKW, rotKW_map k]
      rfl

variable (ent : ℕ × Bool → List Bool)

/-- **The pairs of runs at the cap** of the first two ports `(p'.1, !p'.2)`, `p'`, the entering run first (`ent q`: the
entering flags of the runs of the port `q`, in its order). -/
def capPairs (p' : ℕ × Bool) (x : NodeWG S R) : List (AccTerm × AccTerm) :=
  (List.zip (ent (p'.1, !p'.2)) ((x.2.1.headD []).zip ((x.2.1.drop 1).headD []).reverse)).map fun r =>
    if r.1 then r.2 else (r.2.2, r.2.1)

/-- The decorated letter of a run of one letter: the letter of its segment. -/
def runLetterW (q : ℕ × Bool) (i : ℕ) : ℕ × ℕ × Bool :=
  (((portSegsW segs q).getD i (0, false)).1, 0, ((portSegsW segs q).getD i (0, false)).2)

/-- **The read entry of the pair `i` of a cap** (for Theorem 15.11): when the entering run of the pair of runs `i`
of the cap of the first two ports `(p'.1, !p'.2)`, `p'` is free of frames (its strand starts at its read), the variable
carried at the entering letter is carried at the leaving letter, under the member of its entry times the member of
the leaving run relative to that of the entering run. -/
def readEntry (p' : ℕ × Bool) (x : NodeWG S R) (i : ℕ) : Option (AccTerm × (ℕ × ℕ × Bool) × ℕ) :=
  let e := (ent (p'.1, !p'.2)).getD i false
  let a := if e then (x.2.1.headD []).getD i .one else ((x.2.1.drop 1).headD []).reverse.getD i .one
  let b := if e then ((x.2.1.drop 1).headD []).reverse.getD i .one else (x.2.1.headD []).getD i .one
  let cF := runLetterW segs (p'.1, !p'.2) i
  let cP := runLetterW segs p' (((x.2.1.drop 1).headD []).length - 1 - i)
  if (frameOf a).isNone then
    (x.2.2.2.find? fun t => t.2.1 == if e then cF else cP).map fun t =>
      (.mul (.mul t.1 (.inv a)) b, if e then cP else cF, t.2.2)
  else none

/-- **The read entries of a cap**: those of its pairs of runs. -/
def readEntries (p' : ℕ × Bool) (x : NodeWG S R) : List (AccTerm × (ℕ × ℕ × Bool) × ℕ) :=
  (List.range (x.2.1.headD []).length).filterMap (readEntry segs ent p' x)

/-- **A read entry** carries the variable of a carried entry at the entering letter of its pair, at the leaving
letter, under the member of that entry times the member of the leaving run relative to that of the entering run. -/
theorem readEntry_spec {p' : ℕ × Bool} {x : NodeWG S R} {i : ℕ} {e : AccTerm × (ℕ × ℕ × Bool) × ℕ}
    (h : readEntry segs ent p' x i = some e) :
    ∃ t ∈ x.2.2.2, ∃ (a b : AccTerm) (cE cL : ℕ × ℕ × Bool),
      t.2.1 = cE ∧ e = (.mul (.mul t.1 (.inv a)) b, cL, t.2.2) ∧
      ((a = (x.2.1.headD []).getD i .one ∧ b = ((x.2.1.drop 1).headD []).reverse.getD i .one ∧
          cE = runLetterW segs (p'.1, !p'.2) i ∧ cL = runLetterW segs p' (((x.2.1.drop 1).headD []).length - 1 - i)) ∨
        (a = ((x.2.1.drop 1).headD []).reverse.getD i .one ∧ b = (x.2.1.headD []).getD i .one ∧
          cE = runLetterW segs p' (((x.2.1.drop 1).headD []).length - 1 - i) ∧
          cL = runLetterW segs (p'.1, !p'.2) i)) := by
  unfold readEntry at h
  cases hent : (ent (p'.1, !p'.2)).getD i false
  · simp only [hent, Bool.false_eq_true, ↓reduceIte] at h
    split_ifs at h with hfr
    · obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have hp := List.find?_some ht
      exact ⟨t, List.mem_of_find?_eq_some ht, _, _, _, _, beq_iff_eq.mp hp, rfl, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩
  · simp only [hent, ↓reduceIte] at h
    split_ifs at h with hfr
    · obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have hp := List.find?_some ht
      exact ⟨t, List.mem_of_find?_eq_some ht, _, _, _, _, beq_iff_eq.mp hp, rfl, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩

/-- A pair of runs has a read entry only when its entering run is free of frames at its end. -/
theorem frameOf_of_readEntry {p' : ℕ × Bool} {x : NodeWG S R} {i : ℕ} (h : (readEntry segs ent p' x i).isSome) :
    frameOf (if (ent (p'.1, !p'.2)).getD i false then (x.2.1.headD []).getD i .one
      else ((x.2.1.drop 1).headD []).reverse.getD i .one) = none := by
  unfold readEntry at h
  cases hent : (ent (p'.1, !p'.2)).getD i false
  · simp only [hent, Bool.false_eq_true, ↓reduceIte] at h ⊢
    split_ifs at h with hfr
    · exact Option.isNone_iff_eq_none.mp hfr
    · simp at h
  · simp only [hent, ↓reduceIte] at h ⊢
    split_ifs at h with hfr
    · exact Option.isNone_iff_eq_none.mp hfr
    · simp at h

/-- A defined read entry is one of the read entries. -/
theorem mem_readEntries {p' : ℕ × Bool} {x : NodeWG S R} {i : ℕ} (hi : i < (x.2.1.headD []).length)
    {e : AccTerm × (ℕ × ℕ × Bool) × ℕ} (h : readEntry segs ent p' x i = some e) : e ∈ readEntries segs ent p' x :=
  List.mem_filterMap.mpr ⟨i, List.mem_range.mpr hi, h⟩

/-- The variables of the read entries are variables of carried entries. -/
theorem readEntries_var {p' : ℕ × Bool} {x : NodeWG S R} {e : AccTerm × (ℕ × ℕ × Bool) × ℕ}
    (h : e ∈ readEntries segs ent p' x) : ∃ t ∈ x.2.2.2, e.2.2 = t.2.2 := by
  obtain ⟨i, -, hi⟩ := List.mem_filterMap.mp h
  obtain ⟨t, ht, -, -, -, -, -, rfl, -⟩ := readEntry_spec segs ent hi
  exact ⟨t, ht, rfl⟩

/-- **The instrumented cap** of the first two ports of a node (the two ends `(e, !b)`, `(e, b)` of one ribbon, `p'`
the second): the runs pair up (the segments of the second port are those of the first, reversed), the entering run of
every pair takes the member of the other in the whole state, the read cap reads the two words, and the read entries
of the cap are carried. -/
def capNodeW (p' : ℕ × Bool) (row : List (ℕ × Bool)) (x : NodeWG S R) : NodeWG S R :=
  let ms0 := x.2.1.headD []
  let ms1 := (x.2.1.drop 1).headD []
  let f := capSubst (capPairs ent p' x)
  let y := substW f (x.1, x.2.1.drop 2, x.2.2.1, x.2.2.2 ++ readEntries segs ent p' x)
  (capNode e0 addr p' row x.1, y.2.1,
    y.2.2.1 ++ [(wordCount x.1, (DecoSel.cat (runSel segs (p'.1,!p'.2) ms0) (runSel segs p' ms1)).map f)], y.2.2.2)

/-- The tensor product of two instrumented states: the second placed after the variables and turn slots of the
first. -/
def tensorW (x y : NodeWG S R) : NodeWG S R :=
  (.tensor x.1 y.1, x.2.1 ++ y.2.1.map (List.map (AccTerm.shift (CExpr.varKinds x.1).length)),
    x.2.2.1 ++ shiftTurns (wordCount x.1) (CExpr.varKinds x.1).length y.2.2.1,
    x.2.2.2 ++ shiftCarried (CExpr.varKinds x.1).length y.2.2.2)

/-- **The instrumented fusion** of two nodes along the ribbon `e`. -/
def fuseNodesW (e : ℕ) (b : Bool) (x y : List (ℕ × Bool) × NodeWG S R) : List (ℕ × Bool) × NodeWG S R :=
  let x' := rotKW segs e0 addr (x.1.idxOf (e,b) + 1) x
  let y' := rotKW segs e0 addr (y.1.idxOf (e,!b)) y
  let t := rotKW segs e0 addr (x'.1.length - 1) (x'.1 ++ y'.1, tensorW x'.2 y'.2)
  (t.1.drop 2, capNodeW segs e0 addr ent (e,!b) (t.1.drop 2) t.2)

/-- Fusion with words projects to fusion. -/
theorem fuseNodesW_map (e : ℕ) (b : Bool) (x y : List (ℕ × Bool) × NodeWG S R) :
    mapSnd Prod.fst (fuseNodesW segs e0 addr ent e b x y) =
      fuseNodes e0 addr e b (mapSnd Prod.fst x) (mapSnd Prod.fst y) := by
  set X := rotKW segs e0 addr (x.1.idxOf (e,b) + 1) x with hX
  set Y := rotKW segs e0 addr (y.1.idxOf (e,!b)) y with hY
  have hx : rotK e0 addr ((mapSnd Prod.fst x).1.idxOf (e,b) + 1) (mapSnd Prod.fst x) = (X.1, X.2.1) :=
    (rotKW_map segs e0 addr _ x).symm
  have hy : rotK e0 addr ((mapSnd Prod.fst y).1.idxOf (e,!b)) (mapSnd Prod.fst y) = (Y.1, Y.2.1) :=
    (rotKW_map segs e0 addr _ y).symm
  have ht : rotK e0 addr (X.1.length - 1) (X.1 ++ Y.1, .tensor X.2.1 Y.2.1) =
      ((rotKW segs e0 addr (X.1.length - 1) (X.1 ++ Y.1, tensorW X.2 Y.2)).1,
        (rotKW segs e0 addr (X.1.length - 1) (X.1 ++ Y.1, tensorW X.2 Y.2)).2.1) :=
    (rotKW_map segs e0 addr (X.1.length - 1) (X.1 ++ Y.1, tensorW X.2 Y.2)).symm
  simp only [fuseNodes, hx, hy, ht]
  rfl

/-- **The instrumented cap of a loop** at one node. -/
def capLoopW (e : ℕ) (b : Bool) (x : List (ℕ × Bool) × NodeWG S R) : List (ℕ × Bool) × NodeWG S R :=
  let x' := rotKW segs e0 addr (x.1.idxOf (e,b)) x
  (x'.1.drop 2, capNodeW segs e0 addr ent (e,!b) (x'.1.drop 2) x'.2)

/-- Capping a loop with words projects to capping a loop. -/
theorem capLoopW_map (e : ℕ) (b : Bool) (x : List (ℕ × Bool) × NodeWG S R) :
    mapSnd Prod.fst (capLoopW segs e0 addr ent e b x) = capLoop e0 addr e b (mapSnd Prod.fst x) := by
  have hx := rotKW_map segs e0 addr (x.1.idxOf (e,b)) x
  simp only [capLoopW, capLoop, mapSnd] at hx ⊢
  rw [Prod.mk.injEq] at hx
  rw [← hx.1, ← hx.2]
  rfl

/-- **One instrumented step of the elimination.** -/
def elimStepW (nodes : List (List (ℕ × Bool) × NodeWG S R)) : List (List (ℕ × Bool) × NodeWG S R) :=
  match fuseSplit nodes with
  | some (p,x,y,rest) => fuseNodesW segs e0 addr ent p.1 p.2 x y :: rest
  | none =>
    match capSplit nodes with
    | some (p,x,rest) => capLoopW segs e0 addr ent p.1 p.2 x :: rest
    | none => nodes

/-- The elimination step with words projects to the elimination step. -/
theorem elimStepW_map (nodes : List (List (ℕ × Bool) × NodeWG S R)) :
    (elimStepW segs e0 addr ent nodes).map (mapSnd Prod.fst) = elimStep e0 addr (nodes.map (mapSnd Prod.fst)) := by
  unfold elimStepW elimStep
  rw [fuseSplit_mapSnd]
  cases fuseSplit nodes with
  | some q =>
      obtain ⟨p, x, y, rest⟩ := q
      simp only [Option.map_some, List.map_cons, fuseNodesW_map]
  | none =>
      simp only [Option.map_none]
      rw [capSplit_mapSnd]
      cases capSplit nodes with
      | some q =>
          obtain ⟨p, x, rest⟩ := q
          simp only [Option.map_some, List.map_cons, capLoopW_map]
      | none => rfl

/-- `k` instrumented steps of the elimination. -/
def eliminateW : ℕ → List (List (ℕ × Bool) × NodeWG S R) → List (List (ℕ × Bool) × NodeWG S R)
  | 0, nodes => nodes
  | k + 1, nodes => eliminateW k (elimStepW segs e0 addr ent nodes)

/-- The elimination with words projects to the elimination. -/
theorem eliminateW_map : ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × NodeWG S R)),
    (eliminateW segs e0 addr ent k nodes).map (mapSnd Prod.fst) = eliminate e0 addr k (nodes.map (mapSnd Prod.fst))
  | 0, _ => rfl
  | k + 1, nodes => by
      rw [eliminateW, eliminate, eliminateW_map k, elimStepW_map]

/-- **The instrumented closure**: the tensor product of the remaining states. -/
def closeNodesW : List (List (ℕ × Bool) × NodeWG S R) → NodeWG S R
  | [] => (.identity (e0,false), [], [], [])
  | x :: rest => tensorW x.2 (closeNodesW rest)

/-- Closing with words projects to closing. -/
theorem closeNodesW_fst : ∀ nodes : List (List (ℕ × Bool) × NodeWG S R),
    (closeNodesW e0 nodes).1 = closeNodes e0 (nodes.map (mapSnd Prod.fst))
  | [] => rfl
  | x :: rest => by
      simp only [closeNodesW, tensorW, List.map_cons, closeNodes, closeNodesW_fst rest]

/-! ### The keys of the oracle values -/

/-- The keys of the values of a state are distinct word-node indices of its expression. -/
def KeysOK (x : NodeWG S R) : Prop := (x.2.2.1.map Prod.fst).Nodup ∧ ∀ t ∈ x.2.2.1, t.1 < wordCount x.1

/-- The keys of shifted turns are the shifted keys. -/
theorem map_fst_shiftTurns (k v : ℕ) (ts : List (ℕ × DecoSel R AccTerm)) :
    (shiftTurns k v ts).map Prod.fst = (ts.map Prod.fst).map (· + k) := by
  simp [shiftTurns, Function.comp_def]

/-- Every shifted turn comes from a turn with a shifted key. -/
theorem mem_shiftTurns {k v : ℕ} {ts : List (ℕ × DecoSel R AccTerm)} {t : ℕ × DecoSel R AccTerm}
    (h : t ∈ shiftTurns k v ts) : ∃ t' ∈ ts, t.1 = t'.1 + k := by
  obtain ⟨t', ht', rfl⟩ := List.mem_map.mp h
  exact ⟨t', ht', rfl⟩

/-- Shifting distinct keys gives distinct keys. -/
theorem nodup_shift_keys {k : ℕ} {l : List ℕ} (h : l.Nodup) : (l.map (· + k)).Nodup :=
  h.map fun a b e => by simpa using e

/-- An identity row has one word per port plus one. -/
theorem wordCount_idRow (e0 : ℕ) (addr : ℕ → ℕ) : ∀ row : List (ℕ × Bool),
    wordCount (idRow (S := S) e0 addr row) = row.length + 1
  | [] => rfl
  | _ :: row => by simp only [idRow, wordCount, wordCount_idRow e0 addr row, List.length_cons]; omega

/-- Rotating a node keeps the keys admissible. -/
theorem keysOK_rotNodeW (p : ℕ × Bool) (row : List (ℕ × Bool)) (x : NodeWG S R) (h : KeysOK x) :
    KeysOK (rotNodeW segs e0 addr p row x) := by
  obtain ⟨nd, lt⟩ := h
  refine ⟨?_, fun t ht => ?_⟩
  · simp only [rotNodeW, List.map_append, List.map_cons, List.map_nil, map_fst_shiftTurns]
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨List.nodup_singleton _, nodup_shift_keys nd, ?_⟩,
      List.nodup_singleton _, ?_⟩
    · intro a ha b hb e
      simp only [List.mem_singleton] at ha
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp hb
      omega
    · intro a ha b hb e
      simp only [List.mem_singleton] at hb
      subst hb
      simp only [wordCount] at e
      rcases List.mem_append.mp ha with ha | ha
      · simp only [List.mem_singleton] at ha; omega
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
        obtain ⟨t', ht', rfl⟩ := List.mem_map.mp hc
        have := lt t' ht'
        omega
  · simp only [rotNodeW, rotNode, rotateExpr, wordCount, wordCount_idRow] at ht ⊢
    rcases List.mem_append.mp ht with ht | ht
    · rcases List.mem_append.mp ht with ht | ht
      · simp only [List.mem_singleton] at ht; subst ht; simp
      · obtain ⟨t', ht', e⟩ := mem_shiftTurns ht
        have := lt t' ht'
        omega
    · simp only [List.mem_singleton] at ht; subst ht; simp

/-- Iterated rotation keeps the keys admissible. -/
theorem keysOK_rotKW : ∀ (k : ℕ) (x : List (ℕ × Bool) × NodeWG S R), KeysOK x.2 → KeysOK (rotKW segs e0 addr k x).2
  | 0, _, h => h
  | _ + 1, ([], _), h => h
  | k + 1, (p :: row, c), h => keysOK_rotKW k _ (keysOK_rotNodeW segs e0 addr p row c h)

/-- Capping a node keeps the keys admissible. -/
theorem keysOK_capNodeW (p' : ℕ × Bool) (row : List (ℕ × Bool)) (x : NodeWG S R) (h : KeysOK x) :
    KeysOK (capNodeW segs e0 addr ent p' row x) := by
  obtain ⟨nd, lt⟩ := h
  refine ⟨?_, fun t ht => ?_⟩
  · simp only [capNodeW, substW, List.map_append, List.map_map, List.map_cons, List.map_nil, Function.comp_def]
    refine List.nodup_append.mpr ⟨nd, List.nodup_singleton _, fun a ha b hb e => ?_⟩
    simp only [List.mem_singleton] at hb
    obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ha
    have := lt t' ht'
    omega
  · simp only [capNodeW, substW, capNode, wordCount, wordCount_idRow] at ht ⊢
    rcases List.mem_append.mp ht with ht | ht
    · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
      have := lt t' ht'; simp only; omega
    · simp only [List.mem_singleton] at ht; subst ht; simp

/-- The tensor of nodes with admissible keys has admissible keys. -/
theorem keysOK_tensorW (x y : NodeWG S R) (hx : KeysOK x) (hy : KeysOK y) : KeysOK (tensorW x y) := by
  obtain ⟨ndx, ltx⟩ := hx
  obtain ⟨ndy, lty⟩ := hy
  refine ⟨?_, fun t ht => ?_⟩
  · simp only [tensorW, List.map_append, map_fst_shiftTurns]
    refine List.nodup_append.mpr ⟨ndx, nodup_shift_keys ndy, fun a ha b hb e => ?_⟩
    obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ha
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
    have := ltx t' ht'
    omega
  · simp only [tensorW, wordCount] at ht ⊢
    rcases List.mem_append.mp ht with ht | ht
    · have := ltx t ht; omega
    · obtain ⟨t', ht', e⟩ := mem_shiftTurns ht
      have := lty t' ht'
      omega

/-- Fusing two nodes keeps the keys admissible. -/
theorem keysOK_fuseNodesW (e : ℕ) (b : Bool) (x y : List (ℕ × Bool) × NodeWG S R) (hx : KeysOK x.2) (hy : KeysOK y.2) :
    KeysOK (fuseNodesW segs e0 addr ent e b x y).2 :=
  keysOK_capNodeW segs e0 addr ent _ _ _ (keysOK_rotKW segs e0 addr _ _
    (keysOK_tensorW _ _ (keysOK_rotKW segs e0 addr _ _ hx) (keysOK_rotKW segs e0 addr _ _ hy)))

/-- Capping a loop keeps the keys admissible. -/
theorem keysOK_capLoopW (e : ℕ) (b : Bool) (x : List (ℕ × Bool) × NodeWG S R) (hx : KeysOK x.2) :
    KeysOK (capLoopW segs e0 addr ent e b x).2 :=
  keysOK_capNodeW segs e0 addr ent _ _ _ (keysOK_rotKW segs e0 addr _ _ hx)

end Instrumented

end SymPlGH.Record.Direct
