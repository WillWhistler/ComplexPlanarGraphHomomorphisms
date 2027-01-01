module

public import SymPlGH.Geometry.PlaneTreeData

/-!
# The walk of a spanning tree read off a contour walk

Lemma 17.22 (a spanning tree is thickened, and the off-tree edges give a
noncrossing matching of its contour, removed innermost first by caps), Section 13 and Lemma 15.7.

This file proves, for an abstract set of darts with a fixed-point-free involution `p` (the
mate), tree flags `t` closed under `p`, hosts `hst` and edges `ed`, that a contour walk `W` of
a spanning tree read dart by dart (a tree dart whose mate was already met is a step **up**, any
other tree dart a step **down** across its edge, an off-tree dart a **leg**) replays as a walk
of `PlaneTreeData` from the host of the first dart.

The stack discipline of the walk is the free reduction of the tree word: `red` cancels a dart
against its mate on top of a stack, and a cap order of the tree word reduces it to the empty
stack (`red_nil_of_capOrd`). At every position the top of the reduced stack is the mate of the
current dart exactly when that mate was already met (`head_eq_iff_mem`).

* `walkStepOn`, `walkRunOn`: the walk of `PlaneTreeData` with the far end of an edge given by a
  function (`walkStep g = walkStepOn (farEnd g)`).
* `stepsAux`, `fresh`, `stateOf`: the steps printed from a walk, the first visits of tree
  darts, and the state after a prefix.
* `walkRunOn_stepsAux`: the steps replay from the root to `stateOf W`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Geometry

/-- One step of the walk, with the far end of an edge from a vertex read by `far`. -/
def walkStepOn (far : ℕ → VertexCode → Option VertexCode) (st : WalkState) (step : WalkStep) :
    Option WalkState :=
  match step.1, st.stack with
  | 0, v :: rest =>
      (far step.2 v).map fun w =>
        { st with stack := w :: v :: rest, entered := st.entered ++ [w],
                  downs := st.downs ++ [step.2] }
  | 1, _ :: u :: rest => some { st with stack := u :: rest }
  | 2, v :: _ =>
      (far step.2 v).map fun _ => { st with legs := st.legs ++ [(step.2, v)] }
  | _, _ => none

/-- Replay a walk with the far ends read by `far`. -/
def walkRunOn (far : ℕ → VertexCode → Option VertexCode) : WalkState → List WalkStep →
    Option WalkState
  | st, [] => some st
  | st, step :: rest => (walkStepOn far st step).bind fun st' => walkRunOn far st' rest

/-- A walk step is a walk step on the far-end map. -/
theorem walkStep_eq_walkStepOn (g : SymPlGH.TwoSorted.GraphCode) :
    walkStep g = walkStepOn (farEnd g) := rfl

/-- The walk run of a graph code is the walk run on its far-end map. -/
theorem walkRun_eq_walkRunOn (g : SymPlGH.TwoSorted.GraphCode) :
    ∀ st steps, walkRun g st steps = walkRunOn (farEnd g) st steps
  | _, [] => rfl
  | st, step :: rest => by
    simp only [walkRun, walkRunOn, walkStep_eq_walkStepOn]
    congr 1
    funext st'
    exact walkRun_eq_walkRunOn g st' rest

/-- The walk run on a concatenation of steps. -/
theorem walkRunOn_append (far : ℕ → VertexCode → Option VertexCode) :
    ∀ (st : WalkState) (a b : List WalkStep),
      walkRunOn far st (a ++ b) = (walkRunOn far st a).bind fun st' => walkRunOn far st' b
  | st, [], b => by simp [walkRunOn]
  | st, s :: a, b => by
    simp only [List.cons_append, walkRunOn]
    cases walkStepOn far st s with
    | none => rfl
    | some st' => exact walkRunOn_append far st' a b

namespace TreeWalk

variable {D : Type} [DecidableEq D] (p : D → D)

/-! ## Free reduction of a word of darts -/

/-- One step of the reduction: cancel against the top of the stack, or push. -/
def redStep : List D → D → List D
  | [], x => [x]
  | s :: st, x => if s = p x then st else x :: s :: st

/-- The reduction of a word from a stack (top first). -/
def red (st w : List D) : List D := w.foldl (redStep p) st

/-- Reducing the empty word does nothing. -/
@[simp] theorem red_nil (st : List D) : red p st [] = st := rfl

/-- Reducing a word with first letter `x` reduces the rest from the stack after one reduction step
    on `x`. -/
@[simp] theorem red_cons (st : List D) (x : D) (w : List D) :
    red p st (x :: w) = red p (redStep p st x) w := rfl

/-- Reducing a concatenation reduces the parts in turn. -/
theorem red_append (st u v : List D) : red p st (u ++ v) = red p (red p st u) v := by
  simp [red, List.foldl_append]

/-- A stack with no dart directly above its mate. -/
def Reduced : List D → Prop
  | [] => True
  | [_] => True
  | a :: b :: r => a ≠ p b ∧ Reduced (b :: r)

variable {p}

/-- A reduction step keeps a stack reduced. -/
theorem reduced_redStep (hp : ∀ x, p (p x) = x) :
    ∀ (st : List D) (x : D), Reduced p st → Reduced p (redStep p st x)
  | [], x, _ => trivial
  | [s], x, _ => by
    simp only [redStep]
    split_ifs with h
    · trivial
    · refine ⟨fun e => h ?_, trivial⟩
      rw [e, hp]
  | s :: s' :: st, x, hr => by
    simp only [redStep]
    split_ifs with h
    · exact hr.2
    · refine ⟨fun e => h ?_, hr⟩
      rw [e, hp]

/-- A letter followed by its pair cancels. -/
theorem redStep_cancel (hp : ∀ x, p (p x) = x) :
    ∀ (st : List D) (x : D), Reduced p st → redStep p (redStep p st x) (p x) = st
  | [], x, _ => by simp [redStep, hp]
  | [s], x, _ => by
    by_cases h : s = p x
    · simp [redStep, h]
    · simp [redStep, h, hp]
  | s :: s' :: st, x, hr => by
    by_cases h : s = p x
    · have h' : ¬ s' = p (p x) := fun e => hr.1 (by rw [e, hp]; exact h)
      simp only [redStep, h, ↓reduceIte, h']
    · simp [redStep, h, hp]

/-- Adjacent pairs cancel under reduction. -/
theorem red_cancel (hp : ∀ x, p (p x) = x) (x : D) (r : List D) :
    ∀ (l st : List D), Reduced p st → red p st (l ++ x :: p x :: r) = red p st (l ++ r)
  | [], st, hr => by
    simp only [List.nil_append, red_cons]
    rw [redStep_cancel hp st x hr]
  | y :: l, st, hr => by
    simp only [List.cons_append, red_cons]
    exact red_cancel hp x r l _ (reduced_redStep hp st y hr)

/-- Every dart of the reduced stack comes from the stack or the word. -/
theorem mem_red : ∀ (st w : List D) (s : D), s ∈ red p st w → s ∈ st ∨ s ∈ w
  | st, [], s, h => Or.inl h
  | st, x :: w, s, h => by
    rcases mem_red _ w s h with h | h
    · cases st with
      | nil =>
        simp only [redStep, List.mem_singleton] at h
        exact Or.inr (by simp [h])
      | cons a st =>
        simp only [redStep] at h
        split_ifs at h
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · rcases List.mem_cons.mp h with h | h
          · exact Or.inr (by simp [h])
          · exact Or.inl h
    · exact Or.inr (List.mem_cons_of_mem _ h)

/-- A dart on the stack stays there while its mate does not occur. -/
theorem mem_red_of_mem (hp : ∀ x, p (p x) = x) :
    ∀ (st w : List D) (x : D), x ∈ st → p x ∉ w → x ∈ red p st w
  | st, [], x, h, _ => h
  | st, y :: w, x, h, hw => by
    simp only [red_cons]
    refine mem_red_of_mem hp _ w x ?_ (fun e => hw (List.mem_cons_of_mem _ e))
    cases st with
    | nil => simp at h
    | cons a st =>
      simp only [redStep]
      split_ifs with hay
      · rcases List.mem_cons.mp h with h | h
        · exfalso
          apply hw
          rw [h, hay, hp]
          exact List.mem_cons_self
        · exact h
      · exact List.mem_cons_of_mem _ h

/-! ## Cap orders -/

variable (p)

/-- A dart and its mate are adjacent in a word. -/
def AdjPair (w : List D) (a : D) : Prop :=
  ∃ l r, w = l ++ [a, p a] ++ r ∨ w = l ++ [p a, a] ++ r

/-- Remove a dart and its mate from a word. -/
def removeP (w : List D) (a : D) : List D :=
  w.filter fun d => d ≠ a ∧ d ≠ p a

/-- A cap order: each listed dart and its mate are adjacent when removed, ending empty. -/
def CapOrd : List D → List D → Prop
  | w, [] => w = []
  | w, a :: rest => AdjPair p w a ∧ CapOrd (removeP p w a) rest

variable {p}

/-- Removing a cancelling pair `a, b` from `l ++ [a, b] ++ r` gives `l ++ r`. -/
theorem removeP_eq (l r : List D) (a b : D) (hpb : p a = b ∧ p b = a)
    (hnd : (l ++ [a, b] ++ r).Nodup) (c : D) (hc : c = a ∨ c = b) :
    removeP p (l ++ [a, b] ++ r) c = l ++ r := by
  have h1 := hnd
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.nodup_append,
    List.nodup_cons, List.mem_cons] at h1
  have hab : a ≠ b := fun e => h1.2.1.1 (Or.inl e)
  have hfa : ∀ d ∈ l ++ r, d ≠ a ∧ d ≠ b := by
    intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · exact ⟨fun e => h1.2.2 d hd a (by simp) e, fun e => h1.2.2 d hd b (by simp) e⟩
    · exact ⟨fun e => h1.2.1.1 (Or.inr (e ▸ hd)), fun e => h1.2.1.2.1 (e ▸ hd)⟩
  have hpc : (c = a ∧ p c = b) ∨ (c = b ∧ p c = a) := by
    rcases hc with hc | hc
    · exact Or.inl ⟨hc, hc ▸ hpb.1⟩
    · exact Or.inr ⟨hc, hc ▸ hpb.2⟩
  have hkeep : ∀ d ∈ l ++ r, decide (d ≠ c ∧ d ≠ p c) = true := by
    intro d hd
    rcases hpc with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;> simp [h2, (hfa d hd).1, (hfa d hd).2]
  have hdrop : [a, b].filter (fun d => decide (d ≠ c ∧ d ≠ p c)) = [] := by
    rcases hpc with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;> simp [h2]
  simp only [removeP, List.filter_append, hdrop, List.append_nil]
  rw [List.filter_eq_self.mpr (fun d hd => hkeep d (List.mem_append_left _ hd)),
    List.filter_eq_self.mpr (fun d hd => hkeep d (List.mem_append_right _ hd))]

/-- Removing an element keeps a word without repetitions. -/
theorem nodup_removeP (w : List D) (a : D) (h : w.Nodup) : (removeP p w a).Nodup :=
  h.filter _

/-- **A cap order reduces the word to the empty stack.** -/
theorem red_nil_of_capOrd (hp : ∀ x, p (p x) = x) :
    ∀ (caps w : List D), w.Nodup → CapOrd p w caps → red p [] w = []
  | [], w, _, h => by
    change w = [] at h
    rw [h]; rfl
  | a :: rest, w, hnd, ⟨⟨l, r, hw⟩, hrest⟩ => by
    have ih := red_nil_of_capOrd hp rest _ (nodup_removeP w a hnd) hrest
    rcases hw with hw | hw
    · subst hw
      rw [removeP_eq l r a (p a) ⟨rfl, hp a⟩ hnd a (Or.inl rfl)] at ih
      have := red_cancel hp a r l [] trivial
      simp only [List.append_assoc, List.cons_append, List.nil_append] at this ⊢
      rw [this, ih]
    · subst hw
      rw [removeP_eq l r (p a) a ⟨hp a, rfl⟩ hnd a (Or.inr rfl)] at ih
      have := red_cancel hp (p a) r l [] trivial
      rw [hp] at this
      simp only [List.append_assoc, List.cons_append, List.nil_append] at this ⊢
      rw [this, ih]

/-- **The top of the reduced stack is the mate of the next dart exactly when the mate was met**
(for a word reducing to the empty stack, without repetitions). -/
theorem head_eq_iff_mem (hp : ∀ x, p (p x) = x) (u v : List D) (x : D)
    (hnd : (u ++ x :: v).Nodup) (hred : red p [] (u ++ x :: v) = []) :
    (red p [] u).head? = some (p x) ↔ p x ∈ u := by
  constructor
  · intro h
    have hm : p x ∈ red p [] u := by
      cases hr : red p [] u with
      | nil => simp [hr] at h
      | cons s st => simp only [hr, List.head?_cons, Option.some.injEq] at h; simp [h]
    rcases mem_red _ _ _ hm with h | h
    · simp at h
    · exact h
  · intro h
    by_contra hne
    have hpush : redStep p (red p [] u) x = x :: red p [] u := by
      cases hr : red p [] u with
      | nil => rfl
      | cons s st =>
        have hs : ¬ s = p x := fun e => hne (by rw [hr, e]; rfl)
        simp only [redStep, hs, ↓reduceIte]
    have hv : p x ∉ v := by
      intro hv
      rw [List.nodup_append] at hnd
      exact hnd.2.2 _ h _ (List.mem_cons_of_mem _ hv) rfl
    have := mem_red_of_mem hp (x :: red p [] u) v x List.mem_cons_self hv
    rw [← hpush, ← red_cons, ← red_append, hred] at this
    simp at this

/-! ## The steps printed from a walk, and the state after a prefix -/

variable (p) (t : D → Bool) (hst : D → VertexCode) (ed : D → ℕ) (r0 : VertexCode)

/-- The step printed at a dart, with the darts met before it in `acc`. -/
def stepOf (acc : List D) (x : D) : WalkStep :=
  if t x then (if p x ∈ acc then (1, 0) else (0, ed x)) else (2, ed x)

/-- The steps printed along a word, with the darts met before it in `acc`. -/
def stepsAux : List D → List D → List WalkStep
  | _, [] => []
  | acc, x :: w => stepOf p t ed acc x :: stepsAux (x :: acc) w

/-- The first visits of tree darts along a word, with the darts met before it in `acc`. -/
def freshAux : List D → List D → List D
  | _, [] => []
  | acc, x :: w => (if t x ∧ p x ∉ acc then [x] else []) ++ freshAux (x :: acc) w

/-- The first visits of tree darts along a word. -/
def fresh (u : List D) : List D := freshAux p t [] u

/-- The fresh letters of `u ++ v` are those of `u`, followed by those of `v` computed with `u`
    reversed added to the accumulator. -/
theorem freshAux_append : ∀ (acc u v : List D),
    freshAux p t (acc) (u ++ v) = freshAux p t acc u ++ freshAux p t (u.reverse ++ acc) v
  | acc, [], v => rfl
  | acc, x :: u, v => by
    simp only [List.cons_append, freshAux, List.reverse_cons, List.append_assoc,
      List.cons_append, List.nil_append]
    rw [freshAux_append (x :: acc) u v]

/-- The fresh letters of `u ++ [x]` are those of `u`, followed by `x` when `t x` holds and `p x` is
    not in `u`. -/
theorem fresh_concat (u : List D) (x : D) :
    fresh p t (u ++ [x]) = fresh p t u ++ (if t x ∧ p x ∉ u then [x] else []) := by
  simp [fresh, freshAux_append, freshAux]

/-- The host of the vertex below the top of a dart stack (the root for the empty stack). -/
def hostOf (l : List D) : VertexCode := (l.head?.map (hst ∘ p)).getD r0

/-- A dart stack whose darts leave the vertices of the stack below them. -/
def Linked : List D → Prop
  | [] => True
  | s :: l => hst s = hostOf p hst r0 l ∧ Linked l

/-- The state of the walk after a prefix of the contour walk. -/
def stateOf (u : List D) : WalkState where
  stack := (red p [] (u.filter t)).map (hst ∘ p) ++ [r0]
  entered := r0 :: (fresh p t u).map (hst ∘ p)
  legs := (u.filter fun x => !t x).map fun x => (ed x, hst x)
  downs := (fresh p t u).map ed

/-- The walk state of the empty word is the initial state. -/
theorem stateOf_nil : stateOf p t hst ed r0 [] = WalkState.init r0 := rfl

variable {p t hst ed r0}

omit [DecidableEq D] in
/-- The mapped list with the root appended has head `hostOf p hst r0 l`. -/
theorem map_append_root (l : List D) :
    (l.map (hst ∘ p) ++ [r0]) = hostOf p hst r0 l :: (l.map (hst ∘ p) ++ [r0]).tail := by
  cases l <;> simp [hostOf]

/-- A leg step records a leg. -/
theorem walkStepOn_leg (far : ℕ → VertexCode → Option VertexCode) (st : WalkState)
    {v : VertexCode} {rest : List VertexCode} (h : st.stack = v :: rest) (e : ℕ) :
    walkStepOn far st (2, e) = (far e v).map fun _ => { st with legs := st.legs ++ [(e, v)] } := by
  simp only [walkStepOn, h]

/-- A down step pushes a vertex. -/
theorem walkStepOn_down (far : ℕ → VertexCode → Option VertexCode) (st : WalkState)
    {v : VertexCode} {rest : List VertexCode} (h : st.stack = v :: rest) (e : ℕ) :
    walkStepOn far st (0, e) = (far e v).map fun w =>
      { st with stack := w :: v :: rest, entered := st.entered ++ [w], downs := st.downs ++ [e] } := by
  simp only [walkStepOn, h]

/-- An up step pops a vertex. -/
theorem walkStepOn_up (far : ℕ → VertexCode → Option VertexCode) (st : WalkState)
    {a b : VertexCode} {rest : List VertexCode} (h : st.stack = a :: b :: rest) (n : ℕ) :
    walkStepOn far st (1, n) = some { st with stack := b :: rest } := by
  simp only [walkStepOn, h]

/-- **One step of the walk.** -/
theorem walkStepOn_stateOf (far : ℕ → VertexCode → Option VertexCode) (u : List D) (x : D)
    (hcur : hst x = hostOf p hst r0 (red p [] (u.filter t)))
    (hseen : t x = true → ((red p [] (u.filter t)).head? = some (p x) ↔ p x ∈ u))
    (hfar : far (ed x) (hst x) = some (hst (p x))) :
    walkStepOn far (stateOf p t hst ed r0 u) (stepOf p t ed u.reverse x) =
      some (stateOf p t hst ed r0 (u ++ [x])) := by
  have hstack : (stateOf p t hst ed r0 u).stack = hst x ::
      ((red p [] (u.filter t)).map (hst ∘ p) ++ [r0]).tail := by
    rw [hcur]
    exact map_append_root _
  cases htx : t x with
  | false =>
    have hs : stepOf p t ed u.reverse x = (2, ed x) := by simp [stepOf, htx]
    rw [hs, walkStepOn_leg far _ hstack, hfar, Option.map_some]
    simp [stateOf, htx, List.filter_append, fresh_concat]
  | true =>
    by_cases hmem : p x ∈ u
    · have hs : stepOf p t ed u.reverse x = (1, 0) := by simp [stepOf, htx, hmem]
      have hh := (hseen htx).mpr hmem
      obtain ⟨st', hst'⟩ : ∃ st', red p [] (u.filter t) = p x :: st' := by
        cases h : red p [] (u.filter t) with
        | nil => simp [h] at hh
        | cons s st =>
          simp only [h, List.head?_cons, Option.some.injEq] at hh
          exact ⟨st, by rw [hh]⟩
      have hstack' : (stateOf p t hst ed r0 u).stack = hst (p (p x)) ::
          hostOf p hst r0 st' :: (st'.map (hst ∘ p) ++ [r0]).tail := by
        simp only [stateOf, hst', List.map_cons, Function.comp_apply, List.cons_append]
        rw [← map_append_root]
      have hred : red p [] (u.filter t ++ [x]) = st' := by
        rw [red_append]
        simp [hst', redStep]
      rw [hs, walkStepOn_up far _ hstack', ← map_append_root]
      simp [stateOf, hred, fresh_concat, htx, hmem, List.filter_append]
    · have hs : stepOf p t ed u.reverse x = (0, ed x) := by simp [stepOf, htx, hmem]
      have hpush : red p [] ((u ++ [x]).filter t) = x :: red p [] (u.filter t) := by
        rw [List.filter_append, red_append]
        simp only [htx, List.filter_cons_of_pos, List.filter_nil, red_cons, red_nil]
        cases h : red p [] (u.filter t) with
        | nil => rfl
        | cons s st =>
          have hs : ¬ s = p x := fun e => hmem ((hseen htx).mp (by rw [h, e]; rfl))
          simp only [redStep, hs, ↓reduceIte]
      rw [hs, walkStepOn_down far _ hstack, hfar, Option.map_some]
      simp only [Option.some.injEq]
      have e1 : hst x :: ((red p [] (u.filter t)).map (hst ∘ p) ++ [r0]).tail =
          (red p [] (u.filter t)).map (hst ∘ p) ++ [r0] := by
        rw [hcur]; exact (map_append_root _).symm
      simp only [stateOf, hpush, fresh_concat, htx, hmem, not_false_eq_true, and_self,
        ↓reduceIte, List.map_cons, List.map_append, Function.comp_apply, List.cons_append, e1]
      simp [List.filter_append, htx]

end TreeWalk

end SymPlGH.Geometry
