module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreeStates
public import SymPlGH.Evaluation.Odd.Record.RootCoefficient
public import SymPlGH.Evaluation.Odd.Record.ReadShape
public import SymPlGH.Evaluation.Odd.Record.Cap.CapLayerTest
public import SymPlGH.Evaluation.Odd.Record.ReaderAt

/-!
# The local steps of a tree state

Lemmas 12.7 and 12.8 and Theorem 15.20 and Lemma 15.23.

A tree state is built by local steps from the identity. The term of a juxtaposition `f ⊗ g` of states applies `g`
first and then `f` on its reference output (`termOf_tensor_state`), so the steps build the right part of a
juxtaposition first and then the left part at the left end of the word; a step never passes the reference through a
completed part. The steps (`treeStepCount`): one per coupon of a state, one per layer `1_l ⊗ X ⊗ 1_r` of a composite,
and one check per juxtaposition, when its left part is complete, which reads the label of the juxtaposition.

Before the `j`-th step the state is the partial tree `treePart e j` with its labels read from those of the tree: the
identity before the first step; the partial tree of the state of a composite while that state is being built; the
juxtaposition of an identity with the partial tree of the right part before its last step, and of the partial tree
of the left part with the right part afterwards, the juxtaposition carrying the product of the top labels
of its parts until its check.

The `j`-th step is a move (`treeMove e j`): a map `X` on the window between the words `l` and `r`, at labels read from
those of the tree, under conditions on the labels. A coupon is its own move; a layer `1_l ⊗ X ⊗ 1_r` after a state `s`
moves `X` between `l` and `r` under the label rules of the layer and of the composite; a move of the right part of a
juxtaposition passes the input of the left part, a move of the left part keeps the output of the right part on its
right; a check moves the identity of the empty word at the left end under the label rule of the juxtaposition.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.States
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L)

/-- **The number of local steps of an expression**: a step per coupon and per reader, a step per composite after the
steps of its first map, and a check per juxtaposition after the steps of its parts. -/
def treeStepCount : ∀ {u v : List (Fin R.letters)}, Expr R.signature u v → ℕ
  | _, _, .coupon _ => 1
  | _, _, .id _ => 0
  | _, _, .read _ => 1
  | _, _, .comp s _ => treeStepCount s + 1
  | _, _, .tensor f g => treeStepCount g + treeStepCount f + 1

/-- **A partial tree** on the input `u` with labels read from `Le`: an expression with its labels. -/
structure TreePart (u : List (Fin R.letters)) (Le : Type) where
  w : List (Fin R.letters)
  P : Expr R.signature u w
  lab : Le → Expr.Labels R.Perms R.readerCount P

/-- **The partial tree before the `j`-th step**: the identity before the first step of a coupon or a reader; the
partial tree of the first map of a composite until its layer; the juxtaposition of the identity on the input of the
left part with the partial tree of the right part, then of the partial tree of the left part with the right part,
carrying the product of the top labels of its parts until its check. -/
def treePart : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), ℕ →
    R.TreePart u (Expr.Labels R.Perms R.readerCount e)
  | _, _, .coupon k, j => if j = 0 then ⟨_, .id _, fun _ => (1 : R.Perms)⟩ else ⟨_, .coupon k, id⟩
  | _, _, .id w, _ => ⟨w, .id w, id⟩
  | _, _, .read a, j => if j = 0 then ⟨_, .id _, fun _ => (1 : R.Perms)⟩ else ⟨_, .read a, id⟩
  | _, _, .comp s L, j =>
      if j ≤ R.treeStepCount s then ⟨(treePart s j).w, (treePart s j).P, fun ℓ => (treePart s j).lab ℓ.2.1⟩
      else ⟨_, .comp s L, id⟩
  | _, _, .tensor (u := uf) f g, j =>
      if j < R.treeStepCount g then
        ⟨_, .tensor (.id uf) (treePart g j).P, fun ℓ =>
          (R.topLabel (treePart g j).P ((treePart g j).lab ℓ.2.2), (1 : R.Perms), (treePart g j).lab ℓ.2.2)⟩
      else if j ≤ R.treeStepCount g + R.treeStepCount f then
        ⟨_, .tensor (treePart f (j - R.treeStepCount g)).P g, fun ℓ =>
          (R.topLabel (treePart f (j - R.treeStepCount g)).P ((treePart f (j - R.treeStepCount g)).lab ℓ.2.1) *
              R.topLabel g ℓ.2.2, (treePart f (j - R.treeStepCount g)).lab ℓ.2.1, ℓ.2.2)⟩
      else ⟨_, .tensor f g, id⟩

/-- **After its steps an expression is its own partial tree.** -/
theorem treePart_count : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v),
    R.treePart e (R.treeStepCount e) = ⟨v, e, id⟩
  | _, _, .coupon _ => rfl
  | _, _, .id _ => rfl
  | _, _, .read _ => rfl
  | _, _, .comp s L => by
    simp only [treePart, treeStepCount, show ¬ (treeStepCount R s + 1 ≤ treeStepCount R s) by omega, ↓reduceIte]
  | _, _, .tensor f g => by
    simp only [treePart, treeStepCount,
      show ¬ (treeStepCount R g + treeStepCount R f + 1 < treeStepCount R g) by omega,
      show ¬ (treeStepCount R g + treeStepCount R f + 1 ≤ treeStepCount R g + treeStepCount R f) by omega,
      ↓reduceIte]

/-- **A move on a word**: the map `X` on the window between the words `l` and `r`, at labels read from `Le`, under
conditions on the labels. -/
structure TreeMove (Le : Type) where
  l : List (Fin R.letters)
  r : List (Fin R.letters)
  x : List (Fin R.letters)
  y : List (Fin R.letters)
  X : Expr R.signature x y
  labX : Le → Expr.Labels R.Perms R.readerCount X
  cond : Le → Prop

variable {R}

/-- A move with its labels read through a map of labels. -/
def TreeMove.relabel {Le Le' : Type} (m : R.TreeMove Le) (f : Le' → Le) : R.TreeMove Le' :=
  ⟨m.l, m.r, m.x, m.y, m.X, fun ℓ => m.labX (f ℓ), fun ℓ => m.cond (f ℓ)⟩

/-- A move after the word `a` on its left. -/
def TreeMove.after {Le : Type} (m : R.TreeMove Le) (a : List (Fin R.letters)) : R.TreeMove Le :=
  ⟨a ++ m.l, m.r, m.x, m.y, m.X, m.labX, m.cond⟩

/-- A move before the word `b` on its right. -/
def TreeMove.before {Le : Type} (m : R.TreeMove Le) (b : List (Fin R.letters)) : R.TreeMove Le :=
  ⟨m.l, m.r ++ b, m.x, m.y, m.X, m.labX, m.cond⟩

variable (R)

/-- **The move of a layer**, at the label of the composite, the top label of the state before it and the labels of
the layer: for a layer `1_l ⊗ X ⊗ 1_r`, the map `X` between `l` and `r` under the label rules of the layer and of the
composite (the label of the composite is the product of the labels of the layer and of the state); otherwise the
identity of the empty word, under no condition. -/
def layerMoveCore : ∀ {v' v : List (Fin R.letters)} (L : Expr R.signature v' v),
    R.TreeMove (R.Perms × R.Perms × Expr.Labels R.Perms R.readerCount L)
  | _, _, .tensor (.tensor (.id l) X) (.id r) =>
      ⟨l, r, _, _, X, fun p => p.2.2.2.1.2.2, fun p => R.StepOk X p.2.2 ∧ p.2.2.1 * p.2.1 = p.1⟩
  | _, v, _ => ⟨[], v, [], [], .id [], fun _ => (1 : R.Perms), fun _ => True⟩

/-- **The move of a layer after a state**, at the labels of the composite. -/
def layerMove {u v' v : List (Fin R.letters)} (s : Expr R.signature u v') (L : Expr R.signature v' v) :
    R.TreeMove (Expr.Labels R.Perms R.readerCount (.comp s L)) :=
  (R.layerMoveCore L).relabel fun ℓ => (ℓ.1, R.topLabel s ℓ.2.1, ℓ.2.2)

/-- **The `j`-th step of an expression as a move**: a coupon or a reader is its own move; a step of the first map of
a composite, then the layer; a step of the right part of a juxtaposition after the input of the left part, a step of
the left part before the output of the right part, then the check of the juxtaposition at the left end. -/
def treeMove : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), ℕ →
    R.TreeMove (Expr.Labels R.Perms R.readerCount e)
  | _, _, .coupon k, _ => ⟨[], [], _, _, .coupon k, id, fun _ => True⟩
  | _, _, .id w, _ => ⟨[], w, [], [], .id [], fun _ => (1 : R.Perms), fun _ => True⟩
  | _, _, .read a, _ => ⟨[], [], _, _, .read a, id, fun _ => True⟩
  | _, _, .comp s L, j =>
      if j < R.treeStepCount s then (treeMove s j).relabel fun ℓ => ℓ.2.1 else R.layerMove s L
  | _, _, .tensor (u := uf) (v := vf) (v' := vg) f g, j =>
      if j < R.treeStepCount g then ((treeMove g j).relabel fun ℓ => ℓ.2.2).after uf
      else if j < R.treeStepCount g + R.treeStepCount f then
        ((treeMove f (j - R.treeStepCount g)).relabel fun ℓ => ℓ.2.1).before vg
      else ⟨[], vf ++ vg, [], [], .id [], fun _ => (1 : R.Perms), fun ℓ =>
        R.topLabel f ℓ.2.1 * R.topLabel g ℓ.2.2 = ℓ.1⟩


/-! ### States cast along words -/

section Cast

variable {R}

/-- **A state on a word, cast along an equality of words.** -/
def castState {w w' : List (Fin R.letters)} (h : w = w') (v : R.Reg × WordIdx R.letterDim w → L.K) :
    R.Reg × WordIdx R.letterDim w' → L.K :=
  h ▸ v

/-- A cast state vanishes exactly when the state vanishes. -/
theorem castState_eq_zero_iff {w w' : List (Fin R.letters)} (h : w = w')
    (v : R.Reg × WordIdx R.letterDim w → L.K) : castState h v = 0 ↔ v = 0 := by
  subst h
  rfl

/-- A cast of a word after a letter is a cast of the rest. -/
theorem castState_cons {w w' : List (Fin R.letters)} (a : Fin R.letters) (h : a :: w = a :: w')
    (v : R.Reg × WordIdx R.letterDim (a :: w) → L.K) (ρ : R.Reg) (ia : Fin (R.letterDim a))
    (i : WordIdx R.letterDim w') :
    castState h v (ρ, (ia, i)) = castState (List.cons.inj h).2 (fun p => v (p.1, (ia, p.2))) (ρ, i) := by
  have h' : w = w' := (List.cons.inj h).2
  subst h'
  rfl

/-- **A state cast to the word with an empty right part** reads the state at the left index. -/
theorem castState_append_nil : ∀ (A : List (Fin R.letters)) (h : A = A ++ [])
    (v : R.Reg × WordIdx R.letterDim A → L.K) (ρ : R.Reg) (a : WordIdx R.letterDim A),
    castState h v (ρ, (appendEquiv R.letterDim A []).symm (a, ())) = v (ρ, a)
  | [], _, _, _, _ => rfl
  | c :: A, h, v, ρ, (ia, a) => by
    rw [show (appendEquiv R.letterDim (c :: A) []).symm ((ia, a), ()) =
      (ia, (appendEquiv R.letterDim A []).symm (a, ())) from rfl, castState_cons c h v ρ ia]
    exact castState_append_nil A _ (fun p => v (p.1, (ia, p.2))) ρ a

/-- **A state cast along the associativity of words** reads the state at the reassociated index. -/
theorem castState_append_assoc : ∀ (A r b : List (Fin R.letters)) (h : (A ++ r) ++ b = A ++ (r ++ b))
    (v : R.Reg × WordIdx R.letterDim ((A ++ r) ++ b) → L.K) (ρ : R.Reg) (a : WordIdx R.letterDim A)
    (j : WordIdx R.letterDim r) (k : WordIdx R.letterDim b),
    castState h v (ρ, (appendEquiv R.letterDim A (r ++ b)).symm (a, (appendEquiv R.letterDim r b).symm (j, k))) =
      v (ρ, (appendEquiv R.letterDim (A ++ r) b).symm ((appendEquiv R.letterDim A r).symm (a, j), k))
  | [], _, _, _, _, _, _, _, _ => rfl
  | c :: A, r, b, h, v, ρ, (ia, a), j, k => by
    rw [show (appendEquiv R.letterDim (c :: A) (r ++ b)).symm ((ia, a), (appendEquiv R.letterDim r b).symm (j, k)) =
      (ia, (appendEquiv R.letterDim A (r ++ b)).symm (a, (appendEquiv R.letterDim r b).symm (j, k))) from rfl,
      castState_cons c h v ρ ia]
    exact castState_append_assoc A r b _ (fun p => v (p.1, (ia, p.2))) ρ a j k

/-- **The slice of a state along the last part of its word.** -/
def sliceLast {W b : List (Fin R.letters)} (k : WordIdx R.letterDim b)
    (v : R.Reg × WordIdx R.letterDim (W ++ b) → L.K) : R.Reg × WordIdx R.letterDim W → L.K :=
  fun p => v (p.1, (appendEquiv R.letterDim W b).symm (p.2, k))

/-- **A state on a word with a right part is zero exactly when its slices along the right part are.** -/
theorem eq_zero_iff_sliceLast {W b : List (Fin R.letters)} (v : R.Reg × WordIdx R.letterDim (W ++ b) → L.K) :
    v = 0 ↔ ∀ k, sliceLast k v = 0 := by
  constructor
  · rintro rfl k
    rfl
  · intro h
    funext ⟨ρ, i⟩
    obtain ⟨⟨a, k⟩, rfl⟩ := (appendEquiv R.letterDim W b).symm.surjective i
    exact congrFun (h k) (ρ, a)

end Cast

/-! ### Passed states and moves -/

section Passed

variable (laws : R.Laws)

/-- **Passing the empty word** leaves the state: the passed state reads the state at the index of the window and
of the right part. -/
theorem passedState_nil_left (x r : List (Fin R.letters)) (v : R.Reg × WordIdx R.letterDim (([] ++ x) ++ r) → L.K)
    (p : WordIdx R.letterDim [] × (R.Reg × WordIdx R.letterDim x) × WordIdx R.letterDim r) :
    R.passedState laws [] x r v p =
      L.complexEmbedding (v (p.2.1.1, (appendEquiv R.letterDim x r).symm (p.2.1.2, p.2.2))) := by
  obtain ⟨⟨⟩, ⟨ρ, y⟩, z⟩ := p
  simp [passedState, passFirst, wordPassage, RefPassage.trivial, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rfl

/-- **The passed state with a longer right part, at a split index of the right part**, is the passed state of the
slice. -/
theorem passedState_sliceLast {W l x r b : List (Fin R.letters)} (hw : W = (l ++ x) ++ r)
    (hw' : W ++ b = (l ++ x) ++ (r ++ b)) (v : R.Reg × WordIdx R.letterDim (W ++ b) → L.K)
    (yl : WordIdx R.letterDim l) (q : R.Reg × WordIdx R.letterDim x) (j : WordIdx R.letterDim r)
    (k : WordIdx R.letterDim b) :
    R.passedState laws l x (r ++ b) (castState hw' v) (yl, q, (appendEquiv R.letterDim r b).symm (j, k)) =
      R.passedState laws l x r (castState hw (sliceLast k v)) (yl, q, j) := by
  subst hw
  unfold passedState
  congr 2
  funext q'
  rw [castState_append_assoc (l ++ x) r b hw' v]
  rfl

/-- **A move with a longer right part kills a state exactly when it kills every slice.** -/
theorem growOp_mulVec_sliceLast {W l x y r b : List (Fin R.letters)} (hw : W = (l ++ x) ++ r)
    (hw' : W ++ b = (l ++ x) ++ (r ++ b))
    (X : Matrix (R.Reg × WordIdx R.letterDim y) (R.Reg × WordIdx R.letterDim x) L.K)
    (v : R.Reg × WordIdx R.letterDim (W ++ b) → L.K) :
    R.growOp laws l (r ++ b) X *ᵥ castState hw' v = 0 ↔
      ∀ k, R.growOp laws l r X *ᵥ castState hw (sliceLast k v) = 0 := by
  simp only [R.growOp_mulVec_eq_zero_iff laws]
  constructor
  · intro h k
    funext ⟨yl, q, j⟩
    have := congrFun h (yl, q, (appendEquiv R.letterDim r b).symm (j, k))
    simpa only [midApply, R.passedState_sliceLast laws hw hw', Pi.zero_apply] using this
  · intro h
    funext ⟨yl, q, z⟩
    obtain ⟨⟨j, k⟩, rfl⟩ := (appendEquiv R.letterDim r b).symm.surjective z
    have := congrFun (h k) (yl, q, j)
    simpa only [midApply, R.passedState_sliceLast laws hw hw', Pi.zero_apply] using this

/-- **A move with empty left and right parts kills a state exactly when its map does.** -/
theorem growOp_nil_nil_mulVec {x y : List (Fin R.letters)} (hw : x = ([] ++ x) ++ [])
    (X : Matrix (R.Reg × WordIdx R.letterDim y) (R.Reg × WordIdx R.letterDim x) L.K)
    (v : R.Reg × WordIdx R.letterDim x → L.K) :
    R.growOp laws [] [] X *ᵥ castState hw v = 0 ↔ X *ᵥ v = 0 := by
  rw [R.growOp_mulVec_eq_zero_iff laws]
  have key : ∀ p : WordIdx R.letterDim [] × (R.Reg × WordIdx R.letterDim y) × WordIdx R.letterDim [],
      midApply (X.map L.complexEmbedding) (R.passedState laws [] x [] (castState hw v)) p =
        L.complexEmbedding ((X *ᵥ v) p.2.1) := by
    rintro ⟨⟨⟩, q, ⟨⟩⟩
    simp only [midApply, R.passedState_nil_left laws, castState_append_nil x hw v, Matrix.map_apply, Matrix.mulVec,
      dotProduct, map_sum, map_mul]
  constructor
  · intro h
    funext q
    have e := key ((), q, ())
    rw [h] at e
    exact (map_eq_zero L.complexEmbedding).mp e.symm
  · intro h
    funext p
    rw [key p, h]
    simp

/-- **The identity of the empty word at the left end kills exactly the zero state.** -/
theorem growOp_nil_one_mulVec (r : List (Fin R.letters)) (v : R.Reg × WordIdx R.letterDim r → L.K) :
    R.growOp laws [] r (1 : Matrix (R.Reg × WordIdx R.letterDim []) (R.Reg × WordIdx R.letterDim []) L.K) *ᵥ v = 0 ↔
      v = 0 := by
  rw [R.growOp_mulVec_eq_zero_iff laws, ← R.passedState_eq_zero_iff laws [] [] r v]
  constructor
  · intro h
    funext p
    have := congrFun h p
    simpa [midApply, Matrix.one_apply, Fintype.sum_prod_type] using this
  · intro h
    rw [h]
    funext p
    simp [midApply]

end Passed


/-! ### Juxtapositions of states -/

section Tensor

variable (laws : R.Laws)

/-- **The slice of a juxtaposition of states along the right part** is the left state applied to the slice of the
right state, when the label of the juxtaposition is the product of the top labels. -/
theorem sliceLast_termX_tensor {wF vg : List (Fin R.letters)} (F : Expr R.signature [] wF)
    (g : Expr R.signature [] vg) (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor F g))
    (hℓ : R.topLabel F ℓ.2.1 * R.topLabel g ℓ.2.2 = ℓ.1) (x : R.Reg × WordIdx R.letterDim [] → L.K)
    (k : WordIdx R.letterDim vg) :
    sliceLast k (R.termX laws (Expr.tensor F g) ℓ *ᵥ x) =
      R.termX laws F ℓ.2.1 *ᵥ fun p => (R.termX laws g ℓ.2.2 *ᵥ x) (p.1, k) := by
  rw [R.atUnit_term_tensor laws, ite_eq_left hℓ]
  have hP : wordPassage (R.refPassage laws) ([] : List (Fin R.letters)) = RefPassage.trivial R.Reg L.K := rfl
  rw [hP, R.loopMap_trivial]
  funext ⟨ρ, a⟩
  simp only [sliceLast, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.refl_apply, Equiv.apply_symm_apply, Matrix.mul_apply, extendRight, Matrix.of_apply, Fintype.sum_prod_type,
    Finset.sum_mul, Finset.mul_sum, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  simp [Finset.sum_ite_eq, appendEquiv, Equiv.punitProd, mul_assoc]
  rw [Finset.sum_comm]

/-- **The juxtaposition of the identity of the empty word with a state** is the state. -/
theorem termX_tensor_id_mulVec {w : List (Fin R.letters)} (G : Expr R.signature [] w)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor (Expr.id (S := R.signature) []) G))
    (h1 : ℓ.2.1 = 1) (h0 : R.topLabel G ℓ.2.2 = ℓ.1) (x : R.Reg × WordIdx R.letterDim [] → L.K) :
    R.termX laws (Expr.tensor (Expr.id []) G) ℓ *ᵥ x = R.termX laws G ℓ.2.2 *ᵥ x := by
  have hℓ : R.topLabel (Expr.id (S := R.signature) []) ℓ.2.1 * R.topLabel G ℓ.2.2 = ℓ.1 := by
    change ℓ.2.1 * _ = _
    rw [h1, one_mul, h0]
  funext ⟨ρ, k⟩
  have e := congrFun (R.sliceLast_termX_tensor laws (Expr.id []) G ℓ hℓ x k) (ρ, ())
  rw [R.atUnit_term_id laws, h1, ite_eq_left rfl, Matrix.one_mulVec] at e
  exact e

end Tensor


/-! ### A step kills what its move kills -/

section Kill

variable (laws : R.Laws)

variable {R} in
/-- A partial tree with its labels read through a map of labels. -/
def TreePart.relabel {u : List (Fin R.letters)} {Le Le' : Type} (T : R.TreePart u Le) (f : Le' → Le) :
    R.TreePart u Le' :=
  ⟨T.w, T.P, fun ℓ => T.lab (f ℓ)⟩

variable {R} in
/-- The juxtaposition of the identity of the empty word with a partial tree on the empty input. -/
def TreePart.idLeft {Le Le' : Type} (T : R.TreePart [] Le') (f : Le → Le') : R.TreePart ([] ++ []) Le :=
  ⟨[] ++ T.w, .tensor (.id []) T.P, fun ℓ => (R.topLabel T.P (T.lab (f ℓ)), (1 : R.Perms), T.lab (f ℓ))⟩

variable {R} in
/-- The juxtaposition of a partial tree on the empty input with a state on its right, carrying the product of the top
labels. -/
def TreePart.tensorRight {Le Le' : Type} {vg : List (Fin R.letters)} (T : R.TreePart [] Le')
    (g : Expr R.signature [] vg) (f : Le → Le') (hg : Le → Expr.Labels R.Perms R.readerCount g) :
    R.TreePart ([] ++ []) Le :=
  ⟨T.w ++ vg, .tensor T.P g, fun ℓ => (R.topLabel T.P (T.lab (f ℓ)) * R.topLabel g (hg ℓ), T.lab (f ℓ), hg ℓ)⟩

/-- **A step kills what its move kills**: the word of the partial tree before the step is the window of the move,
and the state after the step vanishes exactly when the move, under its conditions, kills the state before it. -/
def StepKillAt {u : List (Fin R.letters)} {Le : Type} (T T' : R.TreePart u Le) (m : R.TreeMove Le) : Prop :=
  ∃ hw : T.w = (m.l ++ m.x) ++ m.r, ∀ (ℓ : Le) (x : R.Reg × WordIdx R.letterDim u → L.K),
    R.termX laws T'.P (T'.lab ℓ) *ᵥ x = 0 ↔
      (m.cond ℓ → R.growOp laws m.l m.r (R.termX laws m.X (m.labX ℓ)) *ᵥ
        castState hw (R.termX laws T.P (T.lab ℓ) *ᵥ x) = 0)

variable {R laws}

/-- Killing at a step is preserved by relabelling. -/
theorem StepKillAt.relabel {u : List (Fin R.letters)} {Le Le' : Type} {T T' : R.TreePart u Le}
    {m : R.TreeMove Le} (h : R.StepKillAt laws T T' m) (f : Le' → Le) :
    R.StepKillAt laws (T.relabel f) (T'.relabel f) (m.relabel f) := by
  obtain ⟨hw, H⟩ := h
  exact ⟨hw, fun ℓ x => H (f ℓ) x⟩

/-- Killing at a step is preserved by placing an identity on the left. -/
theorem StepKillAt.idLeft {Le Le' : Type} {T T' : R.TreePart [] Le'} {m : R.TreeMove Le'}
    (h : R.StepKillAt laws T T' m) (f : Le → Le') :
    R.StepKillAt laws (T.idLeft f) (T'.idLeft f) ((m.relabel f).after []) := by
  obtain ⟨hw, H⟩ := h
  refine ⟨hw, fun ℓ x => ?_⟩
  have e1 := R.termX_tensor_id_mulVec laws T.P ((T.idLeft f).lab ℓ) rfl rfl x
  have e2 := R.termX_tensor_id_mulVec laws T'.P ((T'.idLeft f).lab ℓ) rfl rfl x
  change R.termX laws (Expr.tensor (Expr.id []) T'.P) ((T'.idLeft f).lab ℓ) *ᵥ x = 0 ↔
    (m.cond (f ℓ) → R.growOp laws m.l m.r (R.termX laws m.X (m.labX (f ℓ))) *ᵥ
      castState hw (R.termX laws (Expr.tensor (Expr.id []) T.P) ((T.idLeft f).lab ℓ) *ᵥ x) = 0)
  rw [e1, e2]
  exact H (f ℓ) x

/-- Killing at a step is preserved by tensoring on the right. -/
theorem StepKillAt.tensorRight {Le Le' : Type} {vg : List (Fin R.letters)} {T T' : R.TreePart [] Le'}
    {m : R.TreeMove Le'} (h : R.StepKillAt laws T T' m) (g : Expr R.signature [] vg) (f : Le → Le')
    (hg : Le → Expr.Labels R.Perms R.readerCount g) :
    R.StepKillAt laws (T.tensorRight g f hg) (T'.tensorRight g f hg) ((m.relabel f).before vg) := by
  obtain ⟨hw, H⟩ := h
  have hw' : T.w ++ vg = (m.l ++ m.x) ++ (m.r ++ vg) := by rw [hw, List.append_assoc]
  refine ⟨hw', fun ℓ x => ?_⟩
  have e : ∀ (T₀ : R.TreePart [] Le') (k : WordIdx R.letterDim vg),
      sliceLast k (R.termX laws (Expr.tensor T₀.P g) ((T₀.tensorRight g f hg).lab ℓ) *ᵥ x) =
        R.termX laws T₀.P (T₀.lab (f ℓ)) *ᵥ fun p => (R.termX laws g (hg ℓ) *ᵥ x) (p.1, k) :=
    fun T₀ k => R.sliceLast_termX_tensor laws T₀.P g _ rfl x k
  change R.termX laws (Expr.tensor T'.P g) ((T'.tensorRight g f hg).lab ℓ) *ᵥ x = 0 ↔
    (m.cond (f ℓ) → R.growOp laws m.l (m.r ++ vg) (R.termX laws m.X (m.labX (f ℓ))) *ᵥ
      castState hw' (R.termX laws (Expr.tensor T.P g) ((T.tensorRight g f hg).lab ℓ) *ᵥ x) = 0)
  rw [eq_zero_iff_sliceLast, R.growOp_mulVec_sliceLast laws hw hw']
  simp only [e]
  constructor
  · intro H1 hc k
    exact ((H (f ℓ) _).mp (H1 k)) hc
  · intro H1 k
    exact (H (f ℓ) _).mpr fun hc => H1 hc k

variable (R laws)

/-- **The step of a coupon**: before it the identity on its input, after it the coupon. -/
theorem stepKill_coupon (k : Fin R.signature.coupons) :
    R.StepKillAt laws (R.treePart (Expr.coupon k) 0) (R.treePart (Expr.coupon k) 1)
      (R.treeMove (Expr.coupon k) 0) := by
  refine ⟨(List.append_nil _).symm, fun ℓ x => ?_⟩
  change R.termX laws (Expr.coupon k) ℓ *ᵥ x = 0 ↔
    (True → R.growOp laws [] [] (R.termX laws (Expr.coupon k) ℓ) *ᵥ
      castState (List.append_nil _).symm (R.termX laws (Expr.id (R.signature.input k)) 1 *ᵥ x) = 0)
  rw [R.atUnit_term_id laws, ite_eq_left rfl, Matrix.one_mulVec, R.growOp_nil_nil_mulVec laws]
  exact ⟨fun h _ => h, fun h => h trivial⟩

/-- **The step of a layer after a state**: the composite vanishes exactly when, under the label rules of the layer
and of the composite, the layer kills the state. -/
theorem stepKill_layer {u l r x y : List (Fin R.letters)} (s : Expr R.signature u ((l ++ x) ++ r))
    (X : Expr R.signature x y) :
    R.StepKillAt laws ((R.treePart s (R.treeStepCount s)).relabel fun ℓ => ℓ.2.1)
      ⟨_, Expr.comp s (Expr.tensor (Expr.tensor (Expr.id l) X) (Expr.id r)), id⟩
      (R.layerMove s (Expr.tensor (Expr.tensor (Expr.id l) X) (Expr.id r))) := by
  rw [R.treePart_count s]
  refine ⟨rfl, fun ℓ z => ?_⟩
  change R.termX laws (Expr.comp s (Expr.tensor (Expr.tensor (Expr.id l) X) (Expr.id r))) ℓ *ᵥ z = 0 ↔
    ((R.StepOk X ℓ.2.2 ∧ ℓ.2.2.1 * R.topLabel s ℓ.2.1 = ℓ.1) →
      R.growOp laws l r (R.termX laws X ℓ.2.2.2.1.2.2) *ᵥ (R.termX laws s ℓ.2.1 *ᵥ z) = 0)
  rw [R.atUnit_term_comp laws, R.termX_step laws]
  change (if ℓ.2.2.1 * R.topLabel s ℓ.2.1 = ℓ.1 then
      (if R.StepOk X ℓ.2.2 then R.growOp laws l r (R.termX laws X ℓ.2.2.2.1.2.2) else 0) * R.termX laws s ℓ.2.1
      else 0) *ᵥ z = 0 ↔ _
  by_cases hc : ℓ.2.2.1 * R.topLabel s ℓ.2.1 = ℓ.1
  · by_cases hs : R.StepOk X ℓ.2.2
    · rw [ite_eq_left hc, ite_eq_left hs, ← Matrix.mulVec_mulVec]
      exact ⟨fun h _ => h, fun h => h ⟨hs, hc⟩⟩
    · rw [ite_eq_left hc, ite_eq_right hs, Matrix.zero_mul, Matrix.zero_mulVec]
      exact ⟨fun _ h => absurd h.1 hs, fun _ => rfl⟩
  · rw [ite_eq_right hc, Matrix.zero_mulVec]
    exact ⟨fun _ h => absurd h.2 hc, fun _ => rfl⟩

/-- **The label of a juxtaposition only gates its term**: the term at a label is the term at the product of the top
labels when the label is that product, and zero otherwise. -/
theorem termX_tensor_label {u v u' v' : List (Fin R.letters)} (f : Expr R.signature u v) (g : Expr R.signature u' v')
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor f g)) :
    R.termX laws (Expr.tensor f g) ℓ =
      if R.topLabel f ℓ.2.1 * R.topLabel g ℓ.2.2 = ℓ.1 then
        R.termX laws (Expr.tensor f g) (R.topLabel f ℓ.2.1 * R.topLabel g ℓ.2.2, ℓ.2.1, ℓ.2.2) else 0 := by
  by_cases hc : R.topLabel f ℓ.2.1 * R.topLabel g ℓ.2.2 = ℓ.1
  · rw [ite_eq_left hc]
    congr 1
    exact Prod.ext hc.symm rfl
  · rw [ite_eq_right hc, R.atUnit_term_tensor laws, ite_eq_right hc]

/-- **The check of a juxtaposition**: the juxtaposition with its own label vanishes exactly when, under the label
rule, the juxtaposition with the product of the top labels does. -/
theorem stepKill_check {vf vg : List (Fin R.letters)} (f : Expr R.signature [] vf) (g : Expr R.signature [] vg) :
    R.StepKillAt laws
      (⟨vf ++ vg, Expr.tensor f g, fun ℓ => (R.topLabel f ℓ.2.1 * R.topLabel g ℓ.2.2, ℓ.2.1, ℓ.2.2)⟩ :
        R.TreePart ([] ++ []) (Expr.Labels R.Perms R.readerCount (Expr.tensor f g)))
      ⟨vf ++ vg, Expr.tensor f g, id⟩
      ⟨[], vf ++ vg, [], [], .id [], fun _ => (1 : R.Perms),
        fun ℓ => R.topLabel f ℓ.2.1 * R.topLabel g ℓ.2.2 = ℓ.1⟩ := by
  refine ⟨rfl, fun ℓ x => ?_⟩
  have e1 : R.termX laws (Expr.id (S := R.signature) []) (1 : R.Perms) = 1 := by
    rw [R.atUnit_term_id laws, ite_eq_left rfl]
  simp only [id_eq]
  rw [e1, R.growOp_nil_one_mulVec laws, castState_eq_zero_iff, R.termX_tensor_label laws f g ℓ]
  by_cases hc : R.topLabel f ℓ.2.1 * R.topLabel g ℓ.2.2 = ℓ.1
  · rw [ite_eq_left hc]
    exact ⟨fun h _ => h, fun h => h hc⟩
  · rw [ite_eq_right hc, Matrix.zero_mulVec]
    exact ⟨fun _ h => absurd h hc, fun _ => rfl⟩

end Kill


/-! ### The steps of a flat tree state -/

section Flat

open Bend

variable (laws : R.Laws)

/-- Casting keeps the step count. -/
theorem treeStepCount_cast {u u' v : List (Fin R.letters)} (hu : u = u') (X : Expr R.signature u v) :
    R.treeStepCount (hu ▸ X) = R.treeStepCount X := by
  subst hu
  rfl

/-- A flat tree state has a step. -/
theorem treeStepCount_pos {v : List (Fin R.letters)} {e : Expr R.signature [] v} (he : IsFlatTreeState e) :
    0 < R.treeStepCount e := by
  cases he with
  | state k h => rw [R.treeStepCount_cast h (Expr.coupon k)]; exact Nat.one_pos
  | insert s k h _ => exact Nat.succ_pos _
  | read s _ => exact Nat.succ_pos _
  | juxtapose s s' _ _ => exact Nat.succ_pos _

/-- Within the steps of `s`, the part of `s ∘ L` is the part of `s` relabelled. -/
theorem treePart_comp_of_le {u v' v : List (Fin R.letters)} (s : Expr R.signature u v') (L : Expr R.signature v' v)
    {j : ℕ} (h : j ≤ R.treeStepCount s) :
    R.treePart (Expr.comp s L) j = (R.treePart s j).relabel fun ℓ => ℓ.2.1 := by
  simp only [treePart, h, ↓reduceIte]
  rfl

/-- Within the steps of `g`, the part of `f ⊗ g` is that of `g` with an identity on the left. -/
theorem treePart_tensor_of_lt {vf vg : List (Fin R.letters)} (f : Expr R.signature [] vf)
    (g : Expr R.signature [] vg) {j : ℕ} (h : j < R.treeStepCount g) :
    R.treePart (Expr.tensor f g) j = (R.treePart g j).idLeft fun ℓ => ℓ.2.2 := by
  simp only [treePart, h, ↓reduceIte]
  rfl

/-- Within the steps of `f`, the part of `f ⊗ g` is that of `f` tensored with `g`. -/
theorem treePart_tensor_of_le {vf vg : List (Fin R.letters)} (f : Expr R.signature [] vf)
    (g : Expr R.signature [] vg) {j : ℕ} (h1 : R.treeStepCount g ≤ j)
    (h2 : j ≤ R.treeStepCount g + R.treeStepCount f) :
    R.treePart (Expr.tensor f g) j =
      (R.treePart f (j - R.treeStepCount g)).tensorRight g (fun ℓ => ℓ.2.1) fun ℓ => ℓ.2.2 := by
  simp only [treePart, show ¬ j < R.treeStepCount g by omega, h2, ↓reduceIte]
  rfl

/-- After its steps, the part of a composite is the whole composite. -/
theorem treePart_comp_succ {u v' v : List (Fin R.letters)} (s : Expr R.signature u v') (L : Expr R.signature v' v) :
    R.treePart (Expr.comp s L) (R.treeStepCount s + 1) = ⟨v, Expr.comp s L, id⟩ :=
  R.treePart_count (Expr.comp s L)

/-- After its steps, the part of a tensor product is the whole tensor product. -/
theorem treePart_tensor_succ {vf vg : List (Fin R.letters)} (f : Expr R.signature [] vf)
    (g : Expr R.signature [] vg) :
    R.treePart (Expr.tensor f g) (R.treeStepCount g + R.treeStepCount f + 1) = ⟨vf ++ vg, Expr.tensor f g, id⟩ :=
  R.treePart_count (Expr.tensor f g)

/-- Within the steps of `s`, the move of `s ∘ L` is the move of `s` relabelled. -/
theorem treeMove_comp_of_lt {u v' v : List (Fin R.letters)} (s : Expr R.signature u v') (L : Expr R.signature v' v)
    {j : ℕ} (h : j < R.treeStepCount s) :
    R.treeMove (Expr.comp s L) j = (R.treeMove s j).relabel fun ℓ => ℓ.2.1 := by
  simp only [treeMove, h, ↓reduceIte]

/-- At the step count of `s`, the move of `s ∘ L` is the layer move. -/
theorem treeMove_comp_count {u v' v : List (Fin R.letters)} (s : Expr R.signature u v') (L : Expr R.signature v' v) :
    R.treeMove (Expr.comp s L) (R.treeStepCount s) = R.layerMove s L := by
  simp only [treeMove, lt_irrefl, ↓reduceIte]

/-- Within the steps of `g`, the move of `f ⊗ g` is that of `g` relabelled. -/
theorem treeMove_tensor_of_lt {vf vg : List (Fin R.letters)} (f : Expr R.signature [] vf)
    (g : Expr R.signature [] vg) {j : ℕ} (h : j < R.treeStepCount g) :
    R.treeMove (Expr.tensor f g) j = ((R.treeMove g j).relabel fun ℓ => ℓ.2.2).after [] := by
  simp only [treeMove, h, ↓reduceIte]

/-- Within the steps of `f`, the move of `f ⊗ g` is that of `f` relabelled before `g`. -/
theorem treeMove_tensor_of_le {vf vg : List (Fin R.letters)} (f : Expr R.signature [] vf)
    (g : Expr R.signature [] vg) {j : ℕ} (h1 : R.treeStepCount g ≤ j)
    (h2 : j < R.treeStepCount g + R.treeStepCount f) :
    R.treeMove (Expr.tensor f g) j = ((R.treeMove f (j - R.treeStepCount g)).relabel fun ℓ => ℓ.2.1).before vg := by
  simp only [treeMove, show ¬ j < R.treeStepCount g by omega, h2, ↓reduceIte]

/-- At the final step, the move of `f ⊗ g` checks the product of the top labels. -/
theorem treeMove_tensor_check {vf vg : List (Fin R.letters)} (f : Expr R.signature [] vf)
    (g : Expr R.signature [] vg) :
    R.treeMove (Expr.tensor f g) (R.treeStepCount g + R.treeStepCount f) =
      ⟨[], vf ++ vg, [], [], .id [], fun _ => (1 : R.Perms),
        fun ℓ => R.topLabel f ℓ.2.1 * R.topLabel g ℓ.2.2 = ℓ.1⟩ := by
  simp only [treeMove, show ¬ R.treeStepCount g + R.treeStepCount f < R.treeStepCount g by omega, lt_irrefl,
    ↓reduceIte]

/-- **The partial tree before the first step of a flat tree state is the identity**: it kills only the zero state. -/
theorem treePart_zero_mulVec_eq_zero_iff : ∀ {v : List (Fin R.letters)} {e : Expr R.signature [] v},
    IsFlatTreeState e → ∀ (ℓ : Expr.Labels R.Perms R.readerCount e) (y : R.Reg × WordIdx R.letterDim [] → L.K),
      R.termX laws (R.treePart e 0).P ((R.treePart e 0).lab ℓ) *ᵥ y = 0 ↔ y = 0 := by
  intro v e he
  induction he with
  | state k h =>
    have key : ∀ {u' : List (Fin R.letters)} (hu : R.signature.input k = u')
        (ℓ : Expr.Labels R.Perms R.readerCount (hu ▸ Expr.coupon k : Expr R.signature u' (R.signature.output k)))
        (y : R.Reg × WordIdx R.letterDim u' → L.K),
        R.termX laws (R.treePart (hu ▸ Expr.coupon k) 0).P ((R.treePart (hu ▸ Expr.coupon k) 0).lab ℓ) *ᵥ y = 0 ↔
          y = 0 := by
      intro u' hu ℓ y
      subst hu
      change R.termX laws (Expr.id _) 1 *ᵥ y = 0 ↔ y = 0
      rw [R.atUnit_term_id laws, ite_eq_left rfl, Matrix.one_mulVec]
    exact key h
  | insert s k h _ ih =>
    intro ℓ y
    rw [R.treePart_comp_of_le s _ (Nat.zero_le _)]
    exact ih ℓ.2.1 y
  | read s _ ih =>
    intro ℓ y
    rw [R.treePart_comp_of_le s _ (Nat.zero_le _)]
    exact ih ℓ.2.1 y
  | juxtapose s s' _ hs' _ ih' =>
    intro ℓ y
    rw [R.treePart_tensor_of_lt s s' (R.treeStepCount_pos hs')]
    have e := R.termX_tensor_id_mulVec laws (R.treePart s' 0).P
      (((R.treePart s' 0).idLeft fun ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor s s') => ℓ.2.2).lab ℓ)
      rfl rfl y
    exact (Iff.of_eq (congrArg (· = 0) e)).trans (ih' ℓ.2.2 y)

/-- **The steps of an expression kill what their moves kill.** -/
def StepKill {u v : List (Fin R.letters)} (e : Expr R.signature u v) (j : ℕ) : Prop :=
  R.StepKillAt laws (R.treePart e j) (R.treePart e (j + 1)) (R.treeMove e j)

/-- Killing at a step is preserved by casting. -/
theorem stepKill_cast {u u' v : List (Fin R.letters)} (hu : u = u') (X : Expr R.signature u v) (j : ℕ)
    (h : R.StepKill laws X j) : R.StepKill laws (hu ▸ X) j := by
  subst hu
  exact h

/-- **The last step of the right part of a juxtaposition**: after it the left part starts from the identity. -/
theorem stepKill_junction {vf vg : List (Fin R.letters)} (f : Expr R.signature [] vf) (g : Expr R.signature [] vg)
    (hf : IsFlatTreeState f) {j : ℕ} (hj : j + 1 = R.treeStepCount g) (H : R.StepKill laws g j) :
    R.StepKillAt laws ((R.treePart g j).idLeft fun ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor f g) => ℓ.2.2)
      ((R.treePart f 0).tensorRight g (fun ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor f g) => ℓ.2.1)
        fun ℓ => ℓ.2.2)
      (((R.treeMove g j).relabel fun ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor f g) => ℓ.2.2).after []) := by
  obtain ⟨hw, H'⟩ := H
  rw [hj, R.treePart_count] at H'
  refine ⟨hw, fun ℓ x => ?_⟩
  have e1 := R.termX_tensor_id_mulVec laws (R.treePart g j).P
    (R.topLabel (R.treePart g j).P ((R.treePart g j).lab ℓ.2.2), (1 : R.Perms), (R.treePart g j).lab ℓ.2.2) rfl rfl x
  have e2 : ∀ k, sliceLast k (R.termX laws (Expr.tensor (R.treePart f 0).P g)
      (R.topLabel (R.treePart f 0).P ((R.treePart f 0).lab ℓ.2.1) * R.topLabel g ℓ.2.2,
        (R.treePart f 0).lab ℓ.2.1, ℓ.2.2) *ᵥ x) =
      R.termX laws (R.treePart f 0).P ((R.treePart f 0).lab ℓ.2.1) *ᵥ
        fun p => (R.termX laws g ℓ.2.2 *ᵥ x) (p.1, k) :=
    fun k => R.sliceLast_termX_tensor laws (R.treePart f 0).P g
      (R.topLabel (R.treePart f 0).P ((R.treePart f 0).lab ℓ.2.1) * R.topLabel g ℓ.2.2,
        (R.treePart f 0).lab ℓ.2.1, ℓ.2.2) rfl x k
  show R.termX laws (Expr.tensor (R.treePart f 0).P g)
      (R.topLabel (R.treePart f 0).P ((R.treePart f 0).lab ℓ.2.1) * R.topLabel g ℓ.2.2,
        (R.treePart f 0).lab ℓ.2.1, ℓ.2.2) *ᵥ x = 0 ↔
    ((R.treeMove g j).cond ℓ.2.2 → R.growOp laws (R.treeMove g j).l (R.treeMove g j).r
      (R.termX laws (R.treeMove g j).X ((R.treeMove g j).labX ℓ.2.2)) *ᵥ
        castState hw (R.termX laws (Expr.tensor (Expr.id []) (R.treePart g j).P)
          (R.topLabel (R.treePart g j).P ((R.treePart g j).lab ℓ.2.2), (1 : R.Perms), (R.treePart g j).lab ℓ.2.2) *ᵥ
            x) = 0)
  rw [e1, ← H' ℓ.2.2 x, eq_zero_iff_sliceLast]
  simp only [e2, R.treePart_zero_mulVec_eq_zero_iff laws hf]
  exact (eq_zero_iff_sliceLast (W := []) (R.termX laws g ℓ.2.2 *ᵥ x)).symm

/-- **Every step of a flat tree state kills what its move kills** (Lemmas 12.7 and 12.8 and Theorem 15.20): a coupon, a
layer
after a state, a step of the right part of a juxtaposition after the input of the left part, a step of the left part
before the output of the right part, and the check of the juxtaposition. -/
theorem stepKill_of_flat : ∀ {v : List (Fin R.letters)} {e : Expr R.signature [] v}, IsFlatTreeState e →
    ∀ j < R.treeStepCount e, R.StepKill laws e j := by
  intro v e he
  induction he with
  | state k h =>
    intro j hj
    rw [R.treeStepCount_cast h] at hj
    have hj0 : j = 0 := by change j < 1 at hj; omega
    subst hj0
    exact R.stepKill_cast laws h (Expr.coupon k) 0 (R.stepKill_coupon laws k)
  | @insert l r s k h _ ih =>
    intro j hj
    change j < R.treeStepCount s + 1 at hj
    rcases Nat.lt_or_ge j (R.treeStepCount s) with hlt | hge
    · unfold StepKill
      rw [R.treePart_comp_of_le s _ hlt.le, R.treePart_comp_of_le s _ hlt, R.treeMove_comp_of_lt s _ hlt]
      exact (ih j hlt).relabel _
    · have hj' : j = R.treeStepCount s := by omega
      subst hj'
      unfold StepKill
      rw [R.treePart_comp_of_le s _ le_rfl, R.treeMove_comp_count, R.treePart_comp_succ]
      exact R.stepKill_layer laws s _
  | @read l r a s _ ih =>
    intro j hj
    change j < R.treeStepCount s + 1 at hj
    rcases Nat.lt_or_ge j (R.treeStepCount s) with hlt | hge
    · unfold StepKill
      rw [R.treePart_comp_of_le s _ hlt.le, R.treePart_comp_of_le s _ hlt, R.treeMove_comp_of_lt s _ hlt]
      exact (ih j hlt).relabel _
    · have hj' : j = R.treeStepCount s := by omega
      subst hj'
      unfold StepKill
      rw [R.treePart_comp_of_le s _ le_rfl, R.treeMove_comp_count, R.treePart_comp_succ]
      exact R.stepKill_layer laws s _
  | juxtapose s s' hs hs' ih ih' =>
    intro j hj
    change j < R.treeStepCount s' + R.treeStepCount s + 1 at hj
    rcases Nat.lt_or_ge (j + 1) (R.treeStepCount s') with h1 | h1
    · unfold StepKill
      rw [R.treePart_tensor_of_lt s s' (by omega : j < _), R.treePart_tensor_of_lt s s' h1,
        R.treeMove_tensor_of_lt s s' (by omega)]
      exact (ih' j (by omega)).idLeft _
    · rcases Nat.lt_or_ge j (R.treeStepCount s') with h2 | h2
      · have hj' : j + 1 = R.treeStepCount s' := by omega
        unfold StepKill
        rw [R.treePart_tensor_of_lt s s' h2, R.treePart_tensor_of_le s s' h1 (by omega),
          R.treeMove_tensor_of_lt s s' h2, show j + 1 - R.treeStepCount s' = 0 by omega]
        exact R.stepKill_junction laws s s' hs hj' (ih' j h2)
      · rcases Nat.lt_or_ge j (R.treeStepCount s' + R.treeStepCount s) with h3 | h3
        · unfold StepKill
          rw [R.treePart_tensor_of_le s s' h2 h3.le, R.treePart_tensor_of_le s s' (by omega) (by omega),
            R.treeMove_tensor_of_le s s' h2 h3,
            show j + 1 - R.treeStepCount s' = (j - R.treeStepCount s') + 1 by omega]
          exact (ih (j - R.treeStepCount s') (by omega)).tensorRight s' _ _
        · have hj' : j = R.treeStepCount s' + R.treeStepCount s := by omega
          subst hj'
          unfold StepKill
          rw [R.treePart_tensor_of_le s s' (by omega) le_rfl, R.treeMove_tensor_check, R.treePart_tensor_succ,
            show R.treeStepCount s' + R.treeStepCount s - R.treeStepCount s' = R.treeStepCount s by omega,
            R.treePart_count s]
          exact R.stepKill_check laws s s'

end Flat

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
