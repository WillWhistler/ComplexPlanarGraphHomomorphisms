module

public import SymPlGH.Paper.Section15Theorem1520TreeMaps
public import SymPlGH.Paper.Section15Theorem1520PrinterGeneralTraces

/-!
# The distributed tree of a printed tree

See Section 15 (Theorem 15.20, Step 7).

The nodes of a printed tree are given by their tensors: an encoder of the nodes (`NodeEnc`) names, for every node at
its labels, an entry of a dictionary and a scalar, the value of the node being the scalar times the entry
(`NodeEnc.Correct`). The distributed tree of a printed tree at its labels (`xtreeOf`) has a state node for its first
node, an inserted node for every node inserted in a gap, with the twist of the positions before the gap, a reader node
for every reader and a pair node for every juxtaposition; it is `none` when rule 1 makes the term vanish. The value of
the tree at its labels is the product of the scalars of its nodes (`xscalar`) times a map represented by this
tree (`xtreeOf_rep`).

The readers at every position of a printed tree (`PrintedTree.readAllT`) are a printed tree whose map is the map of the
tree read at every position (`PrintedTree.toExpr_readAllT`), with the same clusters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.RecordDatum

open Matrix

variable {L : PlanarCounting.Statement.ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)

/-- The right extension of a multiple is the multiple of the right extension. -/
theorem extendRight_smul {Y V : Type} (X : Matrix (R.Reg × V) (R.Reg × Y) L.K) (W : Type) [DecidableEq W]
    (c : L.K) : R.extendRight (c • X) W = c • R.extendRight X W := by
  ext p q
  simp only [extendRight, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]

/-- The loop map of a multiple is the multiple of the loop map. -/
theorem loopMap_smul {Y W W' : Type} [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W]
    [Fintype W'] [DecidableEq W'] (P : RefPassage R.Reg Y L.K) (Z : Matrix (R.Reg × W') (R.Reg × W) L.K)
    (c : L.K) : R.loopMap P (c • Z) = c • R.loopMap P Z := by
  ext ⟨r, y', w'⟩ ⟨b, y, w⟩
  rw [R.loopMap_apply, Matrix.smul_apply, R.loopMap_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s' _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul]
  ring

/-- The grow operator of a multiple is the multiple of the grow operator. -/
theorem growOp_smul (l r : List (Fin R.letters)) {u V : List (Fin R.letters)}
    (X : Matrix (R.Reg × WordIdx R.letterDim V) (R.Reg × WordIdx R.letterDim u) L.K) (c : L.K) :
    R.growOp laws l r (c • X) = c • R.growOp laws l r X := by
  unfold growOp
  rw [R.loopMap_smul]
  ext p q
  simp only [Matrix.submatrix_apply, extendRight, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]

/-- The juxtaposition of two multiples is the multiple of the juxtaposition by the product. -/
theorem tensor_smul_smul {w w' : List (Fin R.letters)}
    (Ms : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim []) L.K)
    (Ms' : Matrix (R.Reg × WordIdx R.letterDim w') (R.Reg × WordIdx R.letterDim []) L.K) (c c' : L.K) :
    (R.extendRight (c • Ms) (WordIdx R.letterDim w') *
        R.loopMap (wordPassage (R.refPassage laws) []) (c' • Ms')).submatrix
      (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim w w'))
      (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim [] [])) =
    (c * c') • (R.extendRight Ms (WordIdx R.letterDim w') *
        R.loopMap (wordPassage (R.refPassage laws) []) Ms').submatrix
      (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim w w'))
      (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim [] [])) := by
  rw [R.extendRight_smul, R.loopMap_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  ext p q
  simp only [Matrix.submatrix_apply, Matrix.smul_apply]

variable {R}

/-- **The entry of a dictionary on a word equal to its word.** -/
def NodeDict.matAt (D : R.NodeDict) (j : D.idx) {w : List (Fin R.letters)} (h : D.word j = w) :
    Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim []) L.K :=
  h ▸ D.mat j

/-- The state coefficient of an entry, on an equal word. -/
theorem canonCoeff_state_matAt (D : R.NodeDict) (j : D.idx) {w : List (Fin R.letters)} (h : D.word j = w)
    (js : List ℕ) :
    R.canonCoeff (D.word j) (R.stateColumn [] (D.mat j)) js = R.canonCoeff w (R.stateColumn [] (D.matAt j h)) js := by
  subst h
  rfl

/-- The inserted coefficient of an entry, on an equal word. -/
theorem canonCoeff_mult_matAt (D : R.NodeDict) (j : D.idx) {w : List (Fin R.letters)} (h : D.word j = w)
    (e : ℕ) (js : List ℕ) :
    R.canonCoeff (D.word j) (R.multColumn [] (D.mat j) e) js =
      R.canonCoeff w (R.multColumn [] (D.matAt j h) e) js := by
  subst h
  rfl

/-- The output types of an entry, on an equal word. -/
theorem canonEdges_word (D : R.NodeDict) (j : D.idx) {w : List (Fin R.letters)} (h : D.word j = w) :
    R.canonEdges (D.word j) = (R.slotTypes (canon w)).map some := by
  subst h
  rfl

end SymPlGH.Evaluation.Odd.Record.RecordDatum

namespace SymPlGH.Paper.EntryForm

open Matrix
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## The readers at every position of a printed tree -/

namespace PrintedTree

variable {n : ℕ} {S : CouponSignature n} {N : ℕ}

/-- A printed tree carried along an equality of words has the carried map. -/
theorem toExpr_cast {w w' : List (Fin n)} (h : w = w') (p : PrintedTree S N w) :
    (h ▸ p).toExpr = Bend.castExpr rfl h p.toExpr := by
  subst h
  rfl

/-- A printed tree carried along an equality of words has the same clusters. -/
theorem clusters_cast {w w' : List (Fin n)} (h : w = w') (p : PrintedTree S N w) : (h ▸ p).clusters = p.clusters := by
  subst h
  rfl

/-- **A reader at the position `q`** of a printed tree (nothing past the end of its word). -/
def readStepT {w : List (Fin n)} (q : ℕ) (p : PrintedTree S N w) : PrintedTree S N w :=
  if hq : q < w.length then
    Bend.take_get_drop w q hq ▸
      PrintedTree.read (l := w.take q) (r := w.drop (q + 1)) (a := w[q]) ((Bend.take_get_drop w q hq).symm ▸ p)
  else p

/-- The readers at the positions of a list, in order. -/
def readListT {w : List (Fin n)} : List ℕ → PrintedTree S N w → PrintedTree S N w
  | [], p => p
  | q :: qs, p => readListT qs (readStepT q p)

/-- **The readers at every position of a printed tree**, from the left. -/
def readAllT {w : List (Fin n)} (p : PrintedTree S N w) : PrintedTree S N w := readListT (List.range w.length) p

/-- The map of a reader step is the read step of the map. -/
theorem toExpr_readStepT {w : List (Fin n)} (q : ℕ) (p : PrintedTree S N w) :
    (readStepT q p).toExpr = Bend.readStep q p.toExpr := by
  by_cases hq : q < w.length
  · rw [Bend.readStep_of_lt q _ hq]
    simp only [readStepT, hq, dite_true]
    rw [toExpr_cast]
    simp only [toExpr]
    rw [toExpr_cast]
  · rw [Bend.readStep_of_not_lt q _ hq]
    simp only [readStepT, hq, dite_false]

/-- A reader step keeps the clusters. -/
theorem clusters_readStepT {w : List (Fin n)} (q : ℕ) (p : PrintedTree S N w) :
    (readStepT q p).clusters = p.clusters := by
  by_cases hq : q < w.length
  · simp only [readStepT, hq, dite_true]
    rw [clusters_cast]
    simp only [clusters]
    rw [clusters_cast]
  · simp only [readStepT, hq, dite_false]

/-- The map of the readers at a list of positions is the map read at these positions. -/
theorem toExpr_readListT {w : List (Fin n)} : ∀ (qs : List ℕ) (p : PrintedTree S N w),
    (readListT qs p).toExpr = Bend.readList qs p.toExpr
  | [], _ => rfl
  | q :: qs, p => by
    rw [readListT, toExpr_readListT qs, toExpr_readStepT]
    rfl

/-- The readers at a list of positions keep the clusters. -/
theorem clusters_readListT {w : List (Fin n)} : ∀ (qs : List ℕ) (p : PrintedTree S N w),
    (readListT qs p).clusters = p.clusters
  | [], _ => rfl
  | q :: qs, p => by rw [readListT, clusters_readListT qs, clusters_readStepT]

/-- **The map of the readers at every position is the map read at every position.** -/
theorem toExpr_readAllT {w : List (Fin n)} (p : PrintedTree S N w) : (readAllT p).toExpr = Bend.readAll p.toExpr :=
  toExpr_readListT _ p

/-- The readers at every position keep the clusters. -/
theorem clusters_readAllT {w : List (Fin n)} (p : PrintedTree S N w) : (readAllT p).clusters = p.clusters :=
  clusters_readListT _ p

end PrintedTree

/-! ## The distributed tree of a printed tree -/

variable (R) in
/-- **An encoder of the nodes** by a dictionary: for every state expression at its labels, an entry and a scalar. -/
abbrev NodeEnc (D : R.NodeDict) : Type :=
  ∀ {w : List (Fin R.letters)} (e : Expr R.signature [] w), Expr.Labels R.Perms R.readerCount e → D.idx × L.K

/-- **The encoder is correct at a node**: the entry of the node is on its word, twisted by its top label and right
linear, and the value of the node is the scalar times the entry. -/
def NodeEnc.CorrectAt (laws : R.Laws) {D : R.NodeDict} (enc : NodeEnc R D) {w : List (Fin R.letters)}
    (e : Expr R.signature [] w) (ℓ : Expr.Labels R.Perms R.readerCount e) : Prop :=
  ∃ h : D.word (enc e ℓ).1 = w,
    R.termX laws e ℓ = (enc e ℓ).2 • D.matAt (enc e ℓ).1 h ∧
    R.Twisted laws (R.topLabel e ℓ) (D.matAt (enc e ℓ).1 h) ∧
    RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) []) (wordPassage (R.refPassage laws) w)
      (D.matAt (enc e ℓ).1 h)

/-- **The encoder is correct** at every state expression and labels. -/
def NodeEnc.Correct (laws : R.Laws) {D : R.NodeDict} (enc : NodeEnc R D) : Prop :=
  ∀ {w : List (Fin R.letters)} (e : Expr R.signature [] w) (ℓ : Expr.Labels R.Perms R.readerCount e),
    enc.CorrectAt laws e ℓ

variable (laws : R.Laws) {D : R.NodeDict} (enc : NodeEnc R D) {N : ℕ}

/-- **The encoder is correct at the nodes of a printed tree**, at their labels. -/
def NodesOK : ∀ {w : List (Fin R.letters)} (p : PrintedTree R.signature N w),
    Expr.Labels R.Perms R.readerCount p.toExpr → Prop
  | _, .node e _, ℓ => enc.CorrectAt laws e ℓ
  | _, .insert s e _, ℓ => enc.CorrectAt laws e ℓ.2.2.2.1.2.2 ∧ NodesOK s ℓ.2.1
  | _, .read s, ℓ => NodesOK s ℓ.2.1
  | _, .juxtapose s s', ℓ => NodesOK s ℓ.2.1 ∧ NodesOK s' ℓ.2.2

/-- A correct encoder is correct at the nodes of every printed tree. -/
theorem nodesOK_of_correct (henc : enc.Correct laws) : ∀ {w : List (Fin R.letters)}
    (p : PrintedTree R.signature N w) (ℓ : Expr.Labels R.Perms R.readerCount p.toExpr), NodesOK laws enc p ℓ
  | _, .node e _, ℓ => henc e ℓ
  | _, .insert s e _, ℓ => ⟨henc e _, nodesOK_of_correct henc s _⟩
  | _, .read s, ℓ => nodesOK_of_correct henc s _
  | _, .juxtapose s s', ℓ => ⟨nodesOK_of_correct henc s _, nodesOK_of_correct henc s' _⟩

/-- **The distributed tree of a printed tree at its labels**, with the types of its leaf positions, or `none` when
rule 1 makes the term vanish: the first node is a state node of its entry, an inserted node is an inserted node of its
entry with the positions before its gap twisted by its top label, a reader is a reader node, and a juxtaposition is a
pair node. -/
def xtreeOf : ∀ {w : List (Fin R.letters)} (p : PrintedTree R.signature N w),
    Expr.Labels R.Perms R.readerCount p.toExpr → Option (DTree (XNode R D) × List (Option (Fin R.letters)))
  | _, .node (w := w) e _, ℓ => some (DTree.star (R.xAlphabet laws D) (.state (enc e ℓ).1), R.slotTypes (canon w))
  | _, .insert (l := l) (r := r) (w := w) s e _, ℓ =>
      if R.topLabel (Expr.tensor (Expr.tensor (Expr.id l) e) (Expr.id r)) ℓ.2.2 * R.topLabel s.toExpr ℓ.2.1 = ℓ.1 then
        if R.StepOk e ℓ.2.2 then
          (xtreeOf s ℓ.2.1).map fun A => R.xinsertAt laws D A l.length (R.topLabel e ℓ.2.2.2.1.2.2)
            (.insert (enc e ℓ.2.2.2.1.2.2).1) w
        else none
      else none
  | _, .read (l := l) (r := r) (a := a) s, ℓ =>
      if R.topLabel (Expr.tensor (Expr.tensor (Expr.id l) (Expr.read a)) (Expr.id r)) ℓ.2.2 *
          R.topLabel s.toExpr ℓ.2.1 = ℓ.1 then
        if R.StepOk (Expr.read a) ℓ.2.2 ∧ (1 : R.Perms) = ℓ.2.2.2.1.2.2.1 then
          (xtreeOf s ℓ.2.1).map fun A => R.xgrowAt laws D A l.length 1 (.base (.read a ℓ.2.2.2.1.2.2.2)) [a]
        else none
      else none
  | _, .juxtapose s s', ℓ =>
      if R.topLabel s.toExpr ℓ.2.1 * R.topLabel s'.toExpr ℓ.2.2 = ℓ.1 then
        match xtreeOf s ℓ.2.1, xtreeOf s' ℓ.2.2 with
        | some A, some A' => some (.node (.base .pair) [A.1, A'.1], A.2 ++ A'.2)
        | _, _ => none
      else none

/-- **The scalar of a printed tree at its labels**: the product of the scalars of its nodes. -/
def xscalar : ∀ {w : List (Fin R.letters)} (p : PrintedTree R.signature N w),
    Expr.Labels R.Perms R.readerCount p.toExpr → L.K
  | _, .node e _, ℓ => (enc e ℓ).2
  | _, .insert s e _, ℓ => (enc e ℓ.2.2.2.1.2.2).2 * xscalar s ℓ.2.1
  | _, .read s, ℓ => xscalar s ℓ.2.1
  | _, .juxtapose s s', ℓ => xscalar s ℓ.2.1 * xscalar s' ℓ.2.2

/-- **The value of a printed tree is its scalar times a map represented by its distributed tree** (Theorem 15.20,
Step 7), with a multiplier position at the start and after every letter. -/
theorem xtreeOf_rep_of_nodesOK : ∀ {w : List (Fin R.letters)} (p : PrintedTree R.signature N w)
    (ℓ : Expr.Labels R.Perms R.readerCount p.toExpr), NodesOK laws enc p ℓ →
    ∃ M, R.termX laws p.toExpr ℓ = xscalar enc p ℓ • M ∧ R.XFlatRep laws D M (xtreeOf laws enc p ℓ)
  | _, .node (w := w) e _, ℓ, hn => by
    obtain ⟨h, hX, -, hrl⟩ := hn
    refine ⟨D.matAt (enc e ℓ).1 h, hX, R.xrep_state laws D _ hrl (.state (enc e ℓ).1)
      (canonEdges_word D _ h) rfl (fun _ js => canonCoeff_state_matAt D _ h js), fun A hA => ?_⟩
    cases hA
    exact R.multAfter_canon _
  | _, .insert (l := l) (r := r) (w := w) s e hw, ℓ, hn => by
    revert ℓ hn
    change ∀ ℓ : Expr.Labels R.Perms R.readerCount
      (Expr.comp s.toExpr (Expr.tensor (Expr.tensor (Expr.id l) e) (Expr.id r))),
        NodesOK laws enc (.insert s e hw) ℓ → ∃ M,
        R.termX laws (Expr.comp s.toExpr (Expr.tensor (Expr.tensor (Expr.id l) e) (Expr.id r))) ℓ = _ ∧ _
    intro ℓ hn
    obtain ⟨hne, hns⟩ := hn
    obtain ⟨Ms, hMs, hrep⟩ := xtreeOf_rep_of_nodesOK s ℓ.2.1 hns
    rw [R.atUnit_term_comp laws]
    simp only [xtreeOf, xscalar]
    by_cases hc : R.topLabel (Expr.tensor (Expr.tensor (Expr.id l) e) (Expr.id r)) ℓ.2.2 *
        R.topLabel s.toExpr ℓ.2.1 = ℓ.1
    · rw [ite_eq_left hc, ite_eq_left hc, R.termX_step laws]
      by_cases hk : R.StepOk e ℓ.2.2
      · rw [ite_eq_left hk, ite_eq_left hk]
        obtain ⟨h, hX, htw, hrl⟩ := hne
        cases hA : xtreeOf laws enc s ℓ.2.1 with
        | none =>
          rw [hA, R.xflatRep_none] at hrep
          refine ⟨0, ?_, (R.xflatRep_none laws D 0).2 rfl⟩
          rw [hMs, hrep, smul_zero, Matrix.mul_zero, smul_zero]
        | some A =>
          rw [hA] at hrep
          refine ⟨R.growOp laws l r (D.matAt _ h) * Ms, ?_, ?_⟩
          · rw [hX, hMs, R.growOp_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
          · exact R.xrep_insertAt laws D _ _ htw hrl (.insert (enc e ℓ.2.2.2.1.2.2).1)
              (canonEdges_word D _ h) rfl (fun e' js => canonCoeff_mult_matAt D _ h e' js) Ms A hrep
      · rw [ite_eq_right hk, ite_eq_right hk, Matrix.zero_mul]
        exact ⟨0, (smul_zero _).symm, (R.xflatRep_none laws D 0).2 rfl⟩
    · rw [ite_eq_right hc, ite_eq_right hc]
      exact ⟨0, (smul_zero _).symm, (R.xflatRep_none laws D 0).2 rfl⟩
  | _, .read (l := l) (r := r) (a := a) s, ℓ, hn => by
    revert ℓ hn
    change ∀ ℓ : Expr.Labels R.Perms R.readerCount
      (Expr.comp s.toExpr (Expr.tensor (Expr.tensor (Expr.id l) (Expr.read a)) (Expr.id r))),
        NodesOK laws enc (.read s) ℓ → ∃ M,
        R.termX laws (Expr.comp s.toExpr (Expr.tensor (Expr.tensor (Expr.id l) (Expr.read a)) (Expr.id r))) ℓ = _ ∧ _
    intro ℓ hn
    obtain ⟨Ms, hMs, hrep⟩ := xtreeOf_rep_of_nodesOK s ℓ.2.1 hn
    rw [R.atUnit_term_comp laws]
    simp only [xtreeOf, xscalar]
    by_cases hc : R.topLabel (Expr.tensor (Expr.tensor (Expr.id l) (Expr.read a)) (Expr.id r)) ℓ.2.2 *
        R.topLabel s.toExpr ℓ.2.1 = ℓ.1
    · rw [ite_eq_left hc, ite_eq_left hc, R.termX_step laws, R.atUnit_term_read laws]
      by_cases hk : R.StepOk (Expr.read a) ℓ.2.2
      · by_cases h1 : (1 : R.Perms) = ℓ.2.2.2.1.2.2.1
        · rw [ite_eq_left hk, ite_eq_left h1, ite_eq_left ⟨hk, h1⟩]
          have hXr := R.term_rightLin laws (Expr.read a) ℓ.2.2.2.1.2.2
          change RightLin _ _ _ (R.termX laws (Expr.read a) ℓ.2.2.2.1.2.2) at hXr
          rw [R.atUnit_term_read laws, ite_eq_left h1] at hXr
          cases hA : xtreeOf laws enc s ℓ.2.1 with
          | none =>
            rw [hA, R.xflatRep_none] at hrep
            refine ⟨0, ?_, (R.xflatRep_none laws D 0).2 rfl⟩
            simp [hMs, hrep]
          | some A =>
            rw [hA] at hrep
            refine ⟨R.growOp laws l r (R.wordReader a ℓ.2.2.2.1.2.2.2) * Ms, ?_, ?_, fun B hB => ?_⟩
            · rw [hMs, Matrix.mul_smul]
            · exact R.xrep_growAt laws D rfl _ _ (R.twisted_wordReader laws a _) hXr
                (.base (.read a ℓ.2.2.2.1.2.2.2)) rfl rfl (fun _ _ => rfl) _ A hrep.1
            · simp only [Option.map_some] at hB
              cases hB
              obtain ⟨T, ts⟩ := A
              obtain ⟨s₀, hts, -⟩ := hrep.1
              have hm := hrep.2 _ rfl
              simp only at hts hm
              subst hts
              exact R.xmultAfter_growAt laws D s₀ hm _ _ T
        · rw [ite_eq_left hk, ite_eq_right h1, R.growOp_zero, Matrix.zero_mul,
            ite_eq_right (fun h' => h1 h'.2)]
          exact ⟨0, (smul_zero _).symm, (R.xflatRep_none laws D 0).2 rfl⟩
      · rw [ite_eq_right hk, Matrix.zero_mul, ite_eq_right (fun h' => hk h'.1)]
        exact ⟨0, (smul_zero _).symm, (R.xflatRep_none laws D 0).2 rfl⟩
    · rw [ite_eq_right hc, ite_eq_right hc]
      exact ⟨0, (smul_zero _).symm, (R.xflatRep_none laws D 0).2 rfl⟩
  | _, .juxtapose s s', ℓ, hn => by
    revert ℓ hn
    change ∀ ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor s.toExpr s'.toExpr),
      NodesOK laws enc (.juxtapose s s') ℓ → ∃ M,
      R.termX laws (Expr.tensor s.toExpr s'.toExpr) ℓ = _ ∧ _
    intro ℓ hn
    obtain ⟨Ms, hMs, hr⟩ := xtreeOf_rep_of_nodesOK s ℓ.2.1 hn.1
    obtain ⟨Ms', hMs', hr'⟩ := xtreeOf_rep_of_nodesOK s' ℓ.2.2 hn.2
    rw [R.atUnit_term_tensor laws]
    simp only [xtreeOf, xscalar]
    by_cases hc : R.topLabel s.toExpr ℓ.2.1 * R.topLabel s'.toExpr ℓ.2.2 = ℓ.1
    · rw [ite_eq_left hc, ite_eq_left hc, hMs, hMs', R.tensor_smul_smul laws]
      cases hA : xtreeOf laws enc s ℓ.2.1 with
      | none =>
        rw [hA, R.xflatRep_none] at hr
        refine ⟨0, ?_, (R.xflatRep_none laws D 0).2 rfl⟩
        rw [hr, R.extendRight_zero, Matrix.zero_mul]
        ext p q
        simp
      | some A =>
        cases hA' : xtreeOf laws enc s' ℓ.2.2 with
        | none =>
          rw [hA', R.xflatRep_none] at hr'
          refine ⟨0, ?_, (R.xflatRep_none laws D 0).2 rfl⟩
          rw [hr', R.loopMap_zero, Matrix.mul_zero]
          ext p q
          simp
        | some A' =>
          rw [hA] at hr
          rw [hA'] at hr'
          exact ⟨_, rfl, R.xrep_pair laws D _ _ A A' hr.1 hr'.1, fun B hB => by
            cases hB
            exact multAfter_append (hr.2 _ rfl) (hr'.2 _ rfl)⟩
    · rw [ite_eq_right hc, ite_eq_right hc]
      exact ⟨0, (smul_zero _).symm, (R.xflatRep_none laws D 0).2 rfl⟩

/-- **The value of a printed tree is its scalar times a map represented by its distributed tree**, for a correct
encoder. -/
theorem xtreeOf_rep (henc : enc.Correct laws) {w : List (Fin R.letters)} (p : PrintedTree R.signature N w)
    (ℓ : Expr.Labels R.Perms R.readerCount p.toExpr) :
    ∃ M, R.termX laws p.toExpr ℓ = xscalar enc p ℓ • M ∧ R.XFlatRep laws D M (xtreeOf laws enc p ℓ) :=
  xtreeOf_rep_of_nodesOK laws enc p ℓ (nodesOK_of_correct laws enc henc p ℓ)

end SymPlGH.Paper.EntryForm
