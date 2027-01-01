module

public import SymPlGH.Paper.Section14RecordProgramOpsFoldRun

/-!
# Folds of the trees with a rule on the way down (proof of Lemma 14.23)

A fold of a tree with a rule on the way down (`DownAlg`) is a fold of the trees of a record (`FoldAlg`) in which a
crossing also changes the threaded state before its child is read (`enterP`): the state then carries what the
crossings above a node pass to it. The machine reads the tree on its tokens as the machine of a fold does, and applies
the rule on the way down when it reads the first token of a crossing (`DownAlg.downStep`). So `3 |code|` steps compute
the fold (`downStep_iterate`), the states stay small when the rules keep bounds (`DownGood`, `size_le`), and
`DownAlg.downTreeP` computes the fold within its budget (`downTreeP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run dropP dropP_run bandProgram bandProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run appP appP_run singleProgram singleProgram_run
  consP consP_run notP notP_run subP subP_run)
open SymPlGH.Complexity.TM2ThreadedListFold
open FoldAlg (FoldFrame FSt frame₀ fstBits foldFrameBits stepInBits Ready iterate_add_eq Inv foldWeight totalμ
  getD_le_of mem_drop_le sum_map_le_of_mem foldStateBound size_le initP ticksP fTag fFl fRem fDone mkFrame mkX
  stateXP restP stkP pendP stP topP tailP emptyP someV fTag_run fFl_run fRem_run fDone_run mkFrame_run mkX_run
  restP_run stkP_run pendP_run stP_run topP_run tailP_run emptyP_run someV_run getD_zero_eq_headD
  foldTreeInBits)

/-- **The rules of a fold of the trees with a rule on the way down**: those of a fold, and at a crossing a change of
the threaded state from its key, node and passage before its child is read. -/
structure DownAlg (V S : Type) (eV : BitEncoding V) (eS : BitEncoding S) where
  v₀ : V
  eqP : Program (List V × S) (V × S) (prodBitEncoding (listBitEncoding eV) eS) (prodBitEncoding eV eS)
  enterP : Program ((ℕ × ℕ × Bool) × S) S (prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB BB)) eS) eS
  crossProgram : Program ((ℕ × ℕ × Bool) × V × S) (V × S)
    (prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB BB)) (prodBitEncoding eV eS)) (prodBitEncoding eV eS)
  readoutP : Program ((ℕ × ℕ × ℕ × ℕ) × S) (V × S)
    (prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB NB))) eS) (prodBitEncoding eV eS)
  cornerP : Program (ℕ × S) (V × S) (prodBitEncoding NB eS) (prodBitEncoding eV eS)

namespace DownAlg

variable {V S : Type} {eV : BitEncoding V} {eS : BitEncoding S} (A : DownAlg V S eV eS)

mutual
/-- **The fold of a tree with a rule on the way down.** -/
def downTree : RTree → S → V × S
  | .equality cs, s => A.eqP.run (downForest cs s)
  | .crossing key p inv c, s => A.crossProgram.run ((key, p, inv), downTree c (A.enterP.run ((key, p, inv), s)))
  | .readout key k p d, s => A.readoutP.run ((key, k, p, d), s)
  | .corner c, s => A.cornerP.run (c, s)

/-- The folds of the further legs of an equality tensor, in order, threading the state. -/
def downForest : RForest → S → List V × S
  | .nil, s => ([], s)
  | .cons t rest, s =>
    ((downTree t s).1 :: (downForest rest (downTree t s).2).1, (downForest rest (downTree t s).2).2)
end

/-! ## The machine -/

/-- **The end of an open node**: the rule of an equality tensor or of a crossing on the values of its legs. -/
def downFinish (f : FoldFrame V) (s : S) : V × S :=
  if f.1 = 0 then A.eqP.run (f.2.2.2, s)
  else A.crossProgram.run ((f.2.1.getD 0 0, f.2.1.getD 1 0, decide (f.2.1.getD 2 0 = 1)), f.2.2.2.headD A.v₀, s)

/-- **The first token of a node**: an equality tensor opens a node; a crossing opens a node and applies the rule on the
way down; a leaf is finished at once. -/
def downHeader (x : FSt V S) : FSt V S :=
  let r := x.1
  let tag := r.headD 4
  if tag = 0 then (r.drop 2, (0, [], r.getD 1 0, []) :: x.2.1, x.2.2.1, x.2.2.2)
  else if tag = 1 then (r.drop 4, (1, [r.getD 1 0, r.getD 2 0, r.getD 3 0], 1, []) :: x.2.1, x.2.2.1,
    A.enterP.run ((r.getD 1 0, r.getD 2 0, decide (r.getD 3 0 = 1)), x.2.2.2))
  else if tag = 2 then
    (r.drop 5, x.2.1, some (A.readoutP.run ((r.getD 1 0, r.getD 2 0, r.getD 3 0, r.getD 4 0), x.2.2.2)).1,
      (A.readoutP.run ((r.getD 1 0, r.getD 2 0, r.getD 3 0, r.getD 4 0), x.2.2.2)).2)
  else if tag = 3 then
    (r.drop 2, x.2.1, some (A.cornerP.run (r.getD 1 0, x.2.2.2)).1, (A.cornerP.run (r.getD 1 0, x.2.2.2)).2)
  else x

/-- **One step of the machine**: deliver the value just finished to the open node above; or end an open node whose
legs are all done; or read the first token of the next node. -/
def downStep (x : FSt V S) : FSt V S :=
  if x.2.2.1.isSome then
    if x.2.1.isEmpty then x
    else
      let f := x.2.1.headD frame₀
      (x.1, (f.1, f.2.1, f.2.2.1 - 1, f.2.2.2 ++ [x.2.2.1.getD A.v₀]) :: x.2.1.tail, none, x.2.2.2)
  else if !x.2.1.isEmpty && decide ((x.2.1.headD frame₀).2.2.1 = 0) then
    (x.1, x.2.1.tail, some (A.downFinish (x.2.1.headD frame₀) x.2.2.2).1, (A.downFinish (x.2.1.headD frame₀) x.2.2.2).2)
  else A.downHeader x

theorem downStep_header {r : List ℕ} {stk : List (FoldFrame V)} {s : S} (h : Ready stk) :
    A.downStep (r, stk, none, s) = A.downHeader (r, stk, none, s) := by
  unfold downStep
  simp only [Option.isSome_none, Bool.false_eq_true, if_false]
  rcases h with rfl | h
  · simp
  · have h' : (stk.head?.getD frame₀).2.2.1 ≠ 0 := by simpa [List.headD_eq_head?_getD] using h
    simp [h']

mutual
/-- **A tree read by the machine**: from its tokens, at most `3 nodes - 1` steps give its fold. -/
theorem downStep_tree : ∀ (t : RTree) (rest : List ℕ) (stk : List (FoldFrame V)) (s : S), Ready stk →
    ∃ k, k + 1 ≤ 3 * t.nodes ∧
      A.downStep^[k] (t.code ++ rest, stk, none, s) = (rest, stk, some (A.downTree t s).1, (A.downTree t s).2)
  | .equality cs, rest, stk, s, h => by
      have h₁ : A.downStep (RTree.code (.equality cs) ++ rest, stk, none, s) =
          (cs.code ++ rest, (0, [], cs.length + 0, []) :: stk, none, s) := by
        rw [downStep_header A h]; simp [downHeader, RTree.code]
      obtain ⟨k, hk, h₂⟩ := downStep_forest cs rest 0 [] [] stk s 0
      have h₃ : A.downStep (rest, (0, [], 0, [] ++ (A.downForest cs s).1) :: stk, none, (A.downForest cs s).2) =
          (rest, stk, some (A.downTree (.equality cs) s).1, (A.downTree (.equality cs) s).2) := by
        simp [downStep, downFinish, downTree]
      refine ⟨1 + (k + 1), by simp only [RTree.nodes]; omega, ?_⟩
      exact iterate_add_eq _ (iterate_add_eq _ (by simpa using h₁) h₂) (by simpa using h₃)
  | .crossing key p inv c, rest, stk, s, h => by
      have hinv : decide (inv.toNat = 1) = inv := by cases inv <;> rfl
      have h₁ : A.downStep (RTree.code (.crossing key p inv c) ++ rest, stk, none, s) =
          (c.code ++ rest, (1, [key, p, inv.toNat], 1, []) :: stk, none, A.enterP.run ((key, p, inv), s)) := by
        rw [downStep_header A h]; simp [downHeader, RTree.code, hinv]
      obtain ⟨k, hk, h₂⟩ := downStep_tree c rest ((1, [key, p, inv.toNat], 1, []) :: stk)
        (A.enterP.run ((key, p, inv), s)) (Or.inr (by simp))
      have h₃ : A.downStep (rest, (1, [key, p, inv.toNat], 1, []) :: stk,
          some (A.downTree c (A.enterP.run ((key, p, inv), s))).1, (A.downTree c (A.enterP.run ((key, p, inv), s))).2) =
          (rest, (1, [key, p, inv.toNat], 0, [(A.downTree c (A.enterP.run ((key, p, inv), s))).1]) :: stk, none,
            (A.downTree c (A.enterP.run ((key, p, inv), s))).2) := by
        simp [downStep]
      have h₄ : A.downStep (rest,
          (1, [key, p, inv.toNat], 0, [(A.downTree c (A.enterP.run ((key, p, inv), s))).1]) :: stk,
          none, (A.downTree c (A.enterP.run ((key, p, inv), s))).2) =
          (rest, stk, some (A.downTree (.crossing key p inv c) s).1, (A.downTree (.crossing key p inv c) s).2) := by
        simp [downStep, downFinish, downTree, hinv]
      refine ⟨1 + (1 + (k + 1)), by simp only [RTree.nodes]; omega, ?_⟩
      exact iterate_add_eq _ (iterate_add_eq _ (iterate_add_eq _ (by simpa using h₁) h₂) (by simpa using h₃))
        (by simpa using h₄)
  | .readout key k' p d, rest, stk, s, h => by
      refine ⟨1, by simp [RTree.nodes], ?_⟩
      simp only [Function.iterate_one]
      rw [downStep_header A h]
      simp [downHeader, RTree.code, downTree]
  | .corner c, rest, stk, s, h => by
      refine ⟨1, by simp [RTree.nodes], ?_⟩
      simp only [Function.iterate_one]
      rw [downStep_header A h]
      simp [downHeader, RTree.code, downTree]

/-- **The further legs of an open node read by the machine**: at most `3 nodes` steps give their folds, delivered to
the open node. -/
theorem downStep_forest : ∀ (cs : RForest) (rest : List ℕ) (m : ℕ) (fl : List ℕ) (done : List V)
    (stk : List (FoldFrame V)) (s : S) (tag : ℕ),
    ∃ k, k ≤ 3 * cs.nodes ∧
      A.downStep^[k] (cs.code ++ rest, (tag, fl, cs.length + m, done) :: stk, none, s) =
        (rest, (tag, fl, m, done ++ (A.downForest cs s).1) :: stk, none, (A.downForest cs s).2)
  | .nil, rest, m, fl, done, stk, s, tag => ⟨0, Nat.zero_le _, by simp [RForest.code, RForest.length, downForest]⟩
  | .cons t cs, rest, m, fl, done, stk, s, tag => by
      obtain ⟨k₁, hk₁, h₁⟩ := downStep_tree t (cs.code ++ rest) ((tag, fl, cs.length + 1 + m, done) :: stk) s
        (Or.inr (by simp))
      have h₂ : A.downStep (cs.code ++ rest, (tag, fl, cs.length + 1 + m, done) :: stk, some (A.downTree t s).1,
          (A.downTree t s).2) = (cs.code ++ rest, (tag, fl, cs.length + m, done ++ [(A.downTree t s).1]) :: stk, none,
          (A.downTree t s).2) := by
        simp [downStep]
      obtain ⟨k₃, hk₃, h₃⟩ := downStep_forest cs rest m fl (done ++ [(A.downTree t s).1]) stk (A.downTree t s).2 tag
      refine ⟨k₃ + (1 + k₁), by simp only [RForest.nodes]; omega, ?_⟩
      have e : (RForest.cons t cs).code ++ rest = t.code ++ (cs.code ++ rest) := by
        simp [RForest.code]
      have e' : (RForest.cons t cs).length + m = cs.length + 1 + m := by simp [RForest.length]
      rw [e, e']
      refine iterate_add_eq _ (iterate_add_eq _ h₁ (by simpa using h₂)) ?_
      rw [h₃]
      simp [downForest]
end

/-- The final state of the machine stays. -/
theorem downStep_final (v : V) (s : S) : A.downStep ([], [], some v, s) = ([], [], some v, s) := by
  simp [downStep]

/-- **The machine computes the fold** after any number of steps from `3 nodes` on. -/
theorem downStep_iterate (t : RTree) (s : S) (n : ℕ) (hn : 3 * t.nodes ≤ n) :
    A.downStep^[n] (t.code, [], none, s) = ([], [], some (A.downTree t s).1, (A.downTree t s).2) := by
  obtain ⟨k, hk, h⟩ := downStep_tree A t [] [] s (Or.inl rfl)
  rw [List.append_nil] at h
  obtain ⟨j, rfl⟩ : ∃ j, n = j + k := ⟨n - k, by omega⟩
  rw [Function.iterate_add_apply, h]
  clear hn h hk
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, downStep_final, ih]

/-! ## The machine of a step -/

/-- A token of the tokens left. -/
def dTokP (j : ℕ) : Program (FSt V S × ℕ) ℕ (stepInBits eV eS) NB := getDP (natProgram j) restP 0

@[simp] theorem dTokP_run (j : ℕ) (x : FSt V S) (e : ℕ) :
    (dTokP (eV := eV) (eS := eS) j).run (x, e) = x.1.getD j 0 := by
  simp [dTokP]

/-- Deliver the value just finished to the last open node. -/
def downDeliverP : Program (FSt V S × ℕ) (FSt V S) (stepInBits eV eS) (fstBits eV eS) :=
  mkX restP (consP (mkFrame (fTag topP) (fFl topP) (subP (fRem topP) (natProgram 1))
      (appP (fDone topP) (singleProgram ((optionGetD eV A.v₀).comp pendP)))) tailP)
    (constant _ (optionBitEncoding eV) none) stP

/-- The end of the last open node. -/
def downFinishP : Program (FSt V S × ℕ) (V × S) (stepInBits eV eS) (prodBitEncoding eV eS) :=
  ifProgram (isNatProgram (fTag topP) 0) (A.eqP.comp ((fDone topP).fanout stP))
    (A.crossProgram.comp (((getDP (natProgram 0) (fFl topP) 0).fanout ((getDP (natProgram 1) (fFl topP) 0).fanout
      (isNatProgram (getDP (natProgram 2) (fFl topP) 0) 1))).fanout ((getDP (natProgram 0) (fDone topP) A.v₀).fanout stP)))

/-- Close the last open node. -/
def downCloseP : Program (FSt V S × ℕ) (FSt V S) (stepInBits eV eS) (fstBits eV eS) :=
  mkX restP tailP (someV ((projectFirst eV eS).comp (downFinishP A))) ((projectSecond eV eS).comp (downFinishP A))

/-- The readout leaf at the tokens left. -/
def downReadoutQ : Program (FSt V S × ℕ) (V × S) (stepInBits eV eS) (prodBitEncoding eV eS) :=
  A.readoutP.comp (((dTokP 1).fanout ((dTokP 2).fanout ((dTokP 3).fanout (dTokP 4)))).fanout stP)

/-- The corner leaf at the tokens left. -/
def downCornerQ : Program (FSt V S × ℕ) (V × S) (stepInBits eV eS) (prodBitEncoding eV eS) :=
  A.cornerP.comp ((dTokP 1).fanout stP)

/-- The state after the rule on the way down at the crossing at the tokens left. -/
def enterQ : Program (FSt V S × ℕ) S (stepInBits eV eS) eS :=
  A.enterP.comp (((dTokP 1).fanout ((dTokP 2).fanout (isNatProgram (dTokP 3) 1))).fanout stP)

/-- Read the first token of the next node. -/
def downHeaderP : Program (FSt V S × ℕ) (FSt V S) (stepInBits eV eS) (fstBits eV eS) :=
  let tag : Program (FSt V S × ℕ) ℕ (stepInBits eV eS) NB := getDP (natProgram 0) restP 4
  ifProgram (isNatProgram tag 0)
    (mkX (dropP (natProgram 2) restP) (consP (mkFrame (natProgram 0) (constant _ LNB []) (dTokP 1)
      (constant _ (listBitEncoding eV) [])) stkP) pendP stP)
  (ifProgram (isNatProgram tag 1)
    (mkX (dropP (natProgram 4) restP) (consP (mkFrame (natProgram 1) (consP (dTokP 1) (consP (dTokP 2) (singleProgram (dTokP 3))))
      (natProgram 1) (constant _ (listBitEncoding eV) [])) stkP) pendP (enterQ A))
  (ifProgram (isNatProgram tag 2)
    (mkX (dropP (natProgram 5) restP) stkP (someV ((projectFirst eV eS).comp (downReadoutQ A)))
      ((projectSecond eV eS).comp (downReadoutQ A)))
  (ifProgram (isNatProgram tag 3)
    (mkX (dropP (natProgram 2) restP) stkP (someV ((projectFirst eV eS).comp (downCornerQ A)))
      ((projectSecond eV eS).comp (downCornerQ A)))
    stateXP)))

/-- **One step of the machine of the fold.** -/
def downStepP : Program (FSt V S × ℕ) (FSt V S) (stepInBits eV eS) (fstBits eV eS) :=
  ifProgram ((optionIsSome eV).comp pendP) (ifProgram emptyP stateXP (downDeliverP A))
    (ifProgram (bandProgram (notP emptyP) (isNatProgram (fRem topP) 0)) (downCloseP A) (downHeaderP A))

theorem downStepP_run (x : FSt V S) (e : ℕ) : (downStepP A).run (x, e) = A.downStep x := by
  obtain ⟨r, stk, p, st⟩ := x
  have hhd : r.getD 0 4 = r.headD 4 := getD_zero_eq_headD r 4
  simp only [downStepP, ifProgram_run, Program.comp_run, Function.comp_apply, optionIsSome_run, pendP_run, emptyP_run,
    bandProgram_run, notP_run, isNatProgram_run, fRem_run, topP_run]
  unfold downStep
  by_cases hp : p.isSome
  · simp only [hp, if_true]
    by_cases he : stk.isEmpty
    · simp [he]
    · simp only [he, if_false, Bool.false_eq_true]
      simp [downDeliverP]
  · simp only [hp, Bool.false_eq_true, if_false]
    split_ifs with h
    · simp [downCloseP, downFinishP, downFinish, List.head?_eq_getElem?]
    · simp only [downHeaderP, downHeader, ifProgram_run, isNatProgram_run, getDP_run, natProgram_run, restP_run, hhd, decide_eq_true_eq]
      split_ifs <;> simp [downReadoutQ, downCornerQ, enterQ]

/-! ## The states stay small -/

/-- **Bounds kept by the rules of a fold with a rule on the way down**, indexed by the number of rules applied. -/
structure DownGood (M : ℕ) (QV : ℕ → V → Prop) (QS : ℕ → S → Prop) (μ : V → ℕ) (c : ℕ) : Prop where
  monoV : ∀ n v, QV n v → QV (n + 1) v
  monoS : ∀ n s, QS n s → QS (n + 1) s
  v₀ : ∀ n, QV n A.v₀
  eq : ∀ n vs s, (∀ v ∈ vs, QV n v) → QS n s → QV (n + 1) (A.eqP.run (vs, s)).1 ∧ QS (n + 1) (A.eqP.run (vs, s)).2
  enter : ∀ n f s, f.1 ≤ M → f.2.1 ≤ M → QS n s → QS (n + 1) (A.enterP.run (f, s))
  cross : ∀ n f v s, f.1 ≤ M → f.2.1 ≤ M → QV n v → QS n s →
    QV (n + 1) (A.crossProgram.run (f, v, s)).1 ∧ QS (n + 1) (A.crossProgram.run (f, v, s)).2
  readout : ∀ n f s, f.1 ≤ M → f.2.1 ≤ M → f.2.2.1 ≤ M → f.2.2.2 ≤ M → QS n s →
    QV (n + 1) (A.readoutP.run (f, s)).1 ∧ QS (n + 1) (A.readoutP.run (f, s)).2
  corner : ∀ n x s, x ≤ M → QS n s → QV (n + 1) (A.cornerP.run (x, s)).1 ∧ QS (n + 1) (A.cornerP.run (x, s)).2
  μv₀ : μ A.v₀ ≤ c
  μeq : ∀ n vs s, (∀ v ∈ vs, QV n v) → QS n s → μ (A.eqP.run (vs, s)).1 ≤ (vs.map μ).sum + c
  μcross : ∀ n f v s, QV n v → QS n s → μ (A.crossProgram.run (f, v, s)).1 ≤ μ v + c
  μreadout : ∀ f s, μ (A.readoutP.run (f, s)).1 ≤ c
  μcorner : ∀ x s, μ (A.cornerP.run (x, s)).1 ≤ c

variable {A} {QV : ℕ → V → Prop} {QS : ℕ → S → Prop} {μ : V → ℕ} {c : ℕ}

theorem inv_mono {M Lc n : ℕ} (G : A.DownGood M QV QS μ c) {x : FSt V S} (h : Inv QV QS μ c M Lc n x) :
    Inv QV QS μ c M Lc (n + 1) x := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, fun f hf => ?_, fun v hv => G.monoV _ _ (h3 v hv), G.monoS _ _ h4, h5, ?_⟩
  swap; · have : 2 * c * n ≤ 2 * c * (n + 1) := Nat.mul_le_mul_left _ (by omega)
          omega
  obtain ⟨a, b, c, d, e⟩ := h2 f hf
  exact ⟨a, b, c, d, fun v hv => G.monoV _ _ (e v hv)⟩

/-- **The invariant is kept by a step**, with one more rule applied. -/
theorem downInv_step {M Lc n : ℕ} (G : A.DownGood M QV QS μ c) (hM : 1 ≤ M) {x : FSt V S}
    (h : Inv QV QS μ c M Lc n x) : Inv QV QS μ c M Lc (n + 1) (A.downStep x) := by
  have hmono := inv_mono G h
  obtain ⟨r, stk, p, st⟩ := x
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hc : 2 * c * (n + 1) = 2 * c * n + 2 * c := by ring
  unfold downStep
  by_cases hp : p.isSome
  · obtain ⟨v, rfl⟩ := Option.isSome_iff_exists.1 hp
    rcases stk with _ | ⟨f, stk⟩
    · simpa using hmono
    · have hf := h2 f (List.mem_cons_self ..)
      simp only [Option.isSome_some, if_true, List.isEmpty_cons, Bool.false_eq_true, if_false, List.headD_cons,
        List.tail_cons, Option.getD_some]
      refine ⟨h1, fun g hg => ?_, by simp, G.monoS _ _ h4, ?_, ?_⟩
      · rcases List.mem_cons.1 hg with rfl | hg
        · refine ⟨hf.1, hf.2.1, hf.2.2.1, (Nat.sub_le _ _).trans hf.2.2.2.1, fun w hw => ?_⟩
          rcases List.mem_append.1 hw with hw | hw
          · exact G.monoV _ _ (hf.2.2.2.2 w hw)
          · rw [List.mem_singleton] at hw; subst hw; exact G.monoV _ _ (h3 _ rfl)
        · obtain ⟨a, b, c, d, e⟩ := h2 g (List.mem_cons_of_mem _ hg)
          exact ⟨a, b, c, d, fun w hw => G.monoV _ _ (e w hw)⟩
      · simp only [foldWeight, List.map_cons, List.sum_cons, List.length_append, List.length_singleton,
          Option.isSome_some, Option.isSome_none, if_true, Bool.false_eq_true, if_false] at h5 ⊢
        omega
      · simp only [totalμ, List.map_cons, List.sum_cons, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none, List.map_nil,
          List.sum_nil] at h6 ⊢
        omega
  · have hpn : p = none := Option.not_isSome_iff_eq_none.1 hp
    subst hpn
    simp only [Option.isSome_none, Bool.false_eq_true, if_false]
    split_ifs with hcl
    · rcases stk with _ | ⟨f, stk⟩
      · simp at hcl
      · have hf := h2 f (List.mem_cons_self ..)
        simp only [List.headD_cons, List.tail_cons]
        have hfin : QV (n + 1) (A.downFinish f st).1 ∧ QS (n + 1) (A.downFinish f st).2 := by
          unfold downFinish
          split_ifs
          · exact G.eq _ _ _ hf.2.2.2.2 h4
          · refine G.cross _ _ _ _ (getD_le_of hf.2.1 0) (getD_le_of hf.2.1 1) ?_ h4
            cases hd : f.2.2.2 with
            | nil => exact G.v₀ n
            | cons w ws => exact hf.2.2.2.2 w (by rw [hd]; exact List.mem_cons_self ..)
        have hμ : μ (A.downFinish f st).1 ≤ (f.2.2.2.map μ).sum + 2 * c := by
          unfold downFinish
          split_ifs
          · have := G.μeq n f.2.2.2 st hf.2.2.2.2 h4; omega
          · have hq : QV n (f.2.2.2.headD A.v₀) := by
              cases hd : f.2.2.2 with
              | nil => exact G.v₀ n
              | cons w ws => exact hf.2.2.2.2 w (by rw [hd]; exact List.mem_cons_self ..)
            refine (G.μcross n _ _ _ hq h4).trans ?_
            cases hd : f.2.2.2 with
            | nil => have := G.μv₀; simp; omega
            | cons w ws => simp only [List.headD_cons, List.map_cons, List.sum_cons]; omega
        refine ⟨h1, fun g hg => ?_, fun w hw => by simp at hw; subst hw; exact hfin.1, hfin.2, ?_, ?_⟩
        · obtain ⟨a, b, c, d, e⟩ := h2 g (List.mem_cons_of_mem _ hg)
          exact ⟨a, b, c, d, fun w hw => G.monoV _ _ (e w hw)⟩
        · simp only [foldWeight, List.map_cons, List.sum_cons, Option.isSome_some, Option.isSome_none, if_true,
            Bool.false_eq_true, if_false] at h5 ⊢
          omega
        · simp only [totalμ, List.map_cons, List.sum_cons, Option.map_some, Option.map_none, Option.getD_some,
            Option.getD_none] at h6 ⊢
          omega
    · unfold downHeader
      simp only
      have hne : ∀ t, r.headD 4 = t → t ≠ 4 → 1 ≤ r.length := by
        intro t ht h4'; cases r with
        | nil => simp at ht; omega
        | cons _ _ => simp
      have hw : ∀ k, 1 ≤ k → 1 ≤ r.length → (r.drop k).length + 1 ≤ r.length := by
        intro k hk hl; rw [List.length_drop]; omega
      split_ifs with t0 t1 t2 t3
      · have hl := hne 0 t0 (by omega)
        refine ⟨mem_drop_le h1 2, fun g hg => ?_, by simp, G.monoS _ _ h4, ?_, ?_⟩
        · rcases List.mem_cons.1 hg with rfl | hg
          · exact ⟨by omega, by simp, by simp, getD_le_of h1 1, by simp⟩
          · exact hmono.2.1 g hg
        · have := hw 2 (by omega) hl
          simp only [foldWeight, List.map_cons, List.sum_cons, List.length_nil, Option.isSome_none, Bool.false_eq_true,
            if_false] at h5 ⊢
          omega
        · simp only [totalμ, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, Option.map_none,
            Option.getD_none] at h6 ⊢
          omega
      · have hl := hne 1 t1 (by omega)
        refine ⟨mem_drop_le h1 4, fun g hg => ?_, by simp,
          G.enter _ _ _ (getD_le_of h1 1) (getD_le_of h1 2) h4, ?_, ?_⟩
        · rcases List.mem_cons.1 hg with rfl | hg
          · refine ⟨hM, fun y hy => ?_, by simp, hM, by simp⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl | rfl <;> exact getD_le_of h1 _
          · exact hmono.2.1 g hg
        · have := hw 4 (by omega) hl
          simp only [foldWeight, List.map_cons, List.sum_cons, List.length_nil, Option.isSome_none, Bool.false_eq_true,
            if_false] at h5 ⊢
          omega
        · simp only [totalμ, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, Option.map_none,
            Option.getD_none] at h6 ⊢
          omega
      · have hl := hne 2 t2 (by omega)
        have hro := G.readout n (r.getD 1 0, r.getD 2 0, r.getD 3 0, r.getD 4 0) st (getD_le_of h1 1)
          (getD_le_of h1 2) (getD_le_of h1 3) (getD_le_of h1 4) h4
        have hμ := G.μreadout (r.getD 1 0, r.getD 2 0, r.getD 3 0, r.getD 4 0) st
        refine ⟨mem_drop_le h1 5, hmono.2.1, fun w hw => by simp at hw; subst hw; exact hro.1, hro.2, ?_, ?_⟩
        · have := hw 5 (by omega) hl
          simp only [foldWeight, Option.isSome_some, Option.isSome_none, if_true, Bool.false_eq_true, if_false] at h5 ⊢
          omega
        · simp only [totalμ, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none] at h6 ⊢
          omega
      · have hl := hne 3 t3 (by omega)
        have hco := G.corner n (r.getD 1 0) st (getD_le_of h1 1) h4
        have hμ := G.μcorner (r.getD 1 0) st
        refine ⟨mem_drop_le h1 2, hmono.2.1, fun w hw => by simp at hw; subst hw; exact hco.1, hco.2, ?_, ?_⟩
        · have := hw 2 (by omega) hl
          simp only [foldWeight, Option.isSome_some, Option.isSome_none, if_true, Bool.false_eq_true, if_false] at h5 ⊢
          omega
        · simp only [totalμ, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none] at h6 ⊢
          omega
      · exact hmono

/-- The invariant holds along the steps. -/
theorem downInv_iterate {M Lc : ℕ} (G : A.DownGood M QV QS μ c) (hM : 1 ≤ M) {x : FSt V S}
    (h : Inv QV QS μ c M Lc 0 x) :
    ∀ k, Inv QV QS μ c M Lc k (A.downStep^[k] x)
  | 0 => h
  | k + 1 => by
      rw [Function.iterate_succ_apply']
      exact downInv_step G hM (downInv_iterate G hM h k)

/-! ## The machine of the fold -/

variable (A)

/-- The steps of the machine, within the budget. -/
def downRunP (s₀ : S) (a b : ℕ) : Program (RTree × S) (FSt V S) (foldTreeInBits eS) (fstBits eV eS) :=
  repeatP (downStepP A) ([], [], none, s₀) a b initP ticksP

/-- **The machine of the fold with a rule on the way down**, within the budget `a (bits + 1)^b`. -/
def downTreeP (s₀ : S) (a b : ℕ) : Program (RTree × S) (V × S) (foldTreeInBits eS) (prodBitEncoding eV eS) :=
  ((optionGetD eV A.v₀).comp ((projectFirst (optionBitEncoding eV) eS).comp ((projectSecond _ _).comp
      ((projectSecond LNB _).comp (A.downRunP s₀ a b))))).fanout
    ((projectSecond (optionBitEncoding eV) eS).comp ((projectSecond _ _).comp ((projectSecond LNB _).comp
      (A.downRunP s₀ a b))))

theorem downStateAfter : ∀ (l : List ℕ) (x : FSt V S), stateAfter (downStepP A).run x l = A.downStep^[l.length] x
  | [], _ => rfl
  | e :: l, x => by
      rw [stateAfter, List.foldl_cons, ← stateAfter, downStepP_run, downStateAfter l, List.length_cons,
        Function.iterate_succ_apply]

/-- **The machine computes the fold with a rule on the way down**, when the rules keep bounds whose bits, with the
tokens, fit the budget. -/
theorem downTreeP_run (s₀ : S) (a b : ℕ) (t : RTree) (s : S) {QV : ℕ → V → Prop} {QS : ℕ → S → Prop} {μ : V → ℕ} {c : ℕ}
    (M B : ℕ) (G : A.DownGood M QV QS μ c) (hs : QS 0 s) (hM : 1 ≤ M) (htok : ∀ y ∈ t.code, y ≤ M)
    (hV : ∀ n ≤ 3 * t.code.length, ∀ v, QV n v → μ v ≤ 2 * c * n → eV.size v ≤ B)
    (hS : ∀ n ≤ 3 * t.code.length, ∀ s', QS n s' → eS.size s' ≤ B)
    (hbud : foldStateBound M t.code.length B ≤ a * ((foldTreeInBits eS).size (t, s) + 1) ^ b) :
    (A.downTreeP s₀ a b).run (t, s) = A.downTree t s := by
  have hinit : (initP (eV := eV) (eS := eS)).run (t, s) = (t.code, [], none, s) := rfl
  have hticks : (ticksP (eS := eS)).run (t, s) = t.code ++ (t.code ++ t.code) := by simp [ticksP]
  have hinv0 : Inv QV QS μ c M t.code.length 0 ((t.code, [], none, s) : FSt V S) :=
    ⟨htok, by simp, by simp, hs, by simp [foldWeight], by simp [totalμ]⟩
  have hrun : (A.downRunP s₀ a b).run (t, s) = A.downStep^[3 * t.code.length] (t.code, [], none, s) := by
    unfold downRunP
    rw [repeatP_run, hinit, hticks, downStateAfter]
    · congr 1; simp; omega
    · intro consumed remaining he
      rw [hinit, downStateAfter]
      have hl : consumed.length ≤ 3 * t.code.length := by
        have := congrArg List.length he; rw [hticks] at this; simp at this; omega
      refine le_trans (size_le (downInv_iterate G hM hinv0 _) (hV _ hl) (hS _ hl)) hbud
  have hfin := A.downStep_iterate t s (3 * t.code.length) (by have := FoldAlg.RTree.nodes_le_code t; omega)
  have e : (A.downTreeP s₀ a b).run (t, s) = (((A.downRunP s₀ a b).run (t, s)).2.2.1.getD A.v₀,
      ((A.downRunP s₀ a b).run (t, s)).2.2.2) := by simp [downTreeP]
  rw [e, hrun, hfin]
  rfl

end DownAlg

end SymPlGH.Paper.Section14Record
