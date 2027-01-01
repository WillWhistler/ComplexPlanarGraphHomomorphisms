module

public import SymPlGH.Even.Direct.Tag3.Tag3ProgClear

/-!
# The clearing of a white bigon, as a program

See Theorem 14.10: the clearing of a white bigon is eight steps on the
drawing and its drawing data (`ReplayTable.tag3ClearD`): the passes of the corners of the two deleted darts, the
clearings of the stems of the two surviving corners after their COPY nodes are read from them, the bundling of the
stem of the deleted `P` from its root (after a strip on the empty word when it is bare) and the bundling of the stem
of the deleted `Q` from its corner (a strip on the empty word when it is bare). The program runs the step programs in
this order on a context of the darts read off the live map (`clearCtx`): the darts of the bigon and of the surviving
corners with their faces, shores, names and vertices, the base, the empty word and the darts after the surviving
corners at their vertices. On the clearing data of a drawing and a table it writes data with the drawing data of the
clearing (`tag3ClearProg_sameCore`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct.CoreProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record SymPlGH.Record.Direct
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run singleProgram singleProgram_run consP consP_run)

/-! ## The bundlings of the deleted darts -/

section Ctx

variable {I : Type} {eI : BitEncoding I}

/-- The state of a step input. -/
def sxSt (x : Program I ClrStepIn eI clrStepInB) : Program I CS eI cSB := (projectFirst cSB _).comp x

/-- Running the program `sxSt x` on `i` returns `(x.run i).1`. -/
@[simp] theorem sxSt_run (x : Program I ClrStepIn eI clrStepInB) (i : I) : (sxSt x).run i = (x.run i).1 := rfl

/-- **A step input with the state `st` and the step `kk`**, the dart, base, empty word and darts of `x`. -/
def withK (x : Program I ClrStepIn eI clrStepInB) (kk : ℕ) (st : Program I CS eI cSB) :
    Program I ClrStepIn eI clrStepInB :=
  st.fanout ((sxC x).fanout (((sxB x).fanout ((natProgram kk).fanout (sxE x))).fanout (sxDs x)))

/-- Running the step setter replaces the step count of the context. -/
@[simp] theorem withK_run (x : Program I ClrStepIn eI clrStepInB) (kk : ℕ) (st : Program I CS eI cSB) (i : I) :
    (withK x kk st).run i =
      (st.run i, ((x.run i).2.1, (((x.run i).2.2.1.1, (kk, (x.run i).2.2.1.2.2)), (x.run i).2.2.2))) := rfl

end Ctx

/-- **The bundling of the stem of the dart from its root at the step `5`**, after a strip on the empty word at the
step `4` when the stem is bare (the last step of `ReplayTable.tag3ClearP`). -/
def d5Program (C : CoreLabels) : Program ClrStepIn CS clrStepInB cSB :=
  let x := xS
  ifProgram (isNilProgram (ddStemProgram (tabAtProgram (sxT x) (sxI x))))
    ((bunRootProgram C).comp (withK x 5 ((rotInsProgram C).comp (withK x 4 (sxSt x)))))
    ((bunRootProgram C).comp (withK x 5 (sxSt x)))

/-- **The bundling of the stem of the dart**: a strip on the empty word at the step `6` when the stem is bare, the
bundling from the corner at the step `7` otherwise (the last step of `ReplayTable.tag3ClearD`). -/
def d6Program (C : CoreLabels) : Program ClrStepIn CS clrStepInB cSB :=
  let x := xS
  ifProgram (isNilProgram (ddStemProgram (tabAtProgram (sxT x) (sxI x))))
    ((rotInsProgram C).comp (withK x 6 (sxSt x)))
    ((bunCornerProgram C).comp (withK x 7 (sxSt x)))

/-- Running the fifth dart program, by whether the stem is empty. -/
theorem d5Program_run (C : CoreLabels) (s : CS) (c : DartCtx) (b kk e₀ : ℕ) (ds : List ℕ) :
    (d5Program C).run (s, (c, ((b, (kk, e₀)), ds))) =
      if (tabAt s.2 c.1).2.2.2.1 = [] then
        (bunRootProgram C).run ((rotInsProgram C).run (s, (c, ((b, (4, e₀)), ds))), (c, ((b, (5, e₀)), ds)))
      else (bunRootProgram C).run (s, (c, ((b, (5, e₀)), ds))) := by
  simp only [d5Program, ifProgram_run, isNilProgram_run, ddStemProgram_run, tabAtProgram_run, sxT_run, sxI_run, Program.identity_run,
    Program.comp_run, withK_run, sxSt_run]
  by_cases h : (tabAt s.2 c.1).2.2.2.1 = [] <;> simp [h]

/-- Running the sixth dart program, by whether the stem is empty. -/
theorem d6Program_run (C : CoreLabels) (s : CS) (c : DartCtx) (b kk e₀ : ℕ) (ds : List ℕ) :
    (d6Program C).run (s, (c, ((b, (kk, e₀)), ds))) =
      if (tabAt s.2 c.1).2.2.2.1 = [] then (rotInsProgram C).run (s, (c, ((b, (6, e₀)), ds)))
      else (bunCornerProgram C).run (s, (c, ((b, (7, e₀)), ds))) := by
  simp only [d6Program, ifProgram_run, isNilProgram_run, ddStemProgram_run, tabAtProgram_run, sxT_run, sxI_run, Program.identity_run,
    Program.comp_run, withK_run, sxSt_run]
  by_cases h : (tabAt s.2 c.1).2.2.2.1 = [] <;> simp [h]

section Writers

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The last step of `ReplayTable.tag3ClearP` at the dart `i`. -/
def d5D (M : LiveMap) (D : ClearData) (i b e₀ : ℕ) : ClearData :=
  if D.stem i = [] then
    T.bundleRootD M (T.insertRootD M (T.rotateD D (M.vertex i) (rotateAt (D.root i) (D.legs (M.vertex i)))) i
      (rotateAt (D.root i) (D.legs (M.vertex i))).tail b 4 e₀) i b 5 e₀
  else T.bundleRootD M D i b 5 e₀

/-- The last step of `ReplayTable.tag3ClearD` at the dart `i`. -/
def d6D (M : LiveMap) (D : ClearData) (i b e₀ : ℕ) : ClearData :=
  if D.stem i = [] then
    T.insertRootD M (T.rotateD D (M.vertex i) (rotateAt (D.root i) (D.legs (M.vertex i)))) i
      (rotateAt (D.root i) (D.legs (M.vertex i))).tail b 6 e₀
  else T.bundleCornerD M D i b 7 e₀

/-- The fifth dart step keeps the core. -/
theorem d5D_sameCore (M : LiveMap) {D D' : ClearData} (h : D.SameCore D') (i b e₀ : ℕ) :
    (d5D T M D i b e₀).SameCore (d5D T M D' i b e₀) := by
  unfold d5D
  rw [← h.stem]
  exact ClearData.SameCore.ite (T.bundleRootD_sameCore M (T.rotateInsert_sameCore M h i b 4 e₀) i b 5 e₀)
    (T.bundleRootD_sameCore M h i b 5 e₀)

/-- The sixth dart step keeps the core. -/
theorem d6D_sameCore (M : LiveMap) {D D' : ClearData} (h : D.SameCore D') (i b e₀ : ℕ) :
    (d6D T M D i b e₀).SameCore (d6D T M D' i b e₀) := by
  unfold d6D
  rw [← h.stem]
  exact ClearData.SameCore.ite (T.rotateInsert_sameCore M h i b 6 e₀) (T.bundleCornerD_sameCore M h i b 7 e₀)

/-- The fifth dart program has the core of the fifth dart step. -/
theorem d5Program_sameCore (M : LiveMap) (m : Macro) (t : DataTab) (i b kk e₀ : ℕ) (ds : List ℕ) :
    (d5D T M (toClear m t) i b e₀).SameCore
      (toClearS ((d5Program (ofTable T)).run ((m, t), (dartCtx M i, ((b, (kk, e₀)), ds))))) := by
  rw [d5Program_run]
  by_cases hs : (tabAt t i).2.2.2.1 = []
  · have e : (tabAt (m, t).2 (dartCtx M i).1).2.2.2.1 = [] := hs
    simp only [e, ↓reduceIte]
    have h₁ := rotInsProgram_sameCore T M m t i b 4 e₀ ds
    have h₂ := (T.bundleRootD_sameCore M h₁ i b 5 e₀).trans
      (bunRootProgram_sameCore T M _ _ i b 5 e₀ ds)
    have hD : d5D T M (toClear m t) i b e₀ = T.bundleRootD M (T.insertRootD M (T.rotateD (toClear m t) (M.vertex i)
        (rotateAt ((toClear m t).root i) ((toClear m t).legs (M.vertex i)))) i
        (rotateAt ((toClear m t).root i) ((toClear m t).legs (M.vertex i))).tail b 4 e₀) i b 5 e₀ := by
      simp [d5D, hs]
    rw [hD]
    exact h₂
  · have e : ¬ (tabAt (m, t).2 (dartCtx M i).1).2.2.2.1 = [] := hs
    simp only [e, ↓reduceIte]
    have hD : d5D T M (toClear m t) i b e₀ = T.bundleRootD M (toClear m t) i b 5 e₀ := by
      simp [d5D, hs]
    rw [hD]
    exact bunRootProgram_sameCore T M m t i b 5 e₀ ds

/-- The sixth dart program has the core of the sixth dart step. -/
theorem d6Program_sameCore (M : LiveMap) (m : Macro) (t : DataTab) (i b kk e₀ : ℕ) (ds : List ℕ) :
    (d6D T M (toClear m t) i b e₀).SameCore
      (toClearS ((d6Program (ofTable T)).run ((m, t), (dartCtx M i, ((b, (kk, e₀)), ds))))) := by
  rw [d6Program_run]
  by_cases hs : (tabAt t i).2.2.2.1 = []
  · have e : (tabAt (m, t).2 (dartCtx M i).1).2.2.2.1 = [] := hs
    simp only [e, ↓reduceIte]
    have hD : d6D T M (toClear m t) i b e₀ = T.insertRootD M (T.rotateD (toClear m t) (M.vertex i)
        (rotateAt ((toClear m t).root i) ((toClear m t).legs (M.vertex i)))) i
        (rotateAt ((toClear m t).root i) ((toClear m t).legs (M.vertex i))).tail b 6 e₀ := by
      simp [d6D, hs]
    rw [hD]
    exact rotInsProgram_sameCore T M m t i b 6 e₀ ds
  · have e : ¬ (tabAt (m, t).2 (dartCtx M i).1).2.2.2.1 = [] := hs
    simp only [e, ↓reduceIte]
    have hD : d6D T M (toClear m t) i b e₀ = T.bundleCornerD M (toClear m t) i b 7 e₀ := by
      simp [d6D, hs]
    rw [hD]
    exact bunCornerProgram_sameCore T M m t i b 7 e₀ ds

end Writers

/-! ## The clearing -/

/-- **The context of the clearing**: the darts of the deleted `P` and `Q` and of the surviving corners after them,
the base and the empty word, and the darts after the surviving corners at their vertices. -/
abbrev ClearCtx := (DartCtx × (DartCtx × (DartCtx × DartCtx))) × ((ℕ × ℕ) × (List ℕ × List ℕ))

/-- The encoding of the context of the clearing. -/
abbrev CCB : BitEncoding ClearCtx :=
  prodBitEncoding (prodBitEncoding dartCB (prodBitEncoding dartCB (prodBitEncoding dartCB dartCB)))
    (prodBitEncoding (prodBitEncoding NB NB) (prodBitEncoding nsB nsB))

/-- The context of the clearing of the white bigon at `d`. -/
def clearCtx (M : LiveMap) (d b e₀ : ℕ) (dsx dsy : List ℕ) : ClearCtx :=
  ((dartCtx M (M.bigonP d), (dartCtx M (M.bigonQ d), (dartCtx M (M.face (M.bigonQ d)),
    dartCtx M (M.face (M.bigonP d))))), ((b, e₀), (dsx, dsy)))

/-- The input of the clearing: a state and a context. -/
abbrev ClrPIn := CS × ClearCtx

/-- The encoding of the input of the clearing. -/
abbrev clrPInB : BitEncoding ClrPIn := prodBitEncoding cSB CCB

/-- The input of a step of the clearing from a state, a dart, a step and a list of darts. -/
def clrStepIn (st : Program ClrPIn CS clrPInB cSB) (c : Program ClrPIn DartCtx clrPInB dartCB) (kk : ℕ)
    (ds : Program ClrPIn (List ℕ) clrPInB nsB) : Program ClrPIn ClrStepIn clrPInB clrStepInB :=
  let nums := (projectSecond _ _).comp (projectSecond cSB CCB)
  st.fanout (c.fanout ((((projectFirst NB NB).comp ((projectFirst _ _).comp nums)).fanout ((natProgram kk).fanout
    ((projectSecond NB NB).comp ((projectFirst _ _).comp nums)))).fanout ds))

/-- Running the program `clrStepIn st c kk ds` on `y` returns `(st.run y, (c.run y, ((y.2.2.1.1,
(kk, y.2.2.1.2)), ds.run y)))`. -/
@[simp] theorem clrStepIn_run (st : Program ClrPIn CS clrPInB cSB) (c : Program ClrPIn DartCtx clrPInB dartCB) (kk : ℕ)
    (ds : Program ClrPIn (List ℕ) clrPInB nsB) (y : ClrPIn) :
    (clrStepIn st c kk ds).run y = (st.run y, (c.run y, ((y.2.2.1.1, (kk, y.2.2.1.2)), ds.run y))) := rfl

section Stages

variable (C : CoreLabels)

/-- The darts of the context: the deleted `P`. -/
def ccProgram : Program ClrPIn DartCtx clrPInB dartCB :=
  (projectFirst dartCB _).comp ((projectFirst _ _).comp (projectSecond cSB CCB))
/-- The deleted `Q`. -/
def ccQ : Program ClrPIn DartCtx clrPInB dartCB :=
  (projectFirst dartCB _).comp ((projectSecond dartCB _).comp ((projectFirst _ _).comp (projectSecond cSB CCB)))
/-- The surviving corner after `Q`. -/
def ccPS : Program ClrPIn DartCtx clrPInB dartCB :=
  (projectFirst dartCB dartCB).comp ((projectSecond dartCB _).comp ((projectSecond dartCB _).comp
    ((projectFirst _ _).comp
    (projectSecond cSB CCB))))
/-- The surviving corner after `P`. -/
def ccQS : Program ClrPIn DartCtx clrPInB dartCB :=
  (projectSecond dartCB dartCB).comp ((projectSecond dartCB _).comp ((projectSecond dartCB _).comp
    ((projectFirst _ _).comp
    (projectSecond cSB CCB))))
/-- The darts after the surviving corner after `Q`. -/
def ccX : Program ClrPIn (List ℕ) clrPInB nsB :=
  (projectFirst nsB nsB).comp ((projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond cSB CCB)))
/-- The darts after the surviving corner after `P`. -/
def ccY : Program ClrPIn (List ℕ) clrPInB nsB :=
  (projectSecond nsB nsB).comp ((projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond cSB CCB)))
/-- No darts. -/
def ccNone : Program ClrPIn (List ℕ) clrPInB nsB := constant _ _ []

/-- The state after the pass of `P` (step `0`). -/
def clrS₁ : Program ClrPIn CS clrPInB cSB := (passP C).comp (clrStepIn (projectFirst cSB CCB) ccProgram 0 ccNone)
/-- The state after the pass of `Q` (step `1`). -/
def clrS₂ : Program ClrPIn CS clrPInB cSB := (passP C).comp (clrStepIn (clrS₁ C) ccQ 1 ccNone)
/-- The state after the COPY node of the corner after `Q` is read from it. -/
def clrS₂r : Program ClrPIn CS clrPInB cSB := (rotRootProgram C).comp (clrStepIn (clrS₂ C) ccPS 2 ccX)
/-- The state after the clearing of the corner after `Q` (step `2`). -/
def clrS₃ : Program ClrPIn CS clrPInB cSB := (rootP C).comp (clrStepIn (clrS₂r C) ccPS 2 ccX)
/-- The state after the COPY node of the corner after `P` is read from it. -/
def clrS₃r : Program ClrPIn CS clrPInB cSB := (rotRootProgram C).comp (clrStepIn (clrS₃ C) ccQS 3 ccY)
/-- The state after the clearing of the corner after `P` (step `3`). -/
def clrS₄ : Program ClrPIn CS clrPInB cSB := (rootP C).comp (clrStepIn (clrS₃r C) ccQS 3 ccY)
/-- The state after the bundling of `P` (steps `4`, `5`). -/
def clrS₅ : Program ClrPIn CS clrPInB cSB := (d5Program C).comp (clrStepIn (clrS₄ C) ccProgram 5 ccNone)

/-- **The clearing of a white bigon** (`ReplayTable.tag3ClearD`): the eight steps in order. -/
def tag3ClearProg : Program ClrPIn CS clrPInB cSB := (d6Program C).comp (clrStepIn (clrS₅ C) ccQ 7 ccNone)

end Stages

section Writers

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The pass program has the core of the clearing pass, from any clearing state. -/
theorem passProgram_sameCoreS (M : LiveMap) (s : CS) (i b kk e₀ : ℕ) (ds : List ℕ) :
    (T.clearPassD M (toClearS s) i b kk e₀).SameCore
      (toClearS ((passP (ofTable T)).run (s, (dartCtx M i, ((b, (kk, e₀)), ds))))) := by
  obtain ⟨m, t⟩ := s
  exact passProgram_sameCore T M m t i b kk e₀ ds

/-- The root rotation program has the core of the rotation, from any clearing state. -/
theorem rotRootProgram_sameCoreS (M : LiveMap) (s : CS) (i : ℕ) (nums : ℕ × (ℕ × ℕ)) (ds : List ℕ) :
    (T.rotateD (toClearS s) (M.vertex i) ((i :: ds).map (toClearS s).root)).SameCore
      (toClearS ((rotRootProgram (ofTable T)).run (s, (dartCtx M i, (nums, ds))))) := by
  obtain ⟨m, t⟩ := s
  exact rotRootProgram_sameCore T M m t i nums ds

/-- The root program has the core of the root clearing, from any clearing state. -/
theorem rootProgram_sameCoreS (M : LiveMap) (s : CS) (i : ℕ) (ds : List ℕ) (b kk e₀ : ℕ) :
    (T.clearRootD M (toClearS s) i ds b kk e₀).SameCore
      (toClearS ((rootP (ofTable T)).run (s, (dartCtx M i, ((b, (kk, e₀)), ds))))) := by
  obtain ⟨m, t⟩ := s
  exact rootProgram_sameCore T M m t i ds b kk e₀

/-- The fifth dart program has the core of the fifth dart step, from any clearing state. -/
theorem d5Program_sameCoreS (M : LiveMap) (s : CS) (i b kk e₀ : ℕ) (ds : List ℕ) :
    (d5D T M (toClearS s) i b e₀).SameCore
      (toClearS ((d5Program (ofTable T)).run (s, (dartCtx M i, ((b, (kk, e₀)), ds))))) := by
  obtain ⟨m, t⟩ := s
  exact d5Program_sameCore T M m t i b kk e₀ ds

/-- The sixth dart program has the core of the sixth dart step, from any clearing state. -/
theorem d6Program_sameCoreS (M : LiveMap) (s : CS) (i b kk e₀ : ℕ) (ds : List ℕ) :
    (d6D T M (toClearS s) i b e₀).SameCore
      (toClearS ((d6Program (ofTable T)).run (s, (dartCtx M i, ((b, (kk, e₀)), ds))))) := by
  obtain ⟨m, t⟩ := s
  exact d6Program_sameCore T M m t i b kk e₀ ds

set_option maxRecDepth 4000 in
/-- **The program of the clearing writes the clearing** (Theorem 14.10): on the clearing data of a drawing and a table,
the state it computes has the drawing data of `ReplayTable.tag3ClearD`. -/
theorem tag3ClearProg_sameCore (M : LiveMap) (m : Macro) (t : DataTab) (d b e₀ : ℕ) (dsx dsy : List ℕ) :
    (T.tag3ClearD M (toClear m t) d b e₀ dsx dsy).SameCore
      (toClearS ((tag3ClearProg (ofTable T)).run ((m, t), clearCtx M d b e₀ dsx dsy))) := by
  set C := ofTable T
  set y : ClrPIn := ((m, t), clearCtx M d b e₀ dsx dsy)
  have h₁ : ClearData.SameCore _ (toClearS ((clrS₁ C).run y)) := passProgram_sameCore T M m t (M.bigonP d) b 0 e₀ []
  have h₂ : ClearData.SameCore _ (toClearS ((clrS₂ C).run y)) :=
    (T.clearPassD_sameCore M h₁ (M.bigonQ d) b 1 e₀).trans
      (passProgram_sameCoreS T M ((clrS₁ C).run y) (M.bigonQ d) b 1 e₀ [])
  have h₂r : ClearData.SameCore _ (toClearS ((clrS₂r C).run y)) :=
    (T.rotateRoot_sameCore h₂ M (M.face (M.bigonQ d)) dsx).trans
      (rotRootProgram_sameCoreS T M ((clrS₂ C).run y) (M.face (M.bigonQ d)) (b, (2, e₀)) dsx)
  have h₃ : ClearData.SameCore _ (toClearS ((clrS₃ C).run y)) :=
    (T.clearRootD_sameCore M h₂r (M.face (M.bigonQ d)) dsx b 2 e₀).trans
      (rootProgram_sameCoreS T M ((clrS₂r C).run y) (M.face (M.bigonQ d)) dsx b 2 e₀)
  have h₃r : ClearData.SameCore _ (toClearS ((clrS₃r C).run y)) :=
    (T.rotateRoot_sameCore h₃ M (M.face (M.bigonP d)) dsy).trans
      (rotRootProgram_sameCoreS T M ((clrS₃ C).run y) (M.face (M.bigonP d)) (b, (3, e₀)) dsy)
  have h₄ : ClearData.SameCore _ (toClearS ((clrS₄ C).run y)) :=
    (T.clearRootD_sameCore M h₃r (M.face (M.bigonP d)) dsy b 3 e₀).trans
      (rootProgram_sameCoreS T M ((clrS₃r C).run y) (M.face (M.bigonP d)) dsy b 3 e₀)
  have h₅ : ClearData.SameCore _ (toClearS ((clrS₅ C).run y)) :=
    (d5D_sameCore T M h₄ (M.bigonP d) b e₀).trans
      (d5Program_sameCoreS T M ((clrS₄ C).run y) (M.bigonP d) b 5 e₀ [])
  exact (d6D_sameCore T M h₅ (M.bigonQ d) b e₀).trans
    (d6Program_sameCoreS T M ((clrS₅ C).run y) (M.bigonQ d) b 7 e₀ [])

end Writers

end SymPlGH.Record.Direct.CoreProg
