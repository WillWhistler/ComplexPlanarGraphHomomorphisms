module

public import SymPlGH.Decision.Compile.Bal.ProgCode
public import SymPlGH.Decision.Compile.Bal.FamTok

/-!
# Programs for the map tests, the unitarity, the isometries and the tests of the listed maps

See Theorem 45.2 and Lemma 43.2. Programs computing, from a shape, the codes of the
formulas of the map tests (`slotsC_computable`), the unitarity of the passages (`unitC_computable`),
the isometry of the decompositions (`isoC_computable`), the tested pairs (`pairsC_computable`) and
the adjoints of the listed maps (`adjsC_computable`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace SymPlGH.Decision.Compile.Bal.Prog

open SymPlGH.Algorithm.Language Expr SymPlGH.Decision.RealTest SymPlGH.Decision.RealTest.Prog
open SymPlGH.Decision.Run SymPlGH.Decision.Run.Prog SymPlGH.Decision.Compile.Prog
open SymPlGH.Decision.Compile SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words

variable {Γ : List Ty}

/-- The codes of a family of formulas of a shape. -/
abbrev famT : Ty := .list (.list tokenT)

/-- `≤` on naturals. -/
def natLeB (a b : Expr Γ .nat) : Expr Γ .bool :=
  prim₂ (α := .nat) (β := .nat) (τ := .bool) (fun a b => decide (a ≤ b)) Primrec.nat_le.decide a b

/-- The program `natLeB` evaluates to `decide (a.eval env ≤ b.eval env)`. -/
@[simp] theorem eval_natLeB (env : Env Γ) (a b : Expr Γ .nat) :
    (natLeB a b).eval env = decide (a.eval env ≤ b.eval env) := rfl

/-- `Shape.bok`. -/
def bokE (S : Expr Γ shapeT) (b : Expr Γ bmT) : Expr Γ .bool :=
  and (natLeB (fst b) (nremE S)) (natLeB (fst (snd b)) (nremE S))

/-- The program `bokE` evaluates to `Shape.bok (S.eval env) (b.eval env)`. -/
@[simp] theorem eval_bokE (env : Env Γ) (S : Expr Γ shapeT) (b : Expr Γ bmT) :
    (bokE S b).eval env = Shape.bok (S.eval env) (b.eval env) := rfl

/-- The remainder code of `k` is `nsym + k` when `k` codes a remainder letter, and zero otherwise. -/
theorem rcodeN_eq (s : Shape) (k : ℕ) :
    s.rcodeN k = if k ≠ 0 ∧ k - 1 < s.nrem then s.nsym + k else 0 := by
  have h := rl_odec s k
  unfold Shape.rl at h
  unfold Shape.rcodeN
  split_ifs at h ⊢ <;> simpa using h

/-- `Shape.rcodeN`. -/
def rcodeNE (S : Expr Γ shapeT) (k : Expr Γ .nat) : Expr Γ .nat :=
  .cond (and (not (natEq k (.const 0))) (natLt (natSub k (.const 1)) (nremE S))) (natAdd (nsymE S) k) (.const 0)

/-- The program `rcodeNE` evaluates to `Shape.rcodeN (S.eval env) (k.eval env)`. -/
@[simp] theorem eval_rcodeNE (env : Env Γ) (S : Expr Γ shapeT) (k : Expr Γ .nat) :
    (rcodeNE S k).eval env = Shape.rcodeN (S.eval env) (k.eval env) := by
  rw [rcodeN_eq]
  by_cases h0 : k.eval env = 0
  · simp [rcodeNE, h0]
  · by_cases h1 : k.eval env - 1 < Shape.nrem (S.eval env) <;> simp [rcodeNE, h0, h1]

/-- Lists of one and two numbers. -/
def ln1 (a : Expr Γ .nat) : Expr Γ (.list .nat) := cons a nil
/-- The two-element list `[a, b]`, as an expression. -/
def ln2 (a b : Expr Γ .nat) : Expr Γ (.list .nat) := cons a (cons b nil)

/-- The program `ln1` evaluates to `[a.eval env]`. -/
@[simp] theorem eval_ln1 (env : Env Γ) (a : Expr Γ .nat) : (ln1 a).eval env = [a.eval env] := rfl
/-- The program `ln2` evaluates to `[a.eval env, b.eval env]`. -/
@[simp] theorem eval_ln2 (env : Env Γ) (a b : Expr Γ .nat) :
    (ln2 a b).eval env = [a.eval env, b.eval env] := rfl

/-- `a + 1`. -/
def succE (a : Expr Γ .nat) : Expr Γ .nat := natAdd a (.const 1)

/-- The program `succE` evaluates to `a.eval env + 1`. -/
@[simp] theorem eval_succE (env : Env Γ) (a : Expr Γ .nat) : (succE a).eval env = a.eval env + 1 := rfl

/-! ### Map tests -/

/-- The codes of `Shape.slotsF`. -/
def slotsP : Expr [shapeT] famT :=
  append (append (append (append (append
    (flatMap (range (nsymE v0)) (map (range (nsymE v1))
      (slotFE v2 (ln2 (succE v1) (succE v0)) (ln2 (succE v0) (succE v1)) (swapIdxE v2 v1 v0))))
    (flatMap (range (nsymE v0)) (map (range (nremE v1))
      (slotFE v2 (ln2 (succE v1) (succE (natAdd (nsymE v2) v0))) (ln2 (succE (natAdd (nsymE v2) v0)) (succE v1))
        (passIdxE v2 v1 v0)))))
    (map (filter (bmapsE v0) (and (natLeB (fst v0) (nremE v1)) (natLeB (fst (snd v0)) (nremE v1))))
      (slotFE v1 (cons (rcodeNE v1 (fst v0)) (slTE v1 (fst (snd (snd v0))))) (ln1 (rcodeNE v1 (fst (snd v0))))
        (snd (snd (snd v0))))))
    (flatMap (range (succE (nremE v0))) (flatMap (range (nremE v1)) (map (eblkE v2 v1 v0)
      (slotFE v3 (ln2 (rcodeNE v3 v2) (succE (natAdd (nsymE v3) v1)))
        (cons (rcodeNE v3 (fst v0)) (slTE v3 (fst (snd v0)))) (snd (snd v0)))))))
    (map (allSymBE v0) (slotFE v1 (slTE v1 (fst v0)) (slTE v1 (fst (snd v0))) (snd (snd v0)))))
    (map (catGensE v0) (slotFE v1 (glCE v1 (fst v0)) (glCE v1 (fst (snd v0))) (snd (snd v0))))

set_option maxHeartbeats 2000000 in
/-- The program `slotsP` evaluates to `(s.slotsF s.mvar).map RFormula.code`. -/
theorem eval_slotsP (s : Shape) : slotsP.eval (s, ()) = (s.slotsF s.mvar).map RFormula.code := by
  simp [slotsP, Shape.slotsF, List.map_flatMap, List.map_filter, Function.comp_def]
  rfl

set_option maxHeartbeats 2000000 in
/-- **The codes of the map tests are computable.** -/
theorem slotsC_computable : TComputable shapeT famT fun s => (Shape.slotsF s (Shape.mvar s)).map RFormula.code :=
  tcomp_of slotsP rfl _ eval_slotsP

/-! ### Unitarity and isometry -/

/-- The code of `Shape.unitaryAt`. -/
def unitaryE (S : Expr Γ shapeT) (lX lY : Expr Γ (.list .nat)) (F : Expr Γ smT) : Expr Γ (.list tokenT) :=
  andCodeE (cons (eqAtE S lX lX (scompE S lX lY lX (sadjE S lX lY F) F) (sPE S lX))
    (cons (eqAtE S lY lY (scompE S lY lX lY F (sadjE S lX lY F)) (sPE S lY)) nil))

/-- The program `unitaryE` evaluates to `Shape.unitaryAt` at the values of its arguments. -/
@[simp] theorem eval_unitaryE (env : Env Γ) (S : Expr Γ shapeT) (lX lY : Expr Γ (.list .nat)) (F : Expr Γ smT) :
    (unitaryE S lX lY F).eval env =
      (Shape.unitaryAt (S.eval env) (Shape.mvar (S.eval env)) (lX.eval env) (lY.eval env) (F.eval env)).code := by
  simp [unitaryE, Shape.unitaryAt, code_andF]

/-- The codes of `Shape.unitF`. -/
def unitP : Expr [shapeT] famT :=
  append
    (flatMap (range (nsymE v0)) (map (range (nsymE v1))
      (unitaryE v2 (ln2 (succE v1) (succE v0)) (ln2 (succE v0) (succE v1)) (mvarE v2 (swapIdxE v2 v1 v0)))))
    (flatMap (range (nsymE v0)) (map (range (nremE v1))
      (unitaryE v2 (ln2 (succE v1) (succE (natAdd (nsymE v2) v0))) (ln2 (succE (natAdd (nsymE v2) v0)) (succE v1))
        (mvarE v2 (passIdxE v2 v1 v0)))))

set_option maxHeartbeats 2000000 in
/-- The program `unitP` evaluates to `(s.unitF s.mvar).map RFormula.code`. -/
theorem eval_unitP (s : Shape) : unitP.eval (s, ()) = (s.unitF s.mvar).map RFormula.code := by
  simp [unitP, Shape.unitF, List.map_flatMap, Function.comp_def]

set_option maxHeartbeats 2000000 in
/-- **The codes of the unitarity tests are computable.** -/
theorem unitC_computable : TComputable shapeT famT fun s => (Shape.unitF s (Shape.mvar s)).map RFormula.code :=
  tcomp_of unitP rfl _ eval_unitP

/-- The codes of `Shape.isoF`. -/
def isoP : Expr [shapeT] famT :=
  flatMap (range (succE (nremE v0))) (map (range (nremE v1))
    (eqAtE v2 (ln2 (rcodeNE v2 v1) (succE (natAdd (nsymE v2) v0))) (ln2 (rcodeNE v2 v1) (succE (natAdd (nsymE v2) v0)))
      (sumSE (cszE v2 (ln2 (rcodeNE v2 v1) (succE (natAdd (nsymE v2) v0))))
        (cszE v2 (ln2 (rcodeNE v2 v1) (succE (natAdd (nsymE v2) v0))))
        (map (eblkE v2 v1 v0)
          (scompE v3 (ln2 (rcodeNE v3 v2) (succE (natAdd (nsymE v3) v1)))
            (cons (rcodeNE v3 (fst v0)) (slTE v3 (fst (snd v0))))
            (ln2 (rcodeNE v3 v2) (succE (natAdd (nsymE v3) v1)))
            (sadjE v3 (ln2 (rcodeNE v3 v2) (succE (natAdd (nsymE v3) v1)))
              (cons (rcodeNE v3 (fst v0)) (slTE v3 (fst (snd v0)))) (mvarE v3 (snd (snd v0))))
            (mvarE v3 (snd (snd v0))))))
      (sPE v2 (ln2 (rcodeNE v2 v1) (succE (natAdd (nsymE v2) v0))))))

set_option maxHeartbeats 2000000 in
/-- The program `isoP` evaluates to `(s.isoF s.mvar).map RFormula.code`. -/
theorem eval_isoP (s : Shape) : isoP.eval (s, ()) = (s.isoF s.mvar).map RFormula.code := by
  simp [isoP, Shape.isoF, List.map_flatMap, Function.comp_def]

set_option maxHeartbeats 2000000 in
/-- **The codes of the isometry tests are computable.** -/
theorem isoC_computable : TComputable shapeT famT fun s => (Shape.isoF s (Shape.mvar s)).map RFormula.code :=
  tcomp_of isoP rfl _ eval_isoP

/-! ### Pairs and adjoints -/

/-- The codes of `Shape.pairsT`. -/
def pairsP : Expr [shapeT] famT :=
  flatMap (bmapsE v0) (flatMap (bmapsE v1)
    (.cond (and (bokE v2 v1) (and (bokE v2 v0) (natEq (fst (snd v1)) (fst v0))))
      (cons (lmemE v2 (fst v1)
          (append (append (nrmE v2 (fst (snd (snd v1)))) (nrmE v2 (fst (snd (snd v0))))) (ln1 (.const 1)))
          (fst (snd v0)) (ln1 (.const 0))
          (spairE v2 (rlNE v2 (fst v1)) (slTE v2 (fst (snd (snd v1)))) (slTE v2 (fst (snd (snd v0))))
            (rlNE v2 (fst (snd v1))) (rlNE v2 (fst (snd v0))) (mvarE v2 (snd (snd (snd v1))))
            (mvarE v2 (snd (snd (snd v0))))))
        nil)
      nil))

set_option maxHeartbeats 2000000 in
/-- The program `pairsP` evaluates to `(s.pairsF s.mvar).map RFormula.code`. -/
theorem eval_pairsP (s : Shape) : pairsP.eval (s, ()) = (s.pairsF s.mvar).map RFormula.code := by
  rw [← Shape.pairsT_eq]
  simp only [pairsP, Shape.pairsT, List.map_flatMap, eval_flatMap, eval_bmapsE, eval_v0, eval_v1]
  refine List.flatMap_congr fun b _ => List.flatMap_congr fun b' _ => ?_
  by_cases h : s.bok b = true ∧ s.bok b' = true ∧ b.2.1 = b'.1
  · rw [ite_of h]
    simp [h.1, h.2.1, h.2.2]
  · rw [ite_of_not h]
    by_cases h₁ : s.bok b = true
    · by_cases h₂ : s.bok b' = true
      · have h₃ : ¬ b.2.1 = b'.1 := fun h₃ => h ⟨h₁, h₂, h₃⟩
        simp [h₁, h₂, h₃]
      · simp [h₁, h₂]
    · simp [h₁]

set_option maxHeartbeats 2000000 in
/-- **The codes of the pair tests are computable.** -/
theorem pairsC_computable : TComputable shapeT famT fun s => (Shape.pairsF s (Shape.mvar s)).map RFormula.code :=
  tcomp_of pairsP rfl _ eval_pairsP

/-- The codes of `Shape.adjsT`. -/
def adjsP : Expr [shapeT] famT :=
  flatMap (bmapsE v0)
    (.cond (bokE v1 v0)
      (cons (lmemE v1 (fst (snd v0)) (ln1 (.const 0)) (fst v0) (fst (snd (snd v0)))
          (sstarE v1 (rlNE v1 (fst v0)) (slTE v1 (fst (snd (snd v0)))) (rlNE v1 (fst (snd v0)))
            (mvarE v1 (snd (snd (snd v0))))))
        nil)
      nil)

set_option maxHeartbeats 2000000 in
/-- The program `adjsP` evaluates to `(s.adjsF s.mvar).map RFormula.code`. -/
theorem eval_adjsP (s : Shape) : adjsP.eval (s, ()) = (s.adjsF s.mvar).map RFormula.code := by
  rw [← Shape.adjsT_eq]
  simp only [adjsP, Shape.adjsT, List.map_flatMap, eval_flatMap, eval_bmapsE, eval_v0]
  refine List.flatMap_congr fun b _ => ?_
  by_cases h : s.bok b = true <;> simp [h]

set_option maxHeartbeats 2000000 in
/-- **The codes of the adjoint tests are computable.** -/
theorem adjsC_computable : TComputable shapeT famT fun s => (Shape.adjsF s (Shape.mvar s)).map RFormula.code :=
  tcomp_of adjsP rfl _ eval_adjsP

end SymPlGH.Decision.Compile.Bal.Prog
