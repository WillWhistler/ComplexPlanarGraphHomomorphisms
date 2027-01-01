module

public import SymPlGH.Decision.Compile.Bal.ProgFam1

/-!
# Programs for the tests of the decompositions, the slides, the passages and the contexts

See Theorem 45.2 and Lemma 43.2. Programs computing, from a shape, the codes of the
formulas of the remainder tests (`remC_computable`), the range tests (`rangeC_computable`), the
prefix tests (`pfxC_computable`), the slides (`slideC_computable`), the passages
(`passC_computable`), the slides of the generators of the whole category (`catSlideC_computable`)
and the context tests (`ctxC_computable`), through their restatements on data (`Shape.remT`, ...).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace SymPlGH.Decision.Compile.Bal.Prog

open SymPlGH.Algorithm.Language Expr SymPlGH.Decision.RealTest SymPlGH.Decision.RealTest.Prog
open SymPlGH.Decision.Run SymPlGH.Decision.Run.Prog SymPlGH.Decision.Compile.Prog
open SymPlGH.Decision.Compile SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words

variable {Γ : List Ty}

/-- Products of token words: `nrm u ++ nrm v ++ [1]`. -/
def catTokE (S : Expr Γ shapeT) (u v : Expr Γ (.list .nat)) : Expr Γ (.list .nat) :=
  append (append (nrmE S u) (nrmE S v)) (ln1 (.const 1))

/-- The program `catTokE` evaluates to `nrm (S.eval env) (u.eval env) ++ nrm (S.eval env) (v.eval
    env) ++ [1]`. -/
@[simp] theorem eval_catTokE (env : Env Γ) (S : Expr Γ shapeT) (u v : Expr Γ (.list .nat)) :
    (catTokE S u v).eval env = nrm (S.eval env) (u.eval env) ++ nrm (S.eval env) (v.eval env) ++ [1] := rfl

/-- `nrm u ++ [0] ++ [1]`. -/
def unitTokE (S : Expr Γ shapeT) (u : Expr Γ (.list .nat)) : Expr Γ (.list .nat) :=
  append (append (nrmE S u) (ln1 (.const 0))) (ln1 (.const 1))

/-- The program `unitTokE` evaluates to `nrm (S.eval env) (u.eval env) ++ [0] ++ [1]`. -/
@[simp] theorem eval_unitTokE (env : Env Γ) (S : Expr Γ shapeT) (u : Expr Γ (.list .nat)) :
    (unitTokE S u).eval env = nrm (S.eval env) (u.eval env) ++ [0] ++ [1] := rfl

/-- The code list `rl (odec k) ++ sl (canonS u)` of a block. -/
def blkLE (S : Expr Γ shapeT) (k : Expr Γ .nat) (u : Expr Γ (.list .nat)) : Expr Γ (.list .nat) :=
  append (rlNE S k) (slTE S u)

/-- The program `blkLE` evaluates to the slot list `Shape.rl` of the decoded index `k` followed by
    the slot list `Shape.sl` of the canonical form of `u`. -/
@[simp] theorem eval_blkLE (env : Env Γ) (S : Expr Γ shapeT) (k : Expr Γ .nat) (u : Expr Γ (.list .nat)) :
    (blkLE S k u).eval env = Shape.rl (S.eval env) (Shape.odec (S.eval env) (k.eval env)) ++
      Shape.sl (S.eval env) (Shape.canonS (S.eval env) (u.eval env)) := by
  simp [blkLE]

/-! ### Remainder tests -/

/-- The language type of the arguments of a remainder test. -/
abbrev remArgT : Ty := .prod shapeT (.prod bmT (.prod .nat (.prod eblT eblT)))

/-- The code of `Shape.remOneT`. -/
def remOneP : Expr [remArgT] (.list tokenT) :=
  let S := fst v0
  let b := fst (snd v0)
  let l := fst (snd (snd v0))
  let x := fst (snd (snd (snd v0)))
  let x' := snd (snd (snd (snd v0)))
  lmemE S (fst x) (catTokE S (fst (snd x)) (fst (snd (snd b)))) (fst x') (unitTokE S (fst (snd x')))
    (sbTestE S (rlNE S (fst b)) (slTE S (fst (snd (snd b)))) (rlNE S (fst (snd b)))
      (ln1 (succE (natAdd (nsymE S) l))) (rlNE S (fst x)) (slTE S (fst (snd x))) (rlNE S (fst x'))
      (slTE S (fst (snd x'))) (splTE S (fst (snd (snd b))) (natAdd (nsymE S) l))
      (splTE S (ln1 (.const 0)) (natAdd (nsymE S) l)) (mvarE S (snd (snd (snd b)))) (mvarE S (snd (snd x)))
      (mvarE S (snd (snd x'))))

set_option maxHeartbeats 2000000 in
/-- The codes of the remainder formulas are computable. -/
theorem remOneC_computable : TComputable remArgT (.list tokenT)
    fun x => (Shape.remOneT x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2).code :=
  tcomp_of remOneP rfl _ fun x => by simp [remOneP, Shape.remOneT]

/-- The expression for one remainder test. -/
def remOneE (S : Expr Γ shapeT) (b : Expr Γ bmT) (l : Expr Γ .nat) (x x' : Expr Γ eblT) : Expr Γ (.list tokenT) :=
  .comp (σ := remArgT) (τ := .list tokenT) _ remOneC_computable (.pair S (.pair b (.pair l (.pair x x'))))

/-- The program `remOneE` evaluates to `Shape.remOneT` at the values of its arguments. -/
@[simp] theorem eval_remOneE (env : Env Γ) (S : Expr Γ shapeT) (b : Expr Γ bmT) (l : Expr Γ .nat)
    (x x' : Expr Γ eblT) : (remOneE S b l x x').eval env =
      (Shape.remOneT (S.eval env) (b.eval env) (l.eval env) (x.eval env) (x'.eval env)).code := rfl

/-- The codes of `Shape.remT`. -/
def remP : Expr [shapeT] famT :=
  flatMap (bmapsE v0)
    (.cond (bokE v1 v0)
      (flatMap (range (nremE v1)) (flatMap (eblkE v2 (fst v1) v0) (map (eblkE v3 (fst (snd v2)) v1)
        (remOneE y4 v3 v2 v1 v0))))
      nil)

set_option maxHeartbeats 2000000 in
/-- The program `remP` evaluates to `(s.remF s.mvar).map RFormula.code`. -/
theorem eval_remP (s : Shape) : remP.eval (s, ()) = (s.remF s.mvar).map RFormula.code := by
  rw [← Shape.remT_eq]
  simp only [remP, Shape.remT, List.map_flatMap, eval_flatMap, eval_bmapsE, eval_v0]
  refine List.flatMap_congr fun b _ => ?_
  by_cases h : s.bok b = true
  · simp [h, List.map_flatMap, Function.comp_def]
  · simp [h]

set_option maxHeartbeats 2000000 in
/-- **The codes of the remainder tests are computable.** -/
theorem remC_computable : TComputable shapeT famT fun s => (Shape.remF s (Shape.mvar s)).map RFormula.code :=
  tcomp_of remP rfl _ eval_remP

/-! ### Range tests -/

/-- The language type of the arguments of a range test. -/
abbrev rangeArgT : Ty := .prod shapeT (.prod .nat (.prod .nat (.prod eblT eblT)))

/-- The code of `Shape.rangeOneT`. -/
def rangeOneP : Expr [rangeArgT] (.list tokenT) :=
  let S := fst v0
  let k := fst (snd v0)
  let m := fst (snd (snd v0))
  let x := fst (snd (snd (snd v0)))
  let x' := snd (snd (snd (snd v0)))
  lmemE S (fst x) (fst (snd x)) (fst x') (fst (snd x'))
    (scompE S (blkLE S (fst x) (fst (snd x))) (ln2 (rcodeNE S k) (succE (natAdd (nsymE S) m)))
      (blkLE S (fst x') (fst (snd x'))) (mvarE S (snd (snd x')))
      (sadjE S (ln2 (rcodeNE S k) (succE (natAdd (nsymE S) m))) (blkLE S (fst x) (fst (snd x)))
        (mvarE S (snd (snd x)))))

set_option maxHeartbeats 2000000 in
/-- The codes of the range formulas are computable. -/
theorem rangeOneC_computable : TComputable rangeArgT (.list tokenT)
    fun x => (Shape.rangeOneT x.1 (Shape.mvar x.1) x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2).code :=
  tcomp_of rangeOneP rfl _ fun x => by simp [rangeOneP, Shape.rangeOneT]

/-- The expression for one range test. -/
def rangeOneE (S : Expr Γ shapeT) (k m : Expr Γ .nat) (x x' : Expr Γ eblT) : Expr Γ (.list tokenT) :=
  .comp (σ := rangeArgT) (τ := .list tokenT) _ rangeOneC_computable (.pair S (.pair k (.pair m (.pair x x'))))

/-- The program `rangeOneE` evaluates to `Shape.rangeOneT` at the values of its arguments. -/
@[simp] theorem eval_rangeOneE (env : Env Γ) (S : Expr Γ shapeT) (k m : Expr Γ .nat) (x x' : Expr Γ eblT) :
    (rangeOneE S k m x x').eval env = (Shape.rangeOneT (S.eval env) (Shape.mvar (S.eval env)) (k.eval env)
      (m.eval env) (x.eval env) (x'.eval env)).code := rfl

/-- The codes of `Shape.rangeT`. -/
def rangeP : Expr [shapeT] famT :=
  flatMap (range (succE (nremE v0))) (flatMap (range (nremE v1)) (flatMap (eblkE v2 v1 v0)
    (map (eblkE v3 v2 v1) (rangeOneE y4 v3 v2 v1 v0))))

set_option maxHeartbeats 2000000 in
/-- The program `rangeP` evaluates to `(s.rangeF s.mvar).map RFormula.code`. -/
theorem eval_rangeP (s : Shape) : rangeP.eval (s, ()) = (s.rangeF s.mvar).map RFormula.code := by
  rw [← Shape.rangeT_eq]
  simp [rangeP, Shape.rangeT, List.map_flatMap, Function.comp_def]

set_option maxHeartbeats 2000000 in
/-- **The codes of the range tests are computable.** -/
theorem rangeC_computable : TComputable shapeT famT fun s => (Shape.rangeF s (Shape.mvar s)).map RFormula.code :=
  tcomp_of rangeP rfl _ eval_rangeP

/-! ### Prefix tests -/

/-- The language type of the arguments of a prefix test. -/
abbrev pfxArgT : Ty := .prod shapeT (.prod .nat (.prod bmT (.prod eblT eblT)))

/-- The code of `Shape.pfxOneT`. -/
def pfxOneP : Expr [pfxArgT] (.list tokenT) :=
  let S := fst v0
  let k := fst (snd v0)
  let b := fst (snd (snd v0))
  let x := fst (snd (snd (snd v0)))
  let x' := snd (snd (snd (snd v0)))
  lmemE S (fst x) (catTokE S (fst (snd x)) (fst (snd (snd b)))) (fst x') (unitTokE S (fst (snd x')))
    (spreE S (ln1 (rcodeNE S k)) (rlNE S (fst b)) (rlNE S (fst (snd b))) (slTE S (fst (snd (snd b))))
      (ln1 (.const 0)) (rlNE S (fst x)) (slTE S (fst (snd x))) (rlNE S (fst x')) (slTE S (fst (snd x')))
      (mvarE S (snd (snd x))) (mvarE S (snd (snd x')))
      (sbHatE S (rlNE S (fst b)) (slTE S (fst (snd (snd b)))) (rlNE S (fst (snd b))) (mvarE S (snd (snd (snd b))))))

set_option maxHeartbeats 2000000 in
/-- The codes of the prefix formulas are computable. -/
theorem pfxOneC_computable : TComputable pfxArgT (.list tokenT)
    fun x => (Shape.pfxOneT x.1 (Shape.mvar x.1) x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2).code :=
  tcomp_of pfxOneP rfl _ fun x => by simp [pfxOneP, Shape.pfxOneT]

/-- The expression for one prefix test. -/
def pfxOneE (S : Expr Γ shapeT) (k : Expr Γ .nat) (b : Expr Γ bmT) (x x' : Expr Γ eblT) : Expr Γ (.list tokenT) :=
  .comp (σ := pfxArgT) (τ := .list tokenT) _ pfxOneC_computable (.pair S (.pair k (.pair b (.pair x x'))))

/-- The program `pfxOneE` evaluates to the code of `Shape.pfxOneT` at the shape's variable map and
    the values of its arguments. -/
@[simp] theorem eval_pfxOneE (env : Env Γ) (S : Expr Γ shapeT) (k : Expr Γ .nat) (b : Expr Γ bmT)
    (x x' : Expr Γ eblT) : (pfxOneE S k b x x').eval env = (Shape.pfxOneT (S.eval env) (Shape.mvar (S.eval env))
      (k.eval env) (b.eval env) (x.eval env) (x'.eval env)).code := rfl

/-- The codes of `Shape.pfxT`. -/
def pfxP : Expr [shapeT] famT :=
  flatMap (range (succE (nremE v0))) (flatMap (bmapsE v1)
    (.cond (and (bokE v2 v0) (and (not (natEq (fst v0) (.const 0))) (not (natEq (fst (snd v0)) (.const 0)))))
      (flatMap (eblkE v2 v1 (natSub (fst v0) (.const 1)))
        (map (eblkE v3 v2 (natSub (fst (snd v1)) (.const 1))) (pfxOneE y4 v3 v2 v1 v0)))
      nil))

set_option maxHeartbeats 2000000 in
/-- The program `pfxP` evaluates to `(s.pfxF s.mvar).map RFormula.code`. -/
theorem eval_pfxP (s : Shape) : pfxP.eval (s, ()) = (s.pfxF s.mvar).map RFormula.code := by
  rw [← Shape.pfxT_eq]
  simp only [pfxP, Shape.pfxT, List.map_flatMap, eval_flatMap, eval_range, eval_succE, eval_nremE, eval_v0]
  refine List.flatMap_congr fun k _ => ?_
  simp only [eval_flatMap, eval_bmapsE, eval_v1]
  refine List.flatMap_congr fun b _ => ?_
  by_cases h : s.bok b = true ∧ b.1 ≠ 0 ∧ b.2.1 ≠ 0
  · rw [ite_of h]
    simp [h.1, h.2.1, h.2.2, List.map_flatMap, Function.comp_def]
  · rw [ite_of_not h]
    by_cases h₁ : s.bok b = true
    · by_cases h₂ : b.1 = 0
      · simp [h₁, h₂]
      · have h₃ : b.2.1 = 0 := by
          by_contra h₃; exact h ⟨h₁, h₂, h₃⟩
        simp [h₁, h₂, h₃]
    · simp [h₁]

set_option maxHeartbeats 2000000 in
/-- **The codes of the prefix tests are computable.** -/
theorem pfxC_computable : TComputable shapeT famT fun s => (Shape.pfxF s (Shape.mvar s)).map RFormula.code :=
  tcomp_of pfxP rfl _ eval_pfxP

/-! ### Slides -/

/-- The code of `Shape.slideG` at the unknown matrices. -/
def slideGE (S : Expr Γ shapeT) (a : Expr Γ .nat) (lm lm' : Expr Γ (.list .nat)) (Pl Pl' : Expr Γ smT)
    (lB : Expr Γ (.list .nat)) (PB : Expr Γ smT) (k : Expr Γ .nat) : Expr Γ (.list tokenT) :=
  let la := ln1 (succE a)
  eqAtE S (append la (append lm lB)) (append lm' la)
    (scompE S (append la (append lm lB)) (append la lm') (append lm' la)
      Pl' (swlE S la (append lm lB) lm' (mvarE S k)))
    (scompE S (append la (append lm lB)) (append (append la lm) lB) (append lm' la)
      (scompE S (append (append la lm) lB) (append (append lm la) lB) (append lm' la)
        (scompE S (append (append lm la) lB) (append lm (append la lB)) (append lm' la)
          (scompE S (append lm (append la lB)) (append lm (append lB la)) (append lm' la)
            (scompE S (append lm (append lB la)) (append (append lm lB) la) (append lm' la)
              (swrE S (append lm lB) lm' la (mvarE S k))
              (sAIE S lm lB la))
            (swlE S lm (append la lB) (append lB la) PB))
          (sAE S lm la lB))
        (swrE S (append la lm) (append lm la) lB Pl))
      (sAIE S la lm lB))

set_option maxHeartbeats 2000000 in
/-- The program `slideGE` evaluates to the code of `Shape.slideG` at the shape's variable map and
    the values of its arguments. -/
@[simp] theorem eval_slideGE (env : Env Γ) (S : Expr Γ shapeT) (a : Expr Γ .nat) (lm lm' : Expr Γ (.list .nat))
    (Pl Pl' : Expr Γ smT) (lB : Expr Γ (.list .nat)) (PB : Expr Γ smT) (k : Expr Γ .nat) :
    (slideGE S a lm lm' Pl Pl' lB PB k).eval env = (Shape.slideG (S.eval env) (Shape.mvar (S.eval env)) (a.eval env)
      (lm.eval env) (lm'.eval env) (Pl.eval env) (Pl'.eval env) (lB.eval env) (PB.eval env) (k.eval env)).code := by
  simp [slideGE, Shape.slideG]

/-- `Shape.spassW` at the unknown matrices. -/
def spassWE (S : Expr Γ shapeT) (a : Expr Γ .nat) (u : Expr Γ (.list .nat)) : Expr Γ smT :=
  .comp (σ := .prod pnT (.list .nat)) (τ := smT) _ spassST_computable (.pair (.pair S a) u)

/-- The program `spassWE` evaluates to `Shape.spassW` at the values of its arguments. -/
@[simp] theorem eval_spassWE (env : Env Γ) (S : Expr Γ shapeT) (a : Expr Γ .nat) (u : Expr Γ (.list .nat)) :
    (spassWE S a u).eval env = Shape.spassW (S.eval env) (Shape.mvar (S.eval env)) (a.eval env) (u.eval env) := rfl

/-- The language type of the arguments of a slide test. -/
abbrev slideArgT : Ty := .prod shapeT (.prod .nat bmT)

/-- The code of `Shape.slideOneT`. -/
def slideOneP : Expr [slideArgT] (.list tokenT) :=
  let S := fst v0
  let a := fst (snd v0)
  let b := snd (snd v0)
  slideGE S a (rlNE S (fst b)) (rlNE S (fst (snd b))) (mvarE S (passIdxE S a (natSub (fst b) (.const 1))))
    (mvarE S (passIdxE S a (natSub (fst (snd b)) (.const 1)))) (slTE S (fst (snd (snd b))))
    (spassWE S a (fst (snd (snd b)))) (snd (snd (snd b)))

set_option maxHeartbeats 2000000 in
/-- The codes of the slide formulas are computable. -/
theorem slideOneC_computable : TComputable slideArgT (.list tokenT)
    fun x => (Shape.slideOneT x.1 (Shape.mvar x.1) x.2.1 x.2.2).code :=
  tcomp_of slideOneP rfl _ fun x => by simp [slideOneP, Shape.slideOneT]

/-- The expression for one slide test. -/
def slideOneE (S : Expr Γ shapeT) (a : Expr Γ .nat) (b : Expr Γ bmT) : Expr Γ (.list tokenT) :=
  .comp (σ := slideArgT) (τ := .list tokenT) _ slideOneC_computable (.pair S (.pair a b))

/-- The program `slideOneE` evaluates to `Shape.slideOneT` at the values of its arguments. -/
@[simp] theorem eval_slideOneE (env : Env Γ) (S : Expr Γ shapeT) (a : Expr Γ .nat) (b : Expr Γ bmT) :
    (slideOneE S a b).eval env =
      (Shape.slideOneT (S.eval env) (Shape.mvar (S.eval env)) (a.eval env) (b.eval env)).code := rfl

/-- The codes of `Shape.slideT`. -/
def slideP : Expr [shapeT] famT :=
  flatMap (range (nsymE v0)) (flatMap (bmapsE v1)
    (.cond (and (bokE v2 v0) (and (not (natEq (fst v0) (.const 0))) (not (natEq (fst (snd v0)) (.const 0)))))
      (cons (slideOneE v2 v1 v0) nil) nil))

set_option maxHeartbeats 2000000 in
/-- The program `slideP` evaluates to `(s.slideF s.mvar).map RFormula.code`. -/
theorem eval_slideP (s : Shape) : slideP.eval (s, ()) = (s.slideF s.mvar).map RFormula.code := by
  rw [← Shape.slideT_eq]
  simp only [slideP, Shape.slideT, List.map_flatMap, eval_flatMap, eval_range, eval_nsymE, eval_v0]
  refine List.flatMap_congr fun a _ => ?_
  simp only [eval_flatMap, eval_bmapsE, eval_v1]
  refine List.flatMap_congr fun b _ => ?_
  by_cases h : s.bok b = true ∧ b.1 ≠ 0 ∧ b.2.1 ≠ 0
  · rw [ite_of h]
    simp [h.1, h.2.1, h.2.2]
  · rw [ite_of_not h]
    by_cases h₁ : s.bok b = true
    · by_cases h₂ : b.1 = 0
      · simp [h₁, h₂]
      · have h₃ : b.2.1 = 0 := by
          by_contra h₃; exact h ⟨h₁, h₂, h₃⟩
        simp [h₁, h₂, h₃]
    · simp [h₁]

set_option maxHeartbeats 2000000 in
/-- **The codes of the slide tests are computable.** -/
theorem slideC_computable : TComputable shapeT famT fun s => (Shape.slideF s (Shape.mvar s)).map RFormula.code :=
  tcomp_of slideP rfl _ eval_slideP

/-! ### Passages -/

/-- The language type of the arguments of a passage test. -/
abbrev passArgT : Ty := .prod shapeT (.prod .nat genT)

/-- The code of one passage test on data. -/
def passOneP : Expr [passArgT] (.list tokenT) :=
  let S := fst v0
  let l := fst (snd v0)
  let g := snd (snd v0)
  lmemE S (succE l) (fst g) (succE l) (fst (snd g))
    (sqmapE S (ln1 (succE (natAdd (nsymE S) l))) (slTE S (fst g)) (slTE S (fst (snd g)))
      (splTE S (fst g) (natAdd (nsymE S) l)) (splTE S (fst (snd g)) (natAdd (nsymE S) l)) (mvarE S (snd (snd g))))

set_option maxHeartbeats 2000000 in
/-- The codes of the passage formulas are computable. -/
theorem passOneC_computable : TComputable passArgT (.list tokenT)
    fun x => (Shape.lmemT x.1 (Shape.mvar x.1) (x.2.1 + 1) x.2.2.1 (x.2.1 + 1) x.2.2.2.1
      (Shape.sqmap x.1 (Shape.mvar x.1) [Shape.nsym x.1 + x.2.1 + 1] (Shape.sl x.1 (Shape.canonS x.1 x.2.2.1))
        (Shape.sl x.1 (Shape.canonS x.1 x.2.2.2.1)) (splN' x.1 x.2.2.1 (Shape.nsym x.1 + x.2.1))
        (splN' x.1 x.2.2.2.1 (Shape.nsym x.1 + x.2.1)) (Shape.mvar x.1 x.2.2.2.2))).code :=
  tcomp_of passOneP rfl _ fun x => by simp [passOneP]

/-- The codes of `Shape.passT`. -/
def passP : Expr [shapeT] famT :=
  flatMap (range (nremE v0)) (map (allSymBE v1)
    (.comp (σ := passArgT) (τ := .list tokenT) _ passOneC_computable (.pair v2 (.pair v1 v0))))

set_option maxHeartbeats 2000000 in
/-- The program `passP` evaluates to `(s.passF s.mvar).map RFormula.code`. -/
theorem eval_passP (s : Shape) : passP.eval (s, ()) = (s.passF s.mvar).map RFormula.code := by
  rw [← Shape.passT_eq]
  simp [passP, Shape.passT, List.map_flatMap, Function.comp_def]

set_option maxHeartbeats 2000000 in
/-- **The codes of the passage tests are computable.** -/
theorem passC_computable : TComputable shapeT famT fun s => (Shape.passF s (Shape.mvar s)).map RFormula.code :=
  tcomp_of passP rfl _ eval_passP

/-! ### Slides of the generators of the whole category -/

/-- `Shape.spassG` at the unknown matrices. -/
def spassGE (S : Expr Γ shapeT) (a : Expr Γ .nat) (l : Expr Γ (.list .nat)) : Expr Γ smT :=
  .comp (σ := .prod pnT (.list .nat)) (τ := smT) _ spassC_computable (.pair (.pair S a) l)

/-- The program `spassGE` evaluates to `Shape.spassG` at the values of its arguments. -/
@[simp] theorem eval_spassGE (env : Env Γ) (S : Expr Γ shapeT) (a : Expr Γ .nat) (l : Expr Γ (.list .nat)) :
    (spassGE S a l).eval env = Shape.spassG (S.eval env) (Shape.mvar (S.eval env)) (a.eval env) (l.eval env) := rfl

/-- The language type of the arguments of a concatenation slide test. -/
abbrev catArgT : Ty := .prod shapeT (.prod genT .nat)

/-- The code of one slide test of a generator of the whole category. -/
def catSlideOneP : Expr [catArgT] (.list tokenT) :=
  let S := fst v0
  let g := fst (snd v0)
  let a := snd (snd v0)
  let lX := glCE S (fst g)
  let lY := glCE S (fst (snd g))
  let la := ln1 (succE a)
  eqAtE S (append la lX) (append lY la)
    (scompE S (append la lX) (append la lY) (append lY la) (spassGE S a (fst (snd g)))
      (swlE S la lX lY (mvarE S (snd (snd g)))))
    (scompE S (append la lX) (append lX la) (append lY la) (swrE S lX lY la (mvarE S (snd (snd g))))
      (spassGE S a (fst g)))

set_option maxHeartbeats 2000000 in
/-- The codes of the category slide formulas are computable. -/
theorem catSlideOneC_computable : TComputable catArgT (.list tokenT)
    fun x => (Shape.catSlideG x.1 (Shape.mvar x.1) x.2.2 (Shape.gl' x.1 (Shape.canonG x.1 x.2.1.1))
      (Shape.gl' x.1 (Shape.canonG x.1 x.2.1.2.1)) (Shape.spassG x.1 (Shape.mvar x.1) x.2.2 x.2.1.2.1)
      (Shape.spassG x.1 (Shape.mvar x.1) x.2.2 x.2.1.1) x.2.1.2.2).code :=
  tcomp_of catSlideOneP rfl _ fun x => by simp [catSlideOneP, Shape.catSlideG]

/-- The codes of `Shape.catSlideT`. -/
def catSlideP : Expr [shapeT] famT :=
  flatMap (catGensE v0) (map (range (nsymE v1))
    (.comp (σ := catArgT) (τ := .list tokenT) _ catSlideOneC_computable (.pair v2 (.pair v1 v0))))

set_option maxHeartbeats 2000000 in
/-- The program `catSlideP` evaluates to `(s.catSlideF s.mvar).map RFormula.code`. -/
theorem eval_catSlideP (s : Shape) : catSlideP.eval (s, ()) = (s.catSlideF s.mvar).map RFormula.code := by
  rw [← Shape.catSlideT_eq]
  simp [catSlideP, Shape.catSlideT, List.map_flatMap, Function.comp_def]

set_option maxHeartbeats 2000000 in
/-- **The codes of the slide tests of the generators of the whole category are computable.** -/
theorem catSlideC_computable :
    TComputable shapeT famT fun s => (Shape.catSlideF s (Shape.mvar s)).map RFormula.code :=
  tcomp_of catSlideP rfl _ eval_catSlideP

/-! ### Context tests -/

/-- The language type of the arguments of a context test. -/
abbrev ctxArgT : Ty := .prod shapeT (.prod .nat (.prod genT (.prod tbT tbT)))

/-- The code of `Shape.ctxOneT`. -/
def ctxOneP : Expr [ctxArgT] (.list tokenT) :=
  let S := fst v0
  let k := fst (snd v0)
  let g := fst (snd (snd v0))
  let p := fst (snd (snd (snd v0)))
  let p' := snd (snd (snd (snd v0)))
  let lN := append (rlNE S k) (ln1 (.const 0))
  let lX := glCE S (fst g)
  let lY := glCE S (fst (snd g))
  lmemE S (fst p) (fst (snd p)) (fst p') (fst (snd p'))
    (scompE S (blkLE S (fst p) (fst (snd p))) (append lN lX) (blkLE S (fst p') (fst (snd p')))
      (scompE S (append lN lX) (append lN lY) (blkLE S (fst p') (fst (snd p'))) (snd (snd p'))
        (swlE S lN lX lY (mvarE S (snd (snd g)))))
      (sadjE S (append lN lX) (blkLE S (fst p) (fst (snd p))) (snd (snd p))))

set_option maxHeartbeats 2000000 in
/-- The codes of the context formulas are computable. -/
theorem ctxOneC_computable : TComputable ctxArgT (.list tokenT)
    fun x => (Shape.ctxOneT x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2).code :=
  tcomp_of ctxOneP rfl _ fun x => by simp [ctxOneP, Shape.ctxOneT]

/-- The forward pass on data in a program. -/
def sencE (S : Expr Γ shapeT) (l : Expr Γ (.list .nat)) (ts : Expr Γ (.list ttT)) : Expr Γ (.list tbT) :=
  .comp (σ := .prod shapeT (.prod (.list .nat) (.list ttT))) (τ := .list tbT) _ sencTT_computable
    (.pair S (.pair l ts))

/-- The program `sencE` evaluates to `sencTT (S.eval env) (l.eval env) (ts.eval env)`. -/
@[simp] theorem eval_sencE (env : Env Γ) (S : Expr Γ shapeT) (l : Expr Γ (.list .nat)) (ts : Expr Γ (.list ttT)) :
    (sencE S l ts).eval env = sencTT (S.eval env) (l.eval env) (ts.eval env) := rfl

/-- `Shape.startB` as a program. -/
def startBP : Expr [.prod shapeT .nat] .bool :=
  or (natEq (snd v0) (.const 0)) (not (all (range (succE (nremE (fst v0))))
    (all (range (nremE (fst v1))) (all (eblkE (fst v2) v1 v0) (not (natEq (fst v0) (snd v3)))))))

/-- **The starts of the context tests are computable.** -/
theorem startBC_computable : TComputable (.prod shapeT .nat) .bool fun x => Shape.startB x.1 x.2 :=
  tcomp_of startBP rfl _ fun x => by simp [startBP, Shape.startB]; rfl

/-- The codes of `Shape.ctxT`. -/
def ctxP : Expr [shapeT] famT :=
  flatMap (catGensE v0) (flatMap (range (succE (nremE v1)))
    (.cond (.comp (σ := .prod shapeT .nat) (τ := .bool) _ startBC_computable (.pair v2 v0))
      (flatMap (sencE v2 (fst v1) (cons (.pair v0 (.pair (ln1 (.const 0)) nil)) nil))
        (map (sencE v3 (fst (snd v2)) (cons (.pair v1 (.pair (ln1 (.const 0)) nil)) nil))
          (.comp (σ := ctxArgT) (τ := .list tokenT) _ ctxOneC_computable
            (.pair y4 (.pair v2 (.pair v3 (.pair v1 v0)))))))
      nil))

set_option maxHeartbeats 2000000 in
/-- The program `ctxP` evaluates to `(s.ctxF s.mvar).map RFormula.code`. -/
theorem eval_ctxP (s : Shape) : ctxP.eval (s, ()) = (s.ctxF s.mvar).map RFormula.code := by
  rw [← Shape.ctxT_eq]
  simp [ctxP, Shape.ctxT, List.map_flatMap, Function.comp_def, apply_ite (List.map RFormula.code)]

set_option maxHeartbeats 2000000 in
/-- **The codes of the context tests are computable.** -/
theorem ctxC_computable : TComputable shapeT famT fun s => (Shape.ctxF s (Shape.mvar s)).map RFormula.code :=
  tcomp_of ctxP rfl _ eval_ctxP

end SymPlGH.Decision.Compile.Bal.Prog
