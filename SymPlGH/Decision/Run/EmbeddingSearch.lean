module

public import SymPlGH.Decision.Run.Embedding
public import SymPlGH.Decision.RealTest.Programs.Arith

/-!
# The embedding search as a program

See Lemmas 45.3 and 17.29.

The atoms `embedAtoms c` and their conjunction code are computed by closed
programs of the language (`embedTokensP`, `eval_embedTokensP`). The selected
embedding `selectEmbedding c` runs the total witness search on the formula
`∃ x₀ … x_{2d-1}, embedAtoms c`. It is computable
(`selectEmbedding_computable`), and at the code of every presentation it
returns `2d` isolating descriptions of real numbers whose complex pairs are
the images of the coordinate basis under a ring homomorphism
(`selectEmbedding_spec`). The described complex matrix is then the image of
the table under that homomorphism (`ringHom_eq_sum`).
-/

@[expose] public section

namespace SymPlGH.Decision.Run

open SymPlGH.Decision.RealTest SymPlGH.Algorithm.Language Expr
open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Decision

namespace Prog

open SymPlGH.Decision.RealTest.Prog

/-- Rational codes. -/
abbrev ratT : Ty := .prod .int .nat
/-- Matrix codes. -/
abbrev codeT : Ty := .prod (.list ratT) (.prod (.list (.list (.list ratT))) (.list (.list (.list ratT))))
/-- Complex polynomials. -/
abbrev cpT : Ty := .prod mpolyT mpolyT

example : codeT.denote = Code := rfl
example : cpT.denote = CP := rfl

variable {Γ : List Ty}

/-- Natural division. -/
def natDiv (a b : Expr Γ .nat) : Expr Γ .nat :=
  prim₂ (α := .nat) (β := .nat) (τ := .nat) (· / ·) Primrec.nat_div a b

/-- The program `natDiv` evaluates to `(a.eval env : ℕ) / b.eval env`. -/
@[simp] theorem eval_natDiv (env : Env Γ) (a b : Expr Γ .nat) :
    (natDiv a b).eval env = (a.eval env : ℕ) / b.eval env := rfl

/-- A left fold of multiplication is the start times the product. -/
theorem foldl_mul_nat (a : ℕ) (l : List ℕ) : l.foldl (fun acc x => acc * x) a = a * l.prod := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => rw [List.foldl_cons, ih, List.prod_cons, mul_assoc]

/-- `clearDen`. -/
def clearDenP : Expr [.list ratT] (.prod .nat (.list .int)) :=
  .let_ (.fold (map v0 (snd v0)) (.const 1) (natMul v1 v0))
    (.pair v0 (map v1 (intMul (fst v0) (intOfNat (natDiv v1 (snd v0))))))

/-- The program `clearDenP` evaluates to `clearDen env.1`. -/
@[simp] theorem eval_clearDenP (env : Env [.list ratT]) : clearDenP.eval env = clearDen env.1 := by
  simp [clearDenP, clearDen, foldl_mul_nat]

/-- `CP.lin`. -/
def linP : Expr [.list .int] cpT :=
  .pair (map (range (length v0)) (.pair (getD v1 v0 0)
      (append (replicate (natMul (.const 2) v0) (.const 0)) (cons (.const 1) nil))))
    (map (range (length v0)) (.pair (getD v1 v0 0)
      (append (replicate (natAdd (natMul (.const 2) v0) (.const 1)) (.const 0))
        (cons (.const 1) nil))))

/-- The program `linP` evaluates to `CP.lin env.1`. -/
@[simp] theorem eval_linP (env : Env [.list .int]) : linP.eval env = CP.lin env.1 := by
  simp [linP, CP.lin]

/-- `CP.sub`. -/
def cpSub (a b : Expr Γ cpT) : Expr Γ cpT :=
  .pair (mpAdd (fst a) (mpNeg (fst b))) (mpAdd (snd a) (mpNeg (snd b)))

/-- The program `cpSub` evaluates to `CP.sub (a.eval env) (b.eval env)`. -/
@[simp] theorem eval_cpSub (env : Env Γ) (a b : Expr Γ cpT) :
    (cpSub a b).eval env = CP.sub (a.eval env) (b.eval env) := by
  simp [cpSub, CP.sub, CP.add, CP.neg]

/-- `CP.mul`. -/
def cpMulP : Expr [.prod cpT cpT] cpT :=
  .pair (mpAdd (mpMul (fst (fst v0)) (fst (snd v0))) (mpNeg (mpMul (snd (fst v0)) (snd (snd v0)))))
    (mpAdd (mpMul (fst (fst v0)) (snd (snd v0))) (mpMul (snd (fst v0)) (fst (snd v0))))

/-- The program `cpMulP` evaluates to `CP.mul env.1.1 env.1.2`. -/
@[simp] theorem eval_cpMulP (env : Env [.prod cpT cpT]) :
    cpMulP.eval env = CP.mul env.1.1 env.1.2 := by
  simp [cpMulP, CP.mul, MPoly.sub]

/-- Builder for `CP.mul`. -/
def cpMul (a b : Expr Γ cpT) : Expr Γ cpT := call cpMulP (.pair a b)

/-- The program `cpMul` evaluates to `CP.mul (a.eval env) (b.eval env)`. -/
@[simp] theorem eval_cpMul (env : Env Γ) (a b : Expr Γ cpT) :
    (cpMul a b).eval env = CP.mul (a.eval env) (b.eval env) := by
  simp [cpMul]

/-- `CP.int`. -/
def cpInt (z : Expr Γ .int) : Expr Γ cpT := .pair (cons (.pair z nil) nil) nil

/-- The program `cpInt` evaluates to `CP.int (z.eval env)`. -/
@[simp] theorem eval_cpInt (env : Env Γ) (z : Expr Γ .int) :
    (cpInt z).eval env = CP.int (z.eval env) := rfl

/-- `CP.var`. -/
def cpVar (k : Expr Γ .nat) : Expr Γ cpT :=
  .pair (cons (.pair (.const 1) (append (replicate (natMul (.const 2) k) (.const 0))
      (cons (.const 1) nil))) nil)
    (cons (.pair (.const 1) (append (replicate (natAdd (natMul (.const 2) k) (.const 1)) (.const 0))
      (cons (.const 1) nil))) nil)

/-- The program `cpVar` evaluates to `CP.var (k.eval env)`. -/
@[simp] theorem eval_cpVar (env : Env Γ) (k : Expr Γ .nat) :
    (cpVar k).eval env = CP.var (k.eval env) := by
  simp [cpVar, CP.var, MPoly.var]

/-- `zeroAtoms`. -/
def zeroAtomsE (p : Expr Γ cpT) : Expr Γ (.list atomT) :=
  cons (.pair (fst p) (.const zeroC)) (cons (.pair (snd p) (.const zeroC)) nil)

/-- The program `zeroAtomsE` evaluates to `zeroAtoms (p.eval env)`. -/
@[simp] theorem eval_zeroAtomsE (env : Env Γ) (p : Expr Γ cpT) :
    (zeroAtomsE p).eval env = zeroAtoms (p.eval env) := rfl

/-- `embedAtoms`. -/
def embedAtomsP : Expr [codeT] (.list atomT) :=
  append
    (.let_ (call clearDenP (fst v0))
      (zeroAtomsE (cpSub (call linP (snd v0)) (cpInt (intOfNat (fst v0))))))
    (flatMap (range (length (fst v0))) (flatMap (range (length (fst v1)))
      (.let_ (call clearDenP (getD (getD (fst (snd v2)) v1 []) v0 []))
        (zeroAtomsE (cpSub (cpMul (cpInt (intOfNat (fst v0))) (cpMul (cpVar v2) (cpVar v1)))
          (call linP (snd v0)))))))

/-- The program `embedAtomsP` evaluates to `embedAtoms env.1`. -/
@[simp] theorem eval_embedAtomsP (env : Env [codeT]) : embedAtomsP.eval env = embedAtoms env.1 := by
  simp [embedAtomsP, embedAtoms]

/-- `conjCode (embedAtoms c)`. -/
def embedTokensP : Expr [codeT] (.list Prog.tokenT) :=
  cons (.const ((1, noAtom) : Token))
    (flatMap (call embedAtomsP v0)
      (cons (.pair (.const 0) v0) (cons (.const ((3, noAtom) : Token)) nil)))

/-- The program `embedTokensP` evaluates to `conjCode (embedAtoms env.1)`. -/
@[simp] theorem eval_embedTokensP (env : Env [codeT]) :
    embedTokensP.eval env = conjCode (embedAtoms env.1) := by
  simp [embedTokensP, conjCode]

set_option linter.unusedSimpArgs false in
/-- The program `embedTokensP` is total. -/
theorem embedTokensP_total : embedTokensP.isTotal = true := by
  simp [embedTokensP, embedAtomsP, clearDenP, linP, cpSub, cpMul, cpMulP, cpInt, cpVar,
    zeroAtomsE, natDiv, Prog.append, Prog.replicate, Prog.flatMap, Prog.nil, mpAdd, mpNeg,
    mpMul, negP, mulP, addExpP, natMax, intNeg, Expr.isTotal, Expr.isTotal_rename, Expr.weaken,
    Expr.weaken1, Expr.call, Expr.v0, Expr.v1, Expr.v2, Expr.fst, Expr.snd, Expr.getD,
    Expr.length, Expr.range, Expr.cons, Expr.map, Expr.natAdd, Expr.natMul, Expr.intMul,
    Expr.intOfNat, Expr.prim₂, Expr.concat]

end Prog

/-- The code of the embedding equations. -/
def embedTokens (c : Code) : List Token := conjCode (embedAtoms c)

/-- The function `embedTokens` is computable. -/
theorem embedTokens_computable : Computable embedTokens :=
  (computable_closed Prog.embedTokensP Prog.embedTokensP_total).of_eq fun c =>
    Prog.eval_embedTokensP (c, ())

/-- The total witness search of `RealTest/WitnessSearch`. -/
noncomputable def witnessSearch : ℕ × List Token → List Iso :=
  Classical.choose exists_witnessSearch

/-- The function `witnessSearch` is computable. -/
theorem witnessSearch_computable : Computable witnessSearch :=
  (Classical.choose_spec exists_witnessSearch).1

/-- For a satisfiable sentence in `n` variables the witness search gives `n` isolating codes of
    values satisfying it. -/
theorem witnessSearch_spec (n : ℕ) (φ : RFormula)
    (h : ∃ L : List ℝ, L.length = n ∧ φ.Holds (envOf L)) :
    (witnessSearch (n, φ.code)).length = n ∧
      ∃ L : List ℝ, List.Forall₂ Describes (witnessSearch (n, φ.code)) L ∧ φ.Holds (envOf L) :=
  (Classical.choose_spec exists_witnessSearch).2 n φ h

/-- **The selected embedding** (Lemma 45.3): `2d` isolating
descriptions, real and imaginary parts of the images of the basis. -/
noncomputable def selectEmbedding (c : Code) : List Iso :=
  witnessSearch (2 * c.1.length, embedTokens c)

/-- The function `selectEmbedding` is computable. -/
theorem selectEmbedding_computable : Computable selectEmbedding :=
  witnessSearch_computable.comp
    (((Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.list_length.comp Primrec.fst)).to_comp).pair embedTokens_computable)

/-- The images of the basis under the complex embedding of `P`, as `2d`
reals. -/
noncomputable def basisParts {q : ℕ} (P : Presentation q) : List ℝ :=
  (List.range (2 * P.field.dimension)).map fun m =>
    if h : m / 2 < P.field.dimension then
      (if m % 2 = 0 then (P.field.complexEmbedding (basis P.field ⟨m / 2, h⟩)).re
        else (P.field.complexEmbedding (basis P.field ⟨m / 2, h⟩)).im)
    else 0

/-- The complex unknowns at the basis parts are the embedded basis elements. -/
theorem unknown_basisParts {q : ℕ} (P : Presentation q) (k : Fin P.field.dimension) :
    CP.unknown (envOf (basisParts P)) k = P.field.complexEmbedding (basis P.field k) := by
  have h1 : 2 * (k : ℕ) < 2 * P.field.dimension := by omega
  have h2 : 2 * (k : ℕ) + 1 < 2 * P.field.dimension := by omega
  apply Complex.ext
  · simp [CP.unknown, envOf, basisParts, List.getD_eq_getElem?_getD, h1]
  · simp only [CP.unknown, envOf, basisParts, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range h2, Option.map_some, Option.getD_some]
    have : (2 * (k : ℕ) + 1) / 2 = k := by omega
    simp [this, Nat.add_mod]

/-- **Correctness of the selected embedding.** At the code of every
presentation the search returns `2d` descriptions of reals `L`, and the
complex pairs of `L` are the images of the coordinate basis under a ring
homomorphism `σ : K →+* ℂ`. -/
theorem selectEmbedding_spec {q : ℕ} (P : Presentation q) :
    (selectEmbedding (matrixCode P)).length = 2 * P.field.dimension ∧
      ∃ L : List ℝ, List.Forall₂ Describes (selectEmbedding (matrixCode P)) L ∧
        ∃ σ : P.field.K →+* ℂ, ∀ k, σ (basis P.field k) = CP.unknown (envOf L) k := by
  have hsat : ∃ L : List ℝ, L.length = 2 * (matrixCode P).1.length ∧
      (conjF (embedAtoms (matrixCode P))).Holds (envOf L) := by
    refine ⟨basisParts P, by simp [basisParts, degree_matrixCode], ?_⟩
    rw [holds_conjF, embedAtoms_iff]
    exact ⟨P.field.complexEmbedding, fun k => (unknown_basisParts P k).symm⟩
  obtain ⟨hlen, L, hL, hφ⟩ := witnessSearch_spec _ _ hsat
  rw [code_conjF] at hlen hL
  refine ⟨by rw [selectEmbedding, embedTokens, hlen, degree_matrixCode], L, hL, ?_⟩
  rw [holds_conjF, embedAtoms_iff] at hφ
  exact hφ

end SymPlGH.Decision.Run
