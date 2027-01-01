module

public import SymPlGH.Decision.Compile.Bal.ProgAct
public import SymPlGH.Decision.Run.SheetCode
public import SymPlGH.Decision.RealTest.WitnessSearch
public import SymPlGH.Decision.Test.Dovetail
public import SymPlGH.Decision.Compile.Bal.SymChecks

/-!
# The positive search of the decision procedure

See Theorem 43.4. A sheet code is sent to one of the branches of Lemma 45.1 (`Branch`, chosen by a
computable function of the code). Each branch has a computable validity test of a shape against the
code (the sheet's own palette tensors among the constants, the tested words) and a computable list of
linear tests of a shape for the code (`TestSpec`: a pair of token words and pairs of entries of their
listed values that must agree, the tests `L_{x,y} = 0` of Theorem 41.3 on the listed basis); the tested words and
slots may be read from the layout of the shape (`Shape.layout`). The sentence of a shape at a list of tests
(`Shape.compileV`) is the sentence with the action checks, the checks of the symmetry of Lemma 43.1
(`Shape.symF`) and the linear tests (`Shape.replicaF`). The
search accepts the shape numbered `k` when it is valid for the code and the real solver proves its
sentence (`posOf`); it is computable (`posOf_computable`). Per branch, soundness (`BranchSound`: a
proof of the sentence of a valid shape gives FRT) and completeness (`BranchComplete`: at FRT some valid
shape has a true sentence) give a positive search in the sense of `Decision.Test.PositiveSearch`
(`positiveSearch`). The semantic content of a true sentence is `Shape.listed_of_compileV`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Decision.Compile

/-- **The branches of the positive tests** (Lemma 45.1). -/
inductive Branch where
  /-- Order one: accept directly. -/
  | orderOne
  /-- Ordinary mode with a nonzero odd moment (Section 43). -/
  | ordinaryOdd
  /-- Ordinary mode with all odd moments vanishing (Section 16, reduced to the sorted problem). -/
  | ordinaryEven
  /-- Sorted mode with an odd nonzero tag (Section 44). -/
  | sortedOdd
  /-- Sorted mode, even case (Section 42). -/
  | sortedEven
  deriving DecidableEq

/-- **A linear test** (for Theorem 43.4): the tested space of maps between the normal words
`(i, U)`, `(j, V)` (remainder codes and token words), the slots `(r, ℓ)` of the decoding factors, the sizes
`(m, n)` of the identities beside the tested map, and the pairs of entries `((x, y), (x', y'))` of the decoded
maps `M_ℓ · (I_m ⊗ h ⊗ I_n) · M_r` that must agree (the replica coordinates `(x^{N+1}, y)` and
`(x, y^{N+1})` in the literal product basis of the carrier; the branch's validity fixes what the factor slots
hold, e.g. `M_ℓ = e_V†` and `M_r = e_U` for encodings, or the factors of the row test of the decoded span). The
identities beside `h` carry the objects a tested map is whiskered by on its way to the decoded word (the
bridges and the strands of the strings of Section 44); a test without them has `(1, 1)`. -/
abbrev TestSpec := ((ℕ × List ℕ) × (ℕ × List ℕ)) × (ℕ × ℕ) × ((ℕ × ℕ) × List ((ℕ × ℕ) × (ℕ × ℕ)))

/-- Linear tests as a type of the language. -/
abbrev Prog.testT : SymPlGH.Algorithm.Language.Ty :=
  .prod (.prod (.prod .nat (.list .nat)) (.prod .nat (.list .nat)))
    (.prod (.prod .nat .nat) (.prod (.prod .nat .nat) (.list (.prod (.prod .nat .nat) (.prod .nat .nat)))))

example : Prog.testT.denote = TestSpec := rfl

/-- Linear tests are codes of the language. -/
instance TestSpec.instPrimcodable : Primcodable TestSpec := Prog.testT.instPrimcodable

/-- The tested map between identities: `I_m ⊗ F ⊗ I_n` for an `r × c` matrix `F`. -/
def fkronI (m n r c : ℕ) (F : FM) : FM := fkron m m (r * n) (c * n) (fid m) (fkron r c n n F (fid n))

/-- `I_m ⊗ F ⊗ I_n` for a symbolic `r × c` matrix `F`. -/
def kronIS (m n r c : ℕ) (F : SM) : SM := kronS m m (r * n) (c * n) (idS m) (kronS r c n n F (idS n))

/-- The symbolic Kronecker product with identities evaluates to the flat one. -/
theorem eval_kronIS (y : ℕ → ℝ) (m n r c : ℕ) (F : SM) :
    SM.eval y (kronIS m n r c F) = fkronI m n r c (SM.eval y F) := by
  simp only [kronIS, fkronI, eval_kronS, eval_idS]

/-- Without identities beside it the tested map is itself, in its box. -/
theorem fkronI_one {r c i j : ℕ} (hi : i < r) (hj : j < c) (F : FM) : fkronI 1 1 r c F i j = F i j := by
  simp only [fkronI, fkron, fid, Nat.mul_one, Nat.one_mul, hi, hj, and_self, ite_true,
    Nat.div_eq_of_lt hi, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj, Nat.div_one,
    Nat.mod_one, Nat.lt_one_iff, one_mul, mul_one]

/-- A product through `I_1 ⊗ F ⊗ I_1` is the product through `F`. -/
theorem fmul_fkronI_one (r c k : ℕ) (F R : FM) : fmul r c k (fkronI 1 1 r c F) R = fmul r c k F R := by
  funext i j
  unfold fmul
  split_ifs with h
  · exact Finset.sum_congr rfl fun l hl => by rw [fkronI_one h.1 (Finset.mem_range.1 hl)]
  · rfl

namespace Shape

variable (s : Shape)

/-- The decoded value `M_ℓ · (I_m ⊗ h ⊗ I_n) · M_r` of a symbolic map `h` of a tested space. -/
def decodeS (t : TestSpec) (h : SM) : SM :=
  let rU := s.csz (s.rl (s.odec t.1.1.1) ++ s.sl (s.canonS t.1.1.2))
  let rV := s.csz (s.rl (s.odec t.1.2.1) ++ s.sl (s.canonS t.1.2.2))
  mulS (s.rows t.2.1.2) (t.2.2.1.1 * (rV * t.2.2.1.2)) (s.cols t.2.1.1) (s.mvar t.2.1.2)
    (mulS (t.2.2.1.1 * (rV * t.2.2.1.2)) (t.2.2.1.1 * (rU * t.2.2.1.2)) (s.cols t.2.1.1)
      (kronIS t.2.2.1.1 t.2.2.1.2 rV rU h) (s.mvar t.2.1.1))

/-- **The formulas of the linear tests** on the decoded listed terms of the tested space. -/
def replicaF (t : TestSpec) : List RFormula :=
  (s.shtermsT s.mvar t.1.1.1 t.1.2.1 t.1.1.2 t.1.2.2).flatMap fun h =>
    t.2.2.2.map fun q => eqF 1 1 (sc (getE (s.decodeS t h) q.1.1 q.1.2)) (sc (getE (s.decodeS t h) q.2.1 q.2.2))

/-- **The sentence of a shape with the action checks, the checks of the symmetry (Lemma 43.1)
and the linear tests `ts`.** -/
def compileV (ts : List TestSpec) : RFormula :=
  exN (2 * s.nU) (andF (s.litF ++ s.checksF s.mvar ++ s.actF s.mvar ++ s.symF s.mvar ++ ts.flatMap s.replicaF))

/-- The decoded flat matrix `M_ℓ · (I_m ⊗ F ⊗ I_n) · M_r` of a map `F` of a tested space. -/
def decodeF (A : ℕ → FM) (t : TestSpec) (F : FM) : FM :=
  fmul (s.rows t.2.1.2) (t.2.2.1.1 * (s.csz (s.rl (s.odec t.1.2.1) ++ s.sl (s.canonS t.1.2.2)) * t.2.2.1.2))
    (s.cols t.2.1.1) (s.mat A t.2.1.2)
    (fmul (t.2.2.1.1 * (s.csz (s.rl (s.odec t.1.2.1) ++ s.sl (s.canonS t.1.2.2)) * t.2.2.1.2))
      (t.2.2.1.1 * (s.csz (s.rl (s.odec t.1.1.1) ++ s.sl (s.canonS t.1.1.2)) * t.2.2.1.2)) (s.cols t.2.1.1)
      (fkronI t.2.2.1.1 t.2.2.1.2 (s.csz (s.rl (s.odec t.1.2.1) ++ s.sl (s.canonS t.1.2.2)))
        (s.csz (s.rl (s.odec t.1.1.1) ++ s.sl (s.canonS t.1.1.2))) F) (s.mat A t.2.1.1))

/-- **A test without identities beside the tested map** decodes as `M_ℓ · F · M_r`. -/
theorem decodeF_one (A : ℕ → FM) {t : TestSpec} (ht : t.2.2.1 = (1, 1)) (F : FM) :
    s.decodeF A t F = fmul (s.rows t.2.1.2) (s.csz (s.rl (s.odec t.1.2.1) ++ s.sl (s.canonS t.1.2.2)))
      (s.cols t.2.1.1) (s.mat A t.2.1.2)
      (fmul (s.csz (s.rl (s.odec t.1.2.1) ++ s.sl (s.canonS t.1.2.2)))
        (s.csz (s.rl (s.odec t.1.1.1) ++ s.sl (s.canonS t.1.1.2))) (s.cols t.2.1.1) F (s.mat A t.2.1.1)) := by
  unfold decodeF
  rw [ht]
  simp only [Nat.one_mul, Nat.mul_one, fmul_fkronI_one]

end Shape

/-- **The linear tests in a model**: the decoded listed terms of each tested space agree at the paired
entries. -/
def Model.ReplicaAt {s : Shape} {A : ℕ → FM} (M : Model s A) (ts : List TestSpec) : Prop :=
  ∀ t ∈ ts, ∀ h ∈ M.hterms (s.odec t.1.1.1) (s.odec t.1.2.1) (s.canonS t.1.1.2) (s.canonS t.1.2.2),
    ∀ q ∈ t.2.2.2, s.decodeF A t (M.r.read h) q.1.1 q.1.2 = s.decodeF A t (M.r.read h) q.2.1 q.2.2

/-- **The linear tests of a test without identities beside the tested map**, in the form
`M_ℓ · read h · M_r`. -/
theorem Model.ReplicaAt.one {s : Shape} {A : ℕ → FM} {M : Model s A} {ts : List TestSpec} (hr : M.ReplicaAt ts)
    {t : TestSpec} (ht : t ∈ ts) (h1 : t.2.2.1 = (1, 1))
    {h : normal M.R M.D (s.odec t.1.1.1) (s.canonS t.1.1.2) ⟶ normal M.R M.D (s.odec t.1.2.1) (s.canonS t.1.2.2)}
    (hh : h ∈ M.hterms (s.odec t.1.1.1) (s.odec t.1.2.1) (s.canonS t.1.1.2) (s.canonS t.1.2.2))
    {q : (ℕ × ℕ) × (ℕ × ℕ)} (hq : q ∈ t.2.2.2) :
    fmul (s.rows t.2.1.2) (s.csz (s.rl (s.odec t.1.2.1) ++ s.sl (s.canonS t.1.2.2))) (s.cols t.2.1.1)
        (s.mat A t.2.1.2) (fmul (s.csz (s.rl (s.odec t.1.2.1) ++ s.sl (s.canonS t.1.2.2)))
          (s.csz (s.rl (s.odec t.1.1.1) ++ s.sl (s.canonS t.1.1.2))) (s.cols t.2.1.1) (M.r.read h)
          (s.mat A t.2.1.1)) q.1.1 q.1.2 =
      fmul (s.rows t.2.1.2) (s.csz (s.rl (s.odec t.1.2.1) ++ s.sl (s.canonS t.1.2.2))) (s.cols t.2.1.1)
        (s.mat A t.2.1.2) (fmul (s.csz (s.rl (s.odec t.1.2.1) ++ s.sl (s.canonS t.1.2.2)))
          (s.csz (s.rl (s.odec t.1.1.1) ++ s.sl (s.canonS t.1.1.2))) (s.cols t.2.1.1) (M.r.read h)
          (s.mat A t.2.1.1)) q.2.1 q.2.2 := by
  have e := hr t ht h hh q hq
  rwa [Shape.decodeF_one s A h1] at e

/-- The data of a branch: the validity of a shape against a code and the linear tests of a shape for a
code. -/
structure BranchSpec where
  /-- Whether a shape is a certificate for the code in this branch. -/
  valid : SheetCode → Shape → Bool
  valid_computable : Computable₂ valid
  /-- The linear tests of the code at a shape (the tested words and slots may be chosen by the
  shape). -/
  tests : SheetCode → Shape → List TestSpec
  tests_computable : Computable₂ tests

/-- **The numbers described by a code**: the numbers of the descriptions of its variables, at which the entries of
the denoted problem are the described values. -/
def Described (c : SheetCode) (S : SymPlGH.Assembly.EdgeProblem) (L : List ℝ) : Prop :=
  List.Forall₂ Describes c.vars L ∧ ∀ (x : Fin S.rows) (y : Fin S.cols),
    NumC.Good (envOf L) (c.entry x y) ∧ S.entry x y = NumC.val (envOf L) (c.entry x y)

/-- **A denoted code describes numbers** at which the real solver decides every formula (`decide_described`). -/
theorem _root_.SymPlGH.Decision.Run.Denotes.described {c : SheetCode} {S : SymPlGH.Assembly.EdgeProblem}
    (h : Denotes c S) :
    ∃ L : List ℝ, Described c S L ∧
      ∀ φ : RFormula, decideTokens (describeTokens c.vars φ.code) = true ↔ φ.Holds (envOf L) := by
  obtain ⟨-, -, -, L, hL, hent⟩ := h
  exact ⟨L, ⟨hL, hent⟩, fun φ => decide_described hL φ⟩

variable (branchOf : SheetCode → Branch) (spec : Branch → BranchSpec)

/-- **Soundness of a branch**: at a code of this branch denoting a sheet, a proof of the sentence of a
valid shape at the described numbers gives FRT. -/
def BranchSound (b : Branch) : Prop :=
  ∀ (c : SheetCode) (S : SymPlGH.Assembly.EdgeProblem) (s : Shape) (L : List ℝ), branchOf c = b →
    Denotes c S → S.IsSheet → Described c S L → (spec b).valid c s = true →
      (s.compileV ((spec b).tests c s)).Holds (envOf L) → S.FRT

/-- **Completeness of a branch**: at a code of this branch denoting a sheet of FRT, at the described
numbers some valid shape has a true sentence. -/
def BranchComplete (b : Branch) : Prop :=
  ∀ (c : SheetCode) (S : SymPlGH.Assembly.EdgeProblem) (L : List ℝ), branchOf c = b →
    Denotes c S → S.IsSheet → S.FRT → Described c S L →
      ∃ s : Shape, (spec b).valid c s = true ∧ (s.compileV ((spec b).tests c s)).Holds (envOf L)

/-- **The positive search**: the shape numbered `k` is valid for the code in its branch and its
sentence is proved at the descriptions of the code. -/
def posOf (c : SheetCode) (k : ℕ) : Bool :=
  ((Encodable.decode k : Option Shape).map fun s =>
    (spec (branchOf c)).valid c s &&
      decideTokens (describeTokens c.vars (s.compileV ((spec (branchOf c)).tests c s)).code)).getD false

/-! ### Branches as codes -/

/-- The number of a branch. -/
def Branch.toFin : Branch → Fin 5
  | .orderOne => 0 | .ordinaryOdd => 1 | .ordinaryEven => 2 | .sortedOdd => 3 | .sortedEven => 4

/-- The branch of a number. -/
def Branch.ofFin : Fin 5 → Branch
  | 0 => .orderOne | 1 => .ordinaryOdd | 2 => .ordinaryEven | 3 => .sortedOdd | 4 => .sortedEven

/-- Branches are numbered. -/
def Branch.equivFin : Branch ≃ Fin 5 where
  toFun := Branch.toFin
  invFun := Branch.ofFin
  left_inv b := by cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Primcodable Branch := Primcodable.ofEquiv (Fin 5) Branch.equivFin

/-- A function of a branch and an argument, computable in the argument for every branch, is computable
at a computable branch. -/
theorem branch_cases_computable {α β : Type} [Primcodable α] [Primcodable β] (f : Branch → α → β)
    (hf : ∀ b, Computable (f b)) (g : α → Branch) (hg : Computable g) : Computable fun a => f (g a) a := by
  have he : ∀ b : Branch, Computable fun a => decide (g a = b) := fun b =>
    (Primrec.eq.decide.comp Primrec.id (Primrec.const b)).to_comp.comp hg
  have key : (fun a => f (g a) a) = fun a =>
      cond (decide (g a = .orderOne)) (f .orderOne a) (cond (decide (g a = .ordinaryOdd)) (f .ordinaryOdd a)
        (cond (decide (g a = .ordinaryEven)) (f .ordinaryEven a)
          (cond (decide (g a = .sortedOdd)) (f .sortedOdd a) (f .sortedEven a)))) := by
    funext a
    cases g a <;> rfl
  rw [key]
  exact Computable.cond (he _) (hf _) (Computable.cond (he _) (hf _) (Computable.cond (he _) (hf _)
    (Computable.cond (he _) (hf _) (hf _))))

/-! ### The code of the sentence with linear tests -/

namespace Prog

open SymPlGH.Algorithm.Language Expr SymPlGH.Decision.RealTest.Prog SymPlGH.Decision.Run.Prog
open SymPlGH.Decision.Compile.Prog

/-- `Shape.decodeS` at the unknown matrices. -/
def decodeP : Expr [.prod shapeT (.prod testT smT)] smT :=
  let S := fst v0
  let t := fst (snd v0)
  let h := snd (snd v0)
  let rU := cszE S (append (rlNE S (fst (fst (fst t)))) (slTE S (snd (fst (fst t)))))
  let rV := cszE S (append (rlNE S (fst (snd (fst t)))) (slTE S (snd (snd (fst t)))))
  let m := fst (fst (snd (snd t)))
  let n := snd (fst (snd (snd t)))
  mulSE (rowsE S (snd (fst (snd t)))) (natMul m (natMul rV n)) (colsE S (fst (fst (snd t))))
    (mvarE S (snd (fst (snd t))))
    (mulSE (natMul m (natMul rV n)) (natMul m (natMul rU n)) (colsE S (fst (fst (snd t))))
      (kronSE m m (natMul rV n) (natMul rU n) (idSE m) (kronSE rV rU n n h (idSE n)))
      (mvarE S (fst (fst (snd t)))))

/-- Decoding a shape, a test and a symbolic matrix from their codes is a total computable program. -/
theorem decode_computable : TComputable (.prod shapeT (.prod testT smT)) smT
    fun x => Shape.decodeS x.1 x.2.1 x.2.2 :=
  tcomp_of decodeP rfl _ fun x => by simp [decodeP, Shape.decodeS, kronIS]

/-- The codes of `Shape.replicaF`. -/
def replicaP : Expr [.prod shapeT testT] famT :=
  flatMap (shtermsTE (fst v0) (fst (fst (fst (snd v0)))) (fst (snd (fst (snd v0))))
      (snd (fst (fst (snd v0)))) (snd (snd (fst (snd v0)))))
    (map (snd (snd (snd (snd v1))))
      (eqCodeE (.const 1) (.const 1)
        (scE (getEE (.comp (σ := .prod shapeT (.prod testT smT)) (τ := smT) _ decode_computable
          (.pair (fst v2) (.pair (snd v2) v1))) (fst (fst v0)) (snd (fst v0))))
        (scE (getEE (.comp (σ := .prod shapeT (.prod testT smT)) (τ := smT) _ decode_computable
          (.pair (fst v2) (.pair (snd v2) v1))) (fst (snd v0)) (snd (snd v0))))))

/-- The codes of the replica formulas of a shape and a test are computable. -/
theorem replicaC_computable : TComputable (.prod shapeT testT) famT
    fun x => (Shape.replicaF x.1 x.2).map RFormula.code :=
  tcomp_of replicaP rfl _ fun x => by
    simp [replicaP, Shape.replicaF, List.map_flatMap, Function.comp_def]

/-- The codes of the families of the sentence with the action checks. -/
def famsAP : Expr [shapeT] famT :=
  append (famE _ litC_computable v0)
    (append (famE _ slotsC_computable v0) (append (famE _ unitC_computable v0)
    (append (famE _ isoC_computable v0) (append (famE _ pairsC_computable v0)
    (append (famE _ adjsC_computable v0) (append (famE _ remC_computable v0)
    (append (famE _ rangeC_computable v0) (append (famE _ pfxC_computable v0)
    (append (famE _ slideC_computable v0) (append (famE _ passC_computable v0)
    (append (famE _ catSlideC_computable v0) (append (famE _ ctxC_computable v0)
    (append (famE _ extraC_computable v0) (famE _ actC_computable v0))))))))))))))

/-- The codes of the literal, check and action formulas of a shape are computable. -/
theorem famsA_computable : TComputable shapeT famT
    fun s => (Shape.litF s ++ Shape.checksF s (Shape.mvar s) ++ Shape.actF s (Shape.mvar s)).map RFormula.code :=
  tcomp_of famsAP rfl _ fun s => by
    simp only [famsAP, eval_append, eval_famE, eval_v0, Shape.checksF, List.map_append, List.append_assoc]

/-- The code of `Shape.compileV`. -/
def compileVP : Expr [.prod shapeT (.list testT)] (.list tokenT) :=
  exTokensE (natMul (.const 2) (nUE (fst v0))) (andCodeE (append
    (.comp (σ := shapeT) (τ := famT) _ famsA_computable (fst v0)) (append
    (.comp (σ := shapeT) (τ := famT) _ symC_computable (fst v0))
    (flatMap (snd v0) (.comp (σ := .prod shapeT testT) (τ := famT) _ replicaC_computable (.pair (fst v1) v0))))))

/-- The code of the compiled sentence of a shape with tests is computable. -/
theorem compileVC_computable : TComputable (.prod shapeT (.list testT)) (.list tokenT)
    fun x => (Shape.compileV x.1 x.2).code :=
  tcomp_of compileVP rfl _ fun x => by
    simp only [compileVP, Shape.compileV, code_exN, code_andF, eval_exTokensE, eval_natMul, eval_const,
      eval_nUE, eval_fst, eval_v0, eval_andCodeE, eval_append, eval_compE, eval_flatMap, eval_snd, eval_pair,
      eval_v1, List.map_append, List.map_flatMap, List.append_assoc]

end Prog

/-- `Shape.compileV` is computable as a function of the tuple of its arguments. -/
theorem Shape.compileV_code_computable :
    Computable fun x : Shape × List TestSpec => (Shape.compileV x.1 x.2).code :=
  Prog.compileVC_computable

/-! ### The search -/

/-! ### The sentence in a model -/

/-- If two lists have the same image under `f` and `g`, a property holds on all images of the first
    exactly when it holds on all images of the second. -/
theorem forall_map_iff {α β γ : Type*} {f : α → γ} {g : β → γ} {P : γ → Prop} {l₁ : List α} {l₂ : List β}
    (h : l₁.map f = l₂.map g) : (∀ a ∈ l₁, P (f a)) ↔ ∀ b ∈ l₂, P (g b) := by
  constructor
  · intro H b hb
    have : g b ∈ l₁.map f := h ▸ List.mem_map_of_mem hb
    obtain ⟨a, ha, e⟩ := List.mem_map.1 this
    exact e ▸ H a ha
  · intro H a ha
    have : f a ∈ l₂.map g := h ▸ List.mem_map_of_mem ha
    obtain ⟨b, hb, e⟩ := List.mem_map.1 this
    exact e ▸ H b hb

namespace Model

variable {s : Shape} {A : ℕ → FM} (M : Model s A) {y : ℕ → ℝ}

/-- The replica formulas of a test hold exactly when the decoded values agree on its pairs for
    every listed term. -/
theorem replicaF_one_iff (hM : ∀ k, SM.eval y (s.mvar k) = s.mat A k) (hS : M.SlotsRead) (t : TestSpec) :
    (∀ φ ∈ s.replicaF t, φ.Holds y) ↔
      ∀ h ∈ M.hterms (s.odec t.1.1.1) (s.odec t.1.2.1) (s.canonS t.1.1.2) (s.canonS t.1.2.2),
        ∀ q ∈ t.2.2.2, s.decodeF A t (M.r.read h) q.1.1 q.1.2 = s.decodeF A t (M.r.read h) q.2.1 q.2.2 := by
  have key := M.eval_shterms (Ms := s.mvar) hM hS (s.odec t.1.1.1) (s.odec t.1.2.1) (s.canonS t.1.1.2)
    (s.canonS t.1.2.2)
  rw [← Shape.shtermsT_eq] at key
  have hdec : ∀ Sg : SM, SM.eval y (s.decodeS t Sg) = s.decodeF A t (SM.eval y Sg) := fun Sg => by
    simp only [Shape.decodeS, Shape.decodeF, eval_mulS, eval_kronIS, hM]
  rw [← forall_map_iff (P := fun F => ∀ q ∈ t.2.2.2, s.decodeF A t F q.1.1 q.1.2 = s.decodeF A t F q.2.1 q.2.2)
    key]
  unfold Shape.replicaF
  constructor
  · intro H Sg hSg q hq
    have h1 := H _ (List.mem_flatMap.2 ⟨Sg, hSg, List.mem_map.2 ⟨q, hq, rfl⟩⟩)
    rw [Shape.holds_eqF_sc] at h1
    rw [← hdec]
    exact h1
  · intro H φ hφ
    obtain ⟨Sg, hSg, hφ⟩ := List.mem_flatMap.1 hφ
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hφ
    rw [Shape.holds_eqF_sc]
    have h2 := H Sg hSg q hq
    rw [← hdec] at h2
    exact h2

/-- **The linear tests are their formulas.** -/
theorem replicaF_iff (hM : ∀ k, SM.eval y (s.mvar k) = s.mat A k) (hS : M.SlotsRead) (ts : List TestSpec) :
    (∀ φ ∈ ts.flatMap s.replicaF, φ.Holds y) ↔ M.ReplicaAt ts := by
  constructor
  · intro H t ht
    exact (M.replicaF_one_iff hM hS t).1 fun φ hφ => H φ (List.mem_flatMap.2 ⟨t, ht, hφ⟩)
  · intro H φ hφ
    obtain ⟨t, ht, hφ⟩ := List.mem_flatMap.1 hφ
    exact (M.replicaF_one_iff hM hS t).2 (H t ht) φ hφ

end Model

namespace Shape

/-- **Passing data in a model with passing action slots and linear tests give a success.** -/
theorem compileV_of_listed (s : Shape) (ts : List TestSpec) (L : List ℝ) {A : ℕ → FM}
    (hb : ∀ k, Boxed (s.rows k) (s.cols k) (A k)) (hl : s.Lits L A) (he : s.Extra A) (ha : s.ActionChecks A)
    (hsym : s.SymChecks A) (M : Model s A) {Dt : M.WData} (hD : Dt.Matches) (hc : M.ListedChecksAt Dt)
    (hr : M.ReplicaAt ts) :
    (s.compileV ts).Holds (envOf L) := by
  unfold compileV
  rw [holds_exN]
  obtain ⟨Lu, hlen, hu⟩ := exists_reals (fun n : Fin s.nU =>
    A (Nat.unpair n).1 (Nat.unpair (Nat.unpair n).2).1 (Nat.unpair (Nat.unpair n).2).2)
  have hA : ∀ k, SM.eval (prepend Lu (envOf L)) (s.mvar k) = A k := by
    intro k
    rw [eval_mvar]
    refine Boxed.ext (boxed_fbox _ _ _) (hb k) fun i hi j hj => ?_
    simp only [fbox, hi, hj, and_self, ite_true]
    rw [hu (envOf L) ⟨_, s.pair_lt_nU hi hj⟩]
    simp
  have hM : ∀ k, SM.eval (prepend Lu (envOf L)) (s.mvar k) = s.mat A k := by
    intro k; rw [hA, mat, fbox_of_boxed (hb k)]
  refine ⟨Lu, hlen, ?_⟩
  rw [holds_andF]
  intro φ hφ
  rcases List.mem_append.1 hφ with hφ | hφ
  · rcases List.mem_append.1 hφ with hφ | hφ
    · rcases List.mem_append.1 hφ with hφ | hφ
      · rcases List.mem_append.1 hφ with hφ | hφ
        · have hA' : (fun k => SM.eval (prepend Lu (envOf L)) (s.mvar k)) = A := funext hA
          exact (s.lits_iff L Lu hlen).2 (hA' ▸ hl) φ hφ
        · exact (M.checks_iff hM hD).2 ⟨hc, he⟩ φ hφ
      · exact (actF_iff hM).2 ha φ hφ
    · exact (Shape.symF_iff hM).2 hsym φ hφ
  · exact (M.replicaF_iff hM hc.slots ts).2 hr φ hφ

/-- **A success of the sentence gives passing data in a model with passing linear tests.** -/
theorem listed_of_compileV (s : Shape) (ts : List TestSpec) (L : List ℝ) (h : (s.compileV ts).Holds (envOf L)) :
    ∃ A : ℕ → FM, (∀ k, Boxed (s.rows k) (s.cols k) (A k)) ∧ s.Lits L A ∧ s.Extra A ∧ s.ActionChecks A ∧
      s.SymChecks A ∧ (∃ (M : Model s A) (Dt : M.WData), Dt.Matches ∧ M.ListedChecksAt Dt ∧ M.ReplicaAt ts) ∧
      ∀ (M : Model s A) (Dt : M.WData), Dt.Matches → M.ListedChecksAt Dt ∧ M.ReplicaAt ts := by
  unfold compileV at h
  rw [holds_exN] at h
  obtain ⟨Lu, hlen, h⟩ := h
  rw [holds_andF] at h
  have hsy : ∀ φ ∈ s.symF s.mvar, φ.Holds (prepend Lu (envOf L)) :=
    fun φ hφ => h φ (List.mem_append_left _ (List.mem_append_right _ hφ))
  replace h : ∀ φ ∈ s.litF ++ s.checksF s.mvar ++ s.actF s.mvar ++ ts.flatMap s.replicaF,
      φ.Holds (prepend Lu (envOf L)) := fun φ hφ => by
    rcases List.mem_append.1 hφ with hφ | hφ
    · exact h φ (List.mem_append_left _ (List.mem_append_left _ hφ))
    · exact h φ (List.mem_append_right _ hφ)
  let A : ℕ → FM := fun k => SM.eval (prepend Lu (envOf L)) (s.mvar k)
  have hb : ∀ k, Boxed (s.rows k) (s.cols k) (A k) := fun k => by
    simp only [A, eval_mvar]; exact boxed_fbox _ _ _
  have hM : ∀ k, SM.eval (prepend Lu (envOf L)) (s.mvar k) = s.mat A k := by
    intro k; rw [mat, fbox_of_boxed (hb k)]
  have hc : ∀ φ ∈ s.checksF s.mvar, φ.Holds (prepend Lu (envOf L)) :=
    fun φ hφ => h φ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hφ)))
  have ha : s.ActionChecks A :=
    (actF_iff hM).1 fun φ hφ => h φ (List.mem_append_left _ (List.mem_append_right _ hφ))
  have hrep : ∀ φ ∈ ts.flatMap s.replicaF, φ.Holds (prepend Lu (envOf L)) :=
    fun φ hφ => h φ (List.mem_append_right _ hφ)
  have hall : ∀ (M : Model s A) (Dt : M.WData), Dt.Matches → M.ListedChecksAt Dt ∧ M.ReplicaAt ts :=
    fun M Dt hD =>
      have hl := ((M.checks_iff hM hD).1 hc).1
      ⟨hl, (M.replicaF_iff hM hl.slots ts).1 hrep⟩
  have hS : (slotModel ha).SlotsRead :=
    ((slotModel ha).slotsRead_iff hM).2 fun φ hφ => hc φ (by
      simp only [checksF, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
        (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hφ))))))))))))
  refine ⟨A, hb, (s.lits_iff L Lu hlen).1 fun φ hφ =>
      h φ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hφ))),
    (s.extra_iff hM).2 fun φ hφ => hc φ (by simp only [checksF, List.mem_append]; exact Or.inr hφ), ha,
    (Shape.symF_iff hM).1 hsy,
    ⟨slotModel ha, (slotModel ha).slotDt, Model.slotDt_matches hS, hall _ _ (Model.slotDt_matches hS)⟩, hall⟩

end Shape

/-! ### The layout of a shape

A branch reads the layout of its certificate (which slots hold the leaves, the coefficients, the free
images, the encodings, which letter is the carrier) from the first further identity of the shape: the
identity `1_0 = 1_0` between empty identity matrices, whose third token component carries the number of
the layout. This identity holds at all matrices (`Shape.extraPair_headerPair`), so it costs nothing in
the sentence. -/

/-- The further identity carrying the number `n`: the identity of size `0` on both sides. -/
def headerPair (n : ℕ) : List MTok × List MTok := ([(1, 0, n)], [(1, 0, n)])

namespace Shape

/-- The number carried by the first further identity of a shape (`0` if there is none). -/
def header (s : Shape) : ℕ :=
  match s.extra with
  | (t :: _, _) :: _ => t.2.2
  | _ => 0

/-- **The layout of a shape**, a value of any type with codes, numbered by its header. -/
def layout (α : Type) [Primcodable α] (s : Shape) : Option α := Encodable.decode s.header

/-- The header of a shape is read from its first extra identity. -/
theorem header_of_extra {s : Shape} {n : ℕ} {l : List (List MTok × List MTok)}
    (h : s.extra = headerPair n :: l) : s.header = n := by
  unfold header; rw [h]; rfl

/-- A shape whose extra identities start with the header pair of `a` has layout `a`. -/
theorem layout_of_extra {α : Type} [Primcodable α] {s : Shape} {a : α} {l : List (List MTok × List MTok)}
    (h : s.extra = headerPair (Encodable.encode a) :: l) : s.layout α = some a := by
  unfold layout; rw [header_of_extra h, Encodable.encodek]

/-- **The header identity holds at all matrices.** -/
theorem extraPair_headerPair (s : Shape) (A : ℕ → FM) (n : ℕ) :
    ∃ (r c : ℕ) (F G : FM), mres (fOps (s.mat A)) s.rows s.cols (headerPair n).1 = some (r, c, F) ∧
      mres (fOps (s.mat A)) s.rows s.cols (headerPair n).2 = some (r, c, G) ∧ fbox r c F = fbox r c G :=
  ⟨0, 0, fid 0, fid 0, rfl, rfl, rfl⟩

end Shape

namespace Prog

open SymPlGH.Algorithm.Language Expr SymPlGH.Decision.Compile.Prog

/-- `Shape.header` as a program. -/
def headerP : Expr [shapeT] .nat :=
  .listCase (extraE v0) (.const 0) (.listCase (fst v0) (.const 0) (snd (snd v0)))

/-- The header of a shape is computable. -/
theorem header_computable' : TComputable shapeT .nat Shape.header :=
  tcomp_of headerP rfl _ fun s => by
    simp only [headerP, Shape.header]
    rcases h : Shape.extra s with _ | ⟨⟨_ | ⟨t, _⟩, _⟩, _⟩ <;> simp [h]

end Prog

/-- The function `Shape.header` is computable. -/
theorem Shape.header_computable : Computable Shape.header := Prog.header_computable'

/-- `layout` is computable as a function of the tuple of its arguments. -/
theorem Shape.layout_computable (α : Type) [Primcodable α] : Computable (Shape.layout α) :=
  (Computable.decode.comp Shape.header_computable).of_eq fun _ => rfl

end SymPlGH.Decision.Compile.Bal
