module

public import SymPlGH.Decision.Compile.Bal.Univ.ProgSent2

/-!
# The code of the sentence of a spanning prefix is computable

Lemma 43.1, computing the list, and Theorem 45.2: the sentence of a spanning prefix
is computed from the integer data alone. The code of the conclusion (`concC_computable`), the size
bound (`bnd_computable`), the dimension sequences (`dims_computable`) and the code of the whole
sentence (`sentC_computable`) are computable functions of the dimension bound `p`, the number `k` of
readings, the typed generators, the token lists of the prefix and the word tokens of the query.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Decision.Compile.Bal.Univ

open SymPlGH.Algorithm.Language Expr SymPlGH.Decision.RealTest SymPlGH.Decision.RealTest.Prog
open SymPlGH.Decision.Run SymPlGH.Decision.Run.Prog SymPlGH.Decision.Compile.Prog
open SymPlGH.Decision.Compile SymPlGH.Decision.Spaces SymPlGH.Decision.Compile.Bal.Prog

/-- Arguments of the conclusion: generators, word tokens of the two words, prefix, dimensions. -/
abbrev kArg : Ty := .prod (.list genT) (.prod (.list .nat) (.prod (.list .nat) (.prod (.list (.list .nat)) (.list .nat))))

/-- The conclusion formula asserts coefficients that express each family value as a combination of
    the prefix values. -/
theorem concF_eq (gs : GenL) (X Y : Word Bool) (L : List (List ℕ)) (ns : List ℕ) : concF gs X Y L ns =
    exN (2 * L.length) (andF ((List.range ns.length).map fun i =>
      eqF (sz (ns.getD i 0) Y) (sz (ns.getD i 0) X) (wS X Y L.length (ns.getD i 0) i)
        (sumS (sz (ns.getD i 0) Y) (sz (ns.getD i 0) X) ((List.range L.length).map fun l =>
          scaleS (sz (ns.getD i 0) Y) (sz (ns.getD i 0) X) (CP.var l)
            (pvT (ns.getD i 0) gs (VLf gs L.length (ns.getD i 0) i) X Y (L.getD l [])))))) := by
  unfold concF
  simp only [pvS_eq_pvT]

section Conc

/-- Context inside the map over the prefix. -/
abbrev C2 : List Ty := [.nat, .nat, kArg]
/-- Context inside the map over the readings. -/
abbrev C1 : List Ty := [.nat, kArg]

/-- The generator index in the inner context. -/
def nI2 : Expr C2 .nat := getD (snd (snd (snd (snd v2)))) v1 0
/-- The target size of the generator in the inner context. -/
def szY2 : Expr C2 .nat := snd (wtkE nI2 (fst (snd (snd v2))))
/-- The source size of the generator in the inner context. -/
def szX2 : Expr C2 .nat := snd (wtkE nI2 (fst (snd v2)))
/-- The list of symbolic values in the inner context. -/
def VL2 : Expr C2 (.list smT) :=
  .comp (σ := .prod (.list genT) (.prod .nat (.prod .nat .nat))) (τ := .list smT) _ VLf_computable
    (.pair (fst v2) (.pair (length (fst (snd (snd (snd v2))))) (.pair nI2 v1)))
/-- The symbolic value in the inner context. -/
def pv2 : Expr C2 smT :=
  .comp (σ := pArg) (τ := smT) _ pvT_computable
    (.pair (.pair nI2 (.pair (fst v2) VL2))
      (.pair (fst (snd v2)) (.pair (fst (snd (snd v2))) (getD (fst (snd (snd (snd v2)))) v0 []))))
/-- The scaled symbolic body in the inner context. -/
def body2 : Expr C2 smT := scaleSE szY2 szX2 (cpVar v0) pv2

/-- The generator index in the outer context. -/
def nI1 : Expr C1 .nat := getD (snd (snd (snd (snd v1)))) v0 0
/-- The target size of the generator in the outer context. -/
def szY1 : Expr C1 .nat := snd (wtkE nI1 (fst (snd (snd v1))))
/-- The source size of the generator in the outer context. -/
def szX1 : Expr C1 .nat := snd (wtkE nI1 (fst (snd v1)))
/-- The code of the equation in the outer context. -/
def body1 : Expr C1 (.list tokenT) :=
  eqCodeE szY1 szX1 (wSE szY1 szX1 (length (fst (snd (snd (snd v1))))) v0)
    (sumSE szY1 szX1 (map (range (length (fst (snd (snd (snd v1)))))) body2))

/-- The code of the concluding formula. -/
def concP : Expr [kArg] (.list tokenT) :=
  exTokensE (natMul (.const 2) (length (fst (snd (snd (snd v0))))))
    (andCodeE (map (range (length (snd (snd (snd (snd v0)))))) body1))

/-- The code of the conclusion formula is a total computable program. -/
theorem concC_computable : TComputable kArg (.list tokenT)
    fun x => (concF x.1 (wB (decW x.2.1)) (wB (decW x.2.2.1)) x.2.2.2.1 x.2.2.2.2).code := by
  refine tcomp_of concP rfl _ fun x => ?_
  obtain ⟨gs, u, v, L, ns⟩ := x
  rw [concF_eq, code_exN, code_andF]
  simp only [concP, body1, body2, pv2, VL2, nI1, nI2, szX1, szX2, szY1, szY2, eval_exTokensE, eval_natMul,
    eval_const, eval_length, eval_andCodeE, eval_map, eval_range, eval_eqCodeE, eval_wSE, eval_sumSE,
    eval_scaleSE, eval_cpVar, eval_compX, eval_pair, eval_getD, eval_fst, eval_snd, eval_v0, eval_v1,
    eval_v2, eval_wtkE, wtk_eq, wdat, List.map_map, wS_eq]
  rfl

end Conc

/-! ### The size bound -/

/-- A left fold adding values over a range is the finite sum. -/
theorem foldl_add_range (m : ℕ) (f : ℕ → ℕ) :
    (List.range m).foldl (fun acc i => acc + f i) 0 = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.range_succ, List.foldl_append, ih, Finset.sum_range_succ]; rfl

/-- Arguments of the bound: dimension bound, generators, word tokens of the two words. -/
abbrev bArg : Ty := .prod .nat (.prod (.list genT) (.prod (.list .nat) (.list .nat)))

/-- The dimension bound is computable. -/
theorem bnd_computable : TComputable bArg .nat
    fun x => bnd x.1 x.2.1 (wB (decW x.2.2.1)) (wB (decW x.2.2.2)) := by
  refine tcomp_of (natAdd (natAdd (natAdd (snd (wtkE (fst v0) (fst (snd (snd v0)))))
      (snd (wtkE (fst v0) (snd (snd (snd v0))))))
    (.fold (range (length (fst (snd v0)))) (.const 0)
      (natAdd v1 (natAdd (snd (wtkE (fst v2) (fst (snd (getD (fst (snd v2)) v0 ([], [], 0))))))
        (snd (wtkE (fst v2) (fst (getD (fst (snd v2)) v0 ([], [], 0))))))))) (.const 1)) rfl _ fun x => ?_
  obtain ⟨p, gs, u, v⟩ := x
  simp only [eval_natAdd, eval_fold, eval_range, eval_length, eval_const, eval_wtkE, eval_fst, eval_snd,
    eval_v0, eval_v1, eval_v2, eval_getD, wtk_eq, wdat, bnd]
  rw [foldl_add_range]
  rfl

/-! ### The dimension sequences -/

/-- The program of the dimension sequences. -/
def dimsP : Expr [.prod .nat .nat] (.list (.list .nat)) :=
  .natRec (snd v0) (.const [[]])
    (cons nil (flatMap (range (natAdd (fst v2) (.const 1))) (map v2 (cons v1 v0))))

/-- The program `dimsP` evaluates to `dims x.1 x.2`. -/
theorem eval_dimsP (x : (Ty.prod .nat .nat).denote) : dimsP.eval (x, ()) = dims x.1 x.2 := by
  obtain ⟨p, k⟩ := x
  simp only [dimsP, eval_natRec]
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Nat.rec, dims] at ih ⊢
    rw [← ih]
    simp [Function.comp_def]

/-- The lists of dimension sequences are computable. -/
theorem dims_computable : TComputable (.prod .nat .nat) (.list (.list .nat)) fun x => dims x.1 x.2 :=
  tcomp_of dimsP rfl _ eval_dimsP

/-! ### The sentence -/

/-- Arguments of one dimension sequence: dimension bound, generators, word tokens, prefix,
dimensions. -/
abbrev oArg : Ty := .prod .nat kArg

/-- The expression for the bound. -/
def bndE : Expr [oArg] .nat :=
  .comp (σ := bArg) (τ := .nat) _ bnd_computable
    (.pair (fst v0) (.pair (fst (snd v0)) (.pair (fst (snd (snd v0))) (fst (snd (snd (snd v0)))))))

/-- The code of one universal clause of the sentence. -/
def oneP : Expr [oArg] (.list tokenT) :=
  allNCodeE (natMul (.const 2) (npairE (.const 2) (npairE (length (snd (snd (snd (snd (snd v0))))))
      (npairE (length (fst (snd v0))) (npairE bndE bndE)))))
    (impCodeE (.comp (σ := hArg) (τ := .list tokenT) _ hypC_computable
        (.pair (fst (snd v0)) (.pair (fst (snd (snd v0))) (.pair (fst (snd (snd (snd v0))))
          (snd (snd (snd (snd (snd v0)))))))))
      (.comp (σ := kArg) (τ := .list tokenT) _ concC_computable (snd v0)))

/-- The codes of the sentences at one dimension sequence are computable. -/
theorem oneC_computable : TComputable oArg (.list tokenT)
    fun x => (oneF x.2.1 (wB (decW x.2.2.1)) (wB (decW x.2.2.2.1))
      (bnd x.1 x.2.1 (wB (decW x.2.2.1)) (wB (decW x.2.2.2.1))) x.2.2.2.2.1 x.2.2.2.2.2).code := by
  refine tcomp_of oneP rfl _ fun x => ?_
  obtain ⟨p, gs, u, v, L, ns⟩ := x
  simp only [oneP, bndE, oneF, code_allN, code_impF, mT, eval_allNCodeE, eval_impCodeE, eval_natMul,
    eval_npairE, eval_const, eval_length, eval_compX, eval_pair, eval_fst, eval_snd, eval_v0]

/-- Arguments of the sentence: dimension bound, number of readings, generators, prefix, word tokens. -/
abbrev sArg : Ty := .prod .nat (.prod .nat (.prod (.list genT) (.prod (.list (.list .nat)) (.prod (.list .nat) (.list .nat)))))

/-- **The code of the sentence of a spanning prefix is computable from the integer data.** -/
theorem sentC_computable : TComputable sArg (.list tokenT)
    fun x => (sentF x.1 x.2.1 x.2.2.1 x.2.2.2.1 (wB (decW x.2.2.2.2.1)) (wB (decW x.2.2.2.2.2))).code := by
  refine tcomp_of (andCodeE (map (.comp (σ := .prod .nat .nat) (τ := .list (.list .nat)) _ dims_computable
      (.pair (fst v0) (fst (snd v0))))
    (.comp (σ := oArg) (τ := .list tokenT) _ oneC_computable
      (.pair (fst v1) (.pair (fst (snd (snd v1))) (.pair (fst (snd (snd (snd (snd v1)))))
        (.pair (snd (snd (snd (snd (snd v1))))) (.pair (fst (snd (snd (snd v1)))) v0)))))))) rfl _ fun x => ?_
  obtain ⟨p, k, gs, L, u, v⟩ := x
  simp only [sentF, code_andF, eval_andCodeE, eval_map, eval_compX, eval_pair, eval_fst, eval_snd, eval_v0,
    eval_v1, List.map_map]
  rfl

end SymPlGH.Decision.Compile.Bal.Univ
