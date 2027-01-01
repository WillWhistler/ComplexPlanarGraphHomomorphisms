module

public import SymPlGH.Decision.Compile.Bal.Graded.OddInst
public import SymPlGH.Decision.Compile.Bal.Graded.MemKeys

/-!
# Theorem 44.4: the queries of a shape within the bounds

Table 41.format: the shape lists the pairs of words at which the completion adds the universal diagram lists, and
Section 41.4, (VB1): the shape lists the pairs that validity and the sentence read, each once.

* `memF_congr`: a membership formula depends only on the set of its terms.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Compile SymPlGH.Decision.Run SymPlGH.Decision.RealTest

/-! ### Membership formulas -/

/-- **A membership formula holds exactly when the value lies in the span of the values of the terms.** -/
theorem holds_memF_iff_span (r c : ℕ) (S : SM) (Ts : List SM) (y : ℕ → ℝ) :
    (memF r c S Ts).Holds y ↔
      fbox r c (SM.eval y S) ∈ Submodule.span ℂ {g | g ∈ Ts.map fun T => fbox r c (SM.eval y T)} := by
  rw [holds_memF, mem_span_list_iff, List.length_map]
  have e : ∀ t, (Ts.map fun T => fbox r c (SM.eval y T)).getD t 0 = fbox r c (SM.eval y (Ts.getD t [])) := by
    intro t
    by_cases ht : t < Ts.length
    · rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact ht), List.getElem_map,
        List.getD_eq_getElem _ _ ht]
    · rw [List.getD_eq_default _ _ (by rw [List.length_map]; omega), List.getD_eq_default _ _ (by omega),
        SymPlGH.Decision.Compile.eval_nil]
      funext i j
      simp [fbox]
  simp only [e]

/-- **A membership formula depends only on the set of its terms.** -/
theorem memF_congr (r c : ℕ) (S : SM) {Ts Ts' : List SM} (h : ∀ T, T ∈ Ts ↔ T ∈ Ts') (y : ℕ → ℝ) :
    (memF r c S Ts).Holds y ↔ (memF r c S Ts').Holds y := by
  rw [holds_memF_iff_span, holds_memF_iff_span]
  have e : {g | g ∈ Ts.map fun T => fbox r c (SM.eval y T)} =
      {g | g ∈ Ts'.map fun T => fbox r c (SM.eval y T)} := by
    ext g
    simp only [Set.mem_ofPred_eq, List.mem_map, h]
  rw [e]

/-! ### The tested spaces that the sentence reads -/

namespace Shape

variable (s : Shape)

/-- A tested space on data: remainder code and word tokens of the source and of the target. -/
abbrev Space := (ℕ × List ℕ) × (ℕ × List ℕ)

/-- The spaces of the pair tests. -/
def pairSpaces : List Space :=
  s.bmaps.flatMap fun b => s.bmaps.flatMap fun b' =>
    if s.bok b ∧ s.bok b' ∧ b.2.1 = b'.1 then
      [((b.1, Prog.nrm s b.2.2.1 ++ Prog.nrm s b'.2.2.1 ++ [1]), (b'.2.1, [0]))] else []

/-- The spaces of the adjoint tests. -/
def adjSpaces : List Space :=
  s.bmaps.flatMap fun b => if s.bok b then [((b.2.1, [0]), (b.1, b.2.2.1))] else []

/-- The spaces of the remainder tests. -/
def remSpaces : List Space :=
  s.bmaps.flatMap fun b => if s.bok b then (List.range s.nrem).flatMap fun l =>
    (s.eblk b.1 l).flatMap fun x => (s.eblk b.2.1 l).map fun x' =>
      ((x.1, Prog.nrm s x.2.1 ++ Prog.nrm s b.2.2.1 ++ [1]), (x'.1, Prog.nrm s x'.2.1 ++ [0] ++ [1]))
    else []

/-- The spaces of the range tests. -/
def rangeSpaces : List Space :=
  (List.range (s.nrem + 1)).flatMap fun k => (List.range s.nrem).flatMap fun m =>
    (s.eblk k m).flatMap fun x => (s.eblk k m).map fun x' => ((x.1, x.2.1), (x'.1, x'.2.1))

/-- The spaces of the prefix tests. -/
def pfxSpaces : List Space :=
  (List.range (s.nrem + 1)).flatMap fun k => s.bmaps.flatMap fun b =>
    if s.bok b ∧ b.1 ≠ 0 ∧ b.2.1 ≠ 0 then
      (s.eblk k (b.1 - 1)).flatMap fun x => (s.eblk k (b.2.1 - 1)).map fun x' =>
        ((x.1, Prog.nrm s x.2.1 ++ Prog.nrm s b.2.2.1 ++ [1]), (x'.1, Prog.nrm s x'.2.1 ++ [0] ++ [1]))
    else []

/-- The spaces of the passage tests. -/
def passSpaces : List Space :=
  (List.range s.nrem).flatMap fun l => s.allSym.map fun g => ((l + 1, g.1), (l + 1, g.2.1))

/-- The spaces of the context tests, at every remainder that encodings reach. -/
def ctxSpaces : List Space :=
  s.catGens.flatMap fun g => (List.range (s.nrem + 1)).flatMap fun k =>
    cond (s.startB k) ((Prog.sencTT s g.1 [(k, [0], [])]).flatMap fun p =>
      (Prog.sencTT s g.2.1 [(k, [0], [])]).map fun p' => ((p.1, p.2.1), (p'.1, p'.2.1))) []

/-- **The spaces of the listed checks** of a shape (Lemma 43.2). -/
def checkSpaces : List Space :=
  s.pairSpaces ++ s.adjSpaces ++ s.remSpaces ++ s.rangeSpaces ++ s.pfxSpaces ++ s.passSpaces ++ s.ctxSpaces

/-- **The spaces that the sentence reads**: those of the listed checks and the tested spaces of the linear tests
`ts`. -/
def readSpaces (ts : List TestSpec) : List Space := s.checkSpaces ++ ts.map Prod.fst

/-- **The query keys that the sentence reads**: the keys of the spaces it reads (`spaceKeys`). -/
def readKeys (ts : List TestSpec) : List (List ℕ × List ℕ) := (s.readSpaces ts).flatMap s.spaceKeys

end Shape

/-! ### The keys are computable -/

namespace Prog

open SymPlGH.Algorithm.Language Expr SymPlGH.Decision.RealTest SymPlGH.Decision.RealTest.Prog
open SymPlGH.Decision.Run.Prog SymPlGH.Decision.Compile.Prog

/-- Tested spaces in the language. -/
abbrev spT : Ty := .prod (.prod .nat (.list .nat)) (.prod .nat (.list .nat))

/-- The program of `Shape.checkSpaces`. -/
def checkSpacesP : Expr [shapeT] (.list spT) :=
  append (append (append (append (append (append
    (flatMap (bmapsE v0) (flatMap (bmapsE v1)
      (.cond (and (bokE v2 v1) (and (bokE v2 v0) (natEq (fst (snd v1)) (fst v0))))
        (cons (.pair (.pair (fst v1) (append (append (nrmE v2 (fst (snd (snd v1)))) (nrmE v2 (fst (snd (snd v0)))))
          (ln1 (.const 1)))) (.pair (fst (snd v0)) (ln1 (.const 0)))) nil) nil)))
    (flatMap (bmapsE v0) (.cond (bokE v1 v0)
      (cons (.pair (.pair (fst (snd v0)) (ln1 (.const 0))) (.pair (fst v0) (fst (snd (snd v0))))) nil) nil)))
    (flatMap (bmapsE v0) (.cond (bokE v1 v0)
      (flatMap (range (nremE v1)) (flatMap (eblkE v2 (fst v1) v0) (map (eblkE v3 (fst (snd v2)) v1)
        (.pair (.pair (fst v1) (append (append (nrmE y4 (fst (snd v1))) (nrmE y4 (fst (snd (snd v3)))))
          (ln1 (.const 1))))
          (.pair (fst v0) (append (append (nrmE y4 (fst (snd v0))) (ln1 (.const 0))) (ln1 (.const 1))))))))
      nil)))
    (flatMap (range (succE (nremE v0))) (flatMap (range (nremE v1)) (flatMap (eblkE v2 v1 v0)
      (map (eblkE v3 v2 v1) (.pair (.pair (fst v1) (fst (snd v1))) (.pair (fst v0) (fst (snd v0)))))))))
    (flatMap (range (succE (nremE v0))) (flatMap (bmapsE v1)
      (.cond (and (bokE v2 v0) (and (not (natEq (fst v0) (.const 0))) (not (natEq (fst (snd v0)) (.const 0)))))
        (flatMap (eblkE v2 v1 (natSub (fst v0) (.const 1)))
          (map (eblkE v3 v2 (natSub (fst (snd v1)) (.const 1)))
            (.pair (.pair (fst v1) (append (append (nrmE y4 (fst (snd v1))) (nrmE y4 (fst (snd (snd v2)))))
              (ln1 (.const 1))))
              (.pair (fst v0) (append (append (nrmE y4 (fst (snd v0))) (ln1 (.const 0))) (ln1 (.const 1)))))))
        nil))))
    (flatMap (range (nremE v0)) (map (allSymBE v1)
      (.pair (.pair (natAdd v1 (.const 1)) (fst v0)) (.pair (natAdd v1 (.const 1)) (fst (snd v0)))))))
    (flatMap (catGensE v0) (flatMap (range (succE (nremE v1)))
      (.cond (.comp (σ := .prod shapeT .nat) (τ := .bool) _ startBC_computable (.pair v2 v0))
        (flatMap (sencE v2 (fst v1) (cons (.pair v0 (.pair (ln1 (.const 0)) nil)) nil))
          (map (sencE v3 (fst (snd v2)) (cons (.pair v1 (.pair (ln1 (.const 0)) nil)) nil))
            (.pair (.pair (fst v1) (fst (snd v1))) (.pair (fst v0) (fst (snd v0))))))
        nil)))

set_option maxHeartbeats 4000000 in
theorem eval_checkSpacesP (s : Shape) : checkSpacesP.eval (s, ()) = s.checkSpaces := by
  simp only [checkSpacesP, Shape.checkSpaces, eval_append]
  congr 1; congr 1; congr 1; congr 1; congr 1; congr 1
  · simp only [Shape.pairSpaces, eval_flatMap, eval_bmapsE, eval_v0]
    refine List.flatMap_congr fun b _ => List.flatMap_congr fun b' _ => ?_
    by_cases h : s.bok b = true ∧ s.bok b' = true ∧ b.2.1 = b'.1
    · rw [ite_of h]; simp [h.1, h.2.1, h.2.2]
    · rw [ite_of_not h]
      by_cases h1 : s.bok b = true <;> by_cases h2 : s.bok b' = true <;> by_cases h3 : b.2.1 = b'.1 <;>
        simp_all
  · simp only [Shape.adjSpaces, eval_flatMap, eval_bmapsE, eval_v0]
    refine List.flatMap_congr fun b _ => ?_
    by_cases h : s.bok b = true <;> simp [h]
  · simp only [Shape.remSpaces, eval_flatMap, eval_bmapsE, eval_v0]
    refine List.flatMap_congr fun b _ => ?_
    by_cases h : s.bok b = true <;> simp [h]
  · simp [Shape.rangeSpaces]
  · simp only [Shape.pfxSpaces, eval_flatMap, eval_range, eval_succE, eval_nremE, eval_v0]
    refine List.flatMap_congr fun k _ => ?_
    simp only [eval_bmapsE]
    refine List.flatMap_congr fun b _ => ?_
    by_cases h : s.bok b = true ∧ b.1 ≠ 0 ∧ b.2.1 ≠ 0
    · rw [ite_of h]; simp [h.1, h.2.1, h.2.2]
    · rw [ite_of_not h]
      by_cases h1 : s.bok b = true <;> by_cases h2 : b.1 = 0 <;> by_cases h3 : b.2.1 = 0 <;> simp_all
  · simp [Shape.passSpaces]
  · simp [Shape.ctxSpaces]

/-- **The spaces of the listed checks are computable.** -/
theorem checkSpaces_computable : Computable Shape.checkSpaces :=
  (tcomp_of checkSpacesP rfl _ eval_checkSpacesP : TComputable shapeT (.list spT) Shape.checkSpaces)

end Prog

open Prog in
/-- **The query keys that the sentence reads are computable.** -/
theorem Shape.readKeys_computable : Computable fun x : Shape × List TestSpec => x.1.readKeys x.2 := by
  have hsp : Computable fun x : Shape × List TestSpec => x.1.readSpaces x.2 :=
    Computable.list_append.comp (checkSpaces_computable.comp Computable.fst)
      (comp_map Computable.snd (Computable.fst.comp Computable.snd).to₂)
  exact (comp_flatMap hsp (SymPlGH.Decision.Compile.Bal.spaceKeys_computable.comp
    (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd)).to₂).of_eq fun _ => rfl


end SymPlGH.Decision.Compile.Bal
