module

public import SymPlGH.Decision.Compile.Bal.Univ.UnivQ
public import SymPlGH.Decision.Compile.Bal.Univ.Sound
public import SymPlGH.Decision.Compile.Bal.Queries

/-!
# Completing a shape by its universal diagram lists

Theorem 45.2: for the finitely many queries in the word tests, the universal
diagram lists of Lemma 43.1 are computed first. That preliminary algorithm uses only the integer shapes. `fillUniv s`
replaces the diagram list of every query `(u, v, _)` of `s` by the universal list `s.univQ u v`
(the least spanning prefix of Lemma 43.1). `univB s` tests that every query carries its
universal list; it holds after `fillUniv` (`univB_fillUniv`), and when it holds and the symmetric part
of the shape is well formed, every query list is a spanning prefix (`prefixOK_of_univB`), the hypothesis
of the soundness theorem `Model.sym_le_span_lvals`.
-/

@[expose] public section

namespace SymPlGH.Decision.Compile.Bal

open SymPlGH.Decision.Compile.Bal.Univ

namespace Shape

/-- **The shape with the universal diagram list at every query.** -/
def fillUniv (s : Shape) : Shape :=
  s.withQueries (s.queries.map fun e => (e.1, e.2.1, s.univQ e.1 e.2.1))

/-- **Every query of the shape carries its universal diagram list.** -/
def univB (s : Shape) : Bool :=
  s.queries.all fun e => decide (e.2.2 = s.univQ e.1 e.2.1)

/-- A shape completed by its universal diagram lists passes the universal-list check `univB`. -/
theorem univB_fillUniv (s : Shape) : s.fillUniv.univB = true := by
  unfold univB fillUniv
  rw [queries_withQueries]
  simp only [List.all_map, List.all_eq_true, Function.comp_apply, decide_eq_true_eq]
  intro e _
  rfl

/-- **The queries of a shape passing `univB` are spanning prefixes** at a well-formed symmetric part. -/
theorem prefixOK_of_univB {s : Shape} (hu : s.univB = true) (hok : s.SymShapeOK)
    {e : List ℕ × List ℕ × List (List ℕ)} (he : e ∈ s.queries) :
    PrefixOK (s.dim 0) s.kdim s.ugens e.2.2 (Model.wordB (s.canonS e.1)) (Model.wordB (s.canonS e.2.1)) := by
  have h := List.all_eq_true.1 hu e he
  rw [decide_eq_true_eq] at h
  have e1 : Model.wordB (s.canonS e.1) = wB (decW e.1) := (wB_wS hok.nsym _).symm
  have e2 : Model.wordB (s.canonS e.2.1) = wB (decW e.2.1) := (wB_wS hok.nsym _).symm
  rw [h, e1, e2]
  exact s.prefixOK_univQ hok e.1 e.2.1

end Shape

namespace Prog

open SymPlGH.Algorithm.Language Expr

/-- The argument type of `Shape.univQ`. -/
abbrev uqArg : Ty := .prod shapeT (.prod (.list .nat) (.list .nat))

/-- `Shape.univQ` as a primitive of the language. -/
def univQE {Γ : List Ty} (a : Expr Γ uqArg) : Expr Γ (.list (.list .nat)) :=
  .comp (σ := uqArg) (τ := .list (.list .nat)) (fun x : Shape × List ℕ × List ℕ => Shape.univQ x.1 x.2.1 x.2.2) univQ_computable a

/-- `Shape.fillUniv` as a program. -/
def fillUnivP : Expr [shapeT] shapeT :=
  (Expr.pair (fst v0) (Expr.pair (fst (snd v0)) (Expr.pair (fst (snd (snd v0))) (Expr.pair (fst (snd (snd (snd v0)))) (Expr.pair (fst (snd (snd (snd (snd v0))))) (Expr.pair (fst (snd (snd (snd (snd (snd v0)))))) (Expr.pair (fst (snd (snd (snd (snd (snd (snd v0))))))) (Expr.pair (fst (snd (snd (snd (snd (snd (snd (snd v0)))))))) (Expr.pair (fst (snd (snd (snd (snd (snd (snd (snd (snd v0))))))))) (Expr.pair (map (queriesE v0) (Expr.pair (fst v0) (Expr.pair (fst (snd v0)) (univQE (Expr.pair v1 (Expr.pair (fst v0) (fst (snd v0)))))))) (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd v0))))))))))))))))))))

/-- Completing a shape is a total computable program. -/
theorem fillUniv_computable' : TComputable shapeT shapeT Shape.fillUniv :=
  tcomp_of fillUnivP rfl _ fun s => by
    simp [fillUnivP, univQE, Shape.fillUniv, Shape.withQueries]

/-- `Shape.univB` as a program. -/
def univBP : Expr [shapeT] .bool :=
  all (queriesE v0) (.comp (σ := .prod (.list (.list .nat)) (.list (.list .nat))) (τ := .bool)
    (fun x => decide (x.1 = x.2)) (Primrec.eq.decide : Primrec₂ fun a b : List (List ℕ) => decide (a = b)).to_comp
    (.pair (snd (snd v0)) (univQE (.pair v1 (.pair (fst v0) (fst (snd v0)))))))

/-- The universal-list check is a total computable program. -/
theorem univB_computable' : TComputable shapeT .bool Shape.univB :=
  tcomp_of univBP rfl _ fun s => by
    simp [univBP, univQE, Shape.univB, Expr.eval]; rfl

end Prog

/-- Completing a shape by its universal diagram lists is computable. -/
theorem Shape.fillUniv_computable : Computable Shape.fillUniv := Prog.fillUniv_computable'

/-- The universal-list check on shapes is computable. -/
theorem Shape.univB_computable : Computable Shape.univB := Prog.univB_computable'

end SymPlGH.Decision.Compile.Bal
