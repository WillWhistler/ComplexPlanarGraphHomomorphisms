module

public import SymPlGH.Decision.Compile.Bal.Graded.MemSound
public import SymPlGH.Decision.Compile.Bal.Graded.MemFormulasCode

/-!
# The sentence of a certificate with the memberships of its requests

Section 44.2 ("The certificate") with Table 41.format: the identities of a certificate are written down from the
completed shape, one membership with quantified coefficients for each instance of each test. The sentence of a
shape with linear tests `ts` and a grading part `g` (`Shape.compileVT`) is the sentence `Shape.compileV` with,
under the same quantifiers over the unknowns, the formulas of the requests of `g` (`Shape.tableF`).

* `Shape.listed_of_compileVT`: a true sentence gives the data of `Shape.listed_of_compileV` and, when the
  generators of the plain calculus are listed among those of the whole category, in every model with data read
  from the shape the maps read by the requests are generated (`TableGen`);
* `Shape.compileVT_code_computable`: the code of the sentence is computable.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal.Graded

namespace Shape

variable (s : Shape)

/-- **The sentence of a shape with the linear tests `ts` and the requests of the grading part `g`.** -/
def compileVT (ts : List TestSpec) (g : GPart) : RFormula :=
  exN (2 * s.nU) (andF (s.litF ++ s.checksF s.mvar ++ s.actF s.mvar ++ s.symF s.mvar ++ ts.flatMap s.replicaF ++
    s.tableF s.mvar g))

/-- **A success of the sentence with requests** gives passing data in a model with passing linear tests, and
generated maps at the requests when the generators of the plain calculus are listed. -/
theorem listed_of_compileVT (ts : List TestSpec) (g : GPart) (L : List ℝ)
    (h : (s.compileVT ts g).Holds (envOf L)) :
    ∃ A : ℕ → FM, (∀ k, Boxed (s.rows k) (s.cols k) (A k)) ∧ s.Lits L A ∧ s.Extra A ∧ s.ActionChecks A ∧
      s.SymChecks A ∧ (∃ (M : Model s A) (Dt : M.WData), Dt.Matches ∧ M.ListedChecksAt Dt ∧ M.ReplicaAt ts) ∧
      (∀ (M : Model s A) (Dt : M.WData), Dt.Matches → M.ListedChecksAt Dt ∧ M.ReplicaAt ts) ∧
      ∀ (M : Model s A) (Dt : M.WData), Dt.Matches → s.plainGensListed = true → TableGen M Dt g := by
  unfold compileVT at h
  rw [holds_exN] at h
  obtain ⟨Lu, hlen, h⟩ := h
  rw [holds_andF] at h
  have htab : ∀ φ ∈ s.tableF s.mvar g, φ.Holds (prepend Lu (envOf L)) :=
    fun φ hφ => h φ (List.mem_append_right _ hφ)
  replace h : ∀ φ ∈ s.litF ++ s.checksF s.mvar ++ s.actF s.mvar ++ s.symF s.mvar ++ ts.flatMap s.replicaF,
      φ.Holds (prepend Lu (envOf L)) := fun φ hφ => h φ (List.mem_append_left _ hφ)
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
  have hEx : s.Extra A := (s.extra_iff hM).2 fun φ hφ => hc φ (by
    simp only [checksF, List.mem_append]; exact Or.inr hφ)
  refine ⟨A, hb, (s.lits_iff L Lu hlen).1 fun φ hφ =>
      h φ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hφ))),
    hEx, ha, (Shape.symF_iff hM).1 hsy,
    ⟨slotModel ha, (slotModel ha).slotDt, Model.slotDt_matches hS, hall _ _ (Model.slotDt_matches hS)⟩, hall,
    fun M Dt hD hcov => fun ht hw => gen_of_table hM (hall M Dt hD).1 hD hEx hcov htab (mem_of_memE hw) ht⟩

end Shape

namespace Prog

open SymPlGH.Algorithm.Language Expr SymPlGH.Decision.RealTest.Prog SymPlGH.Decision.Run.Prog
open SymPlGH.Decision.Compile.Prog

/-- The code of `Shape.compileVT` from the codes of the formulas of the requests. -/
def compileVTP : Expr [.prod (.prod shapeT (.list testT)) famT] (.list tokenT) :=
  exTokensE (natMul (.const 2) (nUE (fst (fst v0)))) (andCodeE (append (append
    (.comp (σ := shapeT) (τ := famT) _ famsA_computable (fst (fst v0))) (append
    (.comp (σ := shapeT) (τ := famT) _ symC_computable (fst (fst v0)))
    (flatMap (snd (fst v0)) (.comp (σ := .prod shapeT testT) (τ := famT) _ replicaC_computable
      (.pair (fst (fst v1)) v0))))) (snd v0)))

theorem compileVTC_computable : TComputable (.prod (.prod shapeT (.list testT)) famT) (.list tokenT)
    fun x => exTokens (2 * Shape.nU x.1.1) (andCode
      ((Shape.litF x.1.1 ++ Shape.checksF x.1.1 (Shape.mvar x.1.1) ++ Shape.actF x.1.1 (Shape.mvar x.1.1) ++
        Shape.symF x.1.1 (Shape.mvar x.1.1) ++ x.1.2.flatMap (Shape.replicaF x.1.1)).map RFormula.code ++ x.2)) :=
  tcomp_of compileVTP rfl _ fun x => by
    simp only [compileVTP, eval_exTokensE, eval_natMul, eval_const, eval_nUE, eval_fst, eval_v0, eval_andCodeE,
      eval_append, eval_compE, eval_flatMap, eval_snd, eval_pair, eval_v1, List.map_append, List.map_flatMap,
      List.append_assoc]

end Prog

/-- **The code of the sentence with requests is computable.** -/
theorem Shape.compileVT_code_computable :
    Computable fun x : (Shape × List TestSpec) × GPart => (Shape.compileVT x.1.1 x.1.2 x.2).code := by
  have h := (Prog.compileVTC_computable : Computable _).comp (Computable.pair Computable.fst
    (tableF_code_computable.comp (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd)))
  refine h.of_eq fun x => ?_
  simp only [Shape.compileVT, code_exN, code_andF, List.map_append]

end SymPlGH.Decision.Compile.Bal
