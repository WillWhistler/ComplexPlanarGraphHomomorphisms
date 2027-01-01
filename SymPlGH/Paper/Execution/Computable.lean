module

public import SymPlGH.Paper.Execution.LiftExecution
public import SymPlGH.Paper.BlockAlgorithmHadamardPart

@[expose] public section

attribute [local simp] Function.swap

/-!
# A computable execution of the procedure

Theorem 40.1, last sentence: some execution of the procedure of Section 40 is a computable
function of a code of the block, whose value, when it does not reject, is a code of the matrix
returned.

The block algorithm of Section 40 (`blockAlgorithm`) computes a run of the structural reduction:
a purification, a lift and a reduced presentation `G` of the lift; when it succeeds it returns
a code of the zero sheet of `G`, its rows and columns numbered. Dividing every entry of that code
by its entry in the first row and the first column (`divideByFirst`) is a computable operation on
codes. The execution read off the run (`exists_execution_of_run`), with the colours of the first
row and the first column chosen in their classes, returns exactly the divided zero sheet
(`sorted_run_execution`, `ordinary_run_execution`); and the block algorithm rejects exactly when
every execution does, both rejecting exactly when the block has no normal form.
-/

noncomputable section

namespace SymPlGH.Decision.Run

open SymPlGH.Algorithm.Language Expr SymPlGH.Decision.RealTest.Prog SymPlGH.Decision.Run.Prog
  SymPlGH.Decision.Run.Spec.Prog SymPlGH.Decision.Run.M1.Prog

/-- **The code divided by its first entry**: the same mode, shore sizes and variables, and the
entry `a_{xy} / a_{00}` at each row `x` and column `y`. -/
def divideByFirst (c : SheetCode) : SheetCode :=
  (c.1, c.2.1, c.2.2.1, (List.range c.rows).map fun x => (List.range c.cols).map fun y =>
    NumC.mul (SheetCode.entry c x y) (NumC.inv (SheetCode.entry c 0 0)))

/-- `divideByFirst` as a program. -/
def divideByFirstP : Expr [sheetT] sheetT :=
  .pair (fst v0) (.pair (fst (snd v0)) (.pair (varsE v0)
    (map (range (rowsE v0)) (map (range (colsE v1))
      (numMul (entryE v2 v1 v0) (.pair (snd (entryE v2 (.const 0) (.const 0)))
        (fst (entryE v2 (.const 0) (.const 0)))))))))

theorem divideByFirst_computable : Computable divideByFirst :=
  (computable_closed divideByFirstP rfl).of_eq fun c => by
    simp only [divideByFirstP, eval_pair, eval_fst, eval_snd, eval_v0, eval_v1, eval_v2, eval_map,
      eval_range, eval_rowsE, eval_colsE, eval_varsE, eval_numMul, eval_entryE]
    rfl

theorem divideByFirst_entry (c : SheetCode) {x y : ℕ} (hx : x < c.rows) (hy : y < c.cols) :
    SheetCode.entry (divideByFirst c) x y =
      NumC.mul (SheetCode.entry c x y) (NumC.inv (SheetCode.entry c 0 0)) := by
  unfold divideByFirst
  conv_lhs => unfold SheetCode.entry
  simp [List.getD_eq_getElem?_getD, hx, hy]
  rfl

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.Decision.RealTest in
/-- The divided code denotes the divided block, for a code of a rectangular block whose first
entry is not zero. -/
theorem denotes_divideByFirst_sorted {l r : ℕ} {c : SheetCode} {F : ExactFieldPresentation}
    {X : Fin l → Fin r → F.K} (hD : Denotes c (.sorted F X)) (hl : 0 < l) (hr : 0 < r)
    (h0 : X ⟨0, hl⟩ ⟨0, hr⟩ ≠ 0) :
    Denotes (divideByFirst c) (.sorted F fun x y => X x y / X ⟨0, hl⟩ ⟨0, hr⟩) := by
  obtain ⟨hord, hrows, hcols, L, hL, hent⟩ := hD
  refine ⟨hord, hrows, hcols, L, hL, fun x y => ?_⟩
  have hx : (x : ℕ) < c.rows := by rw [hrows]; exact x.2
  have hy : (y : ℕ) < c.cols := by rw [hcols]; exact y.2
  rw [divideByFirst_entry c hx hy]
  obtain ⟨g, e⟩ := hent x y
  obtain ⟨g0, e0⟩ := hent ⟨0, hl⟩ ⟨0, hr⟩
  have hv0 : NumC.val (envOf L) (SheetCode.entry c 0 0) ≠ 0 := by
    change EdgeProblem.entry (.sorted F X) ⟨0, hl⟩ ⟨0, hr⟩ = _ at e0
    rw [← e0]
    exact (map_ne_zero _).mpr h0
  refine ⟨NumC.good_mul _ g (NumC.good_inv _ hv0), ?_⟩
  change F.complexEmbedding (X x y / X ⟨0, hl⟩ ⟨0, hr⟩) = _
  rw [map_div₀, NumC.val_mul, NumC.val_inv, div_eq_mul_inv]
  change EdgeProblem.entry (.sorted F X) x y = _ at e
  change EdgeProblem.entry (.sorted F X) ⟨0, hl⟩ ⟨0, hr⟩ = _ at e0
  exact congrArg₂ _ e (congrArg _ e0)

open SymPlGH.GHStatement in
/-- A presentation with its table divided by the first entry. -/
def _root_.SymPlGH.GHStatement.Presentation.divideByFirst {m : ℕ} (X : Presentation m)
    (hm : 0 < m) : Presentation m :=
  ⟨X.field, ⟨fun i j => X.interaction.table i j / X.interaction.table ⟨0, hm⟩ ⟨0, hm⟩,
    fun i j => by rw [X.interaction.symmetric i j]⟩⟩

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Decision.RealTest in
/-- The divided code denotes the divided presentation, for a code of a nonbipartite block whose
first entry is not zero. -/
theorem denotes_divideByFirst_ordinary {m : ℕ} {c : SheetCode} {X : Presentation m}
    (hD : Denotes c (.ordinary X)) (hm : 0 < m) (h0 : X.interaction.table ⟨0, hm⟩ ⟨0, hm⟩ ≠ 0) :
    Denotes (divideByFirst c) (.ordinary (X.divideByFirst hm)) := by
  obtain ⟨hord, hrows, hcols, L, hL, hent⟩ := hD
  refine ⟨hord, hrows, hcols, L, hL, fun x y => ?_⟩
  have hx : (x : ℕ) < c.rows := by rw [hrows]; exact x.2
  have hy : (y : ℕ) < c.cols := by rw [hcols]; exact y.2
  rw [divideByFirst_entry c hx hy]
  obtain ⟨g, e⟩ := hent x y
  obtain ⟨g0, e0⟩ := hent ⟨0, hm⟩ ⟨0, hm⟩
  have hv0 : NumC.val (envOf L) (SheetCode.entry c 0 0) ≠ 0 := by
    change EdgeProblem.entry (.ordinary X) ⟨0, hm⟩ ⟨0, hm⟩ = _ at e0
    rw [← e0]
    exact (map_ne_zero _).mpr h0
  refine ⟨NumC.good_mul _ g (NumC.good_inv _ hv0), ?_⟩
  change X.field.complexEmbedding (X.interaction.table x y / X.interaction.table ⟨0, hm⟩ ⟨0, hm⟩)
    = _
  rw [map_div₀, NumC.val_mul, NumC.val_inv, div_eq_mul_inv]
  change EdgeProblem.entry (.ordinary X) x y = _ at e
  change EdgeProblem.entry (.ordinary X) ⟨0, hm⟩ ⟨0, hm⟩ = _ at e0
  exact congrArg₂ _ e (congrArg _ e0)

end SymPlGH.Decision.Run

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Assembly SymPlGH.Decision.Run
  SymPlGH.Structure SymPlGH.Paper.Choices SymPlGH.FiniteType SymPlGH.Decision
  SymPlGH.Paper.Stages SymPlGH.Paper.Magnitudes SymPlGH.Paper

/-! ### Bipartite blocks -/

section Sorted

variable {l r : ℕ} (b : SheetCode) (Fld : ExactFieldPresentation) (Bk : Fin l → Fin r → Fld.K)
  (hD : Denotes b (.sorted Fld Bk)) (inh : (EdgeProblem.sorted Fld Bk).Inhabited)
  (zf : (EdgeProblem.sorted Fld Bk).ZeroFree)

include hD inh zf in
/-- **The block algorithm returns the matrix of an execution, up to a scalar**: when the block
algorithm succeeds at the code of a bipartite block, the block it returns has a nonzero first
entry, and divided by that entry it is the matrix returned by an execution of the procedure on
the block, its rows and columns numbered. -/
theorem sorted_run_execution (c : SheetCode) (hrun : blockAlgorithm.run b = some c) :
    ∃ (l₀ r₀ : ℕ) (X : Fin l₀ → Fin r₀ → Fld.K) (hl₀ : 0 < l₀) (hr₀ : 0 < r₀),
      Denotes c (.sorted Fld X) ∧ X ⟨0, hl₀⟩ ⟨0, hr₀⟩ ≠ 0 ∧
      ∃ (E : Execution fun x y => qbarι (Fld.intoQbar (Bk x y)))
        (σ : ClassLabelling (TwinClass E.B) (TwinClass (transposeTable E.B))),
        E.result = some σ ∧
        ∃ (e : Fin l₀ ≃ {u : Σ x : Fin l, Fin (E.n (magnitude E.B x)) //
            (σ.left (twinClass E.B u.1)).1 = fun _ => false})
          (e' : Fin r₀ ≃ {v : Σ y : Fin r, Fin (E.n' (magnitude (transposeTable E.B) y)) //
            (σ.right (twinClass (transposeTable E.B) v.1)).1 = fun _ => false}),
          ∀ i j, E.returnedMatrix σ (e i) (e' j) =
            Fld.complexEmbedding (X i j) / Fld.complexEmbedding (X ⟨0, hl₀⟩ ⟨0, hr₀⟩) := by
  obtain ⟨B₁, hDM, zf1, sp1, pur⟩ := exists_sorted_purification b Fld Bk hD zf
  have pur' : IsPurification (fun x y => qbarι (Fld.intoQbar (Bk x y)))
      (EdgeProblem.sorted Fld B₁).entry := pur
  obtain ⟨hm1, hg, hk⟩ := Lift.sem_of_denotesM _ _ hDM inh zf1 sp1
  set d := (Spec.out b (Spec.choice.run b), Spec.moduli b (Spec.choice.run b))
  rw [blockAlgorithm_run_eq] at hrun
  cases hb : Lift.m1B d with
  | false =>
    have hl : Lift.runLift d = none := by simp [Lift.runLift, hb]
    rw [hl] at hrun
    cases hrun
  | true =>
  have pass1 : M1Pass (EdgeProblem.sorted Fld B₁).entry := hm1.1 hb
  have hpow := hk _ (Lift.kChoice_spec d hg)
  have hl' : Lift.runLift d = some (Lift.liftCode d (Lift.kChoice.run d)) := by
    simp [Lift.runLift, hb]
  rw [hl', Option.bind_some] at hrun
  obtain ⟨Lf, X₀, hDX, hlift, hXe⟩ :=
    Lift.sorted_step_lift Fld B₁ d.1 d.2 hDM inh zf1 sp1 pass1 _ hpow
  obtain ⟨g, hf, rfl, -⟩ := Sheet.run_eq_some hrun
  obtain ⟨l₀, r₀, X, hT, -, G, red, e, e', hm⟩ :=
    Sheet.sorted_sheet_step_matrix Fld X₀ _ g hDX hlift (Sheet.findShape_some hf).2
  let R : Run fun x y => qbarι (Fld.intoQbar (Bk x y)) :=
    ⟨(EdgeProblem.sorted Fld B₁).entry, pur', Lf⟩
  have hl : 0 < l := inh.1
  have hr : 0 < r := inh.2
  have hm0 : 0 < Lf.m := by
    obtain ⟨i, -⟩ := Lf.onto ⟨0, hl⟩
    exact Fin.pos i
  have hn0 : 0 < Lf.n := by
    obtain ⟨j, -⟩ := Lf.onto' ⟨0, hr⟩
    exact Fin.pos j
  obtain ⟨x₁, -, hx₁⟩ := G.left_onto (G.leftCore ⟨0, hm0⟩) fun _ => false
  obtain ⟨y₁, -, hy₁⟩ := G.right_onto (G.rightCore ⟨0, hn0⟩) fun _ => false
  have hl₀ : 0 < l₀ := Fin.pos (e.symm ⟨x₁, hx₁⟩)
  have hr₀ : 0 < r₀ := Fin.pos (e'.symm ⟨y₁, hy₁⟩)
  have hent : ∀ i j, Fld.complexEmbedding (X i j) =
      (EdgeProblem.sorted Fld X₀).entry (e i).1 (e' j).1 := fun i j =>
    congrFun (congrFun hm i) j
  have key : ∀ (D : Fin Lf.m → Fin Lf.n → ℂ), D = Lf.table → ∀ G : GridPresentation D,
      G.Reduced → ∀ (i₀ : {i // G.leftWord i = fun _ => false})
        (j₀ : {j // G.rightWord j = fun _ => false}),
      ∃ (E : Execution fun x y => qbarι (Fld.intoQbar (Bk x y)))
        (σ : ClassLabelling (TwinClass E.B) (TwinClass (transposeTable E.B))),
        E.result = some σ ∧
        ∃ (e : {i // G.leftWord i = fun _ => false} ≃
            {u : Σ x : Fin l, Fin (E.n (magnitude E.B x)) //
              (σ.left (twinClass E.B u.1)).1 = fun _ => false})
          (e' : {j // G.rightWord j = fun _ => false} ≃
            {v : Σ y : Fin r, Fin (E.n' (magnitude (transposeTable E.B) y)) //
              (σ.right (twinClass (transposeTable E.B) v.1)).1 = fun _ => false}),
          ∀ i j, E.returnedMatrix σ (e i) (e' j) = D i j / D i₀ j₀ := by
    intro D hD
    subst hD
    intro G red i₀ j₀
    obtain ⟨E, σ, -, hres, e, e', he⟩ := exists_execution_of_run R pass1 hl hr G red i₀ j₀
    exact ⟨E, σ, hres, e, e', he⟩
  obtain ⟨E, σ, hres, e₂, e₂', he⟩ := key _ hXe G red (e ⟨0, hl₀⟩) (e' ⟨0, hr₀⟩)
  have hX0 : X ⟨0, hl₀⟩ ⟨0, hr₀⟩ ≠ 0 := by
    intro h0
    have h1 := hent ⟨0, hl₀⟩ ⟨0, hr₀⟩
    rw [h0, map_zero] at h1
    have h2 := h1.trans (congrFun (congrFun hXe (e ⟨0, hl₀⟩).1) (e' ⟨0, hr₀⟩).1)
    change (0 : ℂ) = (EdgeProblem.sorted Fld B₁).entry _ _ * (Lf.t _ : ℂ) * (Lf.t' _ : ℂ) at h2
    exact mul_ne_zero (mul_ne_zero (zf1 _ _) (by exact_mod_cast (Lf.t_pos _).ne'))
      (by exact_mod_cast (Lf.t'_pos _).ne') h2.symm
  refine ⟨l₀, r₀, X, hl₀, hr₀, hT, hX0, E, σ, hres, e.trans e₂, e'.trans e₂', fun i j => ?_⟩
  refine (he (e i) (e' j)).trans ?_
  rw [hent, hent]

end Sorted

/-! ### Nonbipartite blocks -/

section Ordinary

variable {q : ℕ} (b : SheetCode) (Q : Presentation q) (hD : Denotes b (.ordinary Q))
  (inh : (EdgeProblem.ordinary Q).Inhabited) (zf : (EdgeProblem.ordinary Q).ZeroFree)

include hD inh zf in
/-- **The block algorithm returns the matrix of an execution, up to a scalar**, nonbipartite
blocks: when the block algorithm succeeds at the code of a nonbipartite block, the presentation it
returns has a nonzero first entry, and divided by that entry its matrix is the matrix returned by
an execution of the procedure on the block, its colours numbered. -/
theorem ordinary_run_execution (c : SheetCode) (hrun : blockAlgorithm.run b = some c) :
    ∃ (m : ℕ) (X : Presentation m) (hm : 0 < m), Denotes c (.ordinary X) ∧
      X.interaction.table ⟨0, hm⟩ ⟨0, hm⟩ ≠ 0 ∧
      ∃ (E : SymmetricExecution fun x y => qbarι (Q.denotation.table x y))
        (σ : SymLabelling (TwinClass E.B)), E.result = some σ ∧
        ∃ e : Fin m ≃ {u : Σ x : Fin q, Fin (E.n (magnitude E.B x)) //
            (σ.both.left (twinClass E.B u.1)).1 = fun _ => false},
          ∀ i j, E.returnedMatrix σ (e i) (e j) =
            X.field.complexEmbedding (X.interaction.table i j) /
              X.field.complexEmbedding (X.interaction.table ⟨0, hm⟩ ⟨0, hm⟩) := by
  obtain ⟨Q₁, hDM, zf1, sp1, pur⟩ := exists_ordinary_purification b Q hD zf
  have pur' : IsPurification (fun x y => qbarι (Q.denotation.table x y))
      (EdgeProblem.ordinary Q₁).entry := pur
  obtain ⟨hm1, hg, hk⟩ := Lift.sem_of_denotesM _ _ hDM inh zf1 sp1
  set d := (Spec.out b (Spec.choice.run b), Spec.moduli b (Spec.choice.run b))
  rw [blockAlgorithm_run_eq] at hrun
  cases hb : Lift.m1B d with
  | false =>
    have hl : Lift.runLift d = none := by simp [Lift.runLift, hb]
    rw [hl] at hrun
    cases hrun
  | true =>
  have pass1 : M1Pass (EdgeProblem.ordinary Q₁).entry := hm1.1 hb
  have hpow := hk _ (Lift.kChoice_spec d hg)
  have hl' : Lift.runLift d = some (Lift.liftCode d (Lift.kChoice.run d)) := by
    simp [Lift.runLift, hb]
  rw [hl', Option.bind_some] at hrun
  obtain ⟨Lf, X₀, hDX, hlift, hXe⟩ :=
    Lift.ordinary_step_lift Q₁ d.1 d.2 hDM inh zf1 sp1 pass1 _ hpow
  obtain ⟨g, hf, rfl, -⟩ := Sheet.run_eq_some hrun
  obtain ⟨m, X, hXf, hT, -, G, ord, red, e, hm⟩ :=
    Sheet.ordinary_sheet_step_matrix X₀ _ g hDX hlift (Sheet.findShape_some hf).2
  let R : OrdinaryRun fun x y => qbarι (Q.denotation.table x y) :=
    ⟨(EdgeProblem.ordinary Q₁).entry, pur', Lf⟩
  have hq : 0 < q := inh.1
  have hA : ∀ x y, qbarι (Q.denotation.table x y) ≠ 0 := fun x y => zf x y
  have hs : ∀ x y, qbarι (Q.denotation.table x y) = qbarι (Q.denotation.table y x) :=
    fun x y => by rw [Q.denotation.symmetric]
  have hm0 : 0 < Lf.m := by
    obtain ⟨i, -⟩ := Lf.onto ⟨0, hq⟩
    exact Fin.pos i
  obtain ⟨x₁, -, hx₁⟩ := G.left_onto (G.leftCore ⟨0, hm0⟩) fun _ => false
  have hpos : 0 < m := Fin.pos (e.symm ⟨x₁, hx₁⟩)
  have hent : ∀ i j, X.field.complexEmbedding (X.interaction.table i j) =
      (EdgeProblem.ordinary X₀).entry (e i).1 (e j).1 := fun i j =>
    congrFun (congrFun hm i) j
  have key : ∀ (D : Fin Lf.m → Fin Lf.m → ℂ), D = Lf.table → ∀ G : GridPresentation D,
      G.IsOrdinary → G.Reduced → ∀ (i₀ : {i // G.leftWord i = fun _ => false}),
      ∃ (E : SymmetricExecution fun x y => qbarι (Q.denotation.table x y))
        (σ : SymLabelling (TwinClass E.B)), E.result = some σ ∧
        ∃ e : {i // G.leftWord i = fun _ => false} ≃
            {u : Σ x : Fin q, Fin (E.n (magnitude E.B x)) //
              (σ.both.left (twinClass E.B u.1)).1 = fun _ => false},
          ∀ i j, E.returnedMatrix σ (e i) (e j) = D i j / D i₀ i₀ := by
    intro D hD
    subst hD
    intro G ord red i₀
    obtain ⟨E, σ, -, hres, e, he⟩ :=
      exists_symmetricExecution_of_run R pass1 hq G ord red hA hs i₀
    exact ⟨E, σ, hres, e, he⟩
  obtain ⟨E, σ, hres, e₂, he⟩ := key _ hXe G ord red (e ⟨0, hpos⟩)
  have hX0 : X.interaction.table ⟨0, hpos⟩ ⟨0, hpos⟩ ≠ 0 := by
    intro h0
    have h1 := hent ⟨0, hpos⟩ ⟨0, hpos⟩
    rw [h0, map_zero] at h1
    have h2 := h1.trans (congrFun (congrFun hXe (e ⟨0, hpos⟩).1) (e ⟨0, hpos⟩).1)
    change (0 : ℂ) = (EdgeProblem.ordinary Q₁).entry _ _ * (Lf.t _ : ℂ) * (Lf.t _ : ℂ) at h2
    exact mul_ne_zero (mul_ne_zero (zf1 _ _) (by exact_mod_cast (Lf.t_pos _).ne'))
      (by exact_mod_cast (Lf.t_pos _).ne') h2.symm
  refine ⟨m, X, hpos, hT, hX0, E, σ, hres, e.trans e₂, fun i j => ?_⟩
  refine (he (e i) (e j)).trans ?_
  rw [hent, hent]

end Ordinary

/-! ### Theorem 40.1 -/

/-- The computable execution: the block algorithm, its value divided by its first entry. -/
noncomputable def computableExecution (b : SheetCode) : Option SheetCode :=
  (blockAlgorithm.run b).map divideByFirst

theorem computableExecution_computable : Computable computableExecution :=
  blockAlgorithm.computable.option_map (divideByFirst_computable.comp Computable.snd).to₂

/-- **Theorem 40.1: the normal form of a block is computable.** Every execution of the procedure
of Section 40, at a bipartite or a nonbipartite block `A` (of algebraic numbers, read in `ℂ`),
rejects exactly when `A` has no normal form; when it returns a matrix, that matrix, read over the
algebraic numbers, is a twinned Hadamard matrix and a Hadamard part of a normal form of `A`. Some
execution is a computable function of a code of `A` (`computableExecution`), whose value, when it
does not reject, is a code of the matrix returned, its rows and columns numbered. -/
theorem theorem_40_1_executions :
    (∀ {l r : ℕ} {A : Fin l → Fin r → Qbar}, 0 < l → 0 < r → (∀ x y, A x y ≠ 0) →
      ∀ E : Execution (fun x y => qbarι (A x y)), (E.Rejects ↔ ¬ HasBipartiteNormalForm A) ∧
        ∀ σ, E.result = some σ → ∃ D : Matrix _ _ Qbar, D.map qbarι = E.returnedMatrix σ ∧
          SymPlGH.Classification.IsTwinnedHadamardBlock D ∧
          ∃ F : BipartiteNormalForm A, F.IsHadamardPartOf D) ∧
    (∀ {q : ℕ} {A : Fin q → Fin q → Qbar}, 0 < q → (∀ x y, A x y ≠ 0) → (∀ x y, A x y = A y x) →
      ∀ E : SymmetricExecution (fun x y => qbarι (A x y)), (E.Rejects ↔ ¬ HasNormalForm A) ∧
        ∀ σ, E.result = some σ → ∃ D : Matrix _ _ Qbar, D.map qbarι = E.returnedMatrix σ ∧
          SymPlGH.Classification.IsTwinnedHadamard D ∧ ∃ F : NormalForm A, F.IsHadamardPartOf D) ∧
    ∃ f : SheetCode → Option SheetCode, Computable f ∧
      (∀ {q : ℕ} (b : SheetCode) (Q : Presentation q), Denotes b (.ordinary Q) →
        (EdgeProblem.ordinary Q).Inhabited → (EdgeProblem.ordinary Q).ZeroFree →
        ∃ E : SymmetricExecution (fun x y => qbarι (Q.denotation.table x y)),
          (f b = none ↔ E.Rejects) ∧ ∀ c, f b = some c → ∃ σ, E.result = some σ ∧
            ∃ (m : ℕ) (X : Presentation m), Denotes c (.ordinary X) ∧
              ∃ e : Fin m ≃ {u : Σ x : Fin q, Fin (E.n (magnitude E.B x)) //
                  (σ.both.left (twinClass E.B u.1)).1 = fun _ => false},
                ∀ i j, X.field.complexEmbedding (X.interaction.table i j) =
                  E.returnedMatrix σ (e i) (e j)) ∧
      (∀ {l r : ℕ} (b : SheetCode) (Fld : ExactFieldPresentation) (Bk : Fin l → Fin r → Fld.K),
        Denotes b (.sorted Fld Bk) → (EdgeProblem.sorted Fld Bk).Inhabited →
        (EdgeProblem.sorted Fld Bk).ZeroFree →
        ∃ E : Execution (fun x y => qbarι (Fld.intoQbar (Bk x y))),
          (f b = none ↔ E.Rejects) ∧ ∀ c, f b = some c → ∃ σ, E.result = some σ ∧
            ∃ (l₀ r₀ : ℕ) (X : Fin l₀ → Fin r₀ → Fld.K), Denotes c (.sorted Fld X) ∧
              ∃ (e : Fin l₀ ≃ {u : Σ x : Fin l, Fin (E.n (magnitude E.B x)) //
                  (σ.left (twinClass E.B u.1)).1 = fun _ => false})
                (e' : Fin r₀ ≃ {v : Σ y : Fin r, Fin (E.n' (magnitude (transposeTable E.B) y)) //
                  (σ.right (twinClass (transposeTable E.B) v.1)).1 = fun _ => false}),
                ∀ i j, Fld.complexEmbedding (X i j) = E.returnedMatrix σ (e i) (e' j)) := by
  refine ⟨fun hl hr hA E => ⟨E.rejects_iff_qbar hl hr hA,
      fun σ hσ => E.returned_isHadamardPart hl hr hA hσ⟩,
    fun hq hA symm E => ⟨E.rejects_iff_qbar hq hA symm,
      fun σ hσ => E.returned_isHadamardPart hq hA symm hσ⟩,
    computableExecution, computableExecution_computable, ?_, ?_⟩
  · intro q b Q hD inh zf
    have hA : ∀ x y, Q.denotation.table x y ≠ 0 := denotation_ne_zero Q zf
    cases hrun : blockAlgorithm.run b with
    | none =>
      obtain ⟨E⟩ := nonempty_symmetricExecution_qbar hA Q.denotation.symmetric
      refine ⟨E, ⟨fun _ => (E.rejects_iff_qbar inh.1 hA Q.denotation.symmetric).2
        ((ordinary_run_eq_none_iff b Q hD inh zf).1 hrun), fun _ => by
          simp [computableExecution, hrun]⟩, fun c hc => ?_⟩
      simp [computableExecution, hrun] at hc
    | some c₀ =>
      obtain ⟨m, X, hm, hT, hX0, E, σ, hres, e, he⟩ := ordinary_run_execution b Q hD inh zf c₀ hrun
      refine ⟨E, ⟨fun h => by simp [computableExecution, hrun] at h, fun h => by
        rw [SymmetricExecution.Rejects, hres] at h; cases h⟩, fun c hc => ?_⟩
      have hc' : c = divideByFirst c₀ := by
        simp only [computableExecution, hrun, Option.map_some, Option.some.injEq] at hc
        exact hc.symm
      subst hc'
      refine ⟨σ, hres, m, X.divideByFirst hm, denotes_divideByFirst_ordinary hT hm hX0, e,
        fun i j => ?_⟩
      rw [he]
      exact map_div₀ _ _ _
  · intro l r b Fld Bk hD inh zf
    have hA : ∀ x y, Fld.intoQbar (Bk x y) ≠ 0 := block_ne_zero Fld Bk zf
    cases hrun : blockAlgorithm.run b with
    | none =>
      obtain ⟨E⟩ := nonempty_execution_qbar hA
      refine ⟨E, ⟨fun _ => (E.rejects_iff_qbar inh.1 inh.2 hA).2
        ((sorted_run_eq_none_iff b Fld Bk hD inh zf).1 hrun), fun _ => by
          simp [computableExecution, hrun]⟩, fun c hc => ?_⟩
      simp [computableExecution, hrun] at hc
    | some c₀ =>
      obtain ⟨l₀, r₀, X, hl₀, hr₀, hT, hX0, E, σ, hres, e, e', he⟩ :=
        sorted_run_execution b Fld Bk hD inh zf c₀ hrun
      refine ⟨E, ⟨fun h => by simp [computableExecution, hrun] at h, fun h => by
        rw [Execution.Rejects, hres] at h; cases h⟩, fun c hc => ?_⟩
      have hc' : c = divideByFirst c₀ := by
        simp only [computableExecution, hrun, Option.map_some, Option.some.injEq] at hc
        exact hc.symm
      subst hc'
      refine ⟨σ, hres, l₀, r₀, fun x y => X x y / X ⟨0, hl₀⟩ ⟨0, hr₀⟩,
        denotes_divideByFirst_sorted hT hl₀ hr₀ hX0, e, e', fun i j => ?_⟩
      rw [he]
      exact map_div₀ _ _ _

end SymPlGH.Paper
