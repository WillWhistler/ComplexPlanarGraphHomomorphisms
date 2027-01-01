module

public import SymPlGH.Paper.AutomorphismStructural

/-!
# The block algorithm and the runs of the structural reduction

At the code of a zero-free block the block algorithm computes a run of the structural reduction: a
purification of the block (`Spec.out_step_ordinary`, `Spec.out_step_sorted`), a lift of it at an
admissible power (`Lift.ordinary_step_lift`, `Lift.sorted_step_lift`) and the search for a reduced
presentation of the lift (`Sheet.ordinary_sheet_step_form`, `Sheet.sorted_sheet_step_form`).

`RunFacts` collects what is known about runs: a run passes exactly at a block with a normal form,
every purification of a block in normal form passes the class tests, and the sheets of a reduced
presentation of the lift have finite raw type exactly when the block has a normal form whose
Hadamard part has finite type. From these facts:

* the algorithm rejects a block exactly when the block has no normal form
  (`RunFacts.ordinary_run_eq_none_iff`, `RunFacts.sorted_run_eq_none_iff`);
* when it succeeds, the sheet it returns has finite raw type exactly when the block has a normal
  form whose Hadamard part has finite type (`RunFacts.ordinary_run_sheet`,
  `RunFacts.sorted_run_sheet`);
* hence the two parts of the structural theorem hold (`RunFacts.structuralRejection`,
  `RunFacts.structuralSheet`), and the decider of `AutomorphismDecide` answers the criterion of
  Theorem A (`RunFacts.exists_criterionTest`).

`AutomorphismUnconditional` proves `RunFacts`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Assembly SymPlGH.Decision.Run
  SymPlGH.Structure SymPlGH.Paper.Choices SymPlGH.FiniteType SymPlGH.Decision
open SymPlGH.Paper (NormalForm HasNormalForm HasFiniteTypeNormalForm)

/-- The facts about runs of the structural reduction that the block algorithm needs: a run passes
exactly at a block with a normal form, every purification of a block in normal form passes the class
tests, and the sheets of a reduced presentation of the lift have finite raw type exactly when the
block has a normal form whose Hadamard part has finite type; for symmetric and for rectangular
blocks. -/
structure RunFacts : Prop where
  passes_iff {q : ℕ} {A : Fin q → Fin q → Qbar} (hq : 0 < q) (hA : ∀ x y, A x y ≠ 0)
    (symm : ∀ x y, A x y = A y x)
    (R : OrdinaryRun fun x y => SymPlGH.Bridge.qbarComplexEmbedding (A x y)) :
    R.Passes ↔ HasNormalForm A
  m1Pass {q : ℕ} {A : Fin q → Fin q → Qbar} (F : NormalForm A) {B : Fin q → Fin q → ℂ}
    (h : IsPurification (fun x y => SymPlGH.Bridge.qbarComplexEmbedding (A x y)) B) : M1Pass B
  frt {q : ℕ} {A : Fin q → Fin q → Qbar} (hq : 0 < q) (hA : ∀ x y, A x y ≠ 0)
    (symm : ∀ x y, A x y = A y x)
    (R : OrdinaryRun fun x y => SymPlGH.Bridge.qbarComplexEmbedding (A x y)) (pass : M1Pass R.B)
    (G : GridPresentation R.lift.table) (ord : G.IsOrdinary) (red : G.Reduced) (w : G.Axis → Bool) :
    OrdinaryFRT (G.ordinarySheet w) ↔ HasFiniteTypeNormalForm A
  passes_iffB {l r : ℕ} {A : Fin l → Fin r → Qbar} (hl : 0 < l) (hr : 0 < r) (hA : ∀ x y, A x y ≠ 0)
    (R : Run fun x y => SymPlGH.Bridge.qbarComplexEmbedding (A x y)) :
    R.Passes ↔ SymPlGH.Paper.HasBipartiteNormalForm A
  m1PassB {l r : ℕ} {A : Fin l → Fin r → Qbar} (F : SymPlGH.Paper.BipartiteNormalForm A)
    {B : Fin l → Fin r → ℂ}
    (h : IsPurification (fun x y => SymPlGH.Bridge.qbarComplexEmbedding (A x y)) B) : M1Pass B
  frtB {l r : ℕ} {A : Fin l → Fin r → Qbar} (hl : 0 < l) (hr : 0 < r) (hA : ∀ x y, A x y ≠ 0)
    (R : Run fun x y => SymPlGH.Bridge.qbarComplexEmbedding (A x y)) (pass : M1Pass R.B)
    (G : GridPresentation R.lift.table) (red : G.Reduced) (s u : G.Axis → Bool) :
    SortedFRT (G.sheet s u) ↔ SymPlGH.Paper.HasFiniteTypeBipartiteNormalForm A

/-- The block algorithm is the specialization, then the lift, then the sheet. -/
theorem blockAlgorithm_run_eq (b : SheetCode) :
    blockAlgorithm.run b =
      (Lift.runLift (Spec.out b (Spec.choice.run b), Spec.moduli b (Spec.choice.run b))).bind
        Sheet.run := rfl

section Ordinary

variable {q : ℕ} (b : SheetCode) (Q : Presentation q) (hD : Denotes b (.ordinary Q))
  (inh : (EdgeProblem.ordinary Q).Inhabited) (zf : (EdgeProblem.ordinary Q).ZeroFree)

theorem denotation_ne_zero (zf : (EdgeProblem.ordinary Q).ZeroFree) (x y : Fin q) :
    Q.denotation.table x y ≠ 0 := by
  intro h
  apply zf x y
  show SymPlGH.Bridge.qbarComplexEmbedding (Q.denotation.table x y) = 0
  rw [h, map_zero]

include hD inh zf

omit inh in
/-- The run computed at an ordinary block: its purification, the code of the purification with its
moduli, and the facts the lift stage reads. -/
theorem exists_ordinary_purification :
    ∃ Q₁ : Presentation q,
      DenotesM (Spec.out b (Spec.choice.run b), Spec.moduli b (Spec.choice.run b)) (.ordinary Q₁) ∧
      (EdgeProblem.ordinary Q₁).ZeroFree ∧ (EdgeProblem.ordinary Q₁).Specialized ∧
      IsPurification (EdgeProblem.ordinary Q).entry (EdgeProblem.ordinary Q₁).entry := by
  have hv := Spec.choice_spec b (Spec.adm_of_denotes b _ hD zf)
  obtain ⟨Q₁, hD1, zf1, sp1, pur⟩ := Spec.out_step_ordinary b Q hD zf _ hv
  exact ⟨Q₁, ⟨hD1, Spec.moduli_step b _ hD zf _ hv _ hD1 rfl rfl⟩, zf1, sp1, pur⟩

/-- **The block algorithm rejects an ordinary block only if it has no normal form.** -/
theorem RunFacts.not_hasNormalForm_of_run_eq_none (H : RunFacts)
    (hrun : blockAlgorithm.run b = none) :
    ¬ HasNormalForm Q.denotation.table := by
  rintro ⟨F⟩
  obtain ⟨Q₁, hDM, zf1, sp1, pur⟩ := exists_ordinary_purification b Q hD zf
  have pur' : IsPurification (fun x y => SymPlGH.Bridge.qbarComplexEmbedding
    (Q.denotation.table x y))
      (EdgeProblem.ordinary Q₁).entry := pur
  have pass1 : M1Pass (EdgeProblem.ordinary Q₁).entry := H.m1Pass F pur'
  obtain ⟨hm1, hg, hk⟩ := Lift.sem_of_denotesM _ _ hDM inh zf1 sp1
  have hb := hm1.2 pass1
  set d := (Spec.out b (Spec.choice.run b), Spec.moduli b (Spec.choice.run b))
  have hpow := hk _ (Lift.kChoice_spec d hg)
  rw [blockAlgorithm_run_eq] at hrun
  have hl : Lift.runLift d = some (Lift.liftCode d (Lift.kChoice.run d)) := by
    simp [Lift.runLift, hb]
  rw [hl, Option.bind_some] at hrun
  obtain ⟨Lf, X, hDX, hlift, hXe⟩ :=
    Lift.ordinary_step_lift Q₁ d.1 d.2 hDM inh zf1 sp1 pass1 _ hpow
  have hnot := Sheet.not_m2Pass_of_run_none hDX hlift hrun
  let R : OrdinaryRun fun x y => SymPlGH.Bridge.qbarComplexEmbedding (Q.denotation.table x y) :=
    ⟨(EdgeProblem.ordinary Q₁).entry, pur', Lf⟩
  have hpass := (H.passes_iff inh.1 (denotation_ne_zero Q zf)
    Q.denotation.symmetric R).2 ⟨F⟩
  obtain ⟨-, G, ord, red⟩ := hpass
  have key : ∀ (D : Fin Lf.m → Fin Lf.m → ℂ), D = Lf.table →
      ∃ G : GridPresentation D, G.IsOrdinary ∧ G.Reduced := by
    intro D hD
    subst hD
    exact ⟨G, ord, red⟩
  exact hnot (key _ hXe)

/-- **When the block algorithm succeeds at an ordinary block**, the code it returns denotes a sheet
whose finite raw type is the existence of a normal form whose Hadamard part has finite type. -/
theorem RunFacts.ordinary_run_sheet (H : RunFacts) (c : SheetCode)
    (hrun : blockAlgorithm.run b = some c) :
    ∃ T : EdgeProblem, Denotes c T ∧ T.IsSheet ∧
      (T.FRT ↔ HasFiniteTypeNormalForm Q.denotation.table) := by
  obtain ⟨Q₁, hDM, zf1, sp1, pur⟩ := exists_ordinary_purification b Q hD zf
  have pur' : IsPurification (fun x y => SymPlGH.Bridge.qbarComplexEmbedding
    (Q.denotation.table x y))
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
  have hl : Lift.runLift d = some (Lift.liftCode d (Lift.kChoice.run d)) := by
    simp [Lift.runLift, hb]
  rw [hl, Option.bind_some] at hrun
  obtain ⟨Lf, X, hDX, hlift, hXe⟩ :=
    Lift.ordinary_step_lift Q₁ d.1 d.2 hDM inh zf1 sp1 pass1 _ hpow
  obtain ⟨g, hf, rfl, -⟩ := Sheet.run_eq_some hrun
  obtain ⟨T, hT, hsheet, G, ord, red, hfrt⟩ :=
    Sheet.ordinary_sheet_step_form X _ g hDX hlift (Sheet.findShape_some hf).2
  let R : OrdinaryRun fun x y => SymPlGH.Bridge.qbarComplexEmbedding (Q.denotation.table x y) :=
    ⟨(EdgeProblem.ordinary Q₁).entry, pur', Lf⟩
  have key : ∀ (D : Fin Lf.m → Fin Lf.m → ℂ), D = Lf.table → ∀ G : GridPresentation D,
      G.IsOrdinary → G.Reduced →
        (OrdinaryFRT (G.ordinarySheet fun _ => false) ↔
          HasFiniteTypeNormalForm Q.denotation.table) := by
    intro D hD
    subst hD
    intro G ord red
    exact H.frt inh.1
      (denotation_ne_zero Q zf) Q.denotation.symmetric R pass1 G ord red _
  exact ⟨T, hT, hsheet, hfrt.trans (key _ hXe G ord red)⟩

/-- **The block algorithm rejects an ordinary block exactly when the block has no normal form.** -/
theorem RunFacts.ordinary_run_eq_none_iff (H : RunFacts) :
    blockAlgorithm.run b = none ↔ ¬ HasNormalForm Q.denotation.table := by
  refine ⟨H.not_hasNormalForm_of_run_eq_none b Q hD inh zf, fun h => ?_⟩
  by_contra hne
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hne
  apply h
  obtain ⟨Q₁, hDM, zf1, sp1, pur⟩ := exists_ordinary_purification b Q hD zf
  have pur' : IsPurification (fun x y => SymPlGH.Bridge.qbarComplexEmbedding
    (Q.denotation.table x y))
      (EdgeProblem.ordinary Q₁).entry := pur
  obtain ⟨hm1, hg, hk⟩ := Lift.sem_of_denotesM _ _ hDM inh zf1 sp1
  set d := (Spec.out b (Spec.choice.run b), Spec.moduli b (Spec.choice.run b))
  rw [blockAlgorithm_run_eq] at hc
  cases hb : Lift.m1B d with
  | false =>
    have hl : Lift.runLift d = none := by simp [Lift.runLift, hb]
    rw [hl] at hc
    cases hc
  | true =>
  have pass1 : M1Pass (EdgeProblem.ordinary Q₁).entry := hm1.1 hb
  have hpow := hk _ (Lift.kChoice_spec d hg)
  have hl : Lift.runLift d = some (Lift.liftCode d (Lift.kChoice.run d)) := by
    simp [Lift.runLift, hb]
  rw [hl, Option.bind_some] at hc
  obtain ⟨Lf, X, hDX, hlift, hXe⟩ :=
    Lift.ordinary_step_lift Q₁ d.1 d.2 hDM inh zf1 sp1 pass1 _ hpow
  obtain ⟨g, hf, rfl, -⟩ := Sheet.run_eq_some hc
  obtain ⟨T, -, -, G, ord, red, -⟩ :=
    Sheet.ordinary_sheet_step_form X _ g hDX hlift (Sheet.findShape_some hf).2
  let R : OrdinaryRun fun x y => SymPlGH.Bridge.qbarComplexEmbedding (Q.denotation.table x y) :=
    ⟨(EdgeProblem.ordinary Q₁).entry, pur', Lf⟩
  have key : ∀ (D : Fin Lf.m → Fin Lf.m → ℂ), D = Lf.table → ∀ G : GridPresentation D,
      G.IsOrdinary → G.Reduced → R.Passes := by
    intro D hD
    subst hD
    intro G ord red
    exact ⟨pass1, G, ord, red⟩
  exact (H.passes_iff inh.1 (denotation_ne_zero Q zf)
    Q.denotation.symmetric R).1 (key _ hXe G ord red)

end Ordinary

section Sorted

variable {l r : ℕ} (b : SheetCode) (Fld : ExactFieldPresentation) (Bk : Fin l → Fin r → Fld.K)
  (hD : Denotes b (.sorted Fld Bk)) (inh : (EdgeProblem.sorted Fld Bk).Inhabited)
  (zf : (EdgeProblem.sorted Fld Bk).ZeroFree)

theorem block_ne_zero (zf : (EdgeProblem.sorted Fld Bk).ZeroFree) (x : Fin l) (y : Fin r) :
    Fld.intoQbar (Bk x y) ≠ 0 := by
  intro h
  apply zf x y
  show SymPlGH.Bridge.qbarComplexEmbedding (Fld.intoQbar (Bk x y)) = 0
  rw [h, map_zero]

include hD inh zf

omit inh in
/-- The run computed at a rectangular block. -/
theorem exists_sorted_purification :
    ∃ B₁ : Fin l → Fin r → Fld.K,
      DenotesM (Spec.out b (Spec.choice.run b), Spec.moduli b (Spec.choice.run b))
        (.sorted Fld B₁) ∧
      (EdgeProblem.sorted Fld B₁).ZeroFree ∧ (EdgeProblem.sorted Fld B₁).Specialized ∧
      IsPurification (EdgeProblem.sorted Fld Bk).entry (EdgeProblem.sorted Fld B₁).entry := by
  have hv := Spec.choice_spec b (Spec.adm_of_denotes b _ hD zf)
  obtain ⟨B₁, hD1, zf1, sp1, pur⟩ := Spec.out_step_sorted b Fld Bk hD zf _ hv
  exact ⟨B₁, ⟨hD1, Spec.moduli_step b _ hD zf _ hv _ hD1 rfl rfl⟩, zf1, sp1, pur⟩

/-- **The block algorithm rejects a rectangular block only if it has no bipartite normal form.** -/
theorem RunFacts.not_hasBipartiteNormalForm_of_run_eq_none (H : RunFacts)
    (hrun : blockAlgorithm.run b = none) :
    ¬ SymPlGH.Paper.HasBipartiteNormalForm fun x y => Fld.intoQbar (Bk x y) := by
  rintro ⟨F⟩
  obtain ⟨B₁, hDM, zf1, sp1, pur⟩ := exists_sorted_purification b Fld Bk hD zf
  have pur' : IsPurification (fun x y => SymPlGH.Bridge.qbarComplexEmbedding
    (Fld.intoQbar (Bk x y)))
      (EdgeProblem.sorted Fld B₁).entry := pur
  have pass1 : M1Pass (EdgeProblem.sorted Fld B₁).entry := H.m1PassB F pur'
  obtain ⟨hm1, hg, hk⟩ := Lift.sem_of_denotesM _ _ hDM inh zf1 sp1
  have hb := hm1.2 pass1
  set d := (Spec.out b (Spec.choice.run b), Spec.moduli b (Spec.choice.run b))
  have hpow := hk _ (Lift.kChoice_spec d hg)
  rw [blockAlgorithm_run_eq] at hrun
  have hl : Lift.runLift d = some (Lift.liftCode d (Lift.kChoice.run d)) := by
    simp [Lift.runLift, hb]
  rw [hl, Option.bind_some] at hrun
  obtain ⟨Lf, X, hDX, hlift, hXe⟩ :=
    Lift.sorted_step_lift Fld B₁ d.1 d.2 hDM inh zf1 sp1 pass1 _ hpow
  have hnot := Sheet.not_m2Pass_of_run_none hDX hlift hrun
  let R : Run fun x y => SymPlGH.Bridge.qbarComplexEmbedding (Fld.intoQbar (Bk x y)) :=
    ⟨(EdgeProblem.sorted Fld B₁).entry, pur', Lf⟩
  have hpass := (H.passes_iffB inh.1 inh.2
    (block_ne_zero Fld Bk zf) R).2 ⟨F⟩
  obtain ⟨-, G, red⟩ := hpass
  have key : ∀ (D : Fin Lf.m → Fin Lf.n → ℂ), D = Lf.table →
      ∃ G : GridPresentation D, True ∧ G.Reduced := by
    intro D hD
    subst hD
    exact ⟨G, trivial, red⟩
  exact hnot (key _ hXe)

/-- **When the block algorithm succeeds at a rectangular block**, the sheet it returns has finite
raw type exactly when the block has a bipartite normal form whose Hadamard part has finite type. -/
theorem RunFacts.sorted_run_sheet (H : RunFacts) (c : SheetCode)
    (hrun : blockAlgorithm.run b = some c) :
    ∃ T : EdgeProblem, Denotes c T ∧ T.IsSheet ∧
      (T.FRT ↔ SymPlGH.Paper.HasFiniteTypeBipartiteNormalForm fun x y =>
        Fld.intoQbar (Bk x y)) := by
  obtain ⟨B₁, hDM, zf1, sp1, pur⟩ := exists_sorted_purification b Fld Bk hD zf
  have pur' : IsPurification (fun x y => SymPlGH.Bridge.qbarComplexEmbedding
    (Fld.intoQbar (Bk x y)))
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
  have hl : Lift.runLift d = some (Lift.liftCode d (Lift.kChoice.run d)) := by
    simp [Lift.runLift, hb]
  rw [hl, Option.bind_some] at hrun
  obtain ⟨Lf, X, hDX, hlift, hXe⟩ :=
    Lift.sorted_step_lift Fld B₁ d.1 d.2 hDM inh zf1 sp1 pass1 _ hpow
  obtain ⟨g, hf, rfl, -⟩ := Sheet.run_eq_some hrun
  obtain ⟨T, hT, hsheet, G, red, hfrt⟩ :=
    Sheet.sorted_sheet_step_form Fld X _ g hDX hlift (Sheet.findShape_some hf).2
  let R : Run fun x y => SymPlGH.Bridge.qbarComplexEmbedding (Fld.intoQbar (Bk x y)) :=
    ⟨(EdgeProblem.sorted Fld B₁).entry, pur', Lf⟩
  have key : ∀ (D : Fin Lf.m → Fin Lf.n → ℂ), D = Lf.table → ∀ G : GridPresentation D,
      G.Reduced → (SortedFRT (G.sheet (fun _ => false) fun _ => false) ↔
        SymPlGH.Paper.HasFiniteTypeBipartiteNormalForm fun x y => Fld.intoQbar (Bk x y)) := by
    intro D hD
    subst hD
    intro G red
    exact H.frtB inh.1 inh.2
      (block_ne_zero Fld Bk zf) R pass1 G red _ _
  exact ⟨T, hT, hsheet, hfrt.trans (key _ hXe G red)⟩

/-- **The block algorithm rejects a rectangular block exactly when the block has no bipartite normal
form.** -/
theorem RunFacts.sorted_run_eq_none_iff (H : RunFacts) :
    blockAlgorithm.run b = none ↔
      ¬ SymPlGH.Paper.HasBipartiteNormalForm fun x y => Fld.intoQbar (Bk x y) := by
  refine ⟨H.not_hasBipartiteNormalForm_of_run_eq_none b Fld Bk hD inh zf, fun h => ?_⟩
  by_contra hne
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hne
  apply h
  obtain ⟨B₁, hDM, zf1, sp1, pur⟩ := exists_sorted_purification b Fld Bk hD zf
  have pur' : IsPurification (fun x y => SymPlGH.Bridge.qbarComplexEmbedding
    (Fld.intoQbar (Bk x y)))
      (EdgeProblem.sorted Fld B₁).entry := pur
  obtain ⟨hm1, hg, hk⟩ := Lift.sem_of_denotesM _ _ hDM inh zf1 sp1
  set d := (Spec.out b (Spec.choice.run b), Spec.moduli b (Spec.choice.run b))
  rw [blockAlgorithm_run_eq] at hc
  cases hb : Lift.m1B d with
  | false =>
    have hl : Lift.runLift d = none := by simp [Lift.runLift, hb]
    rw [hl] at hc
    cases hc
  | true =>
  have pass1 : M1Pass (EdgeProblem.sorted Fld B₁).entry := hm1.1 hb
  have hpow := hk _ (Lift.kChoice_spec d hg)
  have hl : Lift.runLift d = some (Lift.liftCode d (Lift.kChoice.run d)) := by
    simp [Lift.runLift, hb]
  rw [hl, Option.bind_some] at hc
  obtain ⟨Lf, X, hDX, hlift, hXe⟩ :=
    Lift.sorted_step_lift Fld B₁ d.1 d.2 hDM inh zf1 sp1 pass1 _ hpow
  obtain ⟨g, hf, rfl, -⟩ := Sheet.run_eq_some hc
  obtain ⟨T, -, -, G, red, -⟩ :=
    Sheet.sorted_sheet_step_form Fld X _ g hDX hlift (Sheet.findShape_some hf).2
  let R : Run fun x y => SymPlGH.Bridge.qbarComplexEmbedding (Fld.intoQbar (Bk x y)) :=
    ⟨(EdgeProblem.sorted Fld B₁).entry, pur', Lf⟩
  have key : ∀ (D : Fin Lf.m → Fin Lf.n → ℂ), D = Lf.table → ∀ G : GridPresentation D,
      G.Reduced → R.Passes := by
    intro D hD
    subst hD
    intro G red
    exact ⟨pass1, G, red⟩
  exact (H.passes_iffB inh.1 inh.2
    (block_ne_zero Fld Bk zf) R).1 (key _ hXe G red)

end Sorted

/-! ### The structural theorem and the decider -/

/-- **The structural theorem, rejections**, from the facts about runs. -/
theorem RunFacts.structuralRejection (H : RunFacts) : StructuralRejection := by
  intro b S hD inh zf hrun hform
  cases S with
  | ordinary Q =>
    obtain ⟨F, -⟩ := hform
    exact H.not_hasNormalForm_of_run_eq_none b Q hD inh zf hrun ⟨F⟩
  | sorted Fld Bk =>
    obtain ⟨F, -⟩ := hform
    exact H.not_hasBipartiteNormalForm_of_run_eq_none b Fld Bk hD inh zf hrun ⟨F⟩

/-- **The structural theorem, outputs**, from the facts about runs. -/
theorem RunFacts.structuralSheet (H : RunFacts) : StructuralSheet := by
  intro b S hD inh zf c hrun
  cases S with
  | ordinary Q => exact H.ordinary_run_sheet b Q hD inh zf c hrun
  | sorted Fld Bk => exact H.sorted_run_sheet b Fld Bk hD inh zf c hrun

/-- The decider of the criterion of Theorem A, from the facts about runs. -/
theorem RunFacts.exists_criterionTest (H : RunFacts) :
    ∃ test : MatrixCode → Bool, Computable test ∧
      ∀ (q : ℕ) (P : Presentation q), test (matrixCode P) = true ↔ SymPlGH.Paper.CriterionHolds P :=
  exists_criterionTest_of_structural H.structuralRejection H.structuralSheet

end SymPlGH.Paper
