module

public import SymPlGH.Paper.AutomorphismUnconditional
public import SymPlGH.Paper.CellAtZeroBipartite

@[expose] public section

attribute [local simp] Function.swap

/-!
# The block algorithm returns a Hadamard part of a normal form

Theorem 40.1. The procedure of Section 40 is a computable function on codes of blocks
(`blockAlgorithm`). At the code of a nonbipartite block `A` it rejects exactly when `A` has no
normal form; otherwise it returns the code of a presentation whose matrix is a twinned Hadamard
matrix and a Hadamard part of a normal form of `A`. At the code of a bipartite block the same holds
with bipartite normal forms and twinned Hadamard blocks (`theorem_40_1`).

The sheet stage returns the zero sheet of a reduced presentation of the lift, renumbered
(`Sheet.ordinary_sheet_step_matrix`, `Sheet.sorted_sheet_step_matrix`); that zero sheet is a
Hadamard part of the normal form of the run (`ordinaryZeroSheet_isHadamardPart`,
`sortedZeroSheet_isBlockHadamardPart`), and a Hadamard part over `ℂ` read back along the embedding of
the algebraic numbers is one over the algebraic numbers.
-/

noncomputable section

namespace SymPlGH.Decision.Run

open SymPlGH.Decision.RealTest SymPlGH.Decision.Arithmetic SymPlGH.Assembly SymPlGH.Structure
  SymPlGH.GHStatement PlanarCounting.Statement SymPlGH.Paper.Choices Matrix

namespace Sheet

open SymPlGH.Decision.Arithmetic SymPlGH.FiniteType

/-- **The sheet step in sorted mode, with the matrix returned**: the output denotes a block that
is a sheet, whose image under the complex embedding of the field is the zero sheet of a reduced
presentation of the lift, renumbered on both sides. -/
theorem sorted_sheet_step_matrix {l r : ℕ}
    (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K) (c : SheetCode) (g : Shape)
    (hD : Denotes c (.sorted F B)) (lifted : (EdgeProblem.sorted F B).Lifted)
    (hp : passB c g = true) :
    ∃ (l₀ r₀ : ℕ) (X : Fin l₀ → Fin r₀ → F.K), Denotes (zeroCode c g) (.sorted F X) ∧
      (EdgeProblem.sorted F X).IsSheet ∧
      ∃ G : GridPresentation (EdgeProblem.sorted F B).entry, G.Reduced ∧
        ∃ (e : Fin l₀ ≃ {x // G.leftWord x = fun _ => false})
          (e' : Fin r₀ ≃ {y // G.rightWord y = fun _ => false}),
          (Matrix.of X).map F.complexEmbedding =
            (G.sheet (fun _ => false) fun _ => false).submatrix e e' := by
  obtain ⟨L, u, hL, hent, hd, hsem⟩ := shape_data hD hp
  obtain ⟨hord, hrows, hcols, -⟩ := hD
  obtain ⟨o, ⟨l', r'⟩, vs, es⟩ := c
  change l' = l at hrows
  change r' = r at hcols
  change o = false at hord
  subst hrows hcols hord
  have hN := Nt_pos (false, (l', r'), vs, es)
  have hA : ∀ (x : Fin (EdgeProblem.sorted F B).rows) (y : Fin (EdgeProblem.sorted F B).cols),
      (EdgeProblem.sorted F B).entry x y =
      (fun x y : ℕ => NumC.val (envOf L) (SheetCode.entry (false, (l', r'), vs, es) x y)) x y :=
    fun x y => (hent x y).2
  have hd' : Disc (EdgeProblem.sorted F B).rows (EdgeProblem.sorted F B).cols false g := hd
  replace hsem : Sem (fun x y : ℕ => NumC.val (envOf L)
    (SheetCode.entry (false, (l', r'), vs, es) x y))
      (EdgeProblem.sorted F B).rows (EdgeProblem.sorted F B).cols (Nt (false, (l', r'), vs, es))
        false g u := hsem
  let G : GridPresentation (EdgeProblem.sorted F B).entry := gridOf hN hA hd' hsem
  let E : Fin (zRows l' g).length → Fin (EdgeProblem.sorted F B).rows :=
    flE l' (fun x => decide (g.lw x = 0))
  let E' : Fin (zCols r' g).length → Fin (EdgeProblem.sorted F B).cols :=
    flE r' (fun y => decide (g.rw y = 0))
  obtain ⟨π, hπ⟩ := exists_zeroRow_equiv G E (flE_injective _ _) (zero_word hN hA hd' hsem)
    (zero_onto hN hA hd' hsem)
  obtain ⟨π', hπ'⟩ := exists_zeroCol_equiv G E' (flE_injective _ _) (zero_word' hN hA hd' hsem)
    (zero_onto' hN hA hd' hsem)
  have key : ∀ (i : Fin (zRows l' g).length) (j : Fin (zCols r' g).length),
      (EdgeProblem.sorted F B).entry (EdgeProblem.zeroRow G (π i)) (EdgeProblem.zeroCol G (π' j)) =
        (EdgeProblem.sorted F B).entry (E i) (E' j) := fun i j =>
    congrArg₂ (EdgeProblem.sorted F B).entry (hπ i) (hπ' j)
  obtain ⟨hl, hr, -, rowU, colU, -⟩ := lifted
  let X : Fin (zRows l' g).length → Fin (zCols r' g).length → F.K := fun i j =>
    B (EdgeProblem.zeroRow (S := .sorted F B) G (π i))
      (EdgeProblem.zeroCol (S := .sorted F B) G (π' j))
  let e : Fin (zRows l' g).length ≃ {x // G.leftWord x = fun _ => false} :=
    Equiv.ofBijective (fun i => ⟨E i, zero_word hN hA hd' hsem i⟩)
      ⟨fun i j h => flE_injective _ _ (congrArg Subtype.val h), fun x => by
        obtain ⟨i, hi⟩ := zero_onto hN hA hd' hsem x.1 x.2
        exact ⟨i, Subtype.ext hi⟩⟩
  let e' : Fin (zCols r' g).length ≃ {y // G.rightWord y = fun _ => false} :=
    Equiv.ofBijective (fun j => ⟨E' j, zero_word' hN hA hd' hsem j⟩)
      ⟨fun i j h => flE_injective _ _ (congrArg Subtype.val h), fun y => by
        obtain ⟨j, hj⟩ := zero_onto' hN hA hd' hsem y.1 y.2
        exact ⟨j, Subtype.ext hj⟩⟩
  have hm : (Matrix.of X).map F.complexEmbedding =
      (G.sheet (fun _ => false) fun _ => false).submatrix e e' := by
    ext i j
    exact key i j
  refine ⟨_, _, X, ⟨rfl, rfl, rfl, L, hL, fun i j => ?_⟩, ?_, G,
    gridOf_reduced hN hA hd' hsem, e, e', hm⟩
  · rw [zeroCode_entry _ g i.2 j.2]
    exact ⟨(hent (E i) (E' j)).1, (key i j).trans (hent (E i) (E' j)).2⟩
  · have L0 := G.zeroLift rowU colU ⟨0, hl⟩ ⟨0, hr⟩ E (flE_injective _ _)
      (zero_word hN hA hd' hsem) (zero_onto hN hA hd' hsem) E' (flE_injective _ _)
      (zero_word' hN hA hd' hsem) (zero_onto' hN hA hd' hsem)
    have hfun : (fun i j => F.complexEmbedding (B (EdgeProblem.zeroRow (S := .sorted F B) G (π i))
        (EdgeProblem.zeroCol (S := .sorted F B) G (π' j)))) =
        fun i j => (EdgeProblem.sorted F B).entry (E i) (E' j) := by
      funext i j
      rw [hπ, hπ']
      rfl
    change Nonempty (PeriodicLift fun i j => F.complexEmbedding
      (B (EdgeProblem.zeroRow (S := .sorted F B) G (π i))
        (EdgeProblem.zeroCol (S := .sorted F B) G (π' j))))
    rw [hfun]
    exact ⟨L0⟩


/-- **The sheet step in ordinary mode, with the matrix returned**: the output denotes a
presentation over the field of the lift that is a sheet, whose matrix, under the complex embedding
of the field, is the zero sheet of a reduced ordinary presentation of the lift, renumbered. -/
theorem ordinary_sheet_step_matrix {q : ℕ} (P : Presentation q) (c : SheetCode) (g : Shape)
    (hD : Denotes c (.ordinary P)) (lifted : (EdgeProblem.ordinary P).Lifted)
    (hp : passB c g = true) :
    ∃ (m : ℕ) (X : Presentation m), X.field = P.field ∧ Denotes (zeroCode c g) (.ordinary X) ∧
      (EdgeProblem.ordinary X).IsSheet ∧
      ∃ G : GridPresentation (EdgeProblem.ordinary P).entry, G.IsOrdinary ∧ G.Reduced ∧
        ∃ e : Fin m ≃ {x // G.leftWord x = fun _ => false},
          (fun i j => X.field.complexEmbedding (X.interaction.table i j)) =
            (G.ordinarySheet fun _ => false).submatrix e e := by
  obtain ⟨L, u, hL, hent, hd, hsem⟩ := shape_data hD hp
  obtain ⟨hord, hrows, hcols, -⟩ := hD
  obtain ⟨o, ⟨l', r'⟩, vs, es⟩ := c
  change l' = q at hrows
  change r' = q at hcols
  change o = true at hord
  subst hrows hcols hord
  have hN := Nt_pos (true, (r', r'), vs, es)
  have hA : ∀ (x : Fin (EdgeProblem.ordinary P).rows) (y : Fin (EdgeProblem.ordinary P).cols),
      (EdgeProblem.ordinary P).entry x y =
      (fun x y : ℕ => NumC.val (envOf L) (SheetCode.entry (true, (r', r'), vs, es) x y)) x y :=
    fun x y => (hent x y).2
  have hd' : Disc (EdgeProblem.ordinary P).rows (EdgeProblem.ordinary P).cols true g := hd
  replace hsem : Sem (fun x y : ℕ => NumC.val (envOf L)
    (SheetCode.entry (true, (r', r'), vs, es) x y))
      (EdgeProblem.ordinary P).rows (EdgeProblem.ordinary P).cols (Nt (true, (r', r'), vs, es))
        true g u := hsem
  have hzc : zCols r' g = zRows r' g := zCols_eq_zRows (hd' : Disc r' r' true g)
  let G : GridPresentation (EdgeProblem.ordinary P).entry := gridOf hN hA hd' hsem
  have mode : G.IsOrdinary := gridOf_isOrdinary hN hA hd' hsem
  let E : Fin (zRows r' g).length → Fin (EdgeProblem.ordinary P).rows :=
    flE r' (fun x => decide (g.lw x = 0))
  have word' : ∀ i, G.rightWord (E i) = fun _ => false := fun i => by
    rw [mode.2.1]; exact zero_word hN hA hd' hsem i
  have onto' : ∀ y, G.rightWord y = (fun _ => false) → ∃ i, E i = y := fun y hy =>
    zero_onto hN hA hd' hsem y (mode.2.1 ▸ hy)
  obtain ⟨π, hπ⟩ := exists_zeroRow_equiv G E (flE_injective _ _) (zero_word hN hA hd' hsem)
    (zero_onto hN hA hd' hsem)
  have key : ∀ (i j : Fin (zRows r' g).length),
      (EdgeProblem.ordinary P).entry (EdgeProblem.zeroRow G (π i)) (EdgeProblem.zeroRow G (π j)) =
        (EdgeProblem.ordinary P).entry (E i) (E j) := fun i j =>
    congrArg₂ (EdgeProblem.ordinary P).entry (hπ i) (hπ j)
  obtain ⟨hl, hr, -, rowU, colU, -⟩ := lifted
  let X : Presentation (zRows r' g).length :=
    { field := P.field, interaction := ⟨fun i j => P.interaction.table
      (EdgeProblem.zeroRow (S := .ordinary P) G (π i))
        (EdgeProblem.zeroRow (S := .ordinary P) G (π j)),
      fun _ _ => P.interaction.symmetric _ _⟩ }
  let e : Fin (zRows r' g).length ≃ {x // G.leftWord x = fun _ => false} :=
    Equiv.ofBijective (fun i => ⟨E i, zero_word hN hA hd' hsem i⟩)
      ⟨fun i j h => flE_injective _ _ (congrArg Subtype.val h), fun x => by
        obtain ⟨i, hi⟩ := zero_onto hN hA hd' hsem x.1 x.2
        exact ⟨i, Subtype.ext hi⟩⟩
  have hm : (fun i j => X.field.complexEmbedding (X.interaction.table i j)) =
      (G.ordinarySheet fun _ => false).submatrix e e := by
    funext i j
    exact key i j
  refine ⟨_, X, rfl, ⟨rfl, rfl, ?_, L, hL, fun i j => ?_⟩, ?_, G, mode,
    gridOf_reduced hN hA hd' hsem, e, hm⟩
  · change (zCols r' g).length = (zRows r' g).length
    rw [hzc]
  · have hj : (j : ℕ) < (zCols r' g).length := by rw [hzc]; exact j.2
    rw [zeroCode_entry _ g i.2 hj]
    change NumC.Good (envOf L) (SheetCode.entry (true, (r', r'), vs, es) ((zRows r' g).getD i 0)
      ((zCols r' g).getD j 0)) ∧ _ = NumC.val (envOf L) (SheetCode.entry (true, (r', r'), vs, es)
      ((zRows r' g).getD i 0) ((zCols r' g).getD j 0))
    rw [hzc]
    exact ⟨(hent (E i) (E j)).1, (key i j).trans (hent (E i) (E j)).2⟩
  · let L0 := G.zeroLift rowU colU ⟨0, hl⟩ ⟨0, hr⟩ E (flE_injective _ _)
      (zero_word hN hA hd' hsem) (zero_onto hN hA hd' hsem) E (flE_injective _ _) word' onto'
    obtain ⟨hc, hw, hph, hs⟩ := mode
    have OL : OrdinaryLift fun i j => (EdgeProblem.ordinary P).entry (E i) (E j) :=
      { L0 with
        class_eq := by
          funext i
          change Fintype.equivFin G.Core (G.leftCore _) = Fintype.equivFin G.Core (G.rightCore _)
          rw [hc]
        phase_eq := by
          funext i
          change G.leftPhase _ = G.rightPhase _
          rw [hph]
        core_symmetric := by
          ext a b
          change G.core _ _ = G.core _ _
          have h := congrFun (congrFun hs ((Fintype.equivFin G.Core).symm a))
            ((Fintype.equivFin G.Core).symm b)
          simpa only [Matrix.transpose_apply] using h }
    have hfun : (fun i j => P.field.complexEmbedding (P.interaction.table
        (EdgeProblem.zeroRow (S := .ordinary P) G (π i))
          (EdgeProblem.zeroRow (S := .ordinary P) G (π j)))) =
        fun i j => (EdgeProblem.ordinary P).entry (E i) (E j) := by
      funext i j
      rw [hπ, hπ]
      rfl
    change Nonempty (OrdinaryLift fun i j => P.field.complexEmbedding (P.interaction.table
      (EdgeProblem.zeroRow (S := .ordinary P) G (π i))
        (EdgeProblem.zeroRow (S := .ordinary P) G (π j))))
    rw [hfun]
    exact ⟨OL⟩



end Sheet

end SymPlGH.Decision.Run

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Assembly SymPlGH.Decision.Run
  SymPlGH.Structure SymPlGH.Paper.Choices SymPlGH.FiniteType SymPlGH.Decision
open SymPlGH.Paper (NormalForm HasNormalForm BipartiteNormalForm HasBipartiteNormalForm
  IsHadamardPart IsBlockHadamardPart)

/-! ### Nonbipartite blocks -/

section Ordinary

variable {q : ℕ} (b : SheetCode) (Q : Presentation q) (hD : Denotes b (.ordinary Q))
  (inh : (EdgeProblem.ordinary Q).Inhabited) (zf : (EdgeProblem.ordinary Q).ZeroFree)

include hD inh zf in
/-- **The matrix returned at a nonbipartite block is a Hadamard part of a normal form of the
block.** When the block algorithm succeeds at the code of a nonbipartite block `A`, the code it
returns denotes a presentation whose matrix is a twinned Hadamard matrix and a Hadamard part of a
normal form of `A`. -/
theorem ordinary_run_hadamardPart (c : SheetCode) (hrun : blockAlgorithm.run b = some c) :
    ∃ (m : ℕ) (X : Presentation m), Denotes c (.ordinary X) ∧ IsTwinnedHadamard X ∧
      ∃ F : NormalForm Q.denotation.table, F.IsHadamardPartOf (Matrix.of X.denotation.table) := by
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
  obtain ⟨Lf, X₀, hDX, hlift, hXe⟩ :=
    Lift.ordinary_step_lift Q₁ d.1 d.2 hDM inh zf1 sp1 pass1 _ hpow
  obtain ⟨g, hf, rfl, -⟩ := Sheet.run_eq_some hrun
  obtain ⟨m, X, hXf, hT, hsheet, G, ord, red, e, hm⟩ :=
    Sheet.ordinary_sheet_step_matrix X₀ _ g hDX hlift (Sheet.findShape_some hf).2
  let R : OrdinaryRun fun x y => SymPlGH.Bridge.qbarComplexEmbedding (Q.denotation.table x y) :=
    ⟨(EdgeProblem.ordinary Q₁).entry, pur', Lf⟩
  have hA : ∀ x y, SymPlGH.Bridge.qbarComplexEmbedding (Q.denotation.table x y) ≠ 0 :=
    fun x y => zf x y
  have key : ∀ (D : Fin Lf.m → Fin Lf.m → ℂ), D = Lf.table → ∀ G : GridPresentation D,
      G.IsOrdinary → G.Reduced → ∃ F : NormalForm Q.denotation.table,
        IsHadamardPart (F.hadamard.map SymPlGH.Bridge.qbarComplexEmbedding)
          (fun a d => SymPlGH.Bridge.qbarComplexEmbedding (F.profileLaw.multiplier a d))
          (SymPlGH.Paper.vanishingDegrees F.phase F.magnitude)
          (G.ordinarySheet fun _ => false) := by
    intro D hD G ord red
    subst hD
    exact ⟨_, SymPlGH.Paper.ordinaryZeroSheet_isHadamardPart hA R pass1 inh.1 G ord red⟩
  obtain ⟨F, hF⟩ := key _ hXe G ord red
  have hrel := hF.relabel e
  have hmap : (fun x y => (G.ordinarySheet fun _ => false) (e x) (e y)) =
      (Matrix.of X.denotation.table).map SymPlGH.Bridge.qbarComplexEmbedding := by
    funext x y
    exact (congrFun (congrFun hm x) y).symm
  replace hrel := cast (congrArg (IsHadamardPart _ _ _) hmap) hrel
  exact ⟨m, X, hT, (isTwinnedHadamard_iff_isSheet X).2 hsheet, F,
    IsHadamardPart.of_map SymPlGH.Bridge.qbarComplexEmbedding.injective
      (SymPlGH.Paper.exists_preimage_of_isOfFinOrder _)
      (SymPlGH.Paper.NormalForm.hadamard_ne_zero F) hrel⟩

end Ordinary

/-! ### Bipartite blocks -/

section Sorted

variable {l r : ℕ} (b : SheetCode) (Fld : ExactFieldPresentation) (Bk : Fin l → Fin r → Fld.K)
  (hD : Denotes b (.sorted Fld Bk)) (inh : (EdgeProblem.sorted Fld Bk).Inhabited)
  (zf : (EdgeProblem.sorted Fld Bk).ZeroFree)

include hD inh zf in
/-- **The matrix returned at a bipartite block is a Hadamard part of a normal form of the block.**
When the block algorithm succeeds at the code of a bipartite block `B`, the code it returns
denotes a block over the same field that is a twinned Hadamard block and a Hadamard part of a
bipartite normal form of `B`. -/
theorem sorted_run_hadamardPart (c : SheetCode) (hrun : blockAlgorithm.run b = some c) :
    ∃ (l₀ r₀ : ℕ) (X : Fin l₀ → Fin r₀ → Fld.K), Denotes c (.sorted Fld X) ∧
      IsTwinnedHadamardBlock Fld X ∧
      ∃ F : BipartiteNormalForm (fun x y => Fld.intoQbar (Bk x y)),
        F.IsHadamardPartOf (Matrix.of fun i j => Fld.intoQbar (X i j)) := by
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
  obtain ⟨Lf, X₀, hDX, hlift, hXe⟩ :=
    Lift.sorted_step_lift Fld B₁ d.1 d.2 hDM inh zf1 sp1 pass1 _ hpow
  obtain ⟨g, hf, rfl, -⟩ := Sheet.run_eq_some hrun
  obtain ⟨l₀, r₀, X, hT, hsheet, G, red, e, e', hm⟩ :=
    Sheet.sorted_sheet_step_matrix Fld X₀ _ g hDX hlift (Sheet.findShape_some hf).2
  let R : Run fun x y => SymPlGH.Bridge.qbarComplexEmbedding (Fld.intoQbar (Bk x y)) :=
    ⟨(EdgeProblem.sorted Fld B₁).entry, pur', Lf⟩
  have hA : ∀ x y, SymPlGH.Bridge.qbarComplexEmbedding (Fld.intoQbar (Bk x y)) ≠ 0 :=
    fun x y => zf x y
  have key : ∀ (D : Fin Lf.m → Fin Lf.n → ℂ), D = Lf.table → ∀ G : GridPresentation D,
      G.Reduced → ∃ F : BipartiteNormalForm (fun x y => Fld.intoQbar (Bk x y)),
        IsBlockHadamardPart (F.hadamard.map SymPlGH.Bridge.qbarComplexEmbedding)
          (fun a d => SymPlGH.Bridge.qbarComplexEmbedding (F.rowProfileLaw.multiplier a d))
          (fun a d => SymPlGH.Bridge.qbarComplexEmbedding (F.colProfileLaw.multiplier a d))
          (SymPlGH.Paper.vanishingDegrees F.rowPhase F.rowMagnitude)
          (SymPlGH.Paper.vanishingDegrees F.colPhase F.colMagnitude)
          (G.sheet (fun _ => false) fun _ => false) := by
    intro D hD G red
    subst hD
    exact ⟨_, SymPlGH.Paper.sortedZeroSheet_isBlockHadamardPart hA R pass1 inh.1 inh.2 G red⟩
  obtain ⟨F, hF⟩ := key _ hXe G red
  have hrel := hF.relabel e e'
  have hmap : (fun x y => (G.sheet (fun _ => false) fun _ => false) (e x) (e' y)) =
      (Matrix.of fun i j => Fld.intoQbar (X i j)).map SymPlGH.Bridge.qbarComplexEmbedding := by
    funext x y
    exact (congrFun (congrFun hm x) y).symm
  replace hrel := cast (congrArg (IsBlockHadamardPart _ _ _ _ _) hmap) hrel
  exact ⟨l₀, r₀, X, hT, (isTwinnedHadamardBlock_iff_isSheet Fld X).2 hsheet, F,
    SymPlGH.Paper.IsBlockHadamardPart.of_map SymPlGH.Bridge.qbarComplexEmbedding.injective
      (SymPlGH.Paper.exists_preimage_of_isOfFinOrder _)
      (SymPlGH.Paper.BipartiteNormalForm.hadamard_ne_zero F) hrel⟩

end Sorted

/-! ### Theorem 40.1 -/

/-- **Theorem 40.1: the normal form of a block is computable.** The procedure of Section 40 is a
computable function that, given a code of a nonbipartite or a bipartite block `A`, rejects or
returns a code of a twinned Hadamard matrix; it returns one if and only if `A` has a normal form,
and the matrix returned is then a Hadamard part of a normal form of `A`. -/
theorem theorem_40_1 :
    Computable blockAlgorithm.run ∧
    (∀ {q : ℕ} (b : SheetCode) (Q : Presentation q), Denotes b (.ordinary Q) →
      (EdgeProblem.ordinary Q).Inhabited → (EdgeProblem.ordinary Q).ZeroFree →
      ((∃ c, blockAlgorithm.run b = some c) ↔ HasNormalForm Q.denotation.table) ∧
      ∀ c, blockAlgorithm.run b = some c →
        ∃ (m : ℕ) (X : Presentation m), Denotes c (.ordinary X) ∧ IsTwinnedHadamard X ∧
          ∃ F : NormalForm Q.denotation.table, F.IsHadamardPartOf (Matrix.of X.denotation.table)) ∧
    (∀ {l r : ℕ} (b : SheetCode) (Fld : ExactFieldPresentation) (Bk : Fin l → Fin r → Fld.K),
      Denotes b (.sorted Fld Bk) → (EdgeProblem.sorted Fld Bk).Inhabited →
      (EdgeProblem.sorted Fld Bk).ZeroFree →
      ((∃ c, blockAlgorithm.run b = some c) ↔
        HasBipartiteNormalForm fun x y => Fld.intoQbar (Bk x y)) ∧
      ∀ c, blockAlgorithm.run b = some c →
        ∃ (l₀ r₀ : ℕ) (X : Fin l₀ → Fin r₀ → Fld.K), Denotes c (.sorted Fld X) ∧
          IsTwinnedHadamardBlock Fld X ∧
          ∃ F : BipartiteNormalForm (fun x y => Fld.intoQbar (Bk x y)),
            F.IsHadamardPartOf (Matrix.of fun i j => Fld.intoQbar (X i j))) := by
  refine ⟨blockAlgorithm.computable, fun b Q hD inh zf => ⟨?_, ordinary_run_hadamardPart b Q hD inh zf⟩,
    fun b Fld Bk hD inh zf => ⟨?_, sorted_run_hadamardPart b Fld Bk hD inh zf⟩⟩
  · rw [← not_iff_not, not_exists, ← ordinary_run_eq_none_iff b Q hD inh zf]
    exact ⟨fun h => Option.eq_none_iff_forall_ne_some.2 h,
      fun h => Option.eq_none_iff_forall_ne_some.1 h⟩
  · rw [← not_iff_not, not_exists, ← sorted_run_eq_none_iff b Fld Bk hD inh zf]
    exact ⟨fun h => Option.eq_none_iff_forall_ne_some.2 h,
      fun h => Option.eq_none_iff_forall_ne_some.1 h⟩

end SymPlGH.Paper
