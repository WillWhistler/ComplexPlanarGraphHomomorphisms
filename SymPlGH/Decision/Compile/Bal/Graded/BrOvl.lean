module

public import SymPlGH.Decision.Compile.Bal.Graded.BrComb

/-!
# The overlap tests from the witnessed memberships

See Lemma 44.1. The forms `bendT` and `pvT` read
the bent map and the presentation of `V V̄` by the right-nested wrap of the unit (`rd_bendT`, `rd_pvT`,
equivalent to the presentation of the strand, `flatPv_sim`). For a covering overlap of two distinct steps
the listed critical overlap with the two complete reductions of the first-rule procedure gives, through the
witnessed membership of `ovlMem`, the admissibility required by the overlap tests (`ovl_ordered`), and by
symmetry of admissibility under adjoints the overlap tests hold (`overlapTests`). The readings are those of
`GradReads` at the grading letters and rules of passing grading data.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.Graded

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Graded FactorsC PObj

variable {s : Shape} {A : ℕ → FM} {M : Model s A} {Dt : M.WData} {g : GPart}

local notation "Rd" => Reads M.r (s.mat A) s.rows s.cols
local notation "VV" => ltabOf s g

namespace BrAll

variable (Z : BrAll M Dt g)

/-- **The bending form reads the bent map** (the admissibility test). -/
theorem rd_bendT (x : List (GLetter Z.Φ.n)) {X Y : M.C} (gX : GoodOb M.r (nO s g) X)
    (gY : GoodOb M.r (nO s g) Y) {lX : List ℕ} (hX : M.r.ol X = lX) {t : TM}
    {f : X ⊗ (Spaces.Graded.strS Z.ltr x).V ⟶ Y ⊗ (Spaces.Graded.strS Z.ltr x).V} (hf : Rd t f) :
    Rd (bendT VV (strandOf VV g.lets (x.map (cl Z.Φ))) lX t) ((Spaces.Graded.strS Z.ltr x).bend f) :=
  (GradRd.LetRd.ofBrAll Z).rd_bendT x gX gY hX hf

/-- The presentation of `V V̄` of a strand through the right-nested wrap of the unit. -/
abbrev flatPv (x : List (GLetter Z.Φ.n)) :
    Pres (genWordCat M.d Dt.G) ((Spaces.Graded.strS Z.ltr x).V ⊗ (Spaces.Graded.strS Z.ltr x).Vb) :=
  GradRd.flatPv Z.ltr x

/-- The presentation of the string space of a string is equivalent to its flat presentation. -/
theorem flatPv_sim (x : List (GLetter Z.Φ.n)) : PSim (Spaces.Graded.strS Z.ltr x).pv.pres (Z.flatPv x) :=
  GradRd.flatPv_sim Z.ltr x

/-- Every summand map of the flat presentation of a string is read by one of the listed forms. -/
theorem rd_pvT (x : List (GLetter Z.Φ.n)) :
    ∀ q, ∃ t ∈ pvT VV g.lets g.wraps (x.map (cl Z.Φ)), Rd t ((Z.flatPv x).j q) :=
  fun q => ((GradRd.LetRd.ofBrAll Z).rd_pvT x q).exact

/-- Every string has a reduction path whose step codes and final string are those computed by
    `reducePath`. -/
theorem exists_path_from (w : List (GLetter Z.Φ.n)) :
    ∃ P : SPath Z.Φ w, codesOf P = (reducePath g.fac (w.map (cl Z.Φ))).1 ∧
      (reducePath g.fac (w.map (cl Z.Φ))).2 = P.last.map (cl Z.Φ) := by
  obtain ⟨hok, hend⟩ := stepsOK_reducePath g.fac (w.map (cl Z.Φ))
  generalize (reducePath g.fac (w.map (cl Z.Φ))).1 = L at hok hend ⊢
  have hok' : StepsOK (FactorsC.fac Z.Φ) L (w.map (cl Z.Φ)) := by rw [Z.hΦ]; exact hok
  obtain ⟨P, hP⟩ := exists_path Z.Φ _ hok'
  refine ⟨P, hP, ?_⟩
  rw [hend, ← hP, annot_codesOf g.fac Z.hΦ P]

/-- A form reading the map of a reduction path also reads it as a map to its final string. -/
theorem rd_mapTo {w x : List (GLetter Z.Φ.n)} (P : SPath Z.Φ w) (h : P.last = x) {t : TM}
    (ht : Rd t (P.map Z.rules)) : Rd t (P.mapTo Z.rules h) :=
  GradRd.RuleRd.rd_mapTo P h ht

/-- **The overlap test at a covering overlap whose first step starts the string** (Lemma 44.1). -/
theorem ovl_ordered
    (hO : ∀ o ∈ overlaps g.fac, ovlEq g.fac o = true ∧
      ∀ m ∈ ovlMem VV g.lets g.wraps g.rules g.fac o, witnessed s g m = true)
    {w : List (GLetter Z.Φ.n)} (s₁ s₂ : StepD Z.Φ w) (hp : s₁.p = []) (hne : s₁ ≠ s₂) (hov : s₁.Overlap s₂)
    (hcov : s₁.Covers s₂) :
    ∃ (x : List (GLetter Z.Φ.n)) (H : SPath Z.Φ s₁.out) (J : SPath Z.Φ s₂.out)
      (hH : (SPath.step s₁ H).last = x) (hJ : (SPath.step s₂ J).last = x),
      (Spaces.Graded.strS Z.ltr x).Adm (A := (SPath.step s₂ J).obj Z.rules) (B := (SPath.step s₁ H).obj Z.rules)
        (M.d.adjoint ((SPath.step s₂ J).mapTo Z.rules hJ) ≫ (SPath.step s₁ H).mapTo Z.rules hH) := by
  have hmem := mem_overlaps Z.Φ s₁ s₂ hp hne hov hcov
  rw [Z.hΦ] at hmem
  obtain ⟨heq, hw⟩ := hO _ hmem
  have hp0 : s₁.p.length = 0 := by simp [hp]
  obtain ⟨H, hHc, hHe⟩ := Z.exists_path_from s₁.out
  obtain ⟨J, hJc, hJe⟩ := Z.exists_path_from s₂.out
  have a1 : applyAt g.fac (w.map (cl Z.Φ)) 0 (cr Z.Φ s₁.r) = s₁.out.map (cl Z.Φ) := by
    rw [← hp0]; exact StepD.applyAt_eq g.fac Z.hΦ s₁
  have a2 : applyAt g.fac (w.map (cl Z.Φ)) s₂.p.length (cr Z.Φ s₂.r) = s₂.out.map (cl Z.Φ) :=
    StepD.applyAt_eq g.fac Z.hΦ s₂
  -- the two complete reductions
  have eL : (overlapPaths g.fac (w.map (cl Z.Φ), (0, cr Z.Φ s₁.r), (s₂.p.length, cr Z.Φ s₂.r))).1 =
      (codesOf (SPath.step s₁ H), H.last.map (cl Z.Φ)) := by
    simp only [overlapPaths, a1, hHc, hHe, codesOf, hp0]
  have eM : (overlapPaths g.fac (w.map (cl Z.Φ), (0, cr Z.Φ s₁.r), (s₂.p.length, cr Z.Φ s₂.r))).2 =
      (codesOf (SPath.step s₂ J), J.last.map (cl Z.Φ)) := by
    simp only [overlapPaths, a2, hJc, hJe, codesOf]
  have hlast : J.last = H.last := by
    unfold ovlEq at heq
    rw [decide_eq_true_eq, eL, eM] at heq
    exact List.map_injective_iff.2 (cl_injective Z.Φ) heq.symm
  refine ⟨H.last, H, J, rfl, hlast, ?_⟩
  unfold ovlMem at hw
  simp only [] at hw
  rw [eL, eM] at hw
  -- the readings
  obtain ⟨L1, L2, -⟩ := Z.rd_pathT (SPath.step s₁ H)
  obtain ⟨M1, M2, M3⟩ := Z.rd_pathT (SPath.step s₂ J)
  have gA := Z.good_obj (SPath.step s₂ J)
  have gB := Z.good_obj (SPath.step s₁ H)
  have hf := Reads.tcomp (Reads.tadj (Z.rd_mapTo (SPath.step s₂ J) hlast M1)) (Z.rd_mapTo (SPath.step s₁ H) rfl L1)
  have hb := Z.rd_bendT H.last gA gB M3.symm hf
  have hY : ∀ p : (Z.flatPath (SPath.step s₁ H)).ι × (Z.flatPv H.last).ι, ∃ t ∈ pairsT VV
      (pathT VV g.lets g.wraps g.rules g.fac (codesOf (SPath.step s₁ H)) (w.map (cl Z.Φ))).2.1
      (pvT VV g.lets g.wraps (H.last.map (cl Z.Φ))),
      Rd t (((Z.flatPath (SPath.step s₁ H)).obj.tensor (Z.flatPv H.last).obj).j p) := fun p => by
    obtain ⟨t1, h1, r1⟩ := L2 p.1
    obtain ⟨t2, h2, r2⟩ := Z.rd_pvT H.last p.2
    exact ⟨_, mem_pairsT h1 h2, Reads.ttens Z.E.hV r1 r2 (good_greal Z.E.hsym _) (good_greal Z.E.hsym _)⟩
  have hm := mem_of_witnessed (X := (Z.flatPath (SPath.step s₂ J)).obj)
    (Y := (Z.flatPath (SPath.step s₁ H)).obj.tensor (Z.flatPv H.last).obj) Z.E M2 hY hb hw
  have s1 := (Z.flatPath_sim (SPath.step s₂ J)).symm
  have s2 := PSim.tens (Z.flatPath_sim (SPath.step s₁ H)).symm (Z.flatPv_sim H.last).symm
  exact Mem.sim_tgt s2 (Mem.sim_src s1 hm)

/-- **The overlap tests** (Lemma 44.1) from the listed critical overlaps. -/
theorem overlapTests
    (hO : ∀ o ∈ overlaps g.fac, ovlEq g.fac o = true ∧
      ∀ m ∈ ovlMem VV g.lets g.wraps g.rules g.fac o, witnessed s g m = true) :
    OverlapTests Z.rules := by
  intro w _ s₁ s₂ hne hov hcov
  by_cases hp : s₁.p = []
  · exact Z.ovl_ordered hO s₁ s₂ hp hne hov hcov
  · have hp2 : s₂.p = [] := by
      have h := hcov.1
      rcases Nat.le_total s₁.p.length s₂.p.length with hl | hl
      · rw [Nat.min_eq_left hl] at h; exact absurd (List.length_eq_zero_iff.1 h) hp
      · rw [Nat.min_eq_right hl] at h; exact List.length_eq_zero_iff.1 h
    have hov' : s₂.Overlap s₁ := ⟨hov.2, hov.1⟩
    have hcov' : s₂.Covers s₁ := ⟨by rw [Nat.min_comm]; exact hcov.1, by rw [Nat.min_comm]; exact hcov.2⟩
    obtain ⟨x, H, J, hH, hJ, had⟩ := Z.ovl_ordered hO s₂ s₁ hp2 (Ne.symm hne) hov' hcov'
    refine ⟨x, J, H, hJ, hH, ?_⟩
    have := had.adjoint
    rwa [M.d.adjoint_comp, M.d.adjoint_adjoint] at this

end BrAll

end SymPlGH.Decision.Compile.Bal.Graded
