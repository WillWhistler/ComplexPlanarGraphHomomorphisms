module

public import SymPlGH.Paper.Section14OpenUnmarkedSubdivideRecords
public import SymPlGH.Source.Checkerboard.CheckerboardDegreeTwoContraction
public import SymPlGH.Source.Map.MapInvariantComponentPlanarity

/-!
# The Euler measure of the subdivided map (proof of Lemma 14.11)

Subdividing an edge by two vertices of degree two keeps the plane Euler measure
(`Subdivide.planarEulerMeasure_map`). Contracting the two edges at the new vertex `V₁` (the degree-two cut at the
dart `p₁ = inr 0`) leaves the old darts other than `a`, and the dart `q₂ = inr 3` of `V₂`, which takes the place of
`a`: the contracted map is the old map (`Subdivide.cutIso`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Source SymPlGH.Source.PermutationSystem SymPlGH.Source.Permutation

variable {D : Type} [Fintype D] [DecidableEq D]

namespace Subdivide

variable {S : PermutationSystem D} (C : S.CheckerboardColouring) (a : D)

theorem left_inr (i : Fin 4) : (map C a).left (.inr i) = .inr (newLeftFun i) := rfl

theorem right_inr0 : (map C a).right (.inr 0) = .inl a := by
  show rightFun S a (.inr 0) = _; simp [rightFun]
theorem right_inr1 : (map C a).right (.inr 1) = .inr 2 := by
  show rightFun S a (.inr 1) = _; simp [rightFun]
theorem right_inr2 : (map C a).right (.inr 2) = .inr 1 := by
  show rightFun S a (.inr 2) = _; simp [rightFun]
theorem right_inr3 : (map C a).right (.inr 3) = .inl (S.right a) := by
  show rightFun S a (.inr 3) = _; simp [rightFun]

/-- The rotation keeps the old darts and the new darts apart. -/
theorem not_sameCycle_inl_inr (x : D) (i : Fin 4) : ¬ (map C a).left.SameCycle (.inl x) (.inr i) := by
  intro h
  have := iff_of_sameCycle_of_invariant (p := (map C a).left) (P := fun z => z.isLeft = true)
    (fun z => by rcases z with z | z <;> rfl) h
  simp at this

/-- The degree-two cut at the dart `p₁` of the new vertex `V₁`. -/
def contractCut : (map C a).DegreeTwoCut where
  root := .inl a
  dart := .inr 0
  colouring := colouring C a
  eligible := by
    refine ⟨⟨by simp [left_inr, newLeftFun], rfl, rfl⟩, fun h => not_sameCycle_inl_inr C a a 0 h.symm, ?_⟩
    show ¬ (map C a).left.SameCycle ((map C a).right (.inr 0)) ((map C a).right (.inr 1))
    rw [right_inr0, right_inr1]
    exact not_sameCycle_inl_inr C a a 2

theorem contractCut_dart : (contractCut C a).dart = .inr 0 := rfl
theorem contractCut_nextDart : (contractCut C a).nextDart = .inr 1 := rfl
theorem contractCut_firstMate : (contractCut C a).firstMate = .inl a := right_inr0 C a
theorem contractCut_secondMate : (contractCut C a).secondMate = .inr 2 := right_inr1 C a

theorem mem_cut_erased (d : D ⊕ Fin 4) :
    d ∈ (contractCut C a).erased ↔ d = .inr 0 ∨ d = .inr 1 ∨ d = .inl a ∨ d = .inr 2 := by
  show d ∈ [(contractCut C a).dart, (contractCut C a).nextDart, (contractCut C a).firstMate, (contractCut C a).secondMate] ↔ _
  rw [contractCut_dart, contractCut_nextDart, contractCut_firstMate, contractCut_secondMate]
  simp

/-- The old dart at a dart after the subdivision: `a` at the new darts. -/
def proj : D ⊕ Fin 4 → D
  | .inl x => x
  | .inr _ => a

theorem inr3_not_erased : (.inr 3 : D ⊕ Fin 4) ∉ (contractCut C a).erased := by
  rw [mem_cut_erased]; simp

theorem inl_not_erased {x : D} (hx : x ≠ a) : (.inl x : D ⊕ Fin 4) ∉ (contractCut C a).erased := by
  rw [mem_cut_erased]; simp [hx]

/-- The darts surviving the cut are the old darts: `q₂` stands for `a`. -/
def survivorDart : {d // d ∉ (contractCut C a).erased} ≃ D where
  toFun d := proj a d.val
  invFun x := if hx : x = a then ⟨.inr 3, inr3_not_erased C a⟩ else ⟨.inl x, inl_not_erased C a hx⟩
  left_inv := by
    rintro ⟨d, hd⟩
    rw [mem_cut_erased] at hd
    rcases d with x | i
    · have hx : x ≠ a := fun e => hd (by simp [e])
      simp [proj, hx]
    · fin_cases i
      · exact absurd (Or.inl rfl) hd
      · exact absurd (Or.inr (Or.inl rfl)) hd
      · exact absurd (Or.inr (Or.inr (Or.inr rfl))) hd
      · simp [proj]
  right_inv := by
    intro x
    by_cases hx : x = a
    · simp [hx, proj]
    · simp [hx, proj]

theorem survivor_ne (s : (contractCut C a).Survivor) :
    s.val.val ≠ .inl a ∧ s.val.val ≠ .inr 0 ∧ s.val.val ≠ .inr 1 ∧ s.val.val ≠ .inr 2 := by
  have h := (contractCut C a).origin_not_erased s
  rw [DegreeTwoCut.origin_val, mem_cut_erased] at h
  exact ⟨fun e => h (by simp [e]), fun e => h (by simp [e]), fun e => h (by simp [e]),
    fun e => h (by simp [e])⟩

theorem left_moved_new (d : D ⊕ Fin 4) : (map C a).left d ≠ d := (contractCut C a).left_moved d

theorem left_firstMate : (map C a).left (contractCut C a).firstMate = .inl (S.left a) := by
  rw [contractCut_firstMate]; rfl

theorem new_dart_eq {i : Fin 4} (h₂ : (.inr i : D ⊕ Fin 4) ≠ .inr 0) (h₃ : (.inr i : D ⊕ Fin 4) ≠ .inr 1)
    (h₄ : (.inr i : D ⊕ Fin 4) ≠ .inr 2) : i = 3 := by
  revert h₂ h₃ h₄; fin_cases i <;> simp

/-- The rotation after the cut. -/
theorem after_left (s : (contractCut C a).Survivor) :
    proj a ((contractCut C a).after.left s).val.val = S.left (proj a s.val.val) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := survivor_ne C a s
  obtain ⟨⟨v, hv₁, hv₂⟩, hv₃, hv₄⟩ := s
  simp only at h₁ h₂ h₃ h₄
  have hM := contractCut_firstMate C a
  rcases v with x | i
  · have hx : x ≠ a := fun e => h₁ (by rw [e])
    by_cases hl : S.left x = a
    · -- the old successor is `a`: the new successor is `q₂`
      have e₁ : (contractCut C a).afterOne.left ⟨.inl x, hv₁, hv₂⟩ = (contractCut C a).remainingCentre := by
        apply Subtype.ext
        exact (map C a).contractNonloopEdge_left_apply_val_of_successor_first (contractCut C a).firstMate
          (contractCut C a).dart (contractCut C a).firstMate_ne_dart ⟨.inl x, hv₁, hv₂⟩
          ((congrArg Sum.inl hl).trans hM.symm) (left_moved_new C a _)
      have e₂ : ((contractCut C a).after.left ⟨⟨.inl x, hv₁, hv₂⟩, hv₃, hv₄⟩).val =
          (contractCut C a).afterOne.left (contractCut C a).remainingMate :=
        (contractCut C a).afterOne.contractNonloopEdge_left_apply_val_of_successor_second
          (contractCut C a).remainingMate (contractCut C a).remainingCentre (contractCut C a).remainingMate_ne_centre
          ⟨⟨.inl x, hv₁, hv₂⟩, hv₃, hv₄⟩ e₁ (contractCut C a).second_moved
      have e₃ : ((contractCut C a).after.left ⟨⟨.inl x, hv₁, hv₂⟩, hv₃, hv₄⟩).val.val = .inr 3 := by
        refine (congrArg Subtype.val e₂).trans ?_
        rw [(contractCut C a).first_remainingMate_step, contractCut_secondMate]
        rfl
      rw [e₃]
      exact hl.symm
    · -- the old successor survives
      have hne₁ : (map C a).left (.inl x) ≠ (contractCut C a).firstMate :=
        fun e => hl (Sum.inl.inj (e.trans hM))
      have hne₂ : (map C a).left (.inl x) ≠ (contractCut C a).dart := Sum.inl_ne_inr
      have e₁ : ((contractCut C a).afterOne.left ⟨.inl x, hv₁, hv₂⟩).val = .inl (S.left x) :=
        (map C a).contractNonloopEdge_left_apply_val_of_successor_survives (contractCut C a).firstMate
          (contractCut C a).dart (contractCut C a).firstMate_ne_dart ⟨.inl x, hv₁, hv₂⟩ hne₁ hne₂
      have hne₃ : (contractCut C a).afterOne.left ⟨.inl x, hv₁, hv₂⟩ ≠ (contractCut C a).remainingMate := fun e =>
        Sum.inl_ne_inr (e₁.symm.trans ((congrArg Subtype.val e).trans (contractCut_secondMate C a)))
      have hne₄ : (contractCut C a).afterOne.left ⟨.inl x, hv₁, hv₂⟩ ≠ (contractCut C a).remainingCentre := fun e =>
        Sum.inl_ne_inr (e₁.symm.trans ((congrArg Subtype.val e).trans (contractCut_nextDart C a)))
      have e₂ : ((contractCut C a).after.left ⟨⟨.inl x, hv₁, hv₂⟩, hv₃, hv₄⟩).val =
          (contractCut C a).afterOne.left ⟨.inl x, hv₁, hv₂⟩ :=
        (contractCut C a).afterOne.contractNonloopEdge_left_apply_val_of_successor_survives
          (contractCut C a).remainingMate (contractCut C a).remainingCentre (contractCut C a).remainingMate_ne_centre
          ⟨⟨.inl x, hv₁, hv₂⟩, hv₃, hv₄⟩ hne₃ hne₄
      have e₃ : ((contractCut C a).after.left ⟨⟨.inl x, hv₁, hv₂⟩, hv₃, hv₄⟩).val.val = .inl (S.left x) :=
        (congrArg Subtype.val e₂).trans e₁
      rw [e₃]
      rfl
  · obtain rfl := new_dart_eq h₂ h₃ h₄
    -- the dart `q₂`: its successor `p₂` is contracted, through `q₁`, `p₁` to the successor of `a`
    have hne₁ : (map C a).left (.inr 3) ≠ (contractCut C a).firstMate := fun e => Sum.inr_ne_inl (e.trans hM)
    have hne₂ : (map C a).left (.inr 3) ≠ (contractCut C a).dart := by
      rw [left_inr, contractCut_dart]; simp [newLeftFun]
    have e₁ : ((contractCut C a).afterOne.left ⟨.inr 3, hv₁, hv₂⟩).val = (map C a).left (.inr 3) :=
      (map C a).contractNonloopEdge_left_apply_val_of_successor_survives (contractCut C a).firstMate
        (contractCut C a).dart (contractCut C a).firstMate_ne_dart ⟨.inr 3, hv₁, hv₂⟩ hne₁ hne₂
    have e₁' : (contractCut C a).afterOne.left ⟨.inr 3, hv₁, hv₂⟩ = (contractCut C a).remainingMate := by
      apply Subtype.ext
      refine e₁.trans ?_
      show (map C a).left (.inr 3) = (contractCut C a).secondMate
      rw [contractCut_secondMate]; rfl
    have hcm : (contractCut C a).afterOne.left (contractCut C a).remainingCentre ≠ (contractCut C a).remainingCentre :=
      fun e => Sum.inl_ne_inr ((left_firstMate C a).symm.trans ((contractCut C a).first_remainingCentre_step.symm.trans
        ((congrArg Subtype.val e).trans (contractCut_nextDart C a))))
    have e₂ : ((contractCut C a).after.left ⟨⟨.inr 3, hv₁, hv₂⟩, hv₃, hv₄⟩).val =
        (contractCut C a).afterOne.left (contractCut C a).remainingCentre :=
      (contractCut C a).afterOne.contractNonloopEdge_left_apply_val_of_successor_first
        (contractCut C a).remainingMate (contractCut C a).remainingCentre (contractCut C a).remainingMate_ne_centre
        ⟨⟨.inr 3, hv₁, hv₂⟩, hv₃, hv₄⟩ e₁' hcm
    have e₃ : ((contractCut C a).after.left ⟨⟨.inr 3, hv₁, hv₂⟩, hv₃, hv₄⟩).val.val = .inl (S.left a) :=
      (congrArg Subtype.val e₂).trans ((contractCut C a).first_remainingCentre_step.trans (left_firstMate C a))
    rw [e₃]
    rfl

/-- The pairing after the cut. -/
theorem after_right (s : (contractCut C a).Survivor) :
    proj a ((contractCut C a).after.right s).val.val = S.right (proj a s.val.val) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := survivor_ne C a s
  obtain ⟨⟨v, hv₁, hv₂⟩, hv₃, hv₄⟩ := s
  simp only at h₁ h₂ h₃ h₄
  have hM := contractCut_firstMate C a
  -- the pairing of a surviving dart avoids the four contracted darts
  have key : (map C a).right v ≠ .inl a ∧ (map C a).right v ≠ .inr 0 ∧ (map C a).right v ≠ .inr 1 ∧
      (map C a).right v ≠ .inr 2 ∧ proj a ((map C a).right v) = S.right (proj a v) := by
    rcases v with x | i
    · have hx : x ≠ a := fun e => h₁ (by rw [e])
      by_cases hb : x = S.right a
      · subst hb
        rw [right_b]
        refine ⟨Sum.inr_ne_inl, by simp, by simp, by simp, ?_⟩
        show a = S.right (S.right a)
        rw [C.pairInvolutive a]
      · rw [right_inl C a hx hb]
        have hra : S.right x ≠ a := fun e => hb (by rw [← e, C.pairInvolutive x])
        exact ⟨fun e => hra (Sum.inl.inj e), Sum.inl_ne_inr, Sum.inl_ne_inr, Sum.inl_ne_inr, rfl⟩
    · obtain rfl := new_dart_eq h₂ h₃ h₄
      rw [right_inr3]
      have hb : S.right a ≠ a := right_ne_self C a
      exact ⟨fun e => hb (Sum.inl.inj e), Sum.inl_ne_inr, Sum.inl_ne_inr, Sum.inl_ne_inr, rfl⟩
  obtain ⟨k₁, k₂, k₃, k₄, k₅⟩ := key
  have e₁ := erasePair_apply_of_image_ne (map C a).right (contractCut C a).firstMate (contractCut C a).dart
    (contractCut C a).firstMate_ne_dart ⟨v, hv₁, hv₂⟩ (fun e => k₁ (e.trans hM)) k₂
  have hne₃ : erasePair (map C a).right (contractCut C a).firstMate (contractCut C a).dart (contractCut C a).firstMate_ne_dart
      ⟨v, hv₁, hv₂⟩ ≠ (contractCut C a).remainingMate := fun e =>
    k₄ ((congrArg Subtype.val e₁).symm.trans ((congrArg Subtype.val e).trans (contractCut_secondMate C a)))
  have hne₄ : erasePair (map C a).right (contractCut C a).firstMate (contractCut C a).dart (contractCut C a).firstMate_ne_dart
      ⟨v, hv₁, hv₂⟩ ≠ (contractCut C a).remainingCentre := fun e =>
    k₃ ((congrArg Subtype.val e₁).symm.trans ((congrArg Subtype.val e).trans (contractCut_nextDart C a)))
  have e₂ := erasePair_apply_of_image_ne
    (erasePair (map C a).right (contractCut C a).firstMate (contractCut C a).dart (contractCut C a).firstMate_ne_dart)
    (contractCut C a).remainingMate (contractCut C a).remainingCentre (contractCut C a).remainingMate_ne_centre
    ⟨⟨v, hv₁, hv₂⟩, hv₃, hv₄⟩ hne₃ hne₄
  have e₃ : ((contractCut C a).after.right ⟨⟨v, hv₁, hv₂⟩, hv₃, hv₄⟩).val.val = (map C a).right v := by
    show (erasePair (erasePair (map C a).right (contractCut C a).firstMate (contractCut C a).dart (contractCut C a).firstMate_ne_dart)
      (contractCut C a).remainingMate (contractCut C a).remainingCentre (contractCut C a).remainingMate_ne_centre
      ⟨⟨v, hv₁, hv₂⟩, hv₃, hv₄⟩).val.val = _
    exact (congrArg (fun z => z.val.val) e₂).trans (congrArg Subtype.val e₁)
  rw [e₃]
  exact k₅

/-- **Contracting the two edges at `V₁` gives back the old map.** -/
def cutIso : (contractCut C a).after.Isomorphism S where
  pointEquiv := (contractCut C a).survivorEquiv.trans (survivorDart C a)
  left_commutes s := after_left C a s
  right_commutes s := after_right C a s

/-- **The subdivision keeps the plane Euler measure.** -/
theorem planarEulerMeasure_map : (map C a).planarEulerMeasure = S.planarEulerMeasure :=
  (contractCut C a).planarEulerMeasure_after.symm.trans (cutIso C a).planarEulerMeasure_eq

end Subdivide

end SymPlGH.Decision.Even.Open
