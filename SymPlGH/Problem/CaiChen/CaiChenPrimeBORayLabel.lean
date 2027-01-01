module

public import SymPlGH.Problem.CaiChen.CaiChenPrimeBORayCapacity
public import SymPlGH.Problem.CaiChen.CaiChenPrimeBOStructural
public import SymPlGH.Problem.CaiChen.CaiChenLegalPurifiedGlobalBO

/-!
# Semantic numeric row labels from prime-purified BO

The row-class capacity bound permits an injective naming of every
active projective ray by a domain colour. This closes the semantic
label premise in the Type Partition theorem. The choice of names is
noncomputable; a polynomial-time label program is a separate resource.
-/

@[expose] public section

namespace SymPlGH.Problem

open scoped Classical

variable {d n : ℕ}

/-- Singleton block orthogonality gives a faithful row ray label. -/
theorem HasPrimePurifiedSingletonBO.exists_faithfulRowRayLabel
    (P : Statement.Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (hBO : HasPrimePurifiedSingletonBO P f)
    (hd : 0 < d) :
    ∃ label : (Fin n → Fin d) → Fin d,
      ∀ first second,
        nonplanarRowVector f first ≠ 0 →
        nonplanarRowVector f second ≠ 0 →
          (label first = label second ↔
            nonplanarRowRayClass P f first =
              nonplanarRowRayClass P f second) := by
  classical
  let rays := nonplanarNonzeroRowRaySet P f
  let Ray := {ray : Submodule P.K (Fin d → P.K) // ray ∈ rays}
  have hcard : Fintype.card Ray ≤ Fintype.card (Fin d) := by
    simpa [Ray, rays] using
      (primePurifiedSingletonBO_nonzeroRowRaySet_card_le
        P f hBO)
  let inject : Ray ↪ Fin d :=
    Classical.choice (Function.Embedding.nonempty_of_card_le hcard)
  let default : Fin d := ⟨0, hd⟩
  let label : (Fin n → Fin d) → Fin d := fun row =>
    if h : projectiveRay P.K (nonplanarRowVector f row) ∈ rays
    then inject ⟨projectiveRay P.K (nonplanarRowVector f row), h⟩
    else default
  refine ⟨label, ?_⟩
  intro first second hfirst hsecond
  have hmem (row : Fin n → Fin d)
      (hrow : nonplanarRowVector f row ≠ 0) :
      projectiveRay P.K (nonplanarRowVector f row) ∈ rays := by
    apply Finset.mem_erase.mpr
    constructor
    · exact (projectiveRay_eq_bot_iff P.K _).not.mpr hrow
    · exact Finset.mem_image.mpr
        ⟨row, Finset.mem_univ _, rfl⟩
  have hleft := hmem first hfirst
  have hright := hmem second hsecond
  change (if h : projectiveRay P.K
          (nonplanarRowVector f first) ∈ rays
        then inject ⟨_, h⟩ else default) =
      (if h : projectiveRay P.K
          (nonplanarRowVector f second) ∈ rays
        then inject ⟨_, h⟩ else default) ↔ _
  simp only [dite_eq_left hleft, dite_eq_left hright]
  constructor
  · intro heq
    have hray : projectiveRay P.K
        (nonplanarRowVector f first) =
        projectiveRay P.K (nonplanarRowVector f second) :=
      congrArg (fun x : Ray => x.val) (inject.injective heq)
    exact Subtype.ext hray
  · intro heq
    have hray : projectiveRay P.K
        (nonplanarRowVector f first) =
        projectiveRay P.K (nonplanarRowVector f second) :=
      congrArg (fun x : NonplanarRowRayClass P f => x.val) heq
    exact congrArg inject (Subtype.ext hray)

/-- On an inhabited domain, global prime-purified BO supplies a
faithful semantic numeric label and Type Partition for each generated
table, without a finite-frame hypothesis. -/
theorem NonplanarRealizable.exists_rowRayTypePartition_of_primeGlobalBO
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPrimePurifiedGlobalBO P L)
    (hd : 0 < d)
    {f : (Fin (n + 1) → Fin d) → P.K}
    (hf : NonplanarRealizable L (n + 1) f) :
    ∃ label : (Fin n → Fin d) → Fin d,
      (∀ first second,
        nonplanarRowVector f first ≠ 0 →
        nonplanarRowVector f second ≠ 0 →
          (label first = label second ↔
            nonplanarRowRayClass P f first =
              nonplanarRowRayClass P f second)) ∧
      CaiChen.IsPrefixTypePartition
        (fun row : Fin n → Fin d =>
          nonplanarRowVector f row ≠ 0) label := by
  obtain ⟨label, hlabel⟩ :=
    (hBO n f hf).exists_faithfulRowRayLabel P f hd
  exact ⟨label, hlabel,
    hf.rowRayTypePartition_of_primeGlobalBO
      P L hBO label hlabel⟩

/-- The paper's legal, jointly printed BO criterion supplies one
Mal'tsev operation preserving every generated PP support. -/
theorem HasPaperPurifiedBO.commonMalTsev
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L) :
    ∃ operation : Fin d → Fin d → Fin d → Fin d,
      IsMalTsev operation ∧
      ∀ (arity : ℕ)
        (relation : (Fin arity → Fin d) → Prop),
        NonplanarPPRelation P L arity relation →
          PreservesRelation operation relation := by
  exact ((primeGlobalBO_iff_paperPurifiedBO P L).mpr hBO).commonMalTsev P L

/-- The same paper-style BO criterion supplies semantic Type
Partition and a faithful bounded row-class name on every generated
table, when the domain is inhabited. -/
theorem NonplanarRealizable.exists_rowRayTypePartition_of_paperBO
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (hd : 0 < d)
    {f : (Fin (n + 1) → Fin d) → P.K}
    (hf : NonplanarRealizable L (n + 1) f) :
    ∃ label : (Fin n → Fin d) → Fin d,
      (∀ first second,
        nonplanarRowVector f first ≠ 0 →
        nonplanarRowVector f second ≠ 0 →
          (label first = label second ↔
            nonplanarRowRayClass P f first =
              nonplanarRowRayClass P f second)) ∧
      CaiChen.IsPrefixTypePartition
        (fun row : Fin n → Fin d =>
          nonplanarRowVector f row ≠ 0) label := by
  exact hf.exists_rowRayTypePartition_of_primeGlobalBO
    P L ((primeGlobalBO_iff_paperPurifiedBO P L).mpr hBO) hd

end SymPlGH.Problem
