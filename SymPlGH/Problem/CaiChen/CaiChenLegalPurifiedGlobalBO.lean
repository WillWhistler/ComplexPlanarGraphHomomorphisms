module

public import SymPlGH.Problem.CaiChen.CaiChenPrintedPurificationNormalization

/-!
# Legal and prime-coordinate global Block Orthogonality

Each finite family of generated tables admits an admissible generator
tuple and a positive integer scale for each component, producing pure
tables. Global BO for those legally normalized tables is equivalent to
the singleton prime-coordinate BO condition. Duplicate family members
and the empty family are allowed here; their inclusion does not change
the condition.
-/

@[expose] public section

namespace SymPlGH.Problem

variable {d : ℕ}

/-- Every finite family of generated tables has one jointly chosen
admissible generator tuple and pure tablewise normalizations that
satisfy Cai–Chen Block Orthogonality. -/
def HasLegallyPurifiedGlobalBO
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d) : Prop :=
  ∀ (I : Type) [Finite I]
      (rowArity : I → ℕ)
      (family : (i : I) →
        (Fin (rowArity i + 1) → Fin d) → P.K),
    (∀ i,
      NonplanarRealizable L (rowArity i + 1) (family i)) →
    ∃ (J : Type) (_ : Fintype J)
      (data : AdmissibleGeneratorTuple (J := J)
        P rowArity family)
      (scale : I → ℕ),
      (∀ i, 0 < scale i) ∧
      (∀ i assignment,
        IsPureComplexValue
          ((scale i : ℂ) *
            data.printedTable P rowArity family
              i assignment)) ∧
      ∀ i,
        CaiChenTableBO
          (fun assignment => (scale i : ℂ) *
            data.printedTable P rowArity family
              i assignment)

/-- The legal finite-family BO condition is exactly the singleton
prime-coordinate BO condition. The forward direction uses a singleton
family; the reverse direction constructs one joint generator tuple and
normalizes each of its components. -/
theorem primeGlobalBO_iff_legallyPurifiedGlobalBO
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d) :
    HasPrimePurifiedGlobalBO P L ↔
      HasLegallyPurifiedGlobalBO P L := by
  constructor
  · intro hprime I _ rowArity family hactual
    obtain ⟨J, hJ, ⟨data⟩⟩ :=
      exists_admissibleGeneratorTuple
        P rowArity family
    letI : Fintype J := hJ
    have hnormalize (i : I) :
        ∃ scale : ℕ, 0 < scale ∧
          ∀ assignment,
            IsPureComplexValue
              ((scale : ℂ) *
                data.printedTable P rowArity family
                  i assignment) :=
      data.exists_pure_normalization
        P rowArity family i
    choose scale hscale hpure using hnormalize
    refine ⟨J, hJ, data, scale, hscale, hpure, ?_⟩
    intro i
    apply (data.componentBO_iff_primeBO
      P rowArity family i (scale i)
        (by exact_mod_cast (hscale i).ne')).mpr
    exact hprime (rowArity i) (family i) (hactual i)
  · intro hlegal arity f hf
    obtain ⟨J, hJ, data, scale, hscale, _, hBO⟩ :=
      hlegal Unit (fun _ => arity)
        (fun _ => f) (fun _ => hf)
    letI : Fintype J := hJ
    exact (data.componentBO_iff_primeBO
      P (fun _ : Unit => arity)
      (fun _ => f) () (scale ())
      (by exact_mod_cast (hscale ()).ne')).mp
        (hBO ())

/-- A unary table has only one row, so its singleton BO condition is
automatic. This reconciles the uniform `arity + 1` interface with the
paper's convention of testing only arities at least two. -/
theorem unary_hasPrimePurifiedSingletonBO
    (P : Statement.Presentation d)
    (f : (Fin (0 + 1) → Fin d) → P.K) :
    HasPrimePurifiedSingletonBO P f := by
  obtain ⟨pure, hpure⟩ := exists_primeGroupPurification
    P (presentationComplexEmbedding P)
      (fun _ : Unit => 0) (singletonRowFamily f)
  refine ⟨pure, hpure, ?_, ?_⟩
  · intro left right
    have hrows : left = right :=
      funext (fun i => Fin.elim0 i)
    subst right
    left
    refine ⟨1, one_pos, ?_⟩
    intro colour
    simp
  · intro left right
    have hrows : left = right :=
      funext (fun i => Fin.elim0 i)
    subst right
    left
    refine ⟨1, one_ne_zero, ?_⟩
    intro colour
    simp

/-- The paper-style quantification: nonempty tuples of pairwise
distinct generated tables, with BO tested only for arity at least two.
The finite generated-family condition above also permits duplicates
and unary tables; the theorem below proves the same BO property. -/
def HasPaperPurifiedBO
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d) : Prop :=
  ∀ (I : Type) [Finite I] [Nonempty I]
      (rowArity : I → ℕ)
      (family : (i : I) →
        (Fin (rowArity i + 1) → Fin d) → P.K),
    Function.Injective
      (fun i : I =>
        (⟨rowArity i, family i⟩ :
          Σ n : ℕ,
            (Fin (n + 1) → Fin d) → P.K)) →
    (∀ i,
      NonplanarRealizable L (rowArity i + 1) (family i)) →
    ∃ (J : Type) (_ : Fintype J)
      (data : AdmissibleGeneratorTuple (J := J)
        P rowArity family)
      (scale : I → ℕ),
      (∀ i, 0 < scale i) ∧
      (∀ i assignment,
        IsPureComplexValue
          ((scale i : ℂ) *
            data.printedTable P rowArity family
              i assignment)) ∧
      ∀ i, 1 ≤ rowArity i →
        CaiChenTableBO
          (fun assignment => (scale i : ℂ) *
            data.printedTable P rowArity family
              i assignment)

/-- Prime-coordinate global Block Orthogonality is equivalent to the paper's purified Block
    Orthogonality. -/
theorem primeGlobalBO_iff_paperPurifiedBO
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d) :
    HasPrimePurifiedGlobalBO P L ↔
      HasPaperPurifiedBO P L := by
  constructor
  · intro hprime I _ _ rowArity family _ hactual
    obtain ⟨J, hJ, data, scale, hscale, hpure, hBO⟩ :=
      (primeGlobalBO_iff_legallyPurifiedGlobalBO
        P L).mp hprime I rowArity family hactual
    exact ⟨J, hJ, data, scale, hscale, hpure,
      fun i _ => hBO i⟩
  · intro hpaper arity f hf
    by_cases hunary : arity = 0
    · subst arity
      exact unary_hasPrimePurifiedSingletonBO P f
    · have hpositive : 1 ≤ arity := by omega
      have hinjective : Function.Injective
          (fun i : Unit =>
            (⟨(fun _ : Unit => arity) i,
              (fun _ : Unit => f) i⟩ :
              Σ n : ℕ,
                (Fin (n + 1) → Fin d) → P.K)) := by
        intro first second _
        exact Subsingleton.elim first second
      obtain ⟨J, hJ, data, scale, hscale, _, hBO⟩ :=
        hpaper Unit (fun _ => arity)
          (fun _ => f) hinjective (fun _ => hf)
      letI : Fintype J := hJ
      exact (data.componentBO_iff_primeBO
        P (fun _ : Unit => arity)
          (fun _ => f) () (scale ())
          (by exact_mod_cast (hscale ()).ne')).mp
            (hBO () hpositive)

end SymPlGH.Problem
