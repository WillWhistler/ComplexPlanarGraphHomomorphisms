module

public import SymPlGH.Problem.Twin.TwinExpansion

/-!
# Well-founded assembly of the planar GH route

The route reasons about a fixed matrix through a
finite branch. A branch may contain presentations that temporarily
increase the number of colours, so only its genuine derived members
are required to have smaller measure than the branch root. A branch
certificate records its terminal FP or hardness proof, or the exact
implication that assembles the decisions of its smaller members.

This module proves the induction rule at the public challenge's FP
and adaptive-Turing-hardness predicates. It assumes certificates for
each member; it makes no assertion that the research case division has
supplied them.
-/

@[expose] public section

namespace SymPlGH.GHStatement

/-- A fixed exact planar GH problem on some finite colour domain. -/
abbrev GHMember := Σ q : ℕ, Presentation q

/-- The twin measure of a member. -/
noncomputable def GHMember.measure (member : GHMember) : ℕ ×ₗ ℕ :=
  twinMeasure member.2.interaction

/-- The member is `#P`-hard or polynomial-time computable. -/
def GHMember.decision (member : GHMember) : Prop :=
  IsTuringHard member.2 ∨ HasPolynomialTimeAlgorithm member.2

/-- The measure order on GH members is well founded. -/
theorem GHMember.measure_wellFounded :
    WellFounded
      (fun smaller larger : GHMember =>
        smaller.measure < larger.measure) :=
  InvImage.wf GHMember.measure twinMeasure_wellFounded

/-- A verified terminal branch at a fixed matrix. A genuine descent
provides both directions: an FP evaluator when
all children are in FP, and a hardness transfer from any hard child.
Every child is strictly below the branch root. Presentations and
hardness-only transfers may occur in the proofs of these fields, but
are not silently treated as descents. -/
inductive GHBranchCertificate (member : GHMember) : Prop where
  | hard (proof : IsTuringHard member.2) : GHBranchCertificate member
  | fp (proof : HasPolynomialTimeAlgorithm member.2) :
      GHBranchCertificate member
  | descent (children : List GHMember)
      (smaller : ∀ child ∈ children,
        child.measure < member.measure)
      (fp_of_all :
        (∀ child ∈ children,
          HasPolynomialTimeAlgorithm child.2) →
        HasPolynomialTimeAlgorithm member.2)
      (hard_of_any : ∀ child ∈ children,
        IsTuringHard child.2 → IsTuringHard member.2) :
      GHBranchCertificate member

private theorem children_all_fp_or_one_hard
    (children : List GHMember)
    (decided : ∀ child ∈ children, child.decision) :
    (∀ child ∈ children,
      HasPolynomialTimeAlgorithm child.2) ∨
      ∃ child ∈ children, IsTuringHard child.2 := by
  induction children with
  | nil =>
      left
      intro child hchild
      cases hchild
  | cons head tail ih =>
      have hhead := decided head (by simp)
      have htail : ∀ child ∈ tail, child.decision := by
        intro child hchild
        exact decided child (by simp [hchild])
      rcases hhead with hard | fp
      · right
        exact ⟨head, by simp, hard⟩
      · rcases ih htail with allFP | someHard
        · left
          intro child hchild
          rcases List.mem_cons.mp hchild with rfl | htailChild
          · exact fp
          · exact allFP child htailChild
        · right
          obtain ⟨child, hchild, hard⟩ := someHard
          exact ⟨child, by simp [hchild], hard⟩

/-- The induction rule: verified branches for all fixed
presentations decide every fixed presentation. -/
theorem ghDecision_of_branchCertificates
    (branches : ∀ member : GHMember,
      GHBranchCertificate member) :
    ∀ member : GHMember, member.decision := by
  intro member
  apply GHMember.measure_wellFounded.induction member
  intro current ih
  cases branches current with
  | hard proof => exact Or.inl proof
  | fp proof => exact Or.inr proof
  | descent children smaller fp_of_all hard_of_any =>
      have hchildren : ∀ child ∈ children, child.decision := by
        intro child hchild
        exact ih child (smaller child hchild)
      rcases children_all_fp_or_one_hard children hchildren with
        allFP | ⟨child, hchild, hard⟩
      · exact Or.inr (fp_of_all allFP)
      · exact Or.inl (hard_of_any child hchild hard)

/-- If the fixed-field coverage theorem and all route branches are
provided, the resulting theorem has exactly the new GH challenge's
universal statement. -/
theorem ghDichotomy_of_branchCertificates
    (coverage : PresentationCoverage)
    (branches : ∀ member : GHMember,
      GHBranchCertificate member) :
    DichotomyStatement := by
  refine ⟨coverage, ?_⟩
  intro q P
  exact ghDecision_of_branchCertificates branches ⟨q, P⟩

end SymPlGH.GHStatement
