module

public import SymPlGH.Assembly.Conditional
public import SymPlGH.Structure.Lift.Tests
public import SymPlGH.Structure.Sheet.Presentation
public import SymPlGH.Problem.Public.PublicFiniteQueryDescent

/-!
# The complex table of an edge problem and its structural predicates

Sections 2, 20 and 40. The tests of the structural
reduction are read on the complex table `EdgeProblem.entry`. `Transfers S T`
records the two consequences of reductions both ways that `Frontier` uses.
-/

@[expose] public section

namespace SymPlGH.Assembly

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure

namespace EdgeProblem

/-- The colours of the left shore (all colours in ordinary mode). -/
def rows : EdgeProblem → ℕ
  | .ordinary (q := q) _ => q
  | .sorted (l := l) _ _ => l

/-- The colours of the right shore (all colours in ordinary mode). -/
def cols : EdgeProblem → ℕ
  | .ordinary (q := q) _ => q
  | .sorted (r := r) _ _ => r

/-- The complex table of the edge, through the fixed embedding of its field. -/
noncomputable def entry : (S : EdgeProblem) → Fin S.rows → Fin S.cols → ℂ
  | .ordinary P => fun x y => P.field.complexEmbedding (P.interaction.table x y)
  | .sorted F B => fun x y => F.complexEmbedding (B x y)

/-- Every entry is nonzero. -/
def ZeroFree (S : EdgeProblem) : Prop := ∀ x y, S.entry x y ≠ 0

/-- Lemma 18.4: after specialization every entry is a root of unity times
a positive rational. -/
def Specialized (S : EdgeProblem) : Prop :=
  ∀ x y, ∃ (φ : ℂ) (c : ℚ), IsOfFinOrder φ ∧ 0 < c ∧ S.entry x y = φ * c

/-- Both shores are inhabited. -/
def Inhabited (S : EdgeProblem) : Prop := 0 < S.rows ∧ 0 < S.cols

/-- The class tests of Theorem 20.2 on the edge. -/
def M1Pass (S : EdgeProblem) : Prop := SymPlGH.Structure.M1Pass S.entry

/-- The profile laws of the edge on both shores. -/
def ProfileLaws (S : EdgeProblem) : Prop := SymPlGH.Structure.ProfileLaws S.entry

/-- The edge is of the kind reached by the lift (Sections 20 and 40). -/
def Lifted (S : EdgeProblem) : Prop := LiftedTable S.entry

/-- A presentation is in the mode of the edge: ordinary in ordinary mode,
any in sorted mode (Theorem 24.2). -/
def InMode : (S : EdgeProblem) → GridPresentation S.entry → Prop
  | .ordinary _, G => G.IsOrdinary
  | .sorted _ _, _ => True

/-- A presentation in the mode of the edge (Theorem 22.8). -/
def HasPresentation (S : EdgeProblem) : Prop := ∃ G : GridPresentation S.entry, S.InMode G

/-- The test of Section 40: a reduced presentation in the mode of the edge. -/
def M2Pass (S : EdgeProblem) : Prop :=
  ∃ G : GridPresentation S.entry, S.InMode G ∧ G.Reduced

/-- Absorption keeps the mode. -/
theorem inMode_absorb : ∀ {S : EdgeProblem} (G : GridPresentation S.entry), S.InMode G →
    S.InMode G.absorb
  | .ordinary _, G, h => G.absorb_isOrdinary h
  | .sorted _ _, _, _ => trivial

/-- Lemma 25.1: a presentation gives a reduced one, in either mode. -/
theorem m2Pass_of_hasPresentation {S : EdgeProblem} (h : S.HasPresentation) : S.M2Pass :=
  let ⟨G, mode⟩ := h
  ⟨G.absorb, inMode_absorb G mode, G.absorb_reduced⟩

end EdgeProblem

/-- Polynomial time descends from `T` to `S` and hardness ascends from `T`
to `S`: the two consequences of reductions both ways used by `Frontier`. -/
def Transfers (S T : EdgeProblem) : Prop :=
  (HasPolynomialTimeAlgorithm T.member.2 → HasPolynomialTimeAlgorithm S.member.2) ∧
    (IsTuringHard T.member.2 → IsTuringHard S.member.2)

namespace Transfers

/-- Every edge problem transfers to itself. -/
theorem refl (S : EdgeProblem) : Transfers S S := ⟨id, id⟩

/-- Transfers between edge problems compose. -/
theorem trans {S T U : EdgeProblem} (first : Transfers S T) (second : Transfers T U) :
    Transfers S U :=
  ⟨fun fp => first.1 (second.1 fp), fun hard => first.2 (second.2 hard)⟩

/-- Costed public queries both ways give the transfers. -/
theorem of_queries {S T : EdgeProblem}
    (forward : PublicFiniteQuery S.member.2 T.member.2)
    (reverse : PublicFiniteQuery T.member.2 S.member.2) : Transfers S T :=
  ⟨hasPolynomialTimeAlgorithm_of_publicFiniteQuery _ _ forward,
    isTuringHard_of_publicFiniteQuery _ _ reverse⟩

/-- If one edge problem transfers to another and the first is not Turing hard, neither is the
    second. -/
theorem not_hard {S T : EdgeProblem} (h : Transfers S T) (notHard : ¬ IsTuringHard S.member.2) :
    ¬ IsTuringHard T.member.2 :=
  fun hard => notHard (h.2 hard)

end Transfers

end SymPlGH.Assembly
