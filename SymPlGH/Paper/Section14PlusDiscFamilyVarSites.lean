module

public import SymPlGH.Paper.Section14PlusDiscFamilyVarAt
public import SymPlGH.Paper.Section14PlusDiscFamilySymbolic

/-!
# Variable addresses at positions of the family (Lemma 14.36)

The list here is in prefix order, including the entries hidden by the pruning
of a pairing. Its weights count variables of local tensors only.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record
open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite

/-- Compose two addresses. The outer prefix contributes the first variables. -/
theorem VarsAt.descend {n : ℕ} {S : CouponSignature n} {x y z : CExpr S} {p q : List Step}
    {i j : ℕ} (h : VarsAt y z p i) (h' : VarsAt x y q j) :
    VarsAt x z (p ++ q) (i + j) := by
  induction h with
  | here => simpa using h'
  | compL _ ih => exact .compL ih
  | compR _ ih => rw [Nat.add_assoc]; exact .compR ih
  | tensorL _ ih => exact .tensorL ih
  | tensorR _ ih => rw [Nat.add_assoc]; exact .tensorR ih

variable {P : PlusData}

abbrev VarSite (P : PlusData) := Disc Letter (Section14Composite.Piece P) × List Step

/-- Number of variables written at the site, excluding the subdiscs. -/
def siteVarWeight (e : VarSite P) : ℕ := ((discLocals e.1).flatMap CExpr.varKinds).length

/-- Extend every address by a common path from a new root. -/
def prependSite (q : List Step) (e : VarSite P) : VarSite P := (e.1, q ++ e.2)

theorem siteVarWeight_map (l : List (VarSite P)) (q : List Step) :
    (l.map (prependSite q)).map siteVarWeight = l.map siteVarWeight := by
  rw [List.map_map]
  rfl

variable (Cat : PlusCatalogue P) (ws : WordProgram)

/-- The prefix totals give the positions of the variables in a compressed expression,
counting from an initial index `i`. -/
def VarSitesAt (c : CExpr P.R.signature) (i : ℕ) (F : List (VarSite P)) : Prop :=
  ∀ e ∈ F, ∃ a b, F = a ++ e :: b ∧
    VarsAt (flatten Cat ws (e.1.term (plusKinds Cat ws))) c e.2 (i + (a.map siteVarWeight).sum)

variable {Cat ws} {c c' : CExpr P.R.signature} {i : ℕ} {F G : List (VarSite P)}

theorem VarSitesAt.nil : VarSitesAt Cat ws c i [] := by
  intro e he
  simp at he

theorem VarSitesAt.above {q : List Step} (h : VarSitesAt Cat ws c 0 F) (hp : VarsAt c c' q i) :
    VarSitesAt Cat ws c' i (F.map (prependSite q)) := by
  intro e he
  obtain ⟨e, hm, rfl⟩ := List.mem_map.mp he
  obtain ⟨a, b, rfl, ht⟩ := h e hm
  rw [Nat.zero_add] at ht
  refine ⟨a.map (prependSite q), b.map (prependSite q), ?_, ?_⟩
  · simp only [List.map_append, List.map_cons]
  · rw [siteVarWeight_map]
    exact hp.descend ht

theorem VarSitesAt.append (h : VarSitesAt Cat ws c 0 F) (h' : VarSitesAt Cat ws c (F.map siteVarWeight).sum G) :
    VarSitesAt Cat ws c 0 (F ++ G) := by
  intro e he
  rcases List.mem_append.mp he with h₁ | h₂
  · obtain ⟨a, b, rfl, ht⟩ := h e h₁
    exact ⟨a, b ++ G, by simp, ht⟩
  · obtain ⟨a, b, rfl, ht⟩ := h' e h₂
    refine ⟨F ++ a, b, by simp, ?_⟩
    rw [Nat.zero_add, List.map_append, List.sum_append]
    exact ht

theorem VarSitesAt.root (d : Disc Letter (Section14Composite.Piece P))
    (h : VarSitesAt Cat ws (flatten Cat ws (d.term (plusKinds Cat ws))) (siteVarWeight (d, [])) F) :
    VarSitesAt Cat ws (flatten Cat ws (d.term (plusKinds Cat ws))) 0 ((d, []) :: F) := by
  intro e he
  rcases List.mem_cons.mp he with rfl | he'
  · exact ⟨[], F, rfl, .here⟩
  · obtain ⟨a, b, rfl, ht⟩ := h e he'
    refine ⟨(d, []) :: a, b, rfl, ?_⟩
    rw [Nat.zero_add, List.map_cons, List.sum_cons]
    exact ht

end SymPlGH.Paper.Section14Record
