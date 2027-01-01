module

public import SymPlGH.Decision.Compile.Bal.Univ.SymComplete
public import SymPlGH.Decision.Compile.Bal.Complete
public import SymPlGH.Decision.Compile.Bal.Queries
public import SymPlGH.Decision.Compile.Bal.Univ.UnivQ

/-!
# Universal lists keep the listed checks

Lemmas 43.1 and 43.2, completeness direction, with Theorem 45.2 (the universal diagram lists are
computed first). Replacing the diagram list of every query of a shape by its universal
list (`Shape.univQ`) keeps the listed checks of data passing the checks of the word lemma, as soon as
every pair of words entering the spaces `H` is a query and the symmetric maps have jointly faithful
ordinary readings (`Model.listedChecksAt_univ`): the universal lists span by
`Model.sym_le_span_lvals`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Compile Univ

namespace Model

variable {s : Shape} {A : ℕ → FM} {M : Model s A} {Dt : M.WData}

/-- Jointly faithful fibres stay jointly faithful after changing the queries. -/
theorem JointFibres.withQ (hJ : M.JointFibres Dt) (qs : List (List ℕ × List ℕ × List (List ℕ))) :
    (M.withQ qs).JointFibres (Dt.withQ qs) := by
  obtain ⟨a, n, T, Φ, ha, hn, hT, hinj, hval⟩ := hJ
  exact ⟨a, n, T, Φ, ha, hn, hT, hinj, fun u U V f h i => hval u U V f ((tv_withQ qs u).symm.trans h) i⟩

/-- The query list with the universal diagram lists. -/
abbrev univQs (s : Shape) : List (List ℕ × List ℕ × List (List ℕ)) :=
  s.queries.map fun e => (e.1, e.2.1, s.univQ e.1 e.2.1)

/-- **Universal lists keep the listed checks** (Lemmas 43.1 and 43.2 and Theorem 45.2). -/
theorem listedChecksAt_univ (hD : Dt.Matches) (hS : M.SlotsRead) (hok : s.SymShapeOK)
    (hJ : M.JointFibres Dt) (ch : AppendChecks Dt.sym Dt.bs Dt.P Dt.E Dt.gens)
    (hg : ∀ (X Y : Word (s.Sym ⊕ s.Rem)), ∀ g ∈ Dt.G X Y,
      (∀ a, SlideWord Dt.P (.letter a) g) ∧ ContextTest Dt.sym Dt.bs Dt.P Dt.E g)
    (hq : ∀ p ∈ M.hpairs Dt, ∃ e ∈ s.queries, s.canonS e.1 = p.1 ∧ s.canonS e.2.1 = p.2) :
    (M.withQ (univQs s)).ListedChecksAt (Dt.withQ (univQs s)) := by
  refine listed_of_appendChecks (hS.withQ _) (hD.withQ _)
    (spanChecks_of (hD.withQ _) fun p hp => ?_) ch hg
  rw [hpairs_withQ] at hp
  obtain ⟨e, he, h1, h2⟩ := hq p hp
  have he' : (e.1, e.2.1, s.univQ e.1 e.2.1) ∈ (s.withQueries (univQs s)).queries :=
    List.mem_map.2 ⟨e, he, rfl⟩
  have hP := s.prefixOK_univQ hok e.1 e.2.1
  have hw1 : wB (decW e.1) = wordB (s.canonS e.1) := wB_wS hok.nsym _
  have hw2 : wB (decW e.2.1) = wordB (s.canonS e.2.1) := wB_wS hok.nsym _
  rw [hw1, hw2] at hP
  have hok' : (s.withQueries (univQs s)).SymShapeOK := ⟨hok.nsym, hok.two, hok.dim, hok.cup0, hok.cup1⟩
  have key := (M.withQ (univQs s)).sym_le_span_lvals (Dt := Dt.withQ (univQs s)) (hD.withQ _) (hS.withQ _)
    hok' (hJ.withQ _) he' (by exact hP)
  obtain ⟨p1, p2⟩ := p
  simp only at h1 h2
  subst h1 h2
  exact key

end Model

end SymPlGH.Decision.Compile.Bal
