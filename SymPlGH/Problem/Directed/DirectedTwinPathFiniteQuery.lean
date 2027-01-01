module

public import SymPlGH.Problem.TypedPoweredPathFiniteQuery
public import SymPlGH.Problem.Directed.DirectedTorsionTwinEdge
public import SymPlGH.Problem.PrimeIsingTypedSideTables

/-!
# Directed same-shore edges with torsion twins

The cross interaction and the matching-grid copy label supply an
actual two-bundle path. Its private tag selects the opposite
shore, and the phase period gives the required directed edge
table on the admitted endpoint colours.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains
open PlanarHom.FiniteLanguageAliases
open PlanarHom.FixedRealRootRestrictions
open PlanarHom.TypedGadgetAppend
open SymPlGH.TypedIncidence
open SymPlGH.Reduction.Exact
open scoped Classical

variable {l r : ℕ} {S Y K : Type} [Fintype S] [Fintype Y] [Field K]
variable (site : Fin l → S) (right : Fin r ≃ S × Y)
variable (a : Fin l → K) (c : Fin r → K) (Ψ V : S → S → K)

/-- The bipartite grid with its torsion endpoint factors. -/
def torsionTwinCrossTable : Matrix (Fin (l + r)) (Fin (l + r)) K :=
  symmetricBlock (fun x z => a x * c z * Ψ (site x) (right z).1 * V (site x) (right z).1)

/-- A matching-grid edge retains the original torsion phases. -/
def torsionTwinCopyTable : Matrix (Fin (l + r)) (Fin (l + r)) K :=
  symmetricBlock (fun y z => if site y = (right z).1 then a y * c z * Ψ (site y) (right z).1 else 0)

/-- Pad the directed left table by zero outside the permitted shore. -/
def directedTwinCrossTable (m : ℕ) : Matrix (Fin (l + r)) (Fin (l + r)) K :=
  fun i j => leftShoreTable (r := r) (fun x => leftShoreTable (r := r) (fun y =>
    (Fintype.card Y : K) * a x ^ m * (a y ^ m)⁻¹ *
      (Ψ (site x) (site y) / Ψ (site y) (site y)) ^ m * V (site x) (site y) ^ m) j) i

/-- The restricted powered path table of the torsion twin tables is the directed twin cross table. -/
theorem directedTwinCrossTable_path {period m n : ℕ} (positive : 0 < n)
    (divides : period ∣ m + n) (leftPhase : ∀ x, a x ^ period = 1)
    (rightPhase : ∀ z, c z ^ period = 1) (diagonalPhase : ∀ s, Ψ s s ^ period = 1)
    (x y : Fin l) :
    restrictedPoweredPathTable (torsionTwinCrossTable site right a c Ψ V)
      (torsionTwinCopyTable site right a c Ψ) (crossDomains l r 1) m n
      (Fin.castAdd r x) (Fin.castAdd r y) =
      directedTwinCrossTable (r := r) (Y := Y) site a Ψ V m (Fin.castAdd r x) (Fin.castAdd r y) := by
  classical
  let f (z : Fin (l + r)) := indicator (crossDomains l r 1) z *
    ((torsionTwinCrossTable site right a c Ψ V (Fin.castAdd r x) z) ^ m *
      (torsionTwinCopyTable site right a c Ψ z (Fin.castAdd r y)) ^ n)
  change (∑ z, f z) = _
  rw [Fintype.sum_equiv finSumFinEquiv.symm f (f ∘ finSumFinEquiv) (by simp),
    Fintype.sum_sum_type]
  change ((∑ z : Fin l, f (Fin.castAdd r z)) + ∑ z : Fin r, f (Fin.natAdd l z)) = _
  simpa [f, crossDomains, Bipartite.domains, indicator, torsionTwinCrossTable, torsionTwinCopyTable,
    directedTwinCrossTable, leftShoreTable] using
    directedTorsionTwinEdge_value site right a c Ψ V positive divides
      leftPhase rightPhase diagonalPhase x y

theorem castAdd_exists_of_leftDomain (i : Fin (l + r))
    (hi : i ∈ crossDomains l r 0) : ∃ x : Fin l, Fin.castAdd r x = i := by
  obtain ⟨c, rfl⟩ := finSumFinEquiv.surjective i
  rcases c with x | y
  · exact ⟨x, rfl⟩
  · change Fin.natAdd l y ∈ crossDomains l r 0 at hi
    simp [crossDomains, Bipartite.domains] at hi

/-- The displayed directed interaction is adjoined by a checked
planar substitution, with both old terminals on the left and the
single new junction on the right. -/
def directedTwinCrossAppendStructuredFiniteQuery [Algebra ℚ K]
    {b u dimension : ℕ} (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin b → Matrix (Fin (l + r)) (Fin (l + r)) K)
    (U : Fin u → Fin (l + r) → K)
    (B : Fin b → Fin 2 → Fin 2 → Prop) (T : Fin u → Fin 2 → Prop)
    (source copy : Fin b)
    (hSource : M source = torsionTwinCrossTable site right a c Ψ V)
    (hCopy : M copy = torsionTwinCopyTable site right a c Ψ)
    (sourcePolicy : B source 0 1) (copyPolicy : B copy 1 0)
    {period m n : ℕ} (positive : 0 < n) (divides : period ∣ m + n)
    (leftPhase : ∀ x, a x ^ period = 1) (rightPhase : ∀ z, c z ^ period = 1)
    (diagonalPhase : ∀ s, Ψ s s ^ period = 1) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (EncodedGraph (appendOne B (fun x y => x = 0 ∧ y = 0)) T))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // EncodedGraph (appendOne B (fun x y => x = 0 ∧ y = 0)) T g} =>
        totalEvaluation (appendOne M (directedTwinCrossTable (r := r) (Y := Y) site a Ψ V m))
          (extendedUnaries U (crossDomains l r)) (fun _ => 1) g.val)
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U (crossDomains l r)) (fun _ => 1) g.val) := by
  refine coloredAppendStructuredFiniteQuery_on_domains basis (poweredPath m n)
    (bundleLabels m n source copy) (fun _ => 1) (poweredPath_planar m n)
    M U (crossDomains l r) B T (fun x y => x = 0 ∧ y = 0) 0 ?_
    (directedTwinCrossTable (r := r) (Y := Y) site a Ψ V m) ?_
  · intro x y hh e
    obtain ⟨rfl, rfl⟩ := hh
    refine Fin.addCases ?_ ?_ e
    · intro i
      simpa [bundleLabels, TwoTerminal.extend] using sourcePolicy
    · intro i
      simpa [bundleLabels, TwoTerminal.extend] using copyPolicy
  · intro x y hh i hi j hj
    obtain ⟨rfl, rfl⟩ := hh
    obtain ⟨x, rfl⟩ := castAdd_exists_of_leftDomain i hi
    obtain ⟨y, rfl⟩ := castAdd_exists_of_leftDomain j hj
    rw [poweredPath_value, hSource, hCopy]
    exact directedTwinCrossTable_path site right a c Ψ V positive divides
      leftPhase rightPhase diagonalPhase x y

end SymPlGH.TwoSorted
