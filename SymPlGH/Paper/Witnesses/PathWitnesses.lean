module

public import SymPlGH.Paper.Witnesses.PathWeights
public import SymPlGH.Paper.Witnesses.ColourWitnesses

/-!
# The native witnesses of a coordinate, path convention

A native witness in the path convention (Section 48) is a colouring, an
index path through the integer transition tables of the edges in their public
order, and one residue below the absolute value of each factor of its weight,
the last factor being the unit coordinate. Its sign is the sign of the weight.
Summing the paths for fixed colours gives the colour weight, so the imbalance
is again `D₀ D^|E|` times the coordinate `j` of the value.

In the choice tree the path is read after the colours, one block of
`Nat.size d` bits per index; the residues are the mixed-radix digits of one
rank below the absolute weight.
-/

@[expose] public section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.GHStatement.CountingEvaluation

variable {q : ℕ} (P : Presentation q) (j : Fin P.field.dimension)

/-- The factors of the weight of a colouring and an index path at a plane graph. -/
def pathFactors (G : PlaneGraphInput) (σ : Fin G.val.vertices → Fin q)
    (p : Fin G.val.edges.length → Fin P.field.dimension) : List ℤ :=
  listPathFactors (natUnitOf P) (edgeTables P (inputSrc G) (inputDst G) σ) j (indexList p)

theorem prod_pathFactors (G : PlaneGraphInput) (σ : Fin G.val.vertices → Fin q)
    (p : Fin G.val.edges.length → Fin P.field.dimension) :
    (pathFactors P j G σ p).prod =
      pathWeight P G.val.vertices G.val.edges.length (inputSrc G) (inputDst G) j σ p := by
  rw [pathFactors, prod_listPathFactors, pathWeight_eq_listPathWeight]

theorem natAbs_list_prod : ∀ l : List ℤ, (l.prod).natAbs = (l.map Int.natAbs).prod
  | [] => rfl
  | a :: l => by simp [Int.natAbs_mul, natAbs_list_prod l]

/-- The residue tuples of a list of factors: one residue below each absolute factor. -/
def residueTuples (Fs : List ℤ) : Finset (List ℕ) :=
  (Finset.range (Fs.map Int.natAbs).prod).image (mixedDigits (Fs.map Int.natAbs))

theorem card_residueTuples (Fs : List ℤ) : (residueTuples Fs).card = (Fs.prod).natAbs := by
  rw [residueTuples, Finset.card_image_of_injOn, Finset.card_range, natAbs_list_prod]
  intro a ha b hb h
  have ha' := mixedValue_mixedDigits (Finset.mem_range.mp ha)
  have hb' := mixedValue_mixedDigits (Finset.mem_range.mp hb)
  rw [← ha', ← hb']
  exact congrArg _ h

theorem indexList_injective {m d : ℕ} : Function.Injective (indexList (m := m) (d := d)) := by
  intro p p' h
  funext t
  have := congrArg (fun l => l[t.val]?) h
  simp [indexList] at this
  exact Fin.ext this

/-- The weight of a colouring with an index path at a plane graph. -/
def pathWeightAt (G : PlaneGraphInput) (x : (Fin G.val.vertices → Fin q) × (Fin G.val.edges.length →
    Fin P.field.dimension)) : ℤ :=
  pathWeight P G.val.vertices G.val.edges.length (inputSrc G) (inputDst G) j x.1 x.2

/-- **The native witnesses** of sign `pos` of the coordinate `j` at a plane
graph, path convention: colours in vertex order, an index path in edge order,
and one residue per factor of its weight. -/
noncomputable def pathWitnesses (pos : Bool) (G : PlaneGraphInput) :
    Finset ((List ℕ × List ℕ) × List ℕ) :=
  ((Finset.univ.filter (fun x => if pos then 0 < pathWeightAt P j G x else pathWeightAt P j G x <
      0)).sigma
    (fun x => residueTuples (pathFactors P j G x.1 x.2))).map
    ⟨fun w => ((colourList w.1.1, indexList w.1.2), w.2), by
      rintro ⟨⟨σ, p⟩, r⟩ ⟨⟨τ, p'⟩, s⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨⟨h1, h2⟩, rfl⟩ := h
      rw [colourList_injective h1, indexList_injective h2]⟩

theorem mem_pathWitnesses (pos : Bool) (G : PlaneGraphInput) (w : (List ℕ × List ℕ) × List ℕ) :
    w ∈ pathWitnesses P j pos G ↔ ∃ (σ : Fin G.val.vertices → Fin q)
      (p : Fin G.val.edges.length → Fin P.field.dimension),
      w.1 = (colourList σ, indexList p) ∧
      (if pos then 0 < pathWeightAt P j G (σ, p) else pathWeightAt P j G (σ, p) < 0) ∧
      w.2 ∈ residueTuples (pathFactors P j G σ p) := by
  constructor
  · intro h
    simp only [pathWitnesses, Finset.mem_map, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ,
      true_and] at h
    obtain ⟨⟨⟨σ, p⟩, r⟩, ⟨hs, hr⟩, rfl⟩ := h
    exact ⟨σ, p, rfl, hs, hr⟩
  · rintro ⟨σ, p, h1, hs, hr⟩
    simp only [pathWitnesses, Finset.mem_map, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact ⟨⟨(σ, p), w.2⟩, ⟨hs, hr⟩, show ((colourList σ, indexList p), w.2) = w by rw [← h1]⟩

/-- **The imbalance of the native path witnesses** equals that of the colour
witnesses, `D₀ D^|E|` times the coordinate `j` of the value. -/
theorem imbalance_pathWitnesses (G : PlaneGraphInput) :
    imbalance (pathWitnesses P j true G) (pathWitnesses P j false G) =
      imbalance (colourWitnesses P j true G) (colourWitnesses P j false G) := by
  have key : ∀ pos, (pathWitnesses P j pos G).card =
      (weightWitnesses (pathWeightAt P j G) pos).card := by
    intro pos
    rw [pathWitnesses, Finset.card_map, weightWitnesses, Finset.card_sigma, Finset.card_sigma]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [card_residueTuples, prod_pathFactors, Finset.card_range]
    rfl
  unfold imbalance colourWitnesses
  rw [key, key, Finset.card_map, Finset.card_map, card_weightWitnesses_sub,
      card_weightWitnesses_sub,
    Fintype.sum_prod_type]
  rfl

end SymPlGH.Paper.Witnesses
