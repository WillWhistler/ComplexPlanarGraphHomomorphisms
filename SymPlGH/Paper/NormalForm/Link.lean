module

public import SymPlGH.Paper.NormalForm.ValueBipartite
public import SymPlGH.Paper.NormalForm.Multiplicities
public import SymPlGH.Structure.Sheet.Forward

/-!
# The normal form against the vocabulary of Theorems B and C

The Hadamard part of a normal form over the algebraic numbers, with its colours
numbered, is a twinned Hadamard matrix (symmetric for a nonbipartite form, a
twinned Hadamard block for a bipartite one): the matrix `H` with each row and
column repeated as a class of `∑_k n_k` twins with root-of-unity phases, of
scale `1`. These are the Hadamard parts of Theorem B and the
matrices of Theorem C.

For a presentation whose matrix has a normal form, the value of its problem on
a plane multigraph is given by the value formula of the normal form, read over
the algebraic numbers.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure.Grid
open scoped BigOperators

/-- The colours of `α × β` with first coordinate `a` are a copy of `β`. -/
theorem card_subtype_fst_eq {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] (a : α) :
    Fintype.card {y : α × β // y.1 = a} = Fintype.card β :=
  Fintype.card_congr
    { toFun := fun y => y.1.2
      invFun := fun z => ⟨(a, z), rfl⟩
      left_inv := fun ⟨⟨a', z⟩, h⟩ => by subst h; rfl
      right_inv := fun _ => rfl }

theorem card_numbered_class {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] {q : ℕ}
    (e : α × β ≃ Fin q) (a : α) :
    Fintype.card {x : Fin q // (e.symm x).1 = a} = Fintype.card β := by
  rw [← card_subtype_fst_eq (β := β) a]
  exact Fintype.card_congr (e.symm.subtypeEquiv fun _ => Iff.rfl)

namespace NormalForm

variable {X : Type} {A : X → X → Qbar} (F : NormalForm A)

/-- The number of colours of the Hadamard part with multiplicities `n`. -/
abbrev partSize (n : Fin F.twins → ℕ) : ℕ := Fintype.card (F.PartColour n)

/-- The Hadamard part with its colours numbered `0, …, N - 1`. -/
def hadamardPartFin (n : Fin F.twins → ℕ) : Fin (F.partSize n) → Fin (F.partSize n) → Qbar :=
  fun x y => F.hadamardPart n ((Fintype.equivFin _).symm x) ((Fintype.equivFin _).symm y)

/-- **The Hadamard part of a normal form is a twinned Hadamard matrix**: the
symmetric Hadamard factor `H`, each index repeated as a class of `∑_k n_k`
twins with the phases `θ_{(0,a,k)}`, scale `1`. -/
def hadamardPartTwinned {n : Fin F.twins → ℕ} (hn : F.Admissible n) :
    SymPlGH.Paper.TwinnedHadamard (F.hadamardPartFin n) where
  order := F.order
  order_pos := F.order_pos
  core := F.hadamard
  core_hadamard := (isRootHadamard_iff_isButsonHadamard _).1 F.hadamard_isRootHadamard
  core_symmetric := F.hadamard_symm
  twinClass x := ((Fintype.equivFin (F.PartColour n)).symm x).1
  twinSize := ∑ k, n k
  twinSize_pos := Finset.sum_pos (fun k _ => hn.1 k) ⟨⟨0, F.twins_pos⟩, Finset.mem_univ _⟩
  twinClass_card a := by
    rw [card_numbered_class (Fintype.equivFin (F.PartColour n)) a, Fintype.card_sigma]
    simp only [Fintype.card_fin]
  scale := 1
  scale_ne_zero := one_ne_zero
  phase x := F.phase 0 ((Fintype.equivFin (F.PartColour n)).symm x).1
    ((Fintype.equivFin (F.PartColour n)).symm x).2.1
  phase_root x := isOfFinOrder_iff_pow_eq_one.1 (F.phase_root _ _ _)
  entry x y := by
    simp only [hadamardPartFin, hadamardPart, one_mul]

/-- The Hadamard part of a normal form, for admissible multiplicities, is a
twinned Hadamard matrix. -/
theorem isTwinnedHadamard_hadamardPart {n : Fin F.twins → ℕ} (hn : F.Admissible n) :
    Nonempty (SymPlGH.Paper.TwinnedHadamard (F.hadamardPartFin n)) :=
  ⟨F.hadamardPartTwinned hn⟩

end NormalForm

namespace BipartiteNormalForm

variable {L R : Type} {B : L → R → Qbar} (F : BipartiteNormalForm B)

/-- The Hadamard part of a bipartite form with its rows and columns numbered. -/
def hadamardPartFin (n : Fin F.rowTwins → ℕ) (n' : Fin F.colTwins → ℕ) :
    Fin (Fintype.card (F.RowPartColour n)) → Fin (Fintype.card (F.ColPartColour n')) → Qbar :=
  fun x y => F.hadamardPart n n' ((Fintype.equivFin _).symm x) ((Fintype.equivFin _).symm y)

/-- **The Hadamard part of a bipartite form is a twinned Hadamard block.** -/
def hadamardPartTwinned {n : Fin F.rowTwins → ℕ} {n' : Fin F.colTwins → ℕ}
    (hn : F.RowAdmissible n) (hn' : F.ColAdmissible n') :
    SymPlGH.Paper.TwinnedHadamardBlock (F.hadamardPartFin n n') where
  order := F.order
  order_pos := F.order_pos
  core := F.hadamard
  core_hadamard := (isRootHadamard_iff_isButsonHadamard _).1 F.hadamard_isRootHadamard
  rowClass x := ((Fintype.equivFin (F.RowPartColour n)).symm x).1
  colClass y := ((Fintype.equivFin (F.ColPartColour n')).symm y).1
  rowSize := ∑ k, n k
  colSize := ∑ k, n' k
  rowSize_pos := Finset.sum_pos (fun k _ => hn.1 k) ⟨⟨0, F.rowTwins_pos⟩, Finset.mem_univ _⟩
  colSize_pos := Finset.sum_pos (fun k _ => hn'.1 k) ⟨⟨0, F.colTwins_pos⟩, Finset.mem_univ _⟩
  rowClass_card a := by
    rw [card_numbered_class (Fintype.equivFin (F.RowPartColour n)) a, Fintype.card_sigma]
    simp only [Fintype.card_fin]
  colClass_card a := by
    rw [card_numbered_class (Fintype.equivFin (F.ColPartColour n')) a, Fintype.card_sigma]
    simp only [Fintype.card_fin]
  scale := 1
  scale_ne_zero := one_ne_zero
  rowPhase x := F.rowPhase 0 ((Fintype.equivFin (F.RowPartColour n)).symm x).1
    ((Fintype.equivFin (F.RowPartColour n)).symm x).2.1
  colPhase y := F.colPhase 0 ((Fintype.equivFin (F.ColPartColour n')).symm y).1
    ((Fintype.equivFin (F.ColPartColour n')).symm y).2.1
  rowPhase_root x := isOfFinOrder_iff_pow_eq_one.1 (F.rowPhase_root _ _ _)
  colPhase_root y := isOfFinOrder_iff_pow_eq_one.1 (F.colPhase_root _ _ _)
  entry x y := by
    simp only [hadamardPartFin, hadamardPart, one_mul]

/-- The Hadamard part of a bipartite form, for admissible multiplicities, is a
twinned Hadamard block. -/
theorem isTwinnedHadamardBlock_hadamardPart {n : Fin F.rowTwins → ℕ} {n' : Fin F.colTwins → ℕ}
    (hn : F.RowAdmissible n) (hn' : F.ColAdmissible n') :
    Nonempty (SymPlGH.Paper.TwinnedHadamardBlock (F.hadamardPartFin n n')) :=
  ⟨F.hadamardPartTwinned hn hn'⟩

end BipartiteNormalForm

/-! ### The value of a presentation in normal form -/

/-- **A block in normal form has the value formula.** If the matrix of a
presentation, read over the algebraic numbers, is in normal form, then for
admissible multiplicities `n` and every plane multigraph the value of its
problem, read over the algebraic numbers, is `λ^{|E|}`, times the local factor
`r(deg v)` at every vertex, times the value of the Hadamard part on the same
graph, times one Ising sum with coupling `κ_j` and signs at
`S_j = {v : b_j(deg v) = 1}` for every Ising bit `j`. -/
theorem value_eq_of_normalForm {q : ℕ} (P : Presentation q) (F : NormalForm P.denotation.table)
    {n : Fin F.twins → ℕ} (hn : F.Admissible n) (input : PlaneGraphInput) :
    P.field.intoQbar (value P input) =
      F.scale ^ input.val.edges.length *
        (∏ v, F.localFactor n ((input.val.toGraph (Classical.choose input.property)).degree v)) *
        homSum (input.val.toGraph (Classical.choose input.property)) (F.hadamardPart n) *
        ∏ j, siteInsertedIsingSum (input.val.toGraph (Classical.choose input.property))
          (fun _ => F.coupling j)
          (fun v => F.signVector ((input.val.toGraph (Classical.choose input.property)).degree v) j)
            := by
  classical
  have h : value P input =
      homSum (input.val.toGraph (Classical.choose input.property)) P.interaction.table := rfl
  rw [h, SymPlGH.Structure.Grid.map_homSum]
  have e := F.homSum_eq_core hn (input.val.toGraph (Classical.choose input.property))
  rw [Fintype.card_fin] at e
  exact e

/-- A presentation whose matrix is in normal form has the value formula for
some admissible multiplicities. -/
theorem exists_value_formula {q : ℕ} (P : Presentation q) (F : NormalForm P.denotation.table) :
    ∃ n : Fin F.twins → ℕ, F.Admissible n ∧ ∀ input : PlaneGraphInput,
      P.field.intoQbar (value P input) =
        F.scale ^ input.val.edges.length *
          (∏ v, F.localFactor n ((input.val.toGraph (Classical.choose input.property)).degree v)) *
          homSum (input.val.toGraph (Classical.choose input.property)) (F.hadamardPart n) *
          ∏ j, siteInsertedIsingSum (input.val.toGraph (Classical.choose input.property))
            (fun _ => F.coupling j)
            (fun v => F.signVector ((input.val.toGraph
              (Classical.choose input.property)).degree v) j) :=
  let ⟨n, hn⟩ := F.exists_admissible
  ⟨n, hn, value_eq_of_normalForm P F hn⟩

end SymPlGH.Paper
