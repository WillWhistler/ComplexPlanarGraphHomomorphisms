module

public import SymPlGH.Problem.ColumnCornerSectors
public import SymPlGH.Problem.Rooted.RootedMixedClassFiniteQuery

/-!
# Costed restriction to one column class

In the corner-expanded graph, a chosen column root determines the
class on every column in a surviving assignment. Rooted probe
attachments isolate that class. Exact recovery divides out one
nonzero projector scalar for each original edge.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ColumnCorners

open SymPlGH.MixedRootedClass SymPlGH.IsingAmbient
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.Complexity.PairProjectionMachines
open SymPlGH.Reduction.Exact
open scoped Classical BigOperators

/-- The first original edge supplies the column root on edgeful inputs. -/
def columnRootIndex (g : MixedCode) : ℕ :=
  (g.edges.headD (0, 0, 0)).2.1

/-- For a code with at least one edge, the column root index is the second entry of the first edge. -/
theorem columnRootIndex_read (g : MixedCode) (edgeful : 0 < g.edges.length) :
    columnRootIndex g = (g.edges.get ⟨0, edgeful⟩).2.1 := by
  unfold columnRootIndex
  have read (xs : List (ℕ × (ℕ × ℕ))) (positive : 0 < xs.length) :
      xs.headD (0, 0, 0) = xs.get ⟨0, positive⟩ := by
    cases xs with
    | nil => simp at positive
    | cons head tail => rfl
  exact congrArg (fun e : ℕ × (ℕ × ℕ) => e.2.1) (read g.edges edgeful)

theorem fp_columnRootIndex : FP encoding BitEncoding.nat columnRootIndex := by
  let N := BitEncoding.nat
  let edgeBits := N.prod (N.prod N)
  exact (((MixedCode.fp_edges.comp (PlanarHom.ListDecompositionMachines.fp_headD edgeBits (0, 0, 0))).comp
    (fp_snd N (N.prod N))).comp (fp_fst N N))

private theorem addCorners_connected (g : MixedCode)
    (connected : (PlanarHom.GraphComponentCode.support g).Connected) :
    (PlanarHom.GraphComponentCode.support (addCornerArcs g)).Connected := by
  apply connected.mono
  intro u v edge
  obtain ⟨different, occurrence, present, hosts⟩ := edge
  exact ⟨different, occurrence, List.mem_append_left _ present, hosts⟩

/-- The corner code with its column root index. -/
def rootedCornerCode (g : MixedCode) : ℕ × MixedCode :=
  (columnRootIndex g, addCornerArcs g)

/-- The rooted corner code is valid. -/
theorem rootedCornerCode_valid (g : MixedCode) (legal : ConnectedCornerValid 0 g) :
    RootedValid 2 (rootedCornerCode g) := by
  refine ⟨addCornerArcs_planarValid_of_oriented g legal, addCorners_connected g legal.2.1, ?_⟩
  change columnRootIndex g < g.vertices
  rw [columnRootIndex_read g legal.2.2.1]
  exact (legal.1.1.1 _ (List.get_mem ..)).2.1

private theorem baseWeight_noUnaries {C K : Type} [Fintype C] [CommSemiring K]
    (g : MixedCode) (valid : g.Valid 1 0) (A : Matrix C C K) (colour : Fin g.vertices → C) :
    sourceAssignmentWeight g A Fin.elim0 (fun _ => 1) colour = binaryWeight g (fun _ : Fin 1 => A) colour := by
  have noUnaries : g.unaries = [] := by
    cases reads : g.unaries with
    | nil => rfl
    | cons p ps => exact ((valid.2 p (by simp [reads])).2.not_ge (Nat.zero_le _)).elim
  simp [sourceAssignmentWeight, binaryWeight, noUnaries]

/-- The rooted class contribution in the actual corner word has
exactly the original assignments of the chosen column sector. -/
theorem rootedCornerCode_value {C I K : Type} [Fintype C] [Field K]
    (classOf : C → I) (sector : I) (A : Matrix C C K) (scale : K)
    (g : MixedCode) (legal : ConnectedCornerValid 0 g) :
    rootedClassValue (cornerTables A (cornerProjector classOf scale)) classOf sector
        (rootedCornerCode g) =
      scale ^ g.edges.length * columnSectorValue classOf sector A Fin.elim0 (fun _ => 1) g := by
  let valid := legal.1.1
  let G := g.toMultiGraph valid
  let root : Fin g.edges.length := ⟨0, legal.2.2.1⟩
  let Q := cornerProjector classOf scale
  have goodRoot := (rootedCornerCode_valid g legal).2.2
  let rootFin : Fin (addCornerArcs g).vertices := ⟨columnRootIndex g, goodRoot⟩
  have rootRead : rootFin = G.dst root := by
    apply Fin.ext
    exact columnRootIndex_read g legal.2.2.1
  unfold rootedClassValue columnSectorValue
  rw [dite_eq_left goodRoot, dite_eq_left valid]
  change atRoot (cornerTables A Q) classOf sector (addCornerArcs g) rootFin = _
  rw [rootRead]
  unfold atRoot
  change (∑ colour : Fin g.vertices → C, if classOf (colour (G.dst root)) = sector then
    binaryWeight (addCornerArcs g) (cornerTables A Q) colour else 0) = _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro colour _
  let onEdge (e : Fin g.edges.length) := classOf (colour (G.dst e))
  let next (e : Fin g.edges.length) := (SymPlGH.Medial.computedRotation g valid (e, true)).1
  let weight := binaryWeight g (fun _ : Fin 1 => A) colour
  rw [baseWeight_noUnaries g valid]
  change (if onEdge root = sector then
    ((addCornerArcs g).edges.map (binaryValue g.vertices 2 (cornerTables A Q) colour)).prod else 0) =
      scale ^ g.edges.length * (if ∀ e, onEdge e = sector then weight else 0)
  rw [edgeProduct_addCornerArcs g valid A Q colour]
  change (if onEdge root = sector then weight *
    (∏ e : Fin g.edges.length, if onEdge e = onEdge (next e) then scale else 0) else 0) =
      scale ^ g.edges.length * (if ∀ e, onEdge e = sector then weight else 0)
  by_cases selected : ∀ e : Fin g.edges.length, onEdge e = sector
  · rw [ite_eq_left (selected root), ite_eq_left selected]
    have all : (∏ e : Fin g.edges.length, if onEdge e = onEdge (next e) then scale else 0) =
        ∏ _ : Fin g.edges.length, scale := Finset.prod_congr rfl
      (fun e _ => ite_eq_left ((selected e).trans (selected (next e)).symm))
    rw [all, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]
  · rw [ite_eq_right selected, mul_zero]
    by_cases rootSelected : onEdge root = sector
    · rw [ite_eq_left rootSelected]
      have fails : ¬ ∀ e, onEdge e = onEdge (next e) := by
        intro all
        have propagates := (computedCornerClassConstraints_iff g legal (classOf ∘ colour) root).1 all
        exact selected (fun e => (propagates e).trans rootSelected)
      obtain ⟨e, he⟩ := not_forall.mp fails
      rw [Finset.prod_eq_zero (Finset.mem_univ e) (ite_eq_right he), mul_zero]
    · exact ite_eq_right rootSelected

/-- The same costed corner writer may be used on a restricted source
language when its actual rooted records satisfy the new promise. -/
def sectorToRootedCornerQueryOn
    {C I K : Type} [Fintype C] [Field K] [Algebra ℚ K] {dimension : ℕ}
    (basis : Module.Basis (Fin dimension) ℚ K) (classOf : C → I) (sector : I)
    (A : Matrix C C K) (scale : K) (nonzero : scale ≠ 0)
    (sourceGood : MixedCode → Prop) (targetGood : ℕ × MixedCode → Prop)
    (sourceShape : ∀ g, sourceGood g → ConnectedCornerValid 0 g)
    (rootedShape : ∀ g, sourceGood g → targetGood (rootedCornerCode g)) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding sourceGood)
      (SymPlGH.BitEncoding.restrict
        (BitEncoding.nat.prod encoding).toFinEncoding targetGood)
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // sourceGood g} =>
        columnSectorValue classOf sector A Fin.elim0 (fun _ => 1) g.val)
      (fun g : {g : ℕ × MixedCode // targetGood g} =>
        rootedClassValue (cornerTables A (cornerProjector classOf scale)) classOf sector g.val) := by
  let F := numberFieldEncoding basis
  let Pair := BitEncoding.nat.prod encoding
  have print : FP encoding Pair rootedCornerCode := fp_columnRootIndex.pair fp_addCornerArcs
  let edgeBits := BitEncoding.nat.prod (BitEncoding.nat.prod BitEncoding.nat)
  have count := MixedCode.fp_edges.comp (PlanarHom.ListUnaryLengthMachine.fp_length edgeBits)
  have power : FP (encoding.prod F.list) F (fun p : MixedCode × List K => scale ^ p.1.edges.length) :=
    ((fp_fst encoding F.list).comp count).comp (PlanarHom.FixedPowerMachines.fp_power basis scale)
  have answer : FP (encoding.prod F.list) F (fun p : MixedCode × List K => p.2.sum) :=
    (fp_snd encoding F.list).comp (PlanarHom.MaterializedFieldListMachines.fp_sum basis)
  have divide : FP (encoding.prod F.list) F (fun p : MixedCode × List K => p.2.sum / scale ^ p.1.edges.length) :=
    (answer.pair power).comp (PlanarHom.FixedFieldArithmetic.fp_division basis)
  apply sourceCertifiedBatchFiniteQuery encoding Pair F F sourceGood targetGood
    (columnSectorValue classOf sector A Fin.elim0 (fun _ => 1))
    (rootedClassValue (cornerTables A (cornerProjector classOf scale)) classOf sector)
    (fun g => [rootedCornerCode g]) (fun g answers => answers.sum / scale ^ g.edges.length)
    (print.comp (PlanarHom.FisherCodeMachines.fp_singleton Pair)) divide
  · intro g legal p member
    obtain rfl := List.mem_singleton.mp member
    exact rootedShape g legal
  · intro g legal
    rw [List.map_singleton, List.sum_singleton, rootedCornerCode_value classOf sector A scale g (sourceShape g legal)]
    exact mul_div_cancel_left₀ _ (pow_ne_zero _ nonzero)

end SymPlGH.TwoSorted.ColumnCorners
