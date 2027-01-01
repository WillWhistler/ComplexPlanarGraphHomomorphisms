module

public import SymPlGH.Problem.Rooted.RootedMixedClassFiniteQuery
public import SymPlGH.Problem.Source.SourceConnectedBatch
public import PlanarHom.SubtypeColorEvaluation

/-!
# Support component restriction for ordered binary palettes

A common support partition makes every nonzero connected assignment
choose a single component. The equality bridge and the rooted moment
reduction select that component, including when its rooted values
coincide with those of another component. The connected component
compiler removes any connectedness promise from the input.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.MixedRootedClass

open SymPlGH.IsingAmbient (binaryWeight evaluate_eq_sum_binaryWeight)
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.Complexity.PairProjectionMachines
open PlanarHom.GraphComponentCode (support componentStructuredFiniteQuery)
open SymPlGH.Reduction.Exact
open scoped Classical

variable {C I K : Type} [Fintype C] [Field K] {b : ℕ}

/-- Restrict each ordered label to the named fibre of the common
support partition. -/
def supportComponentTables (M : Fin b → Matrix C C K) (classOf : C → I) (c : I) :
    Fin b → Matrix {i : C // classOf i = c} {i : C // classOf i = c} K :=
  fun l i j => M l i.val j.val

omit [Fintype C] in
private theorem class_eq_of_nonzero_binaryWeight
    (g : MixedCode) (hg : g.Valid b 0)
    (M : Fin b → Matrix C C K) (classOf : C → I)
    (preserves : ∀ l x y, classOf x ≠ classOf y → M l x y = 0)
    (assignment : Fin g.vertices → C) (nonzero : binaryWeight g M assignment ≠ 0)
    {u v : Fin g.vertices} (joined : (support g).Reachable u v) :
    classOf (assignment u) = classOf (assignment v) := by
  have agree (e : ℕ × ℕ × ℕ) (he : e ∈ g.edges) :
      classOf (assignment ⟨e.1, (hg.1 e he).1⟩) =
        classOf (assignment ⟨e.2.1, (hg.1 e he).2.1⟩) := by
    by_contra different
    have zero : MixedCode.binaryValue g.vertices b M assignment e = 0 := by
      simpa only [MixedCode.binaryValue, dite_eq_left (hg.1 e he)] using
        preserves ⟨e.2.2, (hg.1 e he).2.2⟩ _ _ different
    exact nonzero (List.prod_eq_zero (List.mem_map.mpr ⟨e, he, zero⟩))
  have adjacent {x y : Fin g.vertices} (edge : (support g).Adj x y) :
      classOf (assignment x) = classOf (assignment y) := by
    obtain ⟨_, e, he, ends | ends⟩ := edge
    · have hx : (⟨e.1, (hg.1 e he).1⟩ : Fin g.vertices) = x := Fin.ext ends.1
      have hy : (⟨e.2.1, (hg.1 e he).2.1⟩ : Fin g.vertices) = y := Fin.ext ends.2
      simpa only [hx, hy] using agree e he
    · have hy : (⟨e.1, (hg.1 e he).1⟩ : Fin g.vertices) = y := Fin.ext ends.1
      have hx : (⟨e.2.1, (hg.1 e he).2.1⟩ : Fin g.vertices) = x := Fin.ext ends.2
      simpa only [hx, hy] using (agree e he).symm
  have reach := (SimpleGraph.reachable_iff_reflTransGen u v).mp joined
  clear joined
  induction reach with
  | refl => rfl
  | tail _ step prior => exact prior.trans (adjacent step)

/-- For a code with connected support and tables that vanish between different classes, the value
    with the root in class `c` equals the evaluation with the tables restricted to class `c`. -/
theorem atRoot_eq_supportComponent_evaluate
    (g : MixedCode) (hg : g.Valid b 0) (conn : (support g).Connected)
    (M : Fin b → Matrix C C K) (classOf : C → I)
    (preserves : ∀ l x y, classOf x ≠ classOf y → M l x y = 0)
    (c : I) (root : Fin g.vertices) :
    atRoot M classOf c g root =
      g.evaluate hg (supportComponentTables M classOf c) Fin.elim0 (fun _ => 1) := by
  classical
  let inside (assignment : Fin g.vertices → C) : Prop := ∀ v, classOf (assignment v) = c
  let w := binaryWeight g M
  unfold atRoot
  rw [evaluate_eq_sum_binaryWeight]
  calc
    _ = ∑ assignment : Fin g.vertices → C, if inside assignment then w assignment else 0 := by
      apply Finset.sum_congr rfl
      intro assignment _
      by_cases nonzero : w assignment = 0
      · simp [w] at nonzero
        simp [w, nonzero]
      · have iff : classOf (assignment root) = c ↔ inside assignment := by
          constructor
          · intro eq v
            exact (class_eq_of_nonzero_binaryWeight g hg M classOf preserves assignment nonzero
              (conn.preconnected v root)).trans eq
          · exact fun all => all root
        by_cases h : inside assignment
        · simp only [ite_eq_left h, ite_eq_left (iff.mpr h), w]
        · simp only [ite_eq_right h, ite_eq_right (fun eq => h (iff.mp eq))]
    _ = ∑ assignment : {x : Fin g.vertices → C // inside x}, w assignment.val := by
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype _ (fun assignment => by simp) _
    _ = _ := by
      let e : (Fin g.vertices → {i : C // classOf i = c}) ≃
          {x : Fin g.vertices → C // inside x} := {
        toFun f := ⟨fun v => (f v).val, fun v => (f v).property⟩
        invFun f v := ⟨f.val v, f.property v⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
      have read (assignment : Fin g.vertices → {i : C // classOf i = c}) :
          w (e assignment).val = binaryWeight g (supportComponentTables M classOf c) assignment := by
        apply congrArg List.prod
        apply List.map_congr_left
        intro edge he
        simp only [MixedCode.binaryValue, dite_eq_left (hg.1 edge he)]
        rfl
      rw [← e.sum_comp (fun assignment => w assignment.val)]
      exact Finset.sum_congr rfl (fun assignment _ => read assignment)

variable [Fintype I] [Algebra ℚ K] {dimension : ℕ}

/-- One support component of a jointly available ordered palette
reduces to that palette using the supplied component equality label.
The input may be an arbitrary plane multigraph. -/
def orderedSupportComponentStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin b → Matrix C C K) (classOf : C → I) (c : I)
    (preserves : ∀ l x y, classOf x ≠ classOf y → M l x y = 0)
    (bridge : Fin b) (bridgeRead : ∀ x y, M bridge x y =
      if classOf x = classOf y then 1 else 0) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (PlanarValid b 0))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (PlanarValid b 0))
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // g.PlanarValid b 0} =>
        totalEvaluation (supportComponentTables M classOf c) Fin.elim0 (fun _ => 1) g.val)
      (fun g : {g : MixedCode // g.PlanarValid b 0} =>
        totalEvaluation M Fin.elim0 (fun _ => 1) g.val) := by
  let inputOk (g : MixedCode) := g.PlanarValid b 0 ∧ (support g).Connected ∧ 0 < g.vertices
  let pairBits := BitEncoding.nat.prod encoding
  let rootedQueries (g : MixedCode) : List (ℕ × MixedCode) := [(0, g)]
  let R := supportComponentTables M classOf c
  have prep : FP encoding pairBits.list rootedQueries :=
    ((fp_const encoding BitEncoding.nat 0).pair (fp_id encoding)).comp
      (PlanarHom.FisherCodeMachines.fp_singleton pairBits)
  let roots := sourceCertifiedBatchFiniteQuery encoding pairBits
    (numberFieldEncoding basis) (numberFieldEncoding basis) inputOk (RootedValid b)
    (totalEvaluation R Fin.elim0 (fun _ => 1)) (rootedClassValue M classOf c)
    rootedQueries (fun _ answers => answers.sum) prep
    ((fp_snd encoding (numberFieldEncoding basis).list).comp
      (PlanarHom.MaterializedFieldListMachines.fp_sum basis))
    (by
      intro g hg q member
      obtain rfl := List.mem_singleton.mp member
      exact hg)
    (by
      intro g hg
      simp only [rootedQueries, List.map_singleton, List.sum_cons, List.sum_nil, add_zero]
      rw [rootedClassValue, dite_eq_left hg.2.2, totalEvaluation_valid _ _ _ _ hg.1.1]
      exact atRoot_eq_supportComponent_evaluate g hg.1.1 hg.2.1 M classOf preserves c _)
  exact (rootedClassMixedFiniteQuery basis M classOf bridge 1 one_ne_zero bridgeRead c).comp
    (roots.comp (componentStructuredFiniteQuery basis R Fin.elim0 (fun _ => 1)))

end SymPlGH.MixedRootedClass
