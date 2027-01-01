module

public import SymPlGH.Hardness.Sorted.Writer.Geometry
public import SymPlGH.Hardness.Sorted.Writer.Value
public import SymPlGH.Hardness.Sorted.Writer.Fibre
public import SymPlGH.Problem.ComputedRotationComponents
public import SymPlGH.Problem.ComputedRotationVertexOrbits
public import SymPlGH.Problem.ComputedRotationCutLift
public import PlanarHom.MixedTotalEvaluation

/-!
# The graph writer on a plane graph over binary labels

Lemma 21.5 and Theorem 28.6: the code written from the
computed rotation of a plane graph over binary labels (`rotOf`) is plane
(`writerCode_isPlane_of_planarValid`), and its Holant value times
`q ^ (isolated vertices)` is the value of the graph
(`totalEvaluation_eq_holant_writerCode`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.Writer

open SymPlGH.Statement SymPlGH.Source
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.RadialPotts.Assembly SymPlGH.Medial
open scoped Classical

variable (g : MixedCode) {b : ℕ} (hg : g.Valid b 0)

/-- The computed rotation of the darts of the graph. -/
def rotOf : Equiv.Perm (Fin (2 * g.edges.length)) :=
  (dartIndexEquiv g.edges.length).permCongr (computedRotation g hg)

/-- The dart map of the computed rotation is the computed rotation map. -/
theorem dartMap_rotOf : dartMap (rotOf g hg) = computedRotationMap g hg := rfl

/-- **The written code is plane** for every plane graph. -/
theorem writerCode_isPlane_of_planarValid (hp : g.PlanarValid b 0) (eqL idL : ℕ)
    (lab : Fin g.edges.length → ℕ) : (writerCode eqL idL (rotOf g hp.1) lab).IsPlane :=
  writerCode_isPlane _ _ _ _ (by rw [dartMap_rotOf]; exact computedRotationMap_isPlanar g hp)

/-- The host vertex of a dart. -/
def hostOf : Fin (2 * g.edges.length) → Fin g.vertices := computedRotationDartHost g hg

/-- Two darts lie on the same cycle of the computed rotation exactly when they have the same host
    vertex. -/
theorem rotOf_sameCycle (a c : Fin (2 * g.edges.length)) :
    (rotOf g hg).SameCycle a c ↔ hostOf g hg a = hostOf g hg c := by
  have h : (computedRotationMap g hg).rotationPermutation (computedRotationMap_wellFormed g hg) =
      rotOf g hg := Equiv.ext fun _ => rfl
  rw [← h]
  exact computedRotationMap_rotation_sameCycle_iff_host_eq g hg a c

/-- The number of isolated vertices of the graph. -/
def isoCount : ℕ := Fintype.card {v // v ∉ Set.range (hostOf g hg)}

/-- The label of an edge. -/
def labelOf (e : Fin g.edges.length) : Fin b :=
  ⟨(g.edges.get e).2.2, (hg.1 _ (List.get_mem _ _)).2.2⟩

variable {C K : Type} [Fintype C] [CommSemiring K] {q : ℕ} (cube : Fin q ≃ C)
  (M : Fin b → Matrix C C K)

/-- The labels read on the colours `Fin q`. -/
def labelMatrix (e : Fin g.edges.length) : Matrix (Fin q) (Fin q) K :=
  fun i j => M (labelOf g hg e) (cube i) (cube j)

include hg in
/-- A plane graph over binary labels has no unary rows. -/
theorem unaries_nil : g.unaries = [] := by
  rcases h : g.unaries with _ | ⟨u, us⟩
  · rfl
  · exact absurd (hg.2 u (by simp [h])).2 (Nat.not_lt_zero _)

/-- **The value of the graph** is `q ^ (isolated vertices)` times the Holant
value of the written code. -/
theorem totalEvaluation_eq_holant_writerCode (pal : Palette K q) (eqL idL : ℕ)
    (lab : Fin g.edges.length → ℕ) (T : RowTables pal eqL idL lab (labelMatrix g hg cube M)) :
    totalEvaluation M (fun l : Fin 0 => l.elim0) (fun _ => 1) g =
      (q : K) ^ isoCount g hg * holant pal (writerCode eqL idL (rotOf g hg) lab) := by
  rw [totalEvaluation_valid _ _ _ _ hg, holant_writerCode (rotOf g hg) T]
  unfold isoCount
  rw [← sum_comp_host (rotOf g hg) (hostOf g hg) (rotOf_sameCycle g hg)]
  unfold MixedCode.evaluate
  rw [unaries_nil g hg]
  rw [← (Equiv.arrowCongr (Equiv.refl (Fin g.vertices)) cube).sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Finset.prod_const_one, one_mul, List.map_nil, List.prod_nil, mul_one]
  conv_lhs => rw [← List.ofFn_get g.edges]
  rw [List.map_ofFn, List.prod_ofFn]
  refine Finset.prod_congr rfl fun e _ => ?_
  have hv := hg.1 _ (List.get_mem g.edges e)
  have hsrc : hostOf g hg (srcDart e) = ⟨(g.edges.get e).1, hv.1⟩ :=
    computedRotationDartHost_second g hg e
  have hdst : hostOf g hg (dstDart e) = ⟨(g.edges.get e).2.1, hv.2.1⟩ :=
    computedRotationDartHost_first g hg e
  simp only [Function.comp_apply, binaryValue, hv, and_self, dite_true, labelMatrix, hsrc, hdst,
    Equiv.arrowCongr_apply]
  rfl

end SymPlGH.Hardness.Sorted.Writer
