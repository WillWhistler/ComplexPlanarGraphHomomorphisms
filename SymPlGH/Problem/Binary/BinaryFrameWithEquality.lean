module

public import SymPlGH.Problem.EqualityLabelElimination
public import SymPlGH.Problem.PinnedGraphReindex
public import SymPlGH.Problem.Actual.ActualBinaryGraphOperations
public import SymPlGH.Core.ProjectiveFrame

/-!
# Structural equality preserves finite binary graph type

Eliminate equality occurrences while retaining a marked edge between
the pins. Distinct surviving pins give an original binary graph
value. Coincident pins give the diagonal of a unary value, read by
adding an isolated second terminal.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph PlanarHom.TwoTerminal SymPlGH
open scoped Classical Matrix

variable {V E C K : Type} [Fintype V] [Fintype E] [Fintype C] [Field K] [DecidableEq V]

/-- Read the pinned partition function on the two named vertices. -/
def pinnedBinaryTable (G : MultiGraph V E) (W : E → Matrix C C K)
    (ports : Bool → V) : Matrix C C K :=
  Matrix.of fun i j => pinnedPlaneGraphValue G W ports (pairPins i j)

/-- Use a marked edge to certify an actual two-terminal value
whenever its endpoints survive as distinct vertices. -/
theorem planarBinaryGraphValue_of_distinctMarkedPins (tables : Set (Matrix C C K))
    (G : MultiGraph V E) (W : E → Matrix C C K) (labels : ∀ e, W e ∈ tables)
    (ports : Bool → V) (distinct : ports false ≠ ports true)
    (plane : (G.withEdge (ports false) (ports true)).Planar) :
    PlanarBinaryGraphValue tables (pinnedBinaryTable G W ports) := by
  let Private := {v : V // v ∉ Set.range ports}
  have injective : Function.Injective ports := by
    intro a b same
    cases a <;> cases b
    · rfl
    · exact (distinct same).elim
    · exact (distinct same.symm).elim
    · rfl
  let index : Bool ⊕ Private ≃ V :=
    ((Equiv.ofInjective ports injective).sumCongr (Equiv.refl Private)).trans (Equiv.sumCompl _)
  have atPort (b : Bool) : index.symm (ports b) = .inl b :=
    index.symm_apply_eq.mpr rfl
  let H : TwoTerminal Private E := G.reindex index.symm (Equiv.refl E)
  have matchMarker : IncidenceEquiv (G.withEdge (ports false) (ports true))
      (H.withEdge (.inl false) (.inl true)) :=
    { vertex := index.symm
      edge := Equiv.refl _
      src_eq := by
        rintro (e | e)
        · rfl
        · exact (atPort false).symm
      dst_eq := by
        rintro (e | e)
        · rfl
        · exact (atPort true).symm }
  have hH := planarEdgeGadget_of_withEdge_planar H (matchMarker.planar_iff.mp plane)
  refine ⟨Private,E,inferInstance,inferInstance,H,hH,W,labels,1,?_⟩
  ext x y
  simp only [pinnedBinaryTable,Matrix.of_apply,Units.val_one,one_smul]
  have eq := pinnedPlaneGraphValue_reindex G W ports (pairPins x y) index.symm
  have read : index.symm ∘ ports = Sum.inl := funext atPort
  rw [read,pinnedPlaneGraphValue_pair_eq_coloredSignature] at eq
  exact eq

/-- A finite binary graph frame stays finite when structural
ordinary equality is admitted as an edge label. -/
theorem finite_planarBinaryGraphRays_insert_equality [DecidableEq C]
    (tables : Set (Matrix C C K)) (someColour : C)
    (finite : (projectiveRay K '' {A | PlanarBinaryGraphValue tables A}).Finite) :
    (projectiveRay K '' {A | PlanarBinaryGraphValue (insert 1 tables) A}).Finite := by
  classical
  let diagonalRead : Matrix C C K →ₗ[K] Matrix C C K :=
    { toFun := fun A => Matrix.of fun i j => if i = j then A i someColour else 0
      map_add' := by
        intro A B
        ext i j
        by_cases same : i = j <;> simp [same]
      map_smul' := by
        intro a A
        ext i j
        by_cases same : i = j <;> simp [same] }
  let actual : Set (Matrix C C K) := {A | PlanarBinaryGraphValue tables A}
  have diagFinite := finite_projectiveRay_image K diagonalRead actual finite
  apply (finite.union diagFinite).subset
  rintro _ ⟨_,⟨X,F,_,_,G,⟨D,face⟩,W,labels,a,rfl⟩,rfl⟩
  rw [projectiveRay_smul_nonzero K _ a.ne_zero]
  have marker := face.withEdge_planar (by simp : (Sum.inl false : Bool ⊕ X) ≠ .inl true)
  have support (e : F) : W e ∈ tables ∨ W e = 1 := (Set.mem_insert_iff.mp (labels e)).symm
  obtain ⟨Y,X',_,_,_,H,Z,ports,plane,hZ,value⟩ :=
    exists_equality_free_markedGraph tables G W (Sum.inl : Bool → Bool ⊕ X)
      false true marker support
  have read : coloredSignature G W (fun _ => 1) = pinnedBinaryTable H Z ports := by
    ext x y
    exact (pinnedPlaneGraphValue_pair_eq_coloredSignature G W x y).symm.trans
      (value (pairPins x y))
  rw [read]
  by_cases joined : ports false = ports true
  · let root := ports false
    let new (b : Bool) : Y ⊕ Unit := if b then .inr () else .inl root
    let A := pinnedBinaryTable (addIsolatedVertex H) Z new
    have distinct : new false ≠ new true := by simp [new]
    have plane' : ((addIsolatedVertex H).withEdge (new false) (new true)).Planar :=
      withEdge_planar_addIsolatedVertex H (ports false) (ports true) plane
    have hA : A ∈ actual :=
      planarBinaryGraphValue_of_distinctMarkedPins tables _ Z hZ new distinct plane'
    have eqPorts : ports = fun _ => root := by
      funext b
      cases b
      · rfl
      · exact joined.symm
    have eq : pinnedBinaryTable H Z ports = diagonalRead A := by
      ext x y
      change pinnedPlaneGraphValue H Z ports (pairPins x y) =
        if x = y then pinnedPlaneGraphValue (addIsolatedVertex H) Z new (pairPins x someColour)
        else 0
      rw [eqPorts,pinnedPlaneGraphValue_repeated_pair,
        pinnedPlaneGraphValue_with_isolated_terminal]
      by_cases same : x = y <;> simp [same]
    exact Or.inr ⟨_,⟨A,hA,eq.symm⟩,rfl⟩
  · exact Or.inl ⟨_,planarBinaryGraphValue_of_distinctMarkedPins tables H Z hZ ports joined plane,rfl⟩

end SymPlGH
