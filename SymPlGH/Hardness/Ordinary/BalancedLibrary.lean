module

public import SymPlGH.Hardness.Ordinary.PromiseUndirected
public import SymPlGH.Problem.Ordinary.OrdinaryBoundarySeam
public import SymPlGH.Problem.Ordered.OrderedBoundaryCutRotate

/-!
# The ordered library of balanced drawings

Boundary values of ordered-boundary drawings over binary labels with zero
undirected tally at every vertex (ports included) form an ordered tensor
library (`balancedLibrary`): gluing final intervals identifies ports, whose
tallies add, and reflection and rotation of blocks renumber the ports. A
two-port member is a plane two-terminal template carrying charge zero
(`exists_template_of_balancedTwo`), so it is paid as a neutral label on the
undirected promise.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open PlanarHom PlanarHom.MultiGraph SymPlGH PlanarHom.EdgeSubstitution PlanarHom.FixedGadgetNetwork
open scoped Classical BigOperators Matrix

section Tally

variable {V E : Type} [Fintype E]

/-- Reindexing a multigraph and its edge weights preserves zero undirected tally at every vertex. -/
theorem tallyU_reindex_zero {W F : Type} [Fintype F] (G : MultiGraph V E) (v : V ≃ W) (e : E ≃ F)
    (w : E → ℤ) (zero : ∀ x, tallyU G w x = 0) (y : W) :
    tallyU (G.reindex v e) (w ∘ e.symm) y = 0 := by
  obtain ⟨x, rfl⟩ := v.surjective y
  exact (tallyU_incidenceEquiv (G.reindexEquiv v e) w (w ∘ e.symm) (fun i => by simp [reindexEquiv]) x).trans
    (zero x)

/-- Two balanced graphs mapped into one vertex set form a balanced graph. -/
theorem tallyU_union_zero {X Y Z F : Type} [Fintype X] [Fintype Y] [Fintype F]
    (G : MultiGraph X E) (H : MultiGraph Y F) (f : X → Z) (g : Y → Z) (w : E → ℤ) (w' : F → ℤ)
    (zeroG : ∀ x, tallyU G w x = 0) (zeroH : ∀ y, tallyU H w' y = 0) (z : Z) :
    tallyU (⟨Sum.elim (f ∘ G.src) (g ∘ H.src), Sum.elim (f ∘ G.dst) (g ∘ H.dst)⟩ : MultiGraph Z (E ⊕ F))
      (Sum.elim w w') z = 0 := by
  have split : tallyU (⟨Sum.elim (f ∘ G.src) (g ∘ H.src), Sum.elim (f ∘ G.dst) (g ∘ H.dst)⟩ :
      MultiGraph Z (E ⊕ F)) (Sum.elim w w') z =
      tallyU (⟨f ∘ G.src, f ∘ G.dst⟩ : MultiGraph Z E) w z +
        tallyU (⟨g ∘ H.src, g ∘ H.dst⟩ : MultiGraph Z F) w' z := by
    simp only [tallyU_eq_add, Fintype.sum_sum_type]
    rfl
  rw [split, tallyU_map G w f z, tallyU_map H w' g z]
  simp [zeroG, zeroH]

end Tally

section Library

variable {C K : Type} [Fintype C] [Field K] {b : ℕ}

/-- Boundary values of ordered drawings over the labels `M` whose
undirected tally vanishes at every vertex. -/
def balancedBoundaryValues (M : Fin b → Matrix C C K) (charge : Fin b → ℤ) (n : ℕ) :
    Set ((Fin n → C) → K) :=
  {f | ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : MultiGraph (Fin n ⊕ V) E) (kind : E → Fin b),
    Nonempty (OrderedBoundaryDrawing G) ∧ (∀ x, tallyU G (charge ∘ kind) x = 0) ∧
      f = boundaryGraphValue G (fun ε => M (kind ε)) (fun _ => 1)}

private theorem boundaryGraphValue_oneSort
    {I V E : Type} [Fintype I] [Fintype V] [Fintype E]
    (G : MultiGraph (I ⊕ V) E) (A : E → Matrix C C K) (pins : I → C) :
    typedBoundaryGraphValue G A (fun _ => ()) (fun _ => ()) pins =
      boundaryGraphValue G A (fun _ => 1) pins := by
  rw [typedBoundaryGraphValue_eq_pinned G A (fun _ => ()) (fun _ => ()) pins (fun _ => rfl)]
  simp only [ite_true, boundaryGraphValue]

private theorem splitSeam_oneSort {a b' : ℕ}
    {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph (Fin (a+b') ⊕ V) E) (A : E → Matrix C C K)
    (x : Fin a → C) (z : Fin b' → C) :
    splitTypedSeamValue (splitBoundaryGraph G) A (fun _ => ()) (fun _ => ()) x z =
      boundaryGraphValue G A (fun _ => 1) (Fin.append x z) :=
  (splitTypedSeamValue_splitBoundaryGraph G A (fun _ => ()) (fun _ => ()) x z).trans
    (boundaryGraphValue_oneSort G A _)

variable (M : Fin b → Matrix C C K) (charge : Fin b → ℤ)

/-- The seam contraction of two balanced boundary values along a common block is balanced. -/
theorem balanced_joinSeam {a b' c : ℕ}
    {f : (Fin (a+b') → C) → K} {g : (Fin (c+b') → C) → K}
    (first : f ∈ balancedBoundaryValues M charge (a+b'))
    (second : g ∈ balancedBoundaryValues M charge (c+b')) :
    boundarySeamContraction f g ∈ balancedBoundaryValues M charge (a+c) := by
  obtain ⟨V, E, _, _, G, kind, ⟨D⟩, zeroG, rfl⟩ := first
  obtain ⟨W, F, _, _, H, kind', ⟨T⟩, zeroH, rfl⟩ := second
  let S := boundarySeamGraph (splitBoundaryGraph G) (splitBoundaryGraph H)
  refine ⟨Fin b' ⊕ (V ⊕ W), E ⊕ F, inferInstance, inferInstance, S, Sum.elim kind kind',
    ⟨SplitBoundaryDrawing.joinOrderedSeam D T⟩, fun x => ?_, ?_⟩
  · have zG := tallyU_reindex_zero G splitBoundaryVertexEquiv.symm (Equiv.refl E) _ zeroG
    have zH := tallyU_reindex_zero H splitBoundaryVertexEquiv.symm (Equiv.refl F) _ zeroH
    have := tallyU_union_zero (splitBoundaryGraph G) (splitBoundaryGraph H) seamLeft seamRight
      (charge ∘ kind) (charge ∘ kind') zG zH x
    have e : charge ∘ Sum.elim kind kind' = Sum.elim (charge ∘ kind) (charge ∘ kind') := by
      funext ε
      rcases ε with ε | ε <;> rfl
    rw [e]
    exact this
  · funext pins
    let x (i : Fin a) := pins (Fin.castAdd c i)
    let y (j : Fin c) := pins (Fin.natAdd a j.rev)
    have order : Fin.append x (y ∘ Fin.rev) = pins := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
        simp only [Fin.append_left, Fin.append_right, Function.comp_apply, x, y, Fin.rev_rev]
    have sorts : boundarySeamSort (fun _ : Fin a ⊕ (Fin b' ⊕ V) => ())
        (fun _ : Fin c ⊕ (Fin b' ⊕ W) => ()) = fun _ => () :=
      funext fun _ => Subsingleton.elim _ _
    have read := typedBoundaryGraphValue_boundarySeam_all
      (fun _ => ()) (fun _ => ()) (splitBoundaryGraph G) (splitBoundaryGraph H)
      (fun ε => M (kind ε)) (fun ε => M (kind' ε)) (fun _ => ()) (fun _ => rfl) x y
    rw [sorts, order, boundaryGraphValue_oneSort] at read
    simp only [splitSeam_oneSort] at read
    have labels : (Sum.elim (fun ε => M (kind ε)) (fun ε => M (kind' ε)) : E ⊕ F → Matrix C C K) =
        fun ε => M (Sum.elim kind kind' ε) := by
      funext ε
      rcases ε with ε | ε <;> rfl
    rw [labels] at read
    exact read.symm

/-- Reversing the boundary order of a balanced boundary value gives a balanced boundary value. -/
theorem balanced_reflect {a : ℕ} {f : (Fin a → C) → K} (h : f ∈ balancedBoundaryValues M charge a) :
    (fun p => f (p ∘ Fin.rev)) ∈ balancedBoundaryValues M charge a := by
  obtain ⟨V, E, _, _, G, kind, ⟨D⟩, zero, rfl⟩ := h
  exact ⟨V, E, inferInstance, inferInstance, reflectedBoundaryGraph G, kind, ⟨D.reflectBoundary⟩,
    tallyU_reindex_zero G _ (Equiv.refl E) _ zero,
    (funext (boundaryGraphValue_reindex_ports G Fin.revPerm _ (fun _ => 1))).symm⟩

/-- Exchanging the two boundary blocks of a balanced boundary value gives a balanced boundary
    value. -/
theorem balanced_rotateBlocks {a b' : ℕ} {f : (Fin (a+b') → C) → K}
    (h : f ∈ balancedBoundaryValues M charge (a+b')) :
    (fun p : Fin (b'+a) → C => f (p ∘ finAddFlip)) ∈ balancedBoundaryValues M charge (b'+a) := by
  obtain ⟨V, E, _, _, G, kind, ⟨D⟩, zero, rfl⟩ := h
  exact ⟨V, E, inferInstance, inferInstance, cyclicBlockBoundaryGraph G, kind, ⟨D.rotateBlocks⟩,
    tallyU_reindex_zero G _ (Equiv.refl E) _ zero,
    (funext (boundaryGraphValue_reindex_ports G finAddFlip _ (fun _ => 1))).symm⟩

/-- **The library of balanced drawings.** -/
def balancedLibrary : OrderedTensorLibrary C K where
  values := balancedBoundaryValues M charge
  joinSeam := balanced_joinSeam M charge
  reflect := balanced_reflect M charge
  rotateBlocks := balanced_rotateBlocks M charge

/-- **A balanced two-port drawing is a template carrying charge zero.** -/
theorem exists_template_of_balancedTwo {f : (Fin 2 → C) → K}
    (h : f ∈ balancedBoundaryValues M charge 2) :
    ∃ (T : Template) (ht : T.code.Valid b 0) (hb : T.boundary = 2),
      TwoTerminal.PlanarEdgeGadget (T.edgeGadget hb ht) ∧ CarriesU T hb ht charge 0 ∧
      templateInteraction T M Fin.elim0 = Matrix.of fun x y => f ![x, y] := by
  obtain ⟨V, E, _, _, G, kind, ⟨R⟩, zero, rfl⟩ := h
  let labels : Fin 2 ⊕ V ≃ Bool ⊕ V := finTwoEquiv.sumCongr (Equiv.refl V)
  let H₀ : TwoTerminal V E := G.reindex labels (Equiv.refl E)
  let compare := G.reindexEquiv labels (Equiv.refl E)
  have upper (p : Plane) (member : p ∈ R.drawing.support) : 0 ≤ p.2 := by
    rcases member with (⟨v,rfl⟩ | onEdge)
    · rcases v with i | v
      · exact (R.boundaryAxis i).ge
      · exact (R.privateVertices v).le
    · simp only [Set.mem_iUnion,Set.mem_range] at onEdge
      obtain ⟨e,t,rfl⟩ := onEdge
      rcases eq_or_ne t 0 with rfl | h0
      · rw [R.drawing.curve_zero]
        rcases G.src e with i | v
        · exact (R.boundaryAxis i).ge
        · exact (R.privateVertices v).le
      rcases eq_or_ne t 1 with rfl | h1
      · rw [R.drawing.curve_one]
        rcases G.dst e with i | v
        · exact (R.boundaryAxis i).ge
        · exact (R.privateVertices v).le
      · exact (R.privateCurves e t (PlaneDrawing.inside_of_ne_endpoints h0 h1)).le
  have outside := R.drawing.outerCofacial_of_upperHalfPlane upper (.inl 0) (.inl 1)
    (R.boundaryAxis 0) (R.boundaryAxis 1)
  have plane₀ : TwoTerminal.PlanarEdgeGadget H₀ :=
    ⟨R.drawing.transport compare, (R.drawing.outerCofacial_transport_iff compare (.inl 0) (.inl 1)).mpr outside⟩
  let vertex := Fintype.equivFin V
  let edge := Fintype.equivFin E
  let H := H₀.reindexInternal vertex edge
  let colours := kind ∘ edge.symm
  have zeroH₀ : ∀ x, tallyU H₀ (charge ∘ kind) x = 0 := tallyU_reindex_zero G labels (Equiv.refl E) _ zero
  have balance (v : Bool ⊕ Fin (Fintype.card V)) : tallyU H (charge ∘ colours) v = terminalChargeU 0 v := by
    have := tallyU_reindex_zero H₀ ((Equiv.refl Bool).sumCongr vertex) edge _ zeroH₀ v
    refine this.trans ?_
    rcases v with u | w <;> rfl
  refine ⟨ofColoredTwoTerminal H colours, ofColoredTwoTerminal_valid H colours, rfl,
    ofColoredTwoTerminal_planar H colours (H₀.reindexInternal_planar vertex edge plane₀),
    ofColoredTwoTerminal_carriesU H colours charge 0 balance, ?_⟩
  rw [templateInteraction_colored]
  have same := TwoTerminal.coloredSignature_reindexInternal H₀ vertex edge (fun ε => M (kind ε)) (fun _ => 1)
  change TwoTerminal.coloredSignature H (fun j => M (kind (edge.symm j))) (fun _ => 1) = _
  rw [same]
  ext x y
  unfold boundaryGraphValue TwoTerminal.coloredSignature
  apply Finset.sum_congr rfl
  intro colour _
  have pins (v : Fin 2 ⊕ V) :
      TwoTerminal.extend x y colour (labels v) = Sum.elim (![x,y] : Fin 2 → C) colour v := by
    rcases v with i | v
    · fin_cases i <;> rfl
    · rfl
  apply congrArg (_ * ·)
  apply Finset.prod_congr rfl
  intro e _
  change M (kind e) (TwoTerminal.extend x y colour (labels (G.src e)))
      (TwoTerminal.extend x y colour (labels (G.dst e))) =
    M (kind e) (Sum.elim ![x,y] colour (G.src e)) (Sum.elim ![x,y] colour (G.dst e))
  rw [pins, pins]

end Library

end SymPlGH.Hardness.Ordinary
