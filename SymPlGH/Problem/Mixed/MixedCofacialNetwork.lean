module

public import SymPlGH.Problem.Mixed.MixedOpenCycleRead
public import SymPlGH.Problem.Mixed.MixedTriangleFrame

/-!
# Two-terminal mixed incidence networks

The internal summation is over variable vertices. Ternary centres
are present in the incidence drawing, with their three ordered
spokes, and have no independent colour. This representation and
the numbered mixed code have the same open values.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.MixedTriangles

open PlanarHom PlanarHom.MultiGraph PlanarHom.TwoTerminal PlanarHom.Complexity.MixedCode
open scoped Classical BigOperators Matrix

/-- A two-terminal mixed incidence network: a binary two-terminal graph and ternary ports. -/
structure TwoTerminalNetwork (I E R : Type) where
  binary : TwoTerminal I E
  ports : R → Fin 3 → Bool ⊕ I

namespace TwoTerminalNetwork

variable {I E R C K : Type}

/-- The incidence graph of a network. -/
def incidence (N : TwoTerminalNetwork I E R) :
    MultiGraph ((Bool ⊕ I) ⊕ R) (IncidenceEdge E R) :=
  incidenceGraph N.binary.src N.binary.dst N.ports

/-- In a two-terminal drawing only the two variables are exposed.
A ternary centre is an interior vertex of this incidence graph. -/
def incidenceGadget (N : TwoTerminalNetwork I E R) :
    TwoTerminal (I ⊕ R) (IncidenceEdge E R) :=
  N.incidence.reindex (Equiv.sumAssoc Bool I R) (Equiv.refl _)

variable [Fintype I] [Fintype E] [Fintype R] [Fintype C] [CommSemiring K]

/-- The signature of a network. -/
def signature (N : TwoTerminalNetwork I E R) (M : E → Matrix C C K)
    (A : R → (Fin 3 → C) → K) : Matrix C C K :=
  fun x y => ∑ σ : I → C,
    (∏ e, M e (extend x y σ (N.binary.src e)) (extend x y σ (N.binary.dst e))) *
      ∏ r, A r (extend x y σ ∘ N.ports r)

omit [Fintype E] [Fintype R] in
private theorem sum_pins (f : (Bool ⊕ I → C) → K) (x y : C) :
    (∑ σ : Bool ⊕ I → C, if ∀ j : Bool, σ (.inl j) = pairPins x y j then f σ else 0) =
      ∑ σ : I → C, f (extend x y σ) := by
  let term (p : (Bool → C) × (I → C)) :=
    if p.1 = pairPins x y then f (Sum.elim p.1 p.2) else 0
  calc
    _ = ∑ p, term p := by
      apply Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow Bool I C)
      intro σ
      have decomp : Sum.elim (fun b : Bool => σ (.inl b)) (fun j : I => σ (.inr j)) = σ := by
        funext v
        cases v <;> rfl
      have pinned : (∀ b : Bool, σ (.inl b) = pairPins x y b) ↔
          (fun b : Bool => σ (.inl b)) = pairPins x y := funext_iff.symm
      change (if ∀ b, σ (.inl b) = pairPins x y b then f σ else 0) =
        term (fun b => σ (.inl b), fun j => σ (.inr j))
      simp only [term, pinned, decomp]
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      have extend_eq (σ : I → C) : Sum.elim (pairPins x y) σ = extend x y σ := by
        funext v
        rcases v with b | z
        · cases b <;> rfl
        · rfl
      simp only [term, Finset.sum_ite_eq', Finset.mem_univ, ite_true, extend_eq]

/-- The network signature is the sum over assignments with pinned terminals of the edge and row
    factors. -/
theorem signature_eq_pinned (N : TwoTerminalNetwork I E R) (M : E → Matrix C C K)
    (A : R → (Fin 3 → C) → K) (x y : C) :
    N.signature M A x y =
      ∑ σ : Bool ⊕ I → C, if ∀ j : Bool, σ (.inl j) = pairPins x y j then
        (∏ e, M e (σ (N.binary.src e)) (σ (N.binary.dst e))) *
          ∏ r, A r (σ ∘ N.ports r)
      else 0 := by
  exact (sum_pins (fun σ : Bool ⊕ I → C =>
    (∏ e, M e (σ (N.binary.src e)) (σ (N.binary.dst e))) *
      ∏ r, A r (σ ∘ N.ports r)) x y).symm

end TwoTerminalNetwork

namespace Code

variable {C K : Type} [Fintype C] [CommSemiring K] {b t : ℕ}

/-- The pinned value of a mixed code at pin colours `x, y` is the sum over colourings that agree
    with the pins of the product of binary matrix entries over edges and ternary table values over
    triangles. -/
theorem pinnedValue_occurrences (g : Code) (valid : g.Valid b t)
    (M : Fin b → Matrix C C K) (A : Fin t → (Fin 3 → C) → K)
    (pin : Bool ↪ Fin g.vertices) (x y : C) :
    g.pinnedValue M A pin (pairPins x y) =
      ∑ σ : Fin g.vertices → C, if ∀ j, σ (pin j) = pairPins x y j then
        (∏ e : Fin g.binary.length, M (g.binaryOccurrenceLabel valid e)
          (σ (g.src valid e)) (σ (g.dst valid e))) *
          ∏ r : Fin g.triangles.length, A (g.triangleOccurrenceLabel valid r) (σ ∘ g.ports valid r)
      else 0 := by
  unfold pinnedValue
  apply Finset.sum_congr rfl
  intro σ _
  apply ite_congr rfl (fun _ => ?_) (fun _ => rfl)
  have binary :
      (g.binary.map (binaryValue g.vertices b M σ)).prod =
        ∏ e : Fin g.binary.length, M (g.binaryOccurrenceLabel valid e)
          (σ (g.src valid e)) (σ (g.dst valid e)) := by
    conv_lhs => rw [← List.ofFn_getElem (xs := g.binary), List.map_ofFn, List.prod_ofFn]
    apply Finset.prod_congr rfl
    intro e _
    exact dite_eq_left (valid.1 _ (List.getElem_mem e.isLt))
  have ternary :
      (g.triangles.map (triangleValue g.vertices A σ)).prod =
        ∏ r : Fin g.triangles.length, A (g.triangleOccurrenceLabel valid r) (σ ∘ g.ports valid r) := by
    conv_lhs => rw [← List.ofFn_getElem (xs := g.triangles), List.map_ofFn, List.prod_ofFn]
    apply Finset.prod_congr rfl
    intro r _
    exact dite_eq_left (valid.2 _ (List.getElem_mem r.isLt))
  rw [binary, ternary]

end Code

namespace PlacedBinaryValue

variable {C K : Type} [Fintype C] [Field K]
  {neutral : Set (Matrix C C K)} {ternary : Set ((Fin 3 → C) → K)} {B : Matrix C C K}

/-- A finite incidence network with a cofacial drawing can be
numbered without changing its two-terminal table. -/
theorem of_network {I E R : Type} [Fintype I] [Fintype E] [Fintype R]
    (N : TwoTerminalNetwork I E R) (plane : PlanarEdgeGadget N.incidenceGadget)
    (M : E → Matrix C C K) (A : R → (Fin 3 → C) → K)
    (binary : ∀ e, M e ∈ neutral) (triangles : ∀ r, A r ∈ ternary) (scale : Kˣ) :
    PlacedBinaryValue neutral ternary ((scale : K) • N.signature M A) := by
  let labels := Fintype.equivFin E
  let names := Fintype.equivFin R
  let g := Code.ofIncidences N.binary.src N.binary.dst N.ports labels names
  let valid := Code.ofIncidences_valid N.binary.src N.binary.dst N.ports labels names
  let v := Fintype.equivFin (Bool ⊕ I)
  let pin : Bool ↪ Fin g.vertices := Function.Embedding.inl.trans v.toEmbedding
  let compare := Code.ofIncidencesEquiv N.binary.src N.binary.dst N.ports labels names
  let toGadget := N.incidence.reindexEquiv (Equiv.sumAssoc Bool I R) (Equiv.refl _)
  obtain ⟨drawing, outer⟩ := plane
  have cofacial : (drawing.transport toGadget.symm).OuterCofacial (.inl (.inl false)) (.inl (.inl true)) :=
    (drawing.outerCofacial_transport_iff toGadget.symm (.inl false) (.inl true)).mpr outer
  let D := drawing.transport toGadget.symm
  have target : (D.transport compare).OuterCofacial (.inl (pin false)) (.inl (pin true)) :=
    (D.outerCofacial_transport_iff compare (.inl (.inl false)) (.inl (.inl true))).mpr cofacial
  refine ⟨_, _, M ∘ labels.symm, A ∘ names.symm, fun j => binary _, fun j => triangles _,
    g, pin, valid, D.transport compare, scale, target, ?_⟩
  congr 1
  funext x y
  have read := Code.pinnedValue_ofIncidences_exact N.binary.src N.binary.dst N.ports labels names
    (M ∘ labels.symm) (A ∘ names.symm) (Sum.inl : Bool → Bool ⊕ I) (pairPins x y)
  change g.pinnedValue _ _ pin (pairPins x y) = _ at read
  simp only [Function.comp_apply, Equiv.symm_apply_apply] at read
  change N.signature M A x y = g.pinnedValue _ _ pin (pairPins x y)
  exact (N.signature_eq_pinned M A x y).trans read.symm

/-- Every placed binary value is the signature of a two-terminal network. -/
theorem exists_network (placed : PlacedBinaryValue neutral ternary B) :
    ∃ (I E R : Type) (_ : Fintype I) (_ : Fintype E) (_ : Fintype R)
      (N : TwoTerminalNetwork I E R), PlanarEdgeGadget N.incidenceGadget ∧
      ∃ (M : E → Matrix C C K) (A : R → (Fin 3 → C) → K) (scale : Kˣ),
        (∀ e, M e ∈ neutral) ∧ (∀ r, A r ∈ ternary) ∧ B = (scale : K) • N.signature M A := by
  obtain ⟨b, t, M, A, binaries, ternaries, g, pin, valid, drawing, scale, outer, table⟩ := placed
  let I := {v : Fin g.vertices // v ∉ Set.range pin}
  let order := orderedPortVertexEquiv pin
  let G : MultiGraph (Fin g.vertices) (Fin g.binary.length) := ⟨g.src valid, g.dst valid⟩
  let N : TwoTerminalNetwork I (Fin g.binary.length) (Fin g.triangles.length) :=
    ⟨G.reindex order.symm (Equiv.refl _), fun r i => order.symm (g.ports valid r i)⟩
  let transfer : IncidenceEquiv N.incidence
      (incidenceGraph (g.src valid) (g.dst valid) (g.ports valid)) :=
    ⟨order.sumCongr (Equiv.refl _), Equiv.refl _, by
      rintro (e | ⟨r, i⟩)
      · change Sum.inl (g.src valid e) = Sum.inl (order (order.symm (g.src valid e)))
        rw [Equiv.apply_symm_apply]
      · change Sum.inl (g.ports valid r i) = Sum.inl (order (order.symm (g.ports valid r i)))
        rw [Equiv.apply_symm_apply], by
      rintro (e | ⟨r, i⟩)
      · change Sum.inl (g.dst valid e) = Sum.inl (order (order.symm (g.dst valid e)))
        rw [Equiv.apply_symm_apply]
      · rfl⟩
  let rename := N.incidence.reindexEquiv (Equiv.sumAssoc Bool I (Fin g.triangles.length)) (Equiv.refl _)
  let compare : IncidenceEquiv N.incidenceGadget
      (incidenceGraph (g.src valid) (g.dst valid) (g.ports valid)) := rename.symm.trans transfer
  have cofacial : (drawing.transport compare.symm).OuterCofacial (.inl false) (.inl true) := by
    have leftRead : compare.vertex (.inl false) = .inl (pin false) := rfl
    have rightRead : compare.vertex (.inl true) = .inl (pin true) := rfl
    have inherited := (drawing.outerCofacial_transport_iff compare.symm
      (.inl (pin false)) (.inl (pin true))).mpr outer
    change (drawing.transport compare.symm).OuterCofacial
      (compare.vertex.symm (.inl (pin false))) (compare.vertex.symm (.inl (pin true))) at inherited
    rw [← leftRead, ← rightRead, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at inherited
    exact inherited
  refine ⟨I, _, _, inferInstance, inferInstance, inferInstance, N, ⟨drawing.transport compare.symm, cofacial⟩,
    M ∘ g.binaryOccurrenceLabel valid, A ∘ g.triangleOccurrenceLabel valid, scale,
    fun _ => binaries _, fun _ => ternaries _, ?_⟩
  refine table.trans (congrArg (fun T : Matrix C C K => (scale : K) • T) ?_)
  funext x y
  change g.pinnedValue M A pin (pairPins x y) =
    N.signature (M ∘ g.binaryOccurrenceLabel valid) (A ∘ g.triangleOccurrenceLabel valid) x y
  refine (g.pinnedValue_occurrences valid M A pin x y).trans
    (Eq.trans ?_ (N.signature_eq_pinned _ _ x y).symm)
  let colours : (Fin g.vertices → C) ≃ (Bool ⊕ I → C) := order.symm.arrowCongr (Equiv.refl C)
  apply Finset.sum_equiv colours (fun _ => by simp)
  intro σ _
  have pinRead (b : Bool) : (colours σ) (.inl b) = σ (pin b) := rfl
  have read (v : Fin g.vertices) : (colours σ) (order.symm v) = σ v :=
    congrArg σ (order.apply_symm_apply v)
  have srcRead (e : Fin g.binary.length) :
      (colours σ) (N.binary.src e) = σ (g.src valid e) := read _
  have dstRead (e : Fin g.binary.length) :
      (colours σ) (N.binary.dst e) = σ (g.dst valid e) := read _
  have portRead (r : Fin g.triangles.length) :
      (colours σ) ∘ N.ports r = σ ∘ g.ports valid r :=
    funext fun i => read _
  simp only [pinRead, srcRead, dstRead, portRead, Function.comp_apply]


end PlacedBinaryValue

end SymPlGH.MixedTriangles
