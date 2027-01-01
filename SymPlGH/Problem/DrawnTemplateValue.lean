module

public import SymPlGH.Problem.Ordered.OrderedGateFamilyCompiler
public import SymPlGH.Problem.Ordered.OrderedPortStemTemplate
public import SymPlGH.Problem.Ordered.OrderedBoundaryRim

/-!
# Drawn templates from ordered boundary drawings and their tensors

An ordered boundary drawing over any finite vertex and edge types is numbered
into a drawn template (`DrawnTemplate.ofDrawing`); the template's signature is
the boundary value of the drawing (`templateSignature_ofDrawing`). The
stemmed form (`DrawnTemplate.stemmed`) moves the old ports inside and joins
each to a new port by one edge of a given label.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.OrderedGateFamily

open PlanarHom PlanarHom.MultiGraph PlanarHom.FixedGadgetNetwork PlanarHom.Complexity
open scoped Classical BigOperators Matrix

namespace DrawnTemplate

variable {b n : ℕ}

/-- The signature of a drawn template is the boundary graph value of its drawing. -/
theorem templateSignature_eq {C K : Type} [Fintype C] [CommSemiring K]
    (D : DrawnTemplate b n) (M : Fin b → Matrix C C K) (pins : Fin n → C) :
    templateSignature D.template M Fin.elim0 pins =
      SymPlGH.boundaryGraphValue D.graph (fun e => M (D.label e)) (fun _ => 1) pins := by
  change (∑ η : Fin D.privateCount → C,
    factor (ofColoredFinGraph D.graph D.label).code M Fin.elim0 (mergeColor pins η)) = _
  unfold SymPlGH.boundaryGraphValue
  have enumeration :
      @Pi.instFintype (Fin D.privateCount) (fun _ => C) (fun a b => Classical.propDecidable (a = b)) _ _ =
      @Pi.instFintype (Fin D.privateCount) (fun _ => C) (instDecidableEqFin _) _ _ := Subsingleton.elim _ _
  rw [enumeration]
  apply Finset.sum_congr rfl
  intro y _
  rw [ofColoredFinGraph_factor]
  simp

variable {V E : Type} [Fintype V] [Fintype E]

/-- Number the private vertices and the edges of an ordered boundary drawing. -/
def ofDrawing (G : MultiGraph (Fin n ⊕ V) E) (D : OrderedBoundaryDrawing G) (label : E → Fin b) :
    DrawnTemplate b n :=
  let v := Fintype.equivFin V
  let e := Fintype.equivFin E
  let vertices := (Equiv.refl (Fin n)).sumCongr v
  let H := G.reindex vertices e
  let number := G.reindexEquiv vertices e
  ⟨_, _, H, D.transportPorts number v (fun x => by rcases x <;> rfl), label ∘ e.symm⟩

/-- The template signature of an ordered drawing is the boundary value of the drawn graph. -/
theorem templateSignature_ofDrawing {C K : Type} [Fintype C] [CommSemiring K]
    (G : MultiGraph (Fin n ⊕ V) E) (D : OrderedBoundaryDrawing G) (label : E → Fin b)
    (M : Fin b → Matrix C C K) (pins : Fin n → C) :
    templateSignature (ofDrawing G D label).template M Fin.elim0 pins =
      SymPlGH.boundaryGraphValue G (fun e => M (label e)) (fun _ => 1) pins := by
  rw [templateSignature_eq]
  let v := Fintype.equivFin V
  let e := Fintype.equivFin E
  let numbered := (Equiv.refl (Fin n)).sumCongr v
  change SymPlGH.boundaryGraphValue (G.reindex numbered e) (fun i => M (label (e.symm i))) (fun _ => 1) pins = _
  unfold SymPlGH.boundaryGraphValue
  have enumeration :
      @Pi.instFintype (Fin (Fintype.card V)) (fun _ => C) (fun a b => Classical.propDecidable (a = b)) _ _ =
      @Pi.instFintype (Fin (Fintype.card V)) (fun _ => C) (instDecidableEqFin _) _ _ := Subsingleton.elim _ _
  rw [enumeration]
  apply Fintype.sum_equiv (v.symm.arrowCongr (Equiv.refl C))
  intro colours
  simp only [Finset.prod_const_one, one_mul]
  apply Fintype.prod_equiv e.symm
  intro j
  have paint (p : Fin n ⊕ V) : Sum.elim pins colours (numbered p) =
      Sum.elim pins ((v.symm.arrowCongr (Equiv.refl C)) colours) p := by
    cases p <;> simp [numbered, Equiv.arrowCongr_apply]
  change M (label (e.symm j)) (Sum.elim pins colours (numbered (G.src (e.symm j))))
    (Sum.elim pins colours (numbered (G.dst (e.symm j)))) = _
  rw [paint, paint]

/-- The ports moved inside, each joined to a new port by an edge labelled `stem`. -/
def stemmed (G : MultiGraph (Fin n ⊕ V) E) (D : OrderedBoundaryDrawing G) (label : E → Fin b)
    (stem : Fin b) : DrawnTemplate b n :=
  ofDrawing (portStemGraph G) D.portStems (Sum.elim label fun _ => stem)

/-- If the stem label is assigned the identity matrix, the template signature of the stemmed
    drawing is the boundary graph value of the drawn graph. -/
theorem templateSignature_stemmed {C K : Type} [Fintype C] [CommSemiring K]
    (G : MultiGraph (Fin n ⊕ V) E) (D : OrderedBoundaryDrawing G) (label : E → Fin b) (stem : Fin b)
    (M : Fin b → Matrix C C K) (identity : M stem = 1) (pins : Fin n → C) :
    templateSignature (stemmed G D label stem).template M Fin.elim0 pins =
      SymPlGH.boundaryGraphValue G (fun e => M (label e)) (fun _ => 1) pins := by
  rw [stemmed, templateSignature_ofDrawing]
  have h : (fun e : E ⊕ Fin n => M (Sum.elim label (fun _ => stem) e)) =
      Sum.elim (fun e => M (label e)) (fun _ : Fin n => M stem) := by
    funext x; rcases x <;> rfl
  rw [h, boundaryGraphValue_portStems, identity]
  rw [Finset.sum_eq_single pins]
  · simp
  · intro mid _ ne
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ne
    rw [Finset.prod_eq_zero (Finset.mem_univ i)]
    · simp
    · exact Matrix.one_apply_ne (Ne.symm hi)
  · simp

end DrawnTemplate

end SymPlGH.OrderedGateFamily
