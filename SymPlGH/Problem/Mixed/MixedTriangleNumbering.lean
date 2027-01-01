module

public import SymPlGH.Problem.Mixed.MixedTriangleFiniteQuery

/-!
# Numbering a planar binary and ternary incidence graph

The variable numbering is independent of the ternary centres.
The centres occur only in the planarity witness. Each ternary
occurrence keeps its three ordered ports in the encoded word.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.MixedTriangles.Code

open PlanarHom PlanarHom.MultiGraph
open PlanarHom.Complexity.MixedCode
open scoped Classical

variable {V E R : Type} [Fintype V] [Fintype E] [Fintype R]
  {b t : ℕ}

def binaryWord (src dst : E → V) (label : E → Fin b) (e : E) : EdgeWord :=
  ((Fintype.equivFin V (src e)).val, (Fintype.equivFin V (dst e)).val, (label e).val)

def ternaryWord (ports : R → Fin 3 → V) (label : R → Fin t) (r : R) : TriangleWord :=
  let p := Fintype.equivFin V ∘ ports r
  ((p 0).val, (p 1).val, (p 2).val, (label r).val)

omit [Fintype R] in
theorem ternaryWord_port (ports : R → Fin 3 → V) (label : R → Fin t)
    (r : R) (i : Fin 3) :
    trianglePortIndex (ternaryWord ports label r) i =
      (Fintype.equivFin V (ports r i)).val := by
  fin_cases i <;> rfl

/-- Write each occurrence once in its finite numbering. -/
def ofIncidences (src dst : E → V) (ports : R → Fin 3 → V)
    (binary : E → Fin b) (ternary : R → Fin t) : Code :=
  ⟨Fintype.card V, List.ofFn (binaryWord src dst binary ∘ (Fintype.equivFin E).symm),
    List.ofFn (ternaryWord ports ternary ∘ (Fintype.equivFin R).symm)⟩

/-- The mixed code built from incidence data is valid. -/
theorem ofIncidences_valid (src dst : E → V) (ports : R → Fin 3 → V)
    (binary : E → Fin b) (ternary : R → Fin t) :
    (ofIncidences src dst ports binary ternary).Valid b t := by
  constructor
  · intro word mem
    obtain ⟨num, rfl⟩ := List.mem_ofFn.mp mem
    exact ⟨(Fintype.equivFin V _).isLt, (Fintype.equivFin V _).isLt,
      (binary ((Fintype.equivFin E).symm num)).isLt⟩
  · intro word mem
    obtain ⟨num, rfl⟩ := List.mem_ofFn.mp mem
    refine ⟨fun i => ?_, (ternary ((Fintype.equivFin R).symm num)).isLt⟩
    rw [Function.comp_apply, ternaryWord_port]
    exact (Fintype.equivFin V _).isLt

variable (src dst : E → V) (ports : R → Fin 3 → V)
    (binary : E → Fin b) (ternary : R → Fin t)

def binaryNumber : E ≃ Fin (ofIncidences src dst ports binary ternary).binary.length :=
  (Fintype.equivFin E).trans (finCongr List.length_ofFn.symm)

def ternaryNumber : R ≃ Fin (ofIncidences src dst ports binary ternary).triangles.length :=
  (Fintype.equivFin R).trans (finCongr List.length_ofFn.symm)

theorem binaryNumber_word (e : E) :
    (ofIncidences src dst ports binary ternary).binary[
      (binaryNumber src dst ports binary ternary e).val] =
      binaryWord src dst binary e := by
  simp only [ofIncidences, List.getElem_ofFn, Function.comp_apply]
  change binaryWord src dst binary ((Fintype.equivFin E).symm (Fintype.equivFin E e)) = _
  rw [Equiv.symm_apply_apply]

theorem ternaryNumber_word (r : R) :
    (ofIncidences src dst ports binary ternary).triangles[
      (ternaryNumber src dst ports binary ternary r).val] =
      ternaryWord ports ternary r := by
  simp only [ofIncidences, List.getElem_ofFn, Function.comp_apply]
  change ternaryWord ports ternary ((Fintype.equivFin R).symm (Fintype.equivFin R r)) = _
  rw [Equiv.symm_apply_apply]

/-- The encoded input has exactly the supplied incidence graph,
including every ordered spoke at each ternary centre. -/
def ofIncidencesEquiv :
    let g := ofIncidences src dst ports binary ternary
    let valid := ofIncidences_valid src dst ports binary ternary
    IncidenceEquiv (incidenceGraph src dst ports)
      (incidenceGraph (g.src valid) (g.dst valid) (g.ports valid)) := by
  intro g valid
  let v := Fintype.equivFin V
  let e := binaryNumber src dst ports binary ternary
  let u := ternaryNumber src dst ports binary ternary
  refine ⟨v.sumCongr u, e.sumCongr (u.prodCongr (Equiv.refl (Fin 3))), ?_, ?_⟩
  · rintro (j | ⟨r, i⟩)
    · apply congrArg Sum.inl
      apply Fin.ext
      change g.binary[(e j).val].1 = (v (src j)).val
      rw [binaryNumber_word]
      rfl
    · apply congrArg Sum.inl
      apply Fin.ext
      change trianglePortIndex g.triangles[(u r).val] i = (v (ports r i)).val
      rw [ternaryNumber_word, ternaryWord_port]
  · rintro (j | ⟨r, i⟩)
    · apply congrArg Sum.inl
      apply Fin.ext
      change g.binary[(e j).val].2.1 = (v (dst j)).val
      rw [binaryNumber_word]
      rfl
    · rfl

section Value

variable {C K J : Type} [Fintype C] [CommSemiring K]

/-- Fix the colours at the given ports of the literal mixed instance. -/
def pinnedValue (g : Code) (M : Fin b → Matrix C C K) (A : Fin t → (Fin 3 → C) → K)
    (atPort : J → Fin g.vertices) (pins : J → C) : K :=
  ∑ σ : Fin g.vertices → C, if ∀ j, σ (atPort j) = pins j then
    (g.binary.map (binaryValue g.vertices b M σ)).prod *
      (g.triangles.map (triangleValue g.vertices A σ)).prod
  else 0

/-- Numbering preserves the open tensor as well as the incidence
drawing. There is no colour sum at a ternary centre. -/
theorem pinnedValue_ofIncidences_exact [DecidableEq V]
    (M : Fin b → Matrix C C K) (A : Fin t → (Fin 3 → C) → K)
    (atPort : J → V) (pins : J → C) :
    (ofIncidences src dst ports binary ternary).pinnedValue M A
      (Fintype.equivFin V ∘ atPort) pins =
    ∑ σ : V → C, if ∀ j, σ (atPort j) = pins j then
      (∏ e, M (binary e) (σ (src e)) (σ (dst e))) *
        (∏ r, A (ternary r) (σ ∘ ports r))
    else 0 := by
  let numbering := Fintype.equivFin V
  unfold pinnedValue
  apply Fintype.sum_equiv (numbering.symm.arrowCongr (Equiv.refl C))
  intro σ
  let read : V → C := σ ∘ numbering
  change (if ∀ j, read (atPort j) = pins j then _ else 0) =
    (if ∀ j, read (atPort j) = pins j then _ else 0)
  apply ite_congr rfl (fun _ => ?_) (fun _ => rfl)
  have binaryRead (e : E) :
      binaryValue (Fintype.card V) b M σ (binaryWord src dst binary e) =
        M (binary e) (read (src e)) (read (dst e)) := by
    let word := binaryWord src dst binary e
    have fits : word.1 < Fintype.card V ∧ word.2.1 < Fintype.card V ∧ word.2.2 < b :=
      ⟨(numbering _).isLt, (numbering _).isLt, (binary e).isLt⟩
    exact dite_eq_left fits
  have triangleRead (r : R) :
      triangleValue (Fintype.card V) A σ (ternaryWord ports ternary r) =
        A (ternary r) (read ∘ ports r) := by
    have valid : (∀ i, trianglePortIndex (ternaryWord ports ternary r) i < Fintype.card V) ∧
        triangleLabel (ternaryWord ports ternary r) < t := by
      refine ⟨fun i => ?_, (ternary r).isLt⟩
      rw [ternaryWord_port]
      exact (numbering _).isLt
    rw [triangleValue, dite_eq_left valid]
    apply congrArg (A (ternary r))
    funext i
    exact congrArg σ (Fin.ext (ternaryWord_port ports ternary r i))
  simp only [ofIncidences, List.map_ofFn, List.prod_ofFn, Function.comp_apply, binaryRead, triangleRead]
  exact congrArg₂ (· * ·)
    ((Fintype.equivFin E).symm.prod_comp (fun e => M (binary e) (read (src e)) (read (dst e))))
    ((Fintype.equivFin R).symm.prod_comp (fun r => A (ternary r) (read ∘ ports r)))

end Value

end SymPlGH.MixedTriangles.Code
