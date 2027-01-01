module

public import SymPlGH.Problem.Reverse.ReverseFaceAssemblyDrawing
public import SymPlGH.Problem.Reverse.ReverseFaceFanAtOrderedPorts
public import SymPlGH.Problem.TwoSorted.TwoSortedOccurrenceNumbering

/-!
# The paid graph on the same face-fan drawing

Unused side columns are removed before numbering. Every arm retains
its literal occurrence number and the unbundled graph retains the
same original ordered ports.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.ProjectingSpider

open PlanarHom PlanarHom.MultiGraph SymPlGH.TwoSorted
open scoped Classical

variable {O V : Type} {tail : O → ℕ} (negative : ∀ o : O, Fin (tail o+1) → Bool)

/-- The paid columns of all faces. -/
abbrev ReversePaidFaceColumn := Σ o : O, ReverseFacePaidColumn (negative o)
/-- The vertices of the paid face graph: the original vertices, the face visits, and the paid
    column centres. -/
abbrev ReversePaidFaceVertex := (V ⊕ ReverseFaceVisit tail) ⊕
  (ReverseFaceVisit tail ⊕ ReversePaidFaceColumn negative)
/-- The edges of the paid face graph: two per face visit and three per paid column. -/
abbrev ReversePaidFaceEdge := (ReverseFaceVisit tail × Bool) ⊕ (ReversePaidFaceColumn negative × Fin 3)

variable (arrive : ReverseFaceVisit tail → V)

/-- The left end of an edge of the paid face graph. -/
def reversePaidFaceSource : ReversePaidFaceEdge negative → V ⊕ ReverseFaceVisit tail
  | .inl (a,false) => .inl (arrive a)
  | .inl (a,true) => .inr a
  | .inr (⟨o,c⟩,i) => .inr ⟨o,c.val.corner i⟩

/-- The right end of an edge of the paid face graph. -/
def reversePaidFaceTarget : ReversePaidFaceEdge negative →
    ReverseFaceVisit tail ⊕ ReversePaidFaceColumn negative
  | .inl (a,_) => .inl a
  | .inr (c,_) => .inr c

/-- The graph before replacing conjugate arms by the issued bundles. -/
def reversePaidFaceGraph : ShoreOccurrenceGraph (ReversePaidFaceVertex (V := V) negative)
    (ReversePaidFaceEdge negative) where
  graph := ⟨Sum.inl ∘ reversePaidFaceSource negative arrive, Sum.inr ∘ reversePaidFaceTarget negative⟩
  side := Sum.elim (fun _ => false) (fun _ => true)
  sourceLeft _ := rfl
  targetRight _ := rfl

/-- The multiplicity of an edge of the paid face graph. -/
def reversePaidFaceArmCopies (period : ℕ) : ReversePaidFaceEdge negative → ℕ
  | .inl (_,false) => 1
  | .inl (_,true) => period-1
  | .inr (⟨o,c⟩,i) => (reverseFaceColumnStar (negative o) c.val).copies period i

def reversePaidFaceColumnInclusion :
    ReversePaidFaceColumn negative ↪ ReverseFaceColumn tail :=
  Function.Embedding.sigmaMap (Function.Embedding.refl O) (fun o => Function.Embedding.subtype (ReverseFaceKeepsColumn (negative o)))

/-- The embedding of the paid face graph into the face assembly graph. -/
def reversePaidFaceIncidence :
    IncidenceEmbedding (reversePaidFaceGraph negative arrive).graph (reverseFaceAssemblyGraph tail arrive) where
  vertex := (Function.Embedding.refl _).sumMap ((Function.Embedding.refl _).sumMap
    (reversePaidFaceColumnInclusion negative))
  edge := (Function.Embedding.refl _).sumMap ((reversePaidFaceColumnInclusion negative).prodMap
    (Function.Embedding.refl _))
  src_eq := by
    rintro (⟨a,b⟩ | ⟨⟨o,c⟩,j⟩)
    · cases b <;> rfl
    · rfl
  dst_eq := by rintro (⟨a,b⟩ | ⟨⟨o,c⟩,j⟩) <;> rfl

/-- The ports of the paid face graph, the original ports. -/
def reversePaidFacePorts {n : ℕ} (ports : Fin n ↪ V) :
    Fin n ↪ ReversePaidFaceVertex (V := V) negative :=
  (ports.trans Function.Embedding.inl).trans Function.Embedding.inl

/-- Keep the selected columns on the same face drawing. -/
def reversePaidFaceDrawing {n : ℕ} {ports : Fin n ↪ V}
    (out : OrderedPortDrawing (reverseFaceAssemblyGraph tail arrive)
      ((ports.trans Function.Embedding.inl).trans Function.Embedding.inl)) :
    OrderedPortDrawing (reversePaidFaceGraph negative arrive).graph (reversePaidFacePorts negative ports) where
  drawing := out.drawing.pullback (reversePaidFaceIncidence negative arrive)
  nonnegative v := out.nonnegative ((reversePaidFaceIncidence negative arrive).vertex v)
  curves e t := out.curves ((reversePaidFaceIncidence negative arrive).edge e) t
  axis := out.axis
  order := out.order

end SymPlGH.ProjectingSpider
