module

public import SymPlGH.Problem.BoundaryRibbonInsertion
public import SymPlGH.Problem.Marked.MarkedBinaryStrip
public import SymPlGH.Problem.Fielded.FieldedOccurrenceChart
public import PlanarHom.TwoTerminalFamilyInsertDegree

/-!
# Inserting a charged path into a graded plane graph

Each source occurrence receives the same actual strip. Both old
shores become the left shore of the section. An inner old vertex is
legal because all its incident arms have the same bundle size.
Private words and the order of the original ports are retained.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ResidueBoundaryGadget

open SymPlGH PlanarHom PlanarHom.MultiGraph PlanarHom.TwoTerminal
open SymPlGH.TwoSorted.TwinPhaseCompletionData (boundaryVertexDegree)
open scoped Classical BigOperators

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  (H : ResidueBoundaryGadget R (fun _ : Fin 2 => false))
  {V E : Type} (G : MultiGraph V E)

/-- The vertices after inserting a charged path on each edge. -/
abbrev InsertedVertex (_ : MultiGraph V E) := V ⊕ (Σ _ : E, H.StripPrivate)
/-- The edges after inserting a charged path on each edge. -/
abbrev InsertedEdge (_ : MultiGraph V E) := Σ _ : E, Fin H.input.graph.val.edges.length

/-- The named shores of the expanded graph, before numbering. -/
def insertedSide : InsertedVertex H G → Bool
  | .inl _ => false
  | .inr ⟨_,v⟩ => H.stripSide (.inr v)

theorem insertedSide_read (e : E) (v : Bool ⊕ H.StripPrivate) :
    H.insertedSide G (G.insertFamilyVertex e v) = H.stripSide v := by
  rcases v with b | v
  · cases b
    · exact (H.stripSide_port 0).symm
    · exact (H.stripSide_port 1).symm
  · rfl

/-- A fixed original strip is substituted at every literal edge. -/
def insertedOccurrence : ShoreOccurrenceGraph (InsertedVertex H G) (InsertedEdge H G) where
  graph := G.insertFamily (fun _ => H.stripGraph)
  side := H.insertedSide G
  sourceLeft e := (H.insertedSide_read G e.1 _).trans (H.stripSide_source e.2)
  targetRight e := (H.insertedSide_read G e.1 _).trans (H.stripSide_target e.2)

/-- The left field rows of an inserted vertex. -/
def insertedLeftRows : InsertedVertex H G → List (Fin P.leftFields.length)
  | .inl _ => []
  | .inr ⟨_,v⟩ => H.stripLeftRows (.inr v)

/-- The right field rows of an inserted vertex. -/
def insertedRightRows : InsertedVertex H G → List (Fin P.rightFields.length)
  | .inl _ => []
  | .inr ⟨_,v⟩ => H.stripRightRows (.inr v)

theorem insertedLeftRows_wrong (v : InsertedVertex H G) (right : H.insertedSide G v = true) :
    H.insertedLeftRows G v = [] := by
  rcases v with v | ⟨e,w⟩
  · rfl
  · rcases read : w.val with x | x
    · simp [insertedSide,stripSide,read,shoreSide] at right
    · simp [insertedLeftRows,stripLeftRows,read]

theorem insertedRightRows_wrong (v : InsertedVertex H G) (left : H.insertedSide G v = false) :
    H.insertedRightRows G v = [] := by
  rcases v with v | ⟨e,w⟩
  · rfl
  · rcases read : w.val with x | x
    · simp [insertedRightRows,stripRightRows,read]
    · simp [insertedSide,stripSide,read,shoreSide] at left

variable [Fintype V] [Fintype E]

variable {ports : Fin n ↪ V} (D : OrderedPortDrawing G ports)

/-- Every glued strip retains the old addresses at the ordered boundary. -/
def insertedDrawing : OrderedPortDrawing (H.insertedOccurrence G).graph (ports.trans Function.Embedding.inl) :=
  Classical.choice (D.exists_insertFamily (fun _ => Classical.choice H.stripGraph_exists_drawing))

def insertedInput : FieldedInput P := by
  let O := H.insertedOccurrence G
  exact ⟨O.planeInput (H.insertedDrawing G D).drawing,
    fun v => H.insertedLeftRows G (O.vertexNumber.symm (.inl v)),
    fun v => H.insertedRightRows G (O.vertexNumber.symm (.inr v))⟩

omit [Fintype V] in
private theorem inserted_degree_of_source (v : V) (noTargets : ∀ e, G.dst e ≠ v) :
    (H.insertedOccurrence G).graph.degree (.inl v) =
      G.degree v * H.stripGraph.degree (.inl false) := by
  change (G.insertFamily (fun _ => H.stripGraph)).degree (.inl v) = _
  have count : G.degree v = ∑ e : E, if G.src e = v then 1 else 0 := by
    have empty : (Finset.univ.filter fun e : E => G.dst e = v) = ∅ :=
      Finset.filter_eq_empty_iff.mpr (fun e _ => noTargets e)
    unfold PlanarHom.MultiGraph.degree
    rw [empty,Finset.card_empty,add_zero,Finset.card_filter]
  rw [insertFamily_degree_old,count,Finset.sum_mul]
  simp only [noTargets,ite_false,add_zero]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> simp

omit [Fintype V] in
private theorem inserted_degree_of_target (v : V) (noSources : ∀ e, G.src e ≠ v) :
    (H.insertedOccurrence G).graph.degree (.inl v) =
      G.degree v * H.stripGraph.degree (.inl true) := by
  change (G.insertFamily (fun _ => H.stripGraph)).degree (.inl v) = _
  have count : G.degree v = ∑ e : E, if G.dst e = v then 1 else 0 := by
    have empty : (Finset.univ.filter fun e : E => G.src e = v) = ∅ :=
      Finset.filter_eq_empty_iff.mpr (fun e _ => noSources e)
    unfold PlanarHom.MultiGraph.degree
    rw [empty,Finset.card_empty,zero_add,Finset.card_filter]
  rw [insertFamily_degree_old,count,Finset.sum_mul]
  simp only [noSources,ite_false,zero_add]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> simp

variable (side : V → Bool) (srcSide : ∀ e, side (G.src e) = false) (dstSide : ∀ e, side (G.dst e) = true)

include srcSide dstSide in
omit [Fintype V] in
/-- An original vertex is incident only on one end of the inserted strips. -/
theorem inserted_degree (v : V) :
    (H.insertedOccurrence G).graph.degree (.inl v) =
      G.degree v * H.stripGraph.degree (.inl (side v)) := by
  cases shore : side v
  · exact H.inserted_degree_of_source G v (fun e eq =>
      Bool.false_ne_true (shore.symm.trans ((congrArg side eq).symm.trans (dstSide e))))
  · exact H.inserted_degree_of_target G v (fun e eq =>
      Bool.false_ne_true ((srcSide e).symm.trans ((congrArg side eq).trans shore)))

theorem stripLeft_privateGrade (v : H.StripPrivate) (side : H.stripSide (.inr v) = false) :
    ((H.stripLeftRows (.inr v)).map R.left_grade).sum ≡ H.stripGraph.degree (.inr v) [MOD R.leftOrder] := by
  rw [Nat.ModEq,H.strip_degree,H.stripVertex_private]
  rcases read : v.val with x | x
  · have off := v.property
    rw [read] at off
    simpa only [stripLeftRows,stripVertex_private,read,Sum.elim_inl,boundaryVertexDegree] using H.legal.1 x off
  · simp [stripSide,read,shoreSide] at side

theorem stripRight_privateGrade (v : H.StripPrivate) (side : H.stripSide (.inr v) = true) :
    ((H.stripRightRows (.inr v)).map R.right_grade).sum ≡ H.stripGraph.degree (.inr v) [MOD R.rightOrder] := by
  rw [Nat.ModEq,H.strip_degree,H.stripVertex_private]
  rcases read : v.val with x | x
  · simp [stripSide,read,shoreSide] at side
  · have off := v.property
    rw [read] at off
    simpa only [stripRightRows,stripVertex_private,read,Sum.elim_inr,boundaryVertexDegree] using H.legal.2 x off

variable (balanced : ∀ v ∉ Set.range ports, R.leftOrder ∣ G.degree v)

include side srcSide dstSide balanced in
set_option backward.isDefEq.respectTransparency false in
/-- The actual inserted section graph with the old ordered ports. -/
def insertChargedStrips : ResidueBoundaryGadget R (fun _ : Fin n => false) := by
  let O := H.insertedOccurrence G
  let addressed := ports.trans (Function.Embedding.inl : V ↪ InsertedVertex H G)
  let numbered := O.portNumber addressed
  refine ⟨H.insertedInput G D,numbered,fun i => O.vertexNumber_side (addressed i),
    O.planeInput_ordered (H.insertedDrawing G D),?_⟩
  constructor
  · intro v off
    obtain ⟨u,hu⟩ := O.vertexNumber.surjective (.inl v)
    have tag := O.vertexNumber_side u
    have degree := O.vertexDegree_numbered u
    rw [hu] at tag degree
    change O.code.leftDegree v = O.graph.degree u at degree
    change ((H.insertedLeftRows G (O.vertexNumber.symm (.inl v))).map R.left_grade).sum % R.leftOrder =
      O.code.leftDegree v % R.leftOrder
    rw [← hu,Equiv.symm_apply_apply,degree]
    rcases u with v | ⟨e,w⟩
    · have free : v ∉ Set.range ports := by
        rintro ⟨i,rfl⟩
        exact off ⟨i,hu⟩
      change 0 % R.leftOrder = O.graph.degree (.inl v) % R.leftOrder
      rw [H.inserted_degree G side srcSide dstSide v,Nat.zero_mod]
      exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (balanced v free) _ ) |>.symm
    · change ((H.stripLeftRows (.inr w)).map R.left_grade).sum % R.leftOrder =
        (G.insertFamily (fun _ => H.stripGraph)).degree (.inr ⟨e,w⟩) % R.leftOrder
      rw [insertFamily_degree_private]
      exact H.stripLeft_privateGrade w tag.symm
  · intro v _
    obtain ⟨u,hu⟩ := O.vertexNumber.surjective (.inr v)
    have tag := O.vertexNumber_side u
    have degree := O.vertexDegree_numbered u
    rw [hu] at tag degree
    change O.code.rightDegree v = O.graph.degree u at degree
    change ((H.insertedRightRows G (O.vertexNumber.symm (.inr v))).map R.right_grade).sum % R.rightOrder =
      O.code.rightDegree v % R.rightOrder
    rw [← hu,Equiv.symm_apply_apply,degree]
    rcases u with v | ⟨e,w⟩
    · exact (Bool.false_ne_true tag.symm).elim
    · change ((H.stripRightRows (.inr w)).map R.right_grade).sum % R.rightOrder =
        (G.insertFamily (fun _ => H.stripGraph)).degree (.inr ⟨e,w⟩) % R.rightOrder
      rw [insertFamily_degree_private]
      exact H.stripRight_privateGrade w tag.symm

/-- The fielded chart keeps exactly the private words at their
original strip addresses. -/
def insertedFieldedChart :
    FieldedOccurrenceChart (H.insertChargedStrips G D side srcSide dstSide balanced).input
      (H.insertedOccurrence G).graph (H.insertedSide G) (H.insertedLeftRows G) (H.insertedRightRows G) := by
  let O := H.insertedOccurrence G
  refine ⟨O.numbering.symm,fun v => ?_,?_ ,?_⟩
  · exact (O.vertexNumber_side (O.vertexNumber.symm v)).symm.trans
      (congrArg shoreSide (O.vertexNumber.apply_symm_apply v))
  · rintro (v | v)
    · rfl
    · exact (H.insertedLeftRows_wrong G _ ((O.vertexNumber_side
        (O.vertexNumber.symm (.inr v))).symm.trans
          (congrArg shoreSide (O.vertexNumber.apply_symm_apply (.inr v))))).symm
  · rintro (v | v)
    · exact (H.insertedRightRows_wrong G _ ((O.vertexNumber_side
        (O.vertexNumber.symm (.inl v))).symm.trans
          (congrArg shoreSide (O.vertexNumber.apply_symm_apply (.inl v))))).symm
    · rfl

/-- In the inserted fielded chart, the `i`-th port of the charged strip insertion is incident to
    the original port vertex `ports i`. -/
theorem insertedFieldedChart_ports (i : Fin n) :
    (H.insertedFieldedChart G D side srcSide dstSide balanced).incidence.vertex
      ((H.insertChargedStrips G D side srcSide dstSide balanced).ports i) = .inl (ports i) :=
  (H.insertedOccurrence G).vertexNumber.symm_apply_apply (.inl (ports i))

end SymPlGH.TwoSorted.ResidueBoundaryGadget
