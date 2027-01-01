module

public import SymPlGH.Problem.Reverse.ReverseFaceMomentWriter
public import SymPlGH.Core.ProjectiveCoefficientExtension
public import SymPlGH.Problem.Marked.MarkedTypedCutRead
public import SymPlGH.Problem.Reverse.ReverseFaceOrderedTensor
public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedLocalTransport
public import SymPlGH.Problem.TwoSorted.TwoSortedFieldedAdaptiveHardness
public import PlanarHom.GraphComponentSemantics

/-!
# Exact paid reverse query with freely placed moments

The face identity already accepts arbitrary original vertex weights.
Here each weight is the product of the original unary occurrences at
that vertex. The public row numbers identify these factors on the same
issued block, so the usual three-counter correction applies.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.ProjectingSpider

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open PlanarCounting.Statement SymPlGH.TwoSorted SymPlGH.ConjugateInterpolation
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode Matrix
open scoped Classical BigOperators

set_option backward.isDefEq.respectTransparency false

variable {q : ℕ} (Q : Presentation q q)
  (H : Matrix (Fin q) (Fin q) Q.field.K)
  (conjugate : Q.field.K →+* Q.field.K)

/-- The two official Eulerian source languages share the same word.
The plain value treats both labels as forward edges. -/
def reverseFaceMomentValue (signed : Bool) (x : EvenPlaneInput Q.leftFields.length) : Q.field.K :=
  if signed then evenConjugateValue H conjugate Q.leftFields.get (fun _ => 1) x
    else evenPlainValue H Q.leftFields.get (fun _ => 1) x

private def markWeight (embed : Q.field.K →+* ℂ) (n : ℕ) (colour : Fin q) : ℂ :=
  if h : n < Q.leftFields.length then embed (Q.leftFields.get ⟨n,h⟩ colour) else 1

private def momentWeight (embed : Q.field.K →+* ℂ) (x : MixedCode) (v : ℕ) (c : Fin q) : ℂ :=
  ((reverseFaceMomentLabels x v).map fun n => markWeight Q embed n c).prod

private theorem momentWeight_new (embed : Q.field.K →+* ℂ)
    (x : EvenPlaneInput Q.leftFields.length) {v : ℕ} (outside : x.val.vertices ≤ v) (c : Fin q) :
    momentWeight Q embed x.val v c = 1 := by
  have empty : x.val.unaries.filter (fun row => decide (row.1 = v)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro row mem
    have fit := (x.property.1.1.2 row mem).1
    have no : row.1 ≠ v := by omega
    simp [no]
  simp [momentWeight,reverseFaceMomentLabels,empty]

private theorem originalUnaries_read (embed : Q.field.K →+* ℂ)
    (x : EvenPlaneInput Q.leftFields.length) (old : Fin x.val.vertices → Fin q) :
    embed ((x.val.unaries.map (unaryValue x.val.vertices Q.leftFields.length Q.leftFields.get old)).prod) =
      ∏ v : Fin x.val.vertices, momentWeight Q embed x.val v.val (old v) := by
  rw [map_list_prod,List.map_map]
  rw [← PlanarHom.GraphComponentCode.prod_filtered_partition x.val.unaries
    (fun (v : Fin x.val.vertices) (row : ℕ × ℕ) => row.1 = v.val)
    (embed ∘ unaryValue x.val.vertices Q.leftFields.length Q.leftFields.get old) (by
      intro row mem
      exact ⟨⟨row.1,(x.property.1.1.2 row mem).1⟩,rfl,fun v eq => Fin.ext eq.symm⟩)]
  apply Finset.prod_congr rfl
  intro v _
  unfold momentWeight reverseFaceMomentLabels
  rw [List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro row mem
  obtain ⟨used,atVertex⟩ := List.mem_filter.mp mem
  have valid := x.property.1.1.2 row used
  have atV : (⟨row.1,valid.1⟩ : Fin x.val.vertices) = v := Fin.ext (of_decide_eq_true atVertex)
  simp only [Function.comp_apply,unaryValue,dite_eq_left valid,markWeight,
    dite_eq_left valid.2,atV]

private abbrev SourceGraph (x : EvenPlaneInput Q.leftFields.length) :=
  (reverseFaceMomentGraph x).val
private abbrev SourceMixed (x : EvenPlaneInput Q.leftFields.length) := (SourceGraph Q x).toPlanarHomMixedCode

private theorem originalBinary_read
    (P : ProjectingHalf q) (embed : Q.field.K →+* ℂ)
    (compatible : ∀ a, embed (conjugate a) = star (embed a))
    (read_half : H.map embed = P.H) (signed : Bool)
    (x : EvenPlaneInput Q.leftFields.length) (valid : (SourceGraph Q x).Valid)
    (old : Fin x.val.vertices → Fin q) :
    let G := (SourceMixed Q x).toMultiGraph ((SourceGraph Q x).toPlanarHomMixedCode_valid valid)
    embed ((x.val.edges.map (binaryValue x.val.vertices 2
      (if signed then conjugateTables H conjugate else plainTables H) old)).prod) =
      ∏ e : Fin (SourceMixed Q x).edges.length, faceEdgeSign
        (reverseFacePublicSign (SourceGraph Q x) (reverseFaceMomentSource signed x).val.2 e)
        (P.H (old (G.src e)) (old (G.dst e))) := by
  intro G
  rw [map_list_prod,List.map_map,← List.ofFn_getElem_eq_map,List.prod_ofFn]
  have edges : (SourceMixed Q x).edges.length = x.val.edges.length := by
    change ((x.val.edges.map (fun t => (t.1,t.2.1))).map (fun t => (t.1,t.2,0))).length = _
    simp only [List.length_map]
  symm
  apply Fintype.prod_equiv (finCongr edges)
  intro e
  let i := (finCongr edges) e
  let row := x.val.edges.get i
  have used := x.property.1.1.1 row (List.get_mem _ i)
  have printed : (SourceMixed Q x).edges.get e = (row.1,row.2.1,0) := by
    change ((x.val.edges.map (fun t => (t.1,t.2.1))).map (fun t => (t.1,t.2,0))).get
      ⟨i.val,by simpa only [List.length_map] using i.isLt⟩ = _
    simp only [List.get_eq_getElem,List.getElem_map,row,i,finCongr_apply_coe]
  have src : (⟨row.1,used.1⟩ : Fin x.val.vertices) = G.src e :=
    Fin.ext (congrArg Prod.fst printed).symm
  have dst : (⟨row.2.1,used.2.1⟩ : Fin x.val.vertices) = G.dst e :=
    Fin.ext (congrArg (fun t => t.2.1) printed).symm
  have entry (a b : Fin q) : embed (H a b) = P.H a b :=
    congrArg (fun M : Matrix (Fin q) (Fin q) ℂ => M a b) read_half
  have sign : reverseFacePublicSign (SourceGraph Q x) (reverseFaceMomentSource signed x).val.2 e =
      (signed && decide (row.2.2 = 1)) := by
    cases signed
    · rfl
    · change ((x.val.edges.map (fun t => decide (t.2.2 = 1)))[i.val]?).getD false =
          (true && decide (row.2.2 = 1))
      rw [List.getElem?_map,List.getElem?_eq_getElem i.isLt]
      rfl
  change _ = embed (binaryValue x.val.vertices 2
    (if signed then conjugateTables H conjugate else plainTables H) old row)
  rw [sign]
  simp only [binaryValue,dite_eq_left used,src,dst]
  cases signed <;> by_cases tagged : row.2.2 = 1 <;>
    simp [tagged,faceEdgeSign,conjugateTables,plainTables,compatible,entry]

private theorem momentValue_read
    (P : ProjectingHalf q) (embed : Q.field.K →+* ℂ)
    (compatible : ∀ a, embed (conjugate a) = star (embed a))
    (read_half : H.map embed = P.H) (signed : Bool)
    (x : EvenPlaneInput Q.leftFields.length) (valid : (SourceGraph Q x).Valid) :
    letI : DecidableEq (Fin x.val.vertices) := Classical.decEq _
    let G := (SourceMixed Q x).toMultiGraph ((SourceGraph Q x).toPlanarHomMixedCode_valid valid)
    embed (reverseFaceMomentValue Q H conjugate signed x) =
      ∑ old : Fin x.val.vertices → Fin q,
        (∏ e : Fin (SourceMixed Q x).edges.length, faceEdgeSign
          (reverseFacePublicSign (SourceGraph Q x) (reverseFaceMomentSource signed x).val.2 e)
          (P.H (old (G.src e)) (old (G.dst e)))) *
          (∏ v : Fin x.val.vertices, momentWeight Q embed x.val v.val (old v)) := by
  dsimp only
  have read : reverseFaceMomentValue Q H conjugate signed x =
      x.val.evaluate x.property.1.1 (if signed then conjugateTables H conjugate else plainTables H)
        Q.leftFields.get (fun _ => 1) := by
    cases signed <;> rfl
  rw [read]
  simp only [evaluate,Finset.prod_const_one,one_mul,map_sum,map_mul]
  apply Finset.sum_congr (by ext; simp only [Finset.mem_univ])
  intro old _
  rw [originalUnaries_read Q embed x old,originalBinary_read Q H conjugate P embed compatible read_half
    signed x valid old]

private theorem queryMomentLeftWeight_read (embed : Q.field.K →+* ℂ)
    (period : ℕ) (signed : Bool) (x : EvenPlaneInput Q.leftFields.length)
    (v : Fin ((reverseFaceMomentQueryProgram Q period signed).run x).graph.val.leftVertices)
    (c : Fin q) :
    embed (((((reverseFaceMomentQueryProgram Q period signed).run x).leftMarks v).map
      (fun label => Q.leftFields.get label c)).prod) = momentWeight Q embed x.val v.val c := by
  have rows := reverseFaceMomentQueryProgram_rows Q period signed x
  rw [map_list_prod,List.map_map,momentWeight,← rows.1 v,List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro a _
  simp only [Function.comp_apply,markWeight,dite_eq_left a.isLt]

private theorem queryMomentValue_read
    (P : ProjectingHalf q) (B : Matrix (Fin q) (Fin q) ℂ)
    (embed : Q.field.K →+* ℂ) (readBlock : Matrix.map Q.block embed = P.scale • B)
    (period : ℕ) (signed : Bool) (x : EvenPlaneInput Q.leftFields.length) :
    let query := (reverseFaceMomentQueryProgram Q period signed).run x
    embed (fieldedValue Q query) =
      weightedEdgeTableValue query.graph.val (Classical.choose query.graph.property) (fun _ => P.scale • B)
        (fun v => momentWeight Q embed x.val v.val) (fun _ _ => 1) := by
  intro query
  have rows := reverseFaceMomentQueryProgram_rows Q period signed x
  have entry (i j : Fin q) : embed (Q.block i j) = (P.scale • B) i j :=
    congrArg (fun M : Matrix (Fin q) (Fin q) ℂ => M i j) readBlock
  have weight (v : Fin query.graph.val.leftVertices) (c : Fin q) :
      embed (((query.leftMarks v).map (fun label => Q.leftFields.get label c)).prod) =
        momentWeight Q embed x.val v.val c :=
    queryMomentLeftWeight_read Q embed period signed x v c
  have empty (v : Fin query.graph.val.rightVertices) : query.rightMarks v = [] := rows.2 v
  simp only [fieldedValue,weightedEdgeTableValue,map_sum,map_mul,map_prod,entry,
    weight,empty,List.map_nil,List.prod_nil,map_one,Finset.prod_const_one]

variable (P : ProjectingHalf q) (B : Matrix (Fin q) (Fin q) ℂ)
  (embed : Q.field.K →+* ℂ)
  (compatible : ∀ a, embed (conjugate a) = star (embed a))
  (read_half : H.map embed = P.H)
  (triangle : TriangleLaw P.H B) (unitary : Bᴴ * B = 1)
  (readBlock : Matrix.map Q.block embed = P.scale • B)
  (period : ℕ) (factor : Q.field.Kˣ)
  (bundle : Matrix.map Q.block conjugate = (factor : Q.field.K) •
    (PlanarHom.TwoTerminal.parallelEdges (period-1)).signature Q.block (fun _ => 1))

attribute [local irreducible] reverseFaceMomentQueryProgram reverseFaceMomentEmitter
  reverseFacePublicEmitterProgram reverseFacePaidQueryProgram

include compatible read_half triangle unitary readBlock bundle in
/-- Cross-multiplied payment for the exact fielded output. The old-vertex
embedding is the identity on numbers, and every other left weight is one. -/
theorem reverse_face_moment_payment (signed : Bool) (x : EvenPlaneInput Q.leftFields.length) (base : Fin q) :
    let fees := ((reverseFaceMomentEmitter signed).run x).2.2
    let query := (reverseFaceMomentQueryProgram Q period signed).run x
    ((q : Q.field.K)/(factor : Q.field.K)) ^ fees.1 * reverseFaceMomentValue Q H conjugate signed x =
      ((reverseFacePaidScale Q conjugate base)⁻¹ ^ fees.2.1 * (factor : Q.field.K) ^ fees.2.2) *
        fieldedValue Q query := by
  intro fees query
  let entered := reverseFaceMomentSource signed x
  let valid := Classical.choose entered.val.1.property
  have even : SymPlGH.GHStatement.GraphCode.EvenDegree entered.val.1.val valid := entered.property
  let admitted := reverseFacePublicEmitter_plane entered.val valid even
  let oldGraph := (reverseFacePaidQueryProgram period).run ⟨reverseFacePublicEmitterProgram.run entered.val,admitted⟩
  have out : (reverseFaceMomentEmitter signed).run x = reverseFacePublicEmitterProgram.run entered.val :=
    reverseFaceMomentEmitter_run signed x
  have graph : query.graph = oldGraph := by
    have issued : (⟨(reverseFaceMomentEmitter signed).run x,reverseFaceMomentEmitter_plane signed x⟩ :
        ReverseFaceCertifiedEmission) = ⟨reverseFacePublicEmitterProgram.run entered.val,admitted⟩ :=
      Subtype.ext out
    exact (reverseFaceMomentQueryProgram_graph Q period signed x).trans
      ((reverseFaceMomentBareQuery_run period signed x).trans
        (congrArg (reverseFacePaidQueryProgram period).run issued))
  obtain ⟨left,weights,oldAt,old_read,_,newRead,law⟩ :=
    reverseFacePublicPaidValue_atEmission entered.val valid even admitted P B triangle unitary
      conjugate embed compatible Q.block readBlock period factor bundle
  have sameWeights : weights (fun v => momentWeight Q embed x.val v.val) =
      fun a : Fin oldGraph.val.leftVertices => momentWeight Q embed x.val a.val := by
    funext a c
    by_cases old : a.val < x.val.vertices
    · let v : Fin entered.val.1.val.vertices := ⟨a.val,old⟩
      have same : left v = a := Fin.ext (oldAt v)
      have read := congrFun (old_read (fun v => momentWeight Q embed x.val v.val) v) c
      simpa only [same] using read
    · rw [newRead _ _ _ (fun v eq => old (by
        have atV := (oldAt v).symm.trans (congrArg Fin.val eq)
        exact atV ▸ v.isLt)),momentWeight_new Q embed x (Nat.le_of_not_lt old)]
  have fee : fees = (reverseFacePublicEmitterProgram.run entered.val).2.2 := congrArg (fun y => y.2.2) out
  let contraction (g : PlaneInput) := weightedEdgeTableValue g.val (Classical.choose g.property)
    (fun _ => P.scale • B) (fun v => momentWeight Q embed x.val v.val) (fun _ _ => 1)
  have target : embed (fieldedValue Q query) = contraction oldGraph :=
    (queryMomentValue_read Q P B embed readBlock period signed x).trans (congrArg contraction graph)
  have source := momentValue_read Q H conjugate P embed compatible read_half signed x
    (show (SourceGraph Q x).Valid from valid)
  apply embed.injective
  simp only [map_mul,map_div₀,map_pow,map_natCast,map_inv₀,fee,target,
    reverseFacePaidScale_read Q P B conjugate embed compatible triangle readBlock base]
  rw [source]
  unfold contraction
  first | rw [← sameWeights] | (dsimp only; rw [← sameWeights])
  exact law (fun (v : Fin entered.val.1.val.vertices) => momentWeight Q embed x.val v.val)

section OpenBoundary

open PlanarHom PlanarHom.MultiGraph Kasteleyn Function
open SymPlGH.Bridge.RotationWheel.MeasuredPlaneDrawing

end OpenBoundary

end SymPlGH.ProjectingSpider
