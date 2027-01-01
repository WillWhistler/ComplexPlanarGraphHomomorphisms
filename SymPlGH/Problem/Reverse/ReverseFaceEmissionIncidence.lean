module

public import SymPlGH.Problem.Reverse.ReverseFacePaidColumnRows

/-!
# Incidence of the finite pure-block face writer

The old sites keep their numbers. An original edge number names its
copied visit and its equality sleeve. Each printed column and each
separate arm receives an exact address on the placed paid face graph.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.ProjectingSpider

open PlanarHom.MultiGraph SymPlGH.TwoSorted
open scoped Classical

variable {O : Type} {count n m : ℕ} {tail : O → ℕ}
    (orbit : Fin count ≃ O) (visit : ReverseFaceVisit tail ≃ Fin m)
    (negative : ∀ o : O, Fin (tail o+1) → Bool) (arrive : ReverseFaceVisit tail → Fin n)

/-- The designated original contour numbers, the literal arrival vertex,
and the local outgoing sign. -/
def reverseFaceTypedRows : ReverseFaceEmitterInput :=
  ((n,m),List.ofFn (fun f => List.ofFn (fun i : Fin (tail (orbit f)+1) =>
    ((visit ⟨orbit f,i⟩).val,(arrive ⟨orbit f,i⟩).val,negative (orbit f) i))))

def visitWord : List (ReverseFaceVisit tail) :=
  (List.ofFn orbit).sigma (fun o => List.ofFn (fun i : Fin (tail o+1) => i))

def columnWord : List (ReversePaidFaceColumn negative) :=
  (List.ofFn orbit).sigma (fun o => reverseFacePaidColumnWord (negative o))

private theorem visitWord_nodup : (visitWord (tail := tail) orbit).Nodup :=
  (List.nodup_ofFn.mpr orbit.injective).sigma (fun _ => List.nodup_ofFn.mpr (fun _ _ h => h))

private theorem mem_visitWord (v : ReverseFaceVisit tail) : v ∈ visitWord orbit := by
  rcases v with ⟨o,i⟩
  refine List.mem_sigma.mpr ⟨List.mem_ofFn.mpr ⟨orbit.symm o,orbit.apply_symm_apply o⟩,?_⟩
  exact List.mem_ofFn.mpr ⟨i,rfl⟩

theorem columnWord_nodup : (columnWord orbit negative).Nodup :=
  (List.nodup_ofFn.mpr orbit.injective).sigma (fun o => reverseFacePaidColumnWord_nodup (negative o))

theorem mem_columnWord (c : ReversePaidFaceColumn negative) : c ∈ columnWord orbit negative := by
  rcases c with ⟨o,c⟩
  exact List.mem_sigma.mpr ⟨List.mem_ofFn.mpr ⟨orbit.symm o,orbit.apply_symm_apply o⟩,
    mem_reverseFacePaidColumnWord (negative o) c⟩

def columnNumber : ReversePaidFaceColumn negative ≃ Fin (columnWord orbit negative).length :=
  (List.Nodup.getEquivOfForallMemList _ (columnWord_nodup orbit negative) (mem_columnWord orbit negative)).symm

private def vertexNumber : ReversePaidFaceVertex (V := Fin n) negative ≃
    (Fin (n+m) ⊕ Fin (m+(columnWord orbit negative).length)) :=
  ((((Equiv.refl (Fin n)).sumCongr visit).trans finSumFinEquiv).sumCongr
    ((visit.sumCongr (columnNumber orbit negative)).trans finSumFinEquiv))

def columnRow (c : ReversePaidFaceColumn negative) : ReverseFaceColumnRow :=
  reverseFacePaidColumnRow (negative c.1) (fun i => (visit ⟨c.1,i⟩).val) c.2

theorem columns_read : reverseFaceEmitterColumns (reverseFaceTypedRows orbit visit negative arrive) =
    (columnWord orbit negative).map (columnRow visit negative) := by
  let row (o : O) := List.ofFn (fun i : Fin (tail o+1) =>
    ((visit ⟨o,i⟩).val,(arrive ⟨o,i⟩).val,negative o i))
  change (List.ofFn (row ∘ orbit)).flatMap reverseFaceColumnsOfRow = _
  rw [← List.map_ofFn (f := orbit) (g := row),List.flatMap_map]
  unfold columnWord List.sigma
  rw [List.map_flatMap]
  apply List.flatMap_congr
  intro o _
  rw [reverseFaceColumnsOfRow_atPaid]
  simp only [List.map_map,Function.comp_def]
  rfl

/-- The emitted graph and per-occurrence conjugation bits. -/
abbrev reverseFaceEmittedCode (out : ReverseFaceEmitterOutput) : GraphCode :=
  ⟨out.1.1,out.1.2,out.2.1.map Prod.fst⟩

/-- The flags of the emitted fan arms. -/
abbrev reverseFaceEmittedFlags (out : ReverseFaceEmitterOutput) : List Bool := out.2.1.map Prod.snd

/-- A flag on the literal named arm of the selected paid graph. -/
def reverseFacePaidArmFlag : ReversePaidFaceEdge negative → Bool
  | .inl (_, b) => b
  | .inr (⟨o,c⟩,i) => (reverseFaceColumnStar (negative o) c.val).conjugated i

/-- A flagged arm has `period - 1` copies and an unflagged arm has one. -/
theorem reversePaidFaceArmCopies_of_flag (period : ℕ) (e : ReversePaidFaceEdge negative) :
    reversePaidFaceArmCopies negative period e = (if reverseFacePaidArmFlag negative e then period-1 else 1) := by
  rcases e with ⟨v,b⟩ | ⟨⟨o,c⟩,i⟩
  · cases b <;> rfl
  · rfl

def sleeveWord : List (ReversePaidFaceEdge negative) :=
  ((visitWord (tail := tail) orbit).product [false,true]).map Sum.inl

def ReverseFaceEmissionIncidence.fanWord : List (ReversePaidFaceEdge negative) :=
  ((columnWord orbit negative).product (List.finRange 3)).map Sum.inr
open ReverseFaceEmissionIncidence

def ReverseFaceEmissionIncidence.edgeWord : List (ReversePaidFaceEdge negative) := sleeveWord orbit negative ++ fanWord orbit negative

theorem edgeWord_nodup : (edgeWord orbit negative).Nodup := by
  unfold edgeWord sleeveWord fanWord
  rw [List.nodup_append']
  refine ⟨?_,?_,?_⟩
  · apply List.Nodup.map Sum.inl_injective
    exact (visitWord_nodup (tail := tail) orbit).product (by simp)
  · apply List.Nodup.map Sum.inr_injective
    exact (columnWord_nodup orbit negative).product (List.nodup_finRange 3)
  · simp [List.disjoint_left]

theorem mem_edgeWord (e : ReversePaidFaceEdge negative) : e ∈ edgeWord orbit negative := by
  rcases e with ⟨v,b⟩ | ⟨c,j⟩
  · apply List.mem_append_left
    apply List.mem_map.mpr
    refine ⟨(v,b),List.mem_product.mpr ⟨mem_visitWord orbit v,?_⟩,rfl⟩
    cases b <;> simp
  · apply List.mem_append_right
    exact List.mem_map.mpr ⟨(c,j),List.mem_product.mpr ⟨mem_columnWord orbit negative c, by simp⟩,rfl⟩

def ReverseFaceEmissionIncidence.leftNumber : (Fin n ⊕ ReverseFaceVisit tail) ≃ Fin (n+m) :=
  ((Equiv.refl _).sumCongr visit).trans finSumFinEquiv

def ReverseFaceEmissionIncidence.rightNumber : (ReverseFaceVisit tail ⊕ ReversePaidFaceColumn negative) ≃
    Fin (m+(columnWord orbit negative).length) :=
  (visit.sumCongr (columnNumber orbit negative)).trans finSumFinEquiv

def ReverseFaceEmissionIncidence.armRow (e : ReversePaidFaceEdge negative) : (ℕ × ℕ) × Bool :=
  ((((leftNumber (n := n) visit) (reversePaidFaceSource negative arrive e)).val,
    ((rightNumber orbit visit negative) (reversePaidFaceTarget negative e)).val),
    reverseFacePaidArmFlag negative e)

private theorem visits_read : (reverseFaceTypedRows orbit visit negative arrive).2.flatten =
    (visitWord (tail := tail) orbit).map (fun v => ((visit v).val,(arrive v).val,negative v.1 v.2)) := by
  let row (o : O) := List.ofFn (fun i : Fin (tail o+1) =>
    ((visit ⟨o,i⟩).val,(arrive ⟨o,i⟩).val,negative o i))
  change (List.ofFn (row ∘ orbit)).flatten = _
  rw [← List.map_ofFn (f := orbit) (g := row),List.flatten_eq_flatMap,List.flatMap_map]
  unfold visitWord List.sigma
  rw [List.map_flatMap]
  apply List.flatMap_congr
  intro o _
  simp [List.map_ofFn,Function.comp_def,row]

private theorem fan_read : reverseFaceEmitterFanArms (reverseFaceTypedRows orbit visit negative arrive) =
    (fanWord orbit negative).map (armRow orbit visit negative arrive) := by
  unfold reverseFaceEmitterFanArms fanWord
  rw [columns_read]
  simp only [List.mapIdx_eq_ofFn,List.length_map,List.product,List.map_map,List.map_flatMap]
  conv_rhs => rw [List.flatMap_def, ← List.ofFn_get (columnWord orbit negative),List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  simp only [List.get_eq_getElem,List.getElem_map,Fin.val_cast]
  let c := (columnWord orbit negative)[i.val]
  have index : columnNumber orbit negative c = i := by
    change columnNumber orbit negative ((columnNumber orbit negative).symm i) = i
    exact (columnNumber orbit negative).apply_symm_apply i
  have flags : (List.finRange 3) = [0,1,2] := rfl
  simp only [flags,List.map_cons,List.map_nil,Function.comp_def]
  let star := reverseFaceColumnStar (negative c.1) c.2.val
  change [((n+(visit ⟨c.1,star.corner 0⟩).val,m+i.val),star.flipped),
    ((n+(visit ⟨c.1,star.corner 1⟩).val,m+i.val),!star.flipped),
    ((n+(visit ⟨c.1,star.corner 2⟩).val,m+i.val),!star.flipped)] =
      [armRow orbit visit negative arrive (.inr (c,0)),armRow orbit visit negative arrive (.inr (c,1)),
        armRow orbit visit negative arrive (.inr (c,2))]
  rcases c with ⟨o,d⟩
  simp [armRow,rightNumber,leftNumber,reversePaidFaceSource,reversePaidFaceTarget,reverseFacePaidArmFlag,
    ReverseFaceStar.conjugated,index,star,reverseFaceColumnStar]

/-- The raw edge word is an occurrence-by-occurrence numbering of the
checked typed face graph, and also preserves every paid arm flag. -/
theorem reverseFaceEmit_edges :
    (reverseFaceEmit (reverseFaceTypedRows orbit visit negative arrive)).2.1 =
      (edgeWord orbit negative).map (armRow orbit visit negative arrive) := by
  unfold reverseFaceEmit
  rw [fan_read]
  suffices same : (reverseFaceTypedRows orbit visit negative arrive).2.flatten.flatMap
      (fun v => [((v.2.1,v.1),false),((n+v.1,v.1),true)]) =
        (sleeveWord orbit negative).map (armRow orbit visit negative arrive) by
    change _ = List.map _ (_ ++ _)
    rw [List.map_append]
    exact congrArg (fun pre => pre ++ _) same
  rw [visits_read]
  simp only [sleeveWord,List.product,List.flatMap_map,List.map_map,List.map_flatMap]
  rfl

def ReverseFaceEmissionIncidence.conjugateCount (c : ReversePaidFaceColumn negative) : ℕ :=
  (reverseFaceColumnStar (negative c.1) c.2.val).conjugateCount

private theorem fan_conjugates (c : ReversePaidFaceColumn negative) :
    ((List.finRange 3).filter (fun i => reverseFacePaidArmFlag negative (.inr (c,i)))).length =
      conjugateCount negative c := by
  rcases c with ⟨o,c⟩
  rw [show List.finRange 3 = [0,1,2] from rfl]
  cases h : (reverseFaceColumnStar (negative o) c.val).flipped <;>
    simp [reverseFacePaidArmFlag,conjugateCount,ReverseFaceStar.conjugated,ReverseFaceStar.conjugateCount,h]

open scoped BigOperators in
/-- The three unary fields of the output count precisely the placed
sleeves, kept columns and paid fan-arm occurrences. -/
theorem reverseFaceEmit_ledger [Fintype O] :
    (reverseFaceEmit (reverseFaceTypedRows orbit visit negative arrive)).2.2 =
      (Fintype.card (ReverseFaceVisit tail),Fintype.card (ReversePaidFaceColumn negative),
        ∑ c : ReversePaidFaceColumn negative, conjugateCount negative c) := by
  have visits := Fintype.card_congr
    (List.Nodup.getEquivOfForallMemList _ (visitWord_nodup (tail := tail) orbit) (mem_visitWord orbit))
  rw [Fintype.card_fin] at visits
  have columns := Fintype.card_congr (columnNumber orbit negative)
  rw [Fintype.card_fin] at columns
  have fan : ((reverseFaceEmitterFanArms (reverseFaceTypedRows orbit visit negative arrive)).filter Prod.snd).length =
      ∑ c : ReversePaidFaceColumn negative, conjugateCount negative c := by
    rw [fan_read,List.filter_map,List.length_map]
    change ((fanWord orbit negative).filter (fun e => reverseFacePaidArmFlag negative e)).length = _
    unfold fanWord
    rw [List.filter_map,List.length_map]
    unfold List.product
    rw [List.filter_flatMap,List.length_flatMap]
    simp only [List.filter_map,List.length_map,Function.comp_def,fan_conjugates]
    conv_lhs => rw [← List.ofFn_get (columnWord orbit negative),List.map_ofFn,List.sum_ofFn]
    symm
    apply Fintype.sum_equiv (columnNumber orbit negative)
    intro c
    have same : (columnWord orbit negative).get (columnNumber orbit negative c) = c :=
      (columnNumber orbit negative).symm_apply_apply c
    exact congrArg (conjugateCount negative) same.symm
  change ((reverseFaceTypedRows orbit visit negative arrive).2.flatten.length,
    (reverseFaceEmitterColumns (reverseFaceTypedRows orbit visit negative arrive)).length,_) = _
  rw [visits_read,List.length_map,columns_read,List.length_map,visits,← columns,fan]

/-- A single correspondence for the literal printed vertices, edges and
conjugation bits of the paid graph. -/
structure ReverseFaceEmissionRead (out : ReverseFaceEmitterOutput) where
  left : (Fin n ⊕ ReverseFaceVisit tail) ≃ Fin out.1.1
  right : (ReverseFaceVisit tail ⊕ ReversePaidFaceColumn negative) ≃ Fin out.1.2
  edge : ReversePaidFaceEdge negative ≃ Fin out.2.1.length
  oldAt (v : Fin n) : (left (.inl v)).val = v.val
  armAt (e : ReversePaidFaceEdge negative) :
    out.2.1.get (edge e) = (((left (reversePaidFaceSource negative arrive e)).val,
      (right (reversePaidFaceTarget negative e)).val),reverseFacePaidArmFlag negative e)

/-- Certify incidence from the finite writer, without any geometric
choices in its output numbering. -/
def reverseFaceEmitRead :
    ReverseFaceEmissionRead negative arrive (reverseFaceEmit (reverseFaceTypedRows orbit visit negative arrive)) := by
  let out := reverseFaceEmit (reverseFaceTypedRows orbit visit negative arrive)
  have printed : out.2.1 = (edgeWord orbit negative).map (armRow orbit visit negative arrive) :=
    reverseFaceEmit_edges orbit visit negative arrive
  have length : out.2.1.length = (edgeWord orbit negative).length :=
    (congrArg List.length printed).trans (List.length_map _)
  let index := List.Nodup.getEquivOfForallMemList _ (edgeWord_nodup orbit negative) (mem_edgeWord orbit negative)
  have rightCount : m + (columnWord orbit negative).length = out.1.2 := by
    change _ = m + (reverseFaceEmitterColumns (reverseFaceTypedRows orbit visit negative arrive)).length
    rw [columns_read,List.length_map]
  let e := index.symm.trans (finCongr length.symm)
  refine { left := leftNumber visit
           right := (rightNumber orbit visit negative).trans (finCongr rightCount)
           edge := e
           oldAt := fun _ => rfl
           armAt := ?_ }
  intro a
  change out.2.1[(e a).val] = armRow orbit visit negative arrive a
  rw [List.getElem_of_eq printed,List.getElem_map]
  change armRow orbit visit negative arrive (index (index.symm a)) = _
  rw [Equiv.apply_symm_apply]

namespace ReverseFaceEmissionRead

variable {negative arrive} {out : ReverseFaceEmitterOutput} (r : ReverseFaceEmissionRead negative arrive out)

/-- The edge index in the graph word after forgetting the flags. -/
def codeEdge : ReversePaidFaceEdge negative ≃ Fin (reverseFaceEmittedCode out).edges.length :=
  r.edge.trans (finCongr (List.length_map _).symm)

/-- Code edges keep their indices. -/
@[simp] theorem codeEdge_val (e : ReversePaidFaceEdge negative) :
    (r.codeEdge e).val = (r.edge e).val := rfl

/-- The code edge of an emitted arm joins the left and right numbers of its source and target. -/
theorem at_code_edge (e : ReversePaidFaceEdge negative) :
    (reverseFaceEmittedCode out).edges.get (r.codeEdge e) =
      ((r.left (reversePaidFaceSource negative arrive e)).val,
        (r.right (reversePaidFaceTarget negative e)).val) := by
  have read := congrArg Prod.fst (r.armAt e)
  change (out.2.1.map Prod.fst).get (r.codeEdge e) = _
  rw [List.get_eq_getElem,List.getElem_map]
  change out.2.1[(r.edge e).val].1 = _
  exact read

include r in
/-- The reverse face emitted code is valid. -/
theorem valid : (reverseFaceEmittedCode out).Valid := by
  intro e
  obtain ⟨a,rfl⟩ := r.codeEdge.surjective e
  rw [r.at_code_edge]
  exact ⟨(r.left (reversePaidFaceSource negative arrive a)).isLt,
    (r.right (reversePaidFaceTarget negative a)).isLt⟩

/-- Forgetting the flag leaves exactly the named placed incidence graph. -/
def incidence : IncidenceEquiv (reversePaidFaceGraph negative arrive).graph
    (PlanarCounting.Statement.toPlanarHomGraph ((reverseFaceEmittedCode out).toGraph r.valid)) where
  vertex := r.left.sumCongr r.right
  edge := r.codeEdge
  src_eq e := congrArg Sum.inl (Fin.ext (congrArg Prod.fst (r.at_code_edge e)))
  dst_eq e := congrArg Sum.inr (Fin.ext (congrArg Prod.snd (r.at_code_edge e)))

/-- Interpret the raw output on the same paid geometric placement. -/
def flagged (D : PlaneDrawing (reversePaidFaceGraph negative arrive).graph) : FlaggedPlaneInput :=
  ⟨⟨⟨reverseFaceEmittedCode out,⟨r.valid,PlanarCounting.Statement.fromPlanarHomGraph_isPlane
    (r.incidence.planar_iff.mp ⟨D⟩)⟩⟩,reverseFaceEmittedFlags out⟩,by simp [reverseFaceEmittedFlags]⟩

/-- The flag of an emitted code edge is the arm flag. -/
theorem flagged_at (D : PlaneDrawing (reversePaidFaceGraph negative arrive).graph)
    (e : ReversePaidFaceEdge negative) :
    (r.flagged D).flag (r.codeEdge e) = reverseFacePaidArmFlag negative e := by
  have read := congrArg Prod.snd (r.armAt e)
  change (out.2.1.map Prod.snd).get (Fin.cast (by simp) (r.codeEdge e)) = _
  rw [List.get_eq_getElem,List.getElem_map]
  change out.2.1[(r.edge e).val].2 = _
  exact read

/-- Original ordered ports keep both their vertex numbers and their same
geometric order after the numerical emission. -/
theorem flagged_ordered {p : ℕ} {ports : Fin p ↪ Fin n}
    (D : OrderedPortDrawing (reversePaidFaceGraph negative arrive).graph (reversePaidFacePorts negative ports)) :
    (r.flagged D.drawing).val.1.HasOrderedBoundary
      ((reversePaidFacePorts negative ports).trans r.incidence.vertex.toEmbedding) := by
  let moved := D.transport r.incidence
  exact ⟨moved.drawing,moved.nonnegative,moved.curves,moved.axis,moved.order⟩

end ReverseFaceEmissionRead
end SymPlGH.ProjectingSpider
