module

public import SymPlGH.Problem.TwoPrimary.TwoPrimaryOpenAssembly

/-!
# Reading the ordered source attachments

Sum the private clone and junction colours at each literal mark, and
package all copies of each old edge into the CRT-powered block. The
same ordered pins survive both operations.
-/

@[expose] public section

namespace SymPlGH.TwoSorted.TwoPrimaryMarkLift.Open

open PlanarHom PlanarHom.MultiGraph SymPlGH.TwoSorted.ProductPendant
open SymPlGH.TwoSorted.TwinPhaseCompletionData (nativeColourTag_finSumFinEquiv)
open scoped Classical BigOperators

noncomputable section

variable {q m n arity : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {word : Fin arity → Bool} (D : TwoPrimaryMarkLift (m := m) (n := n) P R)
  (G : ResidueBoundaryGadget D.inducedGrading word)

/-- The value of the attachments of a word of marks at a colour: the product of the attached mark
    values. -/
def attachedWordValue (side : Bool) (marks : List (ShoreMark P side)) (x : Fin q) : P.field.K :=
  (marks.map (fun mark => D.attachedMarkValue side mark x)).prod

/-- The effective weight of a left vertex: the attached value of its source word. -/
def effectiveLeft (v : Fin G.input.graph.val.leftVertices) (x : Fin q) : P.field.K :=
  attachedWordValue D false (D.leftSourceWord G.input v) x

/-- The effective weight of a right vertex: the attached value of its source word. -/
def effectiveRight (v : Fin G.input.graph.val.rightVertices) (x : Fin q) : P.field.K :=
  attachedWordValue D true (D.rightSourceWord G.input v) x

/-- The read of the powered host at a boundary colouring: the weighted value on the shore word, and
    zero off it. -/
def poweredHostRead (colour : Fin arity → Fin q ⊕ Fin q) : P.field.K :=
  if ∀ i, shoreSide (colour i) = word i then
    G.input.graph.val.weightedBaseValue (Classical.choose G.input.graph.property)
      (fun x y => P.block x y ^ D.period.power)
      (fun v x => effectiveLeft D G v x * pinIndicator (boundaryLeftPin G.ports colour v) x)
      (fun v y => effectiveRight D G v y * pinIndicator (boundaryRightPin G.ports colour v) y)
  else 0

private def rowsWeight (left : List (Fin P.leftFields.length)) (right : List (Fin P.rightFields.length))
    (x : Fin (q+q)) : P.field.K :=
  Sum.elim (gradedProductTable P.leftFields left) (gradedProductTable P.rightFields right)
    (finSumFinEquiv.symm x)

private def rowWeight (v : Vertex D G) : Fin (q+q) → P.field.K :=
  rowsWeight (P := P) (leftRows D G v) (rightRows D G v)

private def emptyHostWeight (v : Host D G) (x : Fin (q+q)) : P.field.K :=
  sideSupportedWeight (l := q) (r := q) (shoreSide v) (fun _ => 1) x

private def pieceWeight (i : Site D G) : Private → Fin (q+q) → P.field.K :=
  numberedMacroWeight (D.markedPendant (shoreSide i.1) (label D G i))

private theorem supported_rows_weight (s : Bool)
    (left : List (Fin P.leftFields.length)) (right : List (Fin P.rightFields.length)) (x : Fin (q+q)) :
    sideSupportedWeight (l := q) (r := q) s (rowsWeight (P := P) left right) x =
      if s then supportedShoreWord P true right x else supportedShoreWord P false left x := by
  obtain ⟨colour,rfl⟩ := finSumFinEquiv.surjective x
  have distinct : (0 : Fin 2) ≠ 1 := by decide
  unfold sideSupportedWeight rowsWeight
  rw [nativeColourTag_finSumFinEquiv,finSumFinEquiv.symm_apply_apply]
  cases s <;> cases colour
  all_goals
    simp only [shoreSide,Sum.elim_inl,Sum.elim_inr, boolShoreTag,
      Bool.false_eq_true,Bool.true_eq_false,ite_false,ite_true,distinct,distinct.symm,
      supportedShoreWord,Equiv.symm_apply_apply,dite_false,dite_true,eq_self]
  · exact (shoreWordValue_left _ _).symm
  · exact (shoreWordValue_right _ _).symm

private theorem privateWeight_read (s : Bool) (M : MarkedRootedMacro R s 1 2)
    (v : Private) (x : Fin (q+q)) :
    sideSupportedWeight (l := q) (r := q) (Sum.elim (fun _ => s) (fun _ => !s) v)
      (rowsWeight (P := P) (privateLeftRows s M v) (privateRightRows s M v)) x =
        numberedMacroWeight M v x := by
  rw [supported_rows_weight,numberedWeight_eq]
  cases s <;> cases v <;> rfl


private theorem empty_rows_weight : rowsWeight (P := P) [] [] = fun _ => 1 := by
  funext x
  obtain ⟨colour,rfl⟩ := finSumFinEquiv.surjective x
  cases colour <;> simp [rowsWeight,gradedProductTable]

private theorem rowWeight_split (v : Vertex D G) (x : Fin (q+q)) :
    sideSupportedWeight (l := q) (r := q) (side D G v) (rowWeight D G v) x =
      Sum.elim (emptyHostWeight D G) (fun p : Σ _ : Site D G, Private => pieceWeight D G p.1 p.2) v x := by
  rcases v with v | ⟨i,v⟩
  · change sideSupportedWeight (l := q) (r := q) (shoreSide v) (rowsWeight (P := P) [] []) x =
      sideSupportedWeight (l := q) (r := q) (shoreSide v) (fun _ => 1) x
    rw [empty_rows_weight]
  · cases v with
    | inl v => exact privateWeight_read (shoreSide i.1) (D.markedPendant (shoreSide i.1) (label D G i)) (.inl v) x
    | inr v => exact privateWeight_read (shoreSide i.1) (D.markedPendant (shoreSide i.1) (label D G i)) (.inr v) x

set_option backward.isDefEq.respectTransparency false in
private theorem numbered_tensor (colour : Fin arity → Fin q ⊕ Fin q) :
    (assemble D G).tensor colour =
      weightedPinnedGraphValue (graph D G) (symmetricBlock P.block)
        (fun v => sideSupportedWeight (l := q) (r := q) (side D G v) (rowWeight D G v))
        (ports D G) (finSumFinEquiv ∘ colour) := by
  let H := occurrenceGraph D G
  have left :
      H.leftWeight H.numbering (rowWeight D G) =
        fun v => gradedProductTable P.leftFields ((assemble D G).input.leftMarks v) := by
    funext v x
    change rowWeight D G (H.vertexNumber.symm (.inl v)) (finSumFinEquiv (Sum.inl x)) = _
    simp only [rowWeight,rowsWeight,Equiv.symm_apply_apply,Sum.elim_inl]
    rfl
  have right :
      H.rightWeight H.numbering (rowWeight D G) =
        fun v => gradedProductTable P.rightFields ((assemble D G).input.rightMarks v) := by
    funext v y
    change rowWeight D G (H.vertexNumber.symm (.inr v)) (finSumFinEquiv (Sum.inr y)) = _
    simp only [rowWeight,rowsWeight,Equiv.symm_apply_apply,Sum.elim_inr]
    rfl
  have read := H.weightedPinnedGraphValue_eq_numbered H.numbering H.vertexNumber_side
    P.block (rowWeight D G) (ports D G) word (ports_typed D G) colour
  rw [left,right] at read
  rw [ResidueBoundaryGadget.tensor_eq_weightedRead]
  exact read.symm

private theorem localProduct (v : Host D G) (colour : Fin (q+q)) :
    emptyHostWeight D G v colour *
      (∏ j : Fin (sourceWord D G v).length, rootedWeightedValue (piece D G ⟨v,j⟩)
        (symmetricBlock P.block) (pieceWeight D G ⟨v,j⟩) colour) =
      sideSupportedWeight (l := q) (r := q) (shoreSide v) (mergeShoreWeights (effectiveLeft D G) (effectiveRight D G) v)
        colour := by
  obtain ⟨a,rfl⟩ := finSumFinEquiv.surjective colour
  have zero_ne_one : (0 : Fin 2) ≠ 1 := by decide
  have one_ne_zero : (1 : Fin 2) ≠ 0 := zero_ne_one.symm
  rcases v with v | v <;> rcases a with a | a
  all_goals
    simp only [emptyHostWeight,sideSupportedWeight,nativeColourTag_finSumFinEquiv,boolShoreTag,
      shoreSide,Sum.elim_inl,Sum.elim_inr,Bool.false_eq_true,ite_false,ite_true,zero_ne_one,
      one_ne_zero,zero_mul,one_mul,mergeShoreWeights_left,mergeShoreWeights_right]
  · change (∏ j : Fin (D.leftSourceWord G.input v).length, D.attachedMarkValue false
      ((D.leftSourceWord G.input v).get j) a) = _
    unfold effectiveLeft attachedWordValue
    rw [← List.prod_ofFn]
    congr 1
    exact List.ofFn_getElem_eq_map (D.leftSourceWord G.input v) (fun mark => D.attachedMarkValue false mark a)
  · change (∏ j : Fin (D.rightSourceWord G.input v).length, D.attachedMarkValue true
      ((D.rightSourceWord G.input v).get j) a) = _
    unfold effectiveRight attachedWordValue
    rw [← List.prod_ofFn]
    congr 1
    exact List.ofFn_getElem_eq_map (D.rightSourceWord G.input v) (fun mark => D.attachedMarkValue true mark a)

private theorem base_read (colour : Fin arity → Fin q ⊕ Fin q) :
    weightedPinnedGraphValue (baseGraph D G) (symmetricBlock P.block)
      (fun v => sideSupportedWeight (l := q) (r := q) (shoreSide v) (mergeShoreWeights (effectiveLeft D G) (effectiveRight D G) v))
      G.ports (finSumFinEquiv ∘ colour) = poweredHostRead D G colour := by
  let V := fun v => sideSupportedWeight (l := q) (r := q) (shoreSide v) (mergeShoreWeights (effectiveLeft D G) (effectiveRight D G) v)
  have copies : weightedPinnedGraphValue (baseGraph D G) (symmetricBlock P.block) V
      G.ports (finSumFinEquiv ∘ colour) =
    weightedPinnedGraphValue (original D G) (fun a b => symmetricBlock P.block a b ^ D.period.power) V
      G.ports (finSumFinEquiv ∘ colour) := by
    simp only [weightedPinnedGraphValue,baseGraph,replicateOccurrences,Fintype.prod_sigma,Fin.prod_const]
  rw [copies]
  have power (a b : Fin (q+q)) :
      symmetricBlock P.block a b ^ D.period.power = symmetricBlock (fun x y => P.block x y ^ D.period.power) a b := by
    unfold symmetricBlock
    cases finSumFinEquiv.symm a <;> cases finSumFinEquiv.symm b <;> simp [zero_pow D.period.power_pos.ne']
  simp_rw [power]
  let H := G.input.graph.val.shoreOccurrence (Classical.choose G.input.graph.property)
  let rename : IncidenceEquiv H.graph H.graph := ⟨Equiv.refl _,Equiv.refl _,fun _ => rfl,fun _ => rfl⟩
  have read := H.weightedPinnedGraphValue_eq_numbered rename (fun _ => rfl)
    (fun i j => P.block i j ^ D.period.power)
    (mergeShoreWeights (effectiveLeft D G) (effectiveRight D G))
    G.ports word G.typed colour
  have left :
      H.leftWeight rename (mergeShoreWeights (effectiveLeft D G) (effectiveRight D G)) = effectiveLeft D G := by
    funext v x
    exact mergeShoreWeights_left (effectiveLeft D G) (effectiveRight D G) v x
  have right :
      H.rightWeight rename (mergeShoreWeights (effectiveLeft D G) (effectiveRight D G)) = effectiveRight D G := by
    funext v y
    exact mergeShoreWeights_right (effectiveLeft D G) (effectiveRight D G) v y
  refine read.trans ?_
  rw [left,right]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The weighted host read retains every old vertex, paired mark
occurrence, and ordered pin. -/
theorem assemble_tensor_poweredHost (colour : Fin arity → Fin q ⊕ Fin q) :
    (assemble D G).tensor colour = poweredHostRead D G colour := by
  rw [numbered_tensor,funext fun v => funext (rowWeight_split D G v)]
  change weightedPinnedGraphValue ((baseGraph D G).attachFamily Sigma.fst (piece D G))
    (symmetricBlock P.block) (Sum.elim (emptyHostWeight D G) (fun p => pieceWeight D G p.1 p.2))
    (Sum.inl ∘ G.ports) (finSumFinEquiv ∘ colour) = _
  rw [weightedPinnedGraphValue_attachFamily]
  refine Eq.trans ?_ (base_read D G colour)
  unfold weightedPinnedGraphValue
  apply Finset.sum_congr rfl
  intro a _
  simp only [Fintype.prod_sigma]
  have products :
      (∏ v, emptyHostWeight D G v (a v)) *
        (∏ v, ∏ i : Fin (sourceWord D G v).length,
          rootedWeightedValue (piece D G ⟨v,i⟩) (symmetricBlock P.block)
            (pieceWeight D G ⟨v,i⟩) (a v)) =
      ∏ v, sideSupportedWeight (l := q) (r := q) (shoreSide v)
        (mergeShoreWeights (effectiveLeft D G) (effectiveRight D G) v) (a v) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun v _ => localProduct D G v (a v))
  rw [← products]
  ac_rfl

end
end SymPlGH.TwoSorted.TwoPrimaryMarkLift.Open
