module

public import SymPlGH.Problem.TypedPoweredPathFiniteQuery
public import SymPlGH.Problem.Marked.MarkedBinaryStrip
public import SymPlGH.Problem.Fielded.FieldedOccurrenceRead
public import SymPlGH.Problem.Ordered.OrderedMomentSplitRead

/-!
# The charged marked path of a primary section

Both terminals retain their original bundle degrees. The only
private vertex evaluates the supplied legal field word. The same
pictured strip can be inserted at each occurrence of a local edge.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.TypedIncidence
open PlanarHom PlanarHom.MultiGraph PlanarHom.TwoTerminal
open PlanarCounting.Statement
open SymPlGH.TwoSorted.TwinPhaseCompletionData (boundaryVertexDegree nativeColourTag_finSumFinEquiv)
open scoped Classical BigOperators

def ChargedSectionTwoPath.pathLeaf (a b : ℕ) : Fin (a+b) → Fin 2 :=
  Fin.addCases (fun _ : Fin a => 0) (fun _ : Fin b => 1)
open ChargedSectionTwoPath

def pathOccurrence (a b : ℕ) : ShoreOccurrenceGraph (Fin 2 ⊕ Fin 1) (Fin (a+b)) where
  graph := ⟨fun e => .inl (pathLeaf a b e), fun _ => .inr 0⟩
  side := shoreSide
  sourceLeft _ := rfl
  targetRight _ := rfl

def pathPorts : Fin 2 ↪ Fin 2 ⊕ Fin 1 := Function.Embedding.inl

def ChargedSectionTwoPath.pathFlip (a b : ℕ) : Fin (a+b) → Bool :=
  Fin.addCases (fun _ : Fin a => false) (fun _ : Fin b => true)

def pathNames : Bool ⊕ Fin 1 ≃ Fin 2 ⊕ Fin 1 :=
  finTwoEquiv.symm.sumCongr (Equiv.refl _)

def pathIncidence (a b : ℕ) :
    IncidenceEquiv ((poweredPath a b).reverseWhere (pathFlip a b)) (pathOccurrence a b).graph where
  vertex := pathNames
  edge := Equiv.refl _
  src_eq e := by
    refine Fin.addCases ?_ ?_ e
    · intro i
      change Sum.inl (pathLeaf a b (Fin.castAdd b i)) =
        pathNames (((poweredPath a b).reverseWhere (pathFlip a b)).src (Fin.castAdd b i))
      simp [pathLeaf,pathFlip,MultiGraph.reverseWhere,pathNames]
      rfl
    · intro i
      change Sum.inl (pathLeaf a b (Fin.natAdd a i)) =
        pathNames (((poweredPath a b).reverseWhere (pathFlip a b)).src (Fin.natAdd a i))
      simp [pathLeaf,pathFlip,MultiGraph.reverseWhere,pathNames]
      rfl
  dst_eq e := by
    refine Fin.addCases ?_ ?_ e
    · intro i
      change Sum.inr 0 = pathNames (((poweredPath a b).reverseWhere (pathFlip a b)).dst (Fin.castAdd b i))
      simp [pathFlip,MultiGraph.reverseWhere,pathNames]
    · intro i
      change Sum.inr 0 = pathNames (((poweredPath a b).reverseWhere (pathFlip a b)).dst (Fin.natAdd a i))
      simp [pathFlip,MultiGraph.reverseWhere,pathNames]

def pathPicture (a b : ℕ) : OrderedPortDrawing (pathOccurrence a b).graph pathPorts := by
  let D := binaryStripOrderedDrawing (Classical.choice (poweredPath_planar a b).exists_stripDrawing)
  let reoriented : PlaneDrawing ((poweredPath a b).reverseWhere (pathFlip a b)) :=
    D.drawing.reorient (pathFlip a b) (fun _ => rfl) (fun _ => rfl)
  let ordered : OrderedPortDrawing ((poweredPath a b).reverseWhere (pathFlip a b)) (binaryStripPorts _) :=
    ⟨reoriented,D.nonnegative,fun e t h => D.curves e _
      (PlaneDrawing.orientedTime_inside (pathFlip a b e) t h),D.axis,D.order⟩
  have ports : OrderedPortDrawing.renamedPorts (binaryStripPorts (Fin 1))
      (pathIncidence a b).vertex (pathIncidence a b).vertex.injective = pathPorts := by
    apply Function.Embedding.ext
    intro i
    change Sum.inl (finTwoEquiv.symm (finTwoEquiv i)) = Sum.inl i
    rw [Equiv.symm_apply_apply]
  exact ports ▸ ordered.transport (pathIncidence a b)

theorem pathDegree_centre (a b : ℕ) (i : Fin 1) :
    (pathOccurrence a b).graph.degree (.inr i) = a+b := by
  have eq : i = 0 := Subsingleton.elim _ _
  subst i
  simp [pathOccurrence,PlanarHom.MultiGraph.degree]

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)
  (a b : ℕ) (word : List (Fin P.rightFields.length))

def markedPathInput : FieldedInput P :=
  ⟨(pathOccurrence a b).planeInput (pathPicture a b).drawing,fun _ => [],fun _ => word⟩

/-- The original two-bundle reader at the two ordered left colours. -/
def chargedMarkedPath (grade : (word.map R.right_grade).sum ≡ a+b [MOD R.rightOrder]) :
    ResidueBoundaryGadget R (fun _ : Fin 2 => false) := by
  let O := pathOccurrence a b
  let ports := O.portNumber pathPorts
  refine ⟨markedPathInput a b word,ports,fun i => O.vertexNumber_side (pathPorts i),
    O.planeInput_ordered (pathPicture a b),?_⟩
  constructor
  · intro v off
    obtain ⟨u,hu⟩ := O.vertexNumber.surjective (.inl v)
    have side := O.vertexNumber_side u
    rw [hu] at side
    cases u with
    | inl i => exact (off ⟨i,hu⟩).elim
    | inr i => exact (Bool.false_ne_true side).elim
  · intro v _
    obtain ⟨u,hu⟩ := O.vertexNumber.surjective (.inr v)
    have side := O.vertexNumber_side u
    have degree := O.vertexDegree_numbered u
    rw [hu] at side degree
    cases u with
    | inl i => exact (Bool.false_ne_true side.symm).elim
    | inr i =>
      change (word.map R.right_grade).sum % R.rightOrder = O.code.rightDegree v % R.rightOrder
      rw [show O.code.rightDegree v = O.graph.degree (.inr i) from degree,pathDegree_centre]
      exact grade

/-- If the grades of the word sum to `a + b` modulo the right order, the charged marked path has
    unmarked terminals. -/
theorem chargedMarkedPath_unmarked
    (grade : (word.map R.right_grade).sum ≡ a+b [MOD R.rightOrder]) :
    (chargedMarkedPath R a b word grade).UnmarkedTerminals := by
  constructor
  · intro _ _
    rfl
  · intro v atPort
    obtain ⟨i,hit⟩ := atPort
    have side := (chargedMarkedPath R a b word grade).typed i
    rw [hit] at side
    cases side

private def pathLeftFields : Fin 2 ⊕ Fin 1 → List (Fin P.leftFields.length) := fun _ => []

private def pathRightFields : Fin 2 ⊕ Fin 1 → List (Fin P.rightFields.length) :=
  Sum.elim (fun _ => []) (fun _ => word)

private def pathChart (grade : (word.map R.right_grade).sum ≡ a+b [MOD R.rightOrder]) :
    FieldedOccurrenceChart (chargedMarkedPath R a b word grade).input
      (pathOccurrence a b).graph shoreSide (pathLeftFields (P := P)) (pathRightFields word) := by
  let O := pathOccurrence a b
  let num := O.numbering
  refine ⟨num.symm,fun v => ?_,fun v => ?_,fun v => ?_⟩
  · exact (O.vertexNumber_side (O.vertexNumber.symm v)).symm.trans
      (congrArg shoreSide (O.vertexNumber.apply_symm_apply v))
  · cases v <;> rfl
  · obtain ⟨u,hu⟩ := O.vertexNumber.surjective v
    have same : num.symm.vertex v = u := (congrArg O.vertexNumber.symm hu).symm.trans (O.vertexNumber.symm_apply_apply u)
    have side := O.vertexNumber_side u
    rw [hu] at side
    change rightFieldWord (markedPathInput a b word) v = pathRightFields word (num.symm.vertex v)
    rw [same]
    cases v <;> cases u <;> first | rfl | cases side

/-- The single original junction word is evaluated at the
sum of the two bundle degrees, with no terminal normalization. -/
theorem chargedMarkedPath_tensor
    (grade : (word.map R.right_grade).sum ≡ a+b [MOD R.rightOrder]) (x y : Fin l) :
    (chargedMarkedPath R a b word grade).tensor ![.inl x,.inl y] =
      ∑ j : Fin r, P.block x j ^ a * gradedProductTable P.rightFields word j * P.block y j ^ b := by
  let G := chargedMarkedPath R a b word grade
  let O := pathOccurrence a b
  let pins : Fin 2 → Fin l ⊕ Fin r := ![.inl x,.inl y]
  let Z := pathChart R a b word grade
  have value := (Z.weightedRead_eq_tensor G pins).symm
  unfold FieldedOccurrenceChart.weightedRead at value
  have place : Z.incidence.vertex ∘ G.ports = Sum.inl := by
    funext i
    exact O.vertexNumber.symm_apply_apply (pathPorts i)
  rw [place,weightedPinnedGraphValue_inl] at value
  rw [value]
  let W := FieldedOccurrenceChart.markedAddressWeight (P := P) shoreSide pathLeftFields (pathRightFields word)
  let : DecidableEq (Fin 1) := Classical.decEq _
  let extension (f : Fin 1 → Fin (l+r)) := Sum.elim (finSumFinEquiv ∘ pins) f
  change (∑ f : Fin 1 → Fin (l+r),
      (∏ v, W v (extension f v)) *
        ∏ e, symmetricBlock P.block (extension f (O.graph.src e)) (extension f (O.graph.dst e))) = _
  have leftWeight (i : Fin 2) : W (.inl i) ((finSumFinEquiv ∘ pins) i) = 1 := by
    fin_cases i <;>
      simp only [W,FieldedOccurrenceChart.markedAddressWeight,sideSupportedWeight,Function.comp_apply,
        nativeColourTag_finSumFinEquiv,shoreSide,boolShoreTag,Sum.elim_inl,
        Equiv.symm_apply_apply,pathLeftFields,gradedProductTable,List.map_nil,List.prod_nil] <;>
      rfl
  have weights (f : Fin 1 → Fin (l+r)) : (∏ v, W v (extension f v)) = W (.inr 0) (f 0) := by
    rw [Fintype.prod_sum_type]
    simp only [extension,Sum.elim_inl,Sum.elim_inr,leftWeight,Finset.prod_const_one,one_mul,Fin.prod_univ_one]
  simp only [weights]
  rw [← (Equiv.funUnique (Fin 1) (Fin (l+r))).symm.sum_comp, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  have place' (c : Fin l ⊕ Fin r) :
      ((Equiv.funUnique (Fin 1) (Fin (l+r))).symm (finSumFinEquiv c)) 0 = finSumFinEquiv c := rfl
  simp only [place']
  have centre (c : Fin r) : W (.inr 0) (finSumFinEquiv (.inr c)) = gradedProductTable P.rightFields word c := by
    simp only [W,FieldedOccurrenceChart.markedAddressWeight,sideSupportedWeight,Function.comp_apply,
      nativeColourTag_finSumFinEquiv,shoreSide,boolShoreTag,Sum.elim_inr,ite_true,Equiv.symm_apply_apply,pathRightFields]
  have wrong (c : Fin l) : W (.inr 0) (finSumFinEquiv (.inl c)) = 0 := by
    have different : ¬ TwinPhaseCompletionData.nativeColourTag
        (finSumFinEquiv (Sum.inl c : Fin l ⊕ Fin r)) = boolShoreTag true := by
      rw [nativeColourTag_finSumFinEquiv]
      exact Fin.zero_ne_one
    exact ite_eq_right different
  simp only [centre,wrong,zero_mul,Finset.sum_const_zero,zero_add]
  apply Finset.sum_congr rfl
  intro c _
  let f := (Equiv.funUnique (Fin 1) (Fin (l+r))).symm (finSumFinEquiv (Sum.inr c))
  change gradedProductTable P.rightFields word c *
      (∏ e, symmetricBlock P.block (extension f (O.graph.src e)) (extension f (O.graph.dst e))) = _
  rw [← finSumFinEquiv.prod_comp,Fintype.prod_sum_type]
  have leftRead (e : Fin a) : symmetricBlock P.block (extension f (O.graph.src (finSumFinEquiv (.inl e))))
        (extension f (O.graph.dst (finSumFinEquiv (.inl e)))) = P.block x c := by
    change symmetricBlock P.block (finSumFinEquiv (pins (pathLeaf a b (Fin.castAdd b e))))
      (finSumFinEquiv (.inr c)) = _
    rw [pathLeaf,Fin.addCases_left]
    exact symmetricBlock_left_right P.block x c
  have rightRead (e : Fin b) : symmetricBlock P.block (extension f (O.graph.src (finSumFinEquiv (.inr e))))
        (extension f (O.graph.dst (finSumFinEquiv (.inr e)))) = P.block y c := by
    change symmetricBlock P.block (finSumFinEquiv (pins (pathLeaf a b (Fin.natAdd a e))))
      (finSumFinEquiv (.inr c)) = _
    rw [pathLeaf,Fin.addCases_right]
    exact symmetricBlock_left_right P.block y c
  simp only [leftRead,rightRead,Fin.prod_const]
  ac_rfl

end SymPlGH.TwoSorted
