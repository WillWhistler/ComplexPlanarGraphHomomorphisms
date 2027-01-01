module

public import SymPlGH.Problem.Odd.OddDerivativeCubeFrame

/-!
# A derivative cube tied along its private corners

The private corners form a chain along five primal cube edges.
Each of those radial faces contains two new length-two paths.
The terminal corners retain their original order and have no new arm.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.DerivativeCube.Tied

open SymPlGH.TwoSorted.StarCube (Face Corner Axis Arm armFace)
open PlanarCounting.Statement (toPlanarHomGraph fromPlanarHomGraph_isPlane)
open PlanarHom PlanarHom.MultiGraph unitInterval

/-- The five ties of the chain along primal cube edges. -/
abbrev Tie := Fin 5
/-- The sixteen left vertices of the tied cube: the six old faces and two centres for each tie. -/
abbrev Centre := Fin 16
/-- The edges of the tied cube: the cube arms and, for each tie, two paths of two ports. -/
abbrev Edge := Arm ⊕ (Tie × Fin 2 × Fin 2)

/-- The five selected primal edges, ordered along the chain. -/
def ends (tie : Tie) : Fin 2 → Corner :=
  (![![2,3],![3,1],![1,5],![5,7],![7,6]] : Tie → Fin 2 → Corner) tie

/-- The old faces are the first six left vertices. -/
def oldFace (face : Face) : Centre := Fin.castAdd 10 face

/-- Each tie has two independent left centres. -/
def centre (tie : Tie) (path : Fin 2) : Centre := ⟨6+2*tie.val+path.val,by omega⟩

/-- The left end of an edge of the tied cube. -/
def source : Edge → Centre
  | .inl (c,a) => oldFace (armFace c a)
  | .inr (e,path,_) => centre e path

/-- The corner end of an edge of the tied cube. -/
def target : Edge → Corner
  | .inl (c,_) => c
  | .inr (e,_,port) => ends e port

/-- The radial incidence code with the five two-path insertions. -/
def graph : MultiGraph (Centre ⊕ Corner) Edge where
  src e := .inl (source e)
  dst e := .inr (target e)

def OddDerivativeCubeTiedFrame.point : Centre ⊕ Corner → IntegerStraightDrawing.Point
  | .inl i => ![(500,10),(500,440),(500,1000),(500,240),(330,260),(670,260),
      (442,245),(438,245),(442,445),(438,445),(500,568),(500,572),
      (558,445),(562,445),(558,245),(562,245)] i
  | .inr j => ![(0,0),(440,570),(440,170),(440,320),(1000,0),(560,570),(560,170),(560,320)] j
open OddDerivativeCubeTiedFrame

private theorem point_injective : Function.Injective point := by
  change ∀ x y, point x = point y → x = y
  decide

private theorem edges_separated (e f : Edge) (different : e ≠ f) : IntegerStraightDrawing.Separated
    (point (graph.src e)) (point (graph.dst e)) (point (graph.src f)) (point (graph.dst f)) := by
  revert different f
  rcases e with ⟨c,a⟩ | ⟨t,p,j⟩
  · fin_cases c <;> fin_cases a <;> decide
  · fin_cases t <;> fin_cases p <;> fin_cases j <;> decide

private theorem edges_avoid (e : Edge) (v : Centre ⊕ Corner) : IntegerStraightDrawing.Avoids
    (point (graph.src e)) (point (graph.dst e)) (point v) := by
  revert v
  rcases e with ⟨c,a⟩ | ⟨t,p,j⟩
  · fin_cases c <;> fin_cases a <;> decide
  · fin_cases t <;> fin_cases p <;> fin_cases j <;> decide

theorem OddDerivativeCubeTiedFrame.certificate : IntegerStraightDrawing.Certificate graph point where
  injective := point_injective
  nondegenerate := fun _ eq => Sum.inl_ne_inr (point_injective eq)
  separated := edges_separated
  avoids := edges_avoid

def OddDerivativeCubeTiedFrame.drawing : PlaneDrawing graph := IntegerStraightDrawing.drawing certificate

def OddDerivativeCubeTiedFrame.number : Edge ≃ Fin (Fintype.card Edge) := Fintype.equivFin Edge

/-- Number the old arms and both paths of every tie as distinct edge
occurrences. All eight original corner numbers are unchanged. -/
def code : GraphCode where
  leftVertices := 16
  rightVertices := 8
  edges := List.ofFn fun i => ((source (number.symm i)).val,(target (number.symm i)).val)

/-- The numbering of the edges of the tied cube by the edges of its graph code. -/
def edgeNumber : Edge ≃ Fin code.edges.length :=
  number.trans (finCongr (by simp [code]))

/-- The edge of the code at the number of `e` has the endpoints of `e`. -/
theorem code_get (e : Edge) : code.edges.get (edgeNumber e) = ((source e).val,(target e).val) := by
  let ends (i : Fin (Fintype.card Edge)) := ((source (number.symm i)).val,(target (number.symm i)).val)
  let i : Fin (List.ofFn ends).length := edgeNumber e
  change (List.ofFn ends).get i = _
  rw [List.get_ofFn, show Fin.cast List.length_ofFn i = number e from Fin.ext rfl]
  exact congrArg (fun f : Edge => ((source f).val,(target f).val)) (number.symm_apply_apply e)

/-- The tied frame code is valid. -/
theorem code_valid : code.Valid := by
  intro e
  obtain ⟨f,rfl⟩ := edgeNumber.surjective e
  rw [code_get]
  exact ⟨(source f).isLt,(target f).isLt⟩

def OddDerivativeCubeTiedFrame.incidence : IncidenceEquiv graph (toPlanarHomGraph (code.toGraph code_valid)) where
  vertex := Equiv.refl _
  edge := edgeNumber
  src_eq f := congrArg Sum.inl (Fin.ext (congrArg Prod.fst (code_get f)))
  dst_eq f := congrArg Sum.inr (Fin.ext (congrArg Prod.snd (code_get f)))

def codeDrawing_oddDerivativeCubeTiedFrame : PlaneDrawing (toPlanarHomGraph (code.toGraph code_valid)) := drawing.transport incidence

/-- The tied cube as a plane input. -/
def frame : PlaneInput := ⟨code,code_valid,fromPlanarHomGraph_isPlane ⟨codeDrawing_oddDerivativeCubeTiedFrame⟩⟩

/-- The two terminal corners of the tied cube, as its ports. -/
def ports : Fin 2 ↪ Centre ⊕ Corner := ⟨fun i => .inr (![0,4] i),by decide⟩

private theorem all_nonnegative : ∀ v, 0 ≤ (point v).2 := by decide
private theorem left_positive : ∀ v : Centre, 0 < (point (.inl v)).2 := by decide

private theorem curve_positive (e : Edge) (t : I) (inside : Inside t) :
    0 < (drawing.curve e t).2 := by
  change 0 < (1-(t : ℝ)) * ((point (.inl (source e))).2 : ℝ) +
    (t : ℝ) * ((point (.inr (target e))).2 : ℝ)
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr inside.2)
    (by exact_mod_cast left_positive (source e)))
    (mul_nonneg inside.1.le (by exact_mod_cast all_nonnegative (.inr (target e))))

/-- The tied frame has its ports in order on the boundary. -/
theorem frame_ordered : frame.HasOrderedBoundary ports := by
  refine ⟨codeDrawing_oddDerivativeCubeTiedFrame,?_,?_,?_,?_⟩
  · intro v
    change 0 ≤ ((point v).2 : ℝ)
    exact_mod_cast all_nonnegative v
  · intro e t ht
    exact curve_positive (edgeNumber.symm e) t ht
  · intro i
    change ((point (ports i)).2 : ℝ) = 0
    exact_mod_cast (show (point (ports i)).2 = 0 by fin_cases i <;> rfl)
  · intro i j lt
    have pair : i = 0 ∧ j = 1 := by fin_cases i <;> fin_cases j <;> simp_all
    obtain ⟨rfl,rfl⟩ := pair
    change ((point (ports 0)).1 : ℝ) < ((point (ports 1)).1 : ℝ)
    exact_mod_cast (show (point (ports 0)).1 < (point (ports 1)).1 by decide)

end SymPlGH.TwoSorted.DerivativeCube.Tied
