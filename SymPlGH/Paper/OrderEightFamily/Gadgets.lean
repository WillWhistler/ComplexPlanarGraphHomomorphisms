module

public import SymPlGH.Paper.OpeningTorsion
public import SymPlGH.Paper.OrderEightFamily.Values
public import SymPlGH.Problem.Ordinary.OrdinaryLoopPowerCoupon
public import SymPlGH.Problem.Ordinary.OrdinaryHadamardCup

/-!
# Small plane gadgets with one and two terminals

The values of the plane gadgets used in Section 46.4 of the paper, for an arbitrary matrix `M`,
as ordered boundary values of `M` (gadgets with their terminals in order on the outer face).
Every gadget is assembled by the plane operations of the library: edges with multiplicities,
loops, side-by-side placement, rotation and reflection of the boundary, identification of
neighbouring terminals, and gluing along a terminal with a summation over its colour.

* `pendant k l`: a terminal joined by `k` parallel edges to a leaf with `l` loops.
* `path k k' l`: two terminals joined to one inner vertex with `l` loops, by `k` and `k'`
  parallel edges.
* `bridge`: two terminals and two adjacent inner vertices, each joined to both terminals
  (the graph `K₄` less the edge between the terminals), with multiplicities and loops.
* `wheel`: the wheel with four spokes, the terminals adjacent on the rim.
* `cubeAdjacent`, `cubeFace`: the cube, the terminals adjacent, or opposite on one face.
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEightFamily

open SymPlGH SymPlGH.FiniteType

variable {C K : Type} [Fintype C] [Field K] (M : Matrix C C K)

local notation "Vals" => ordinaryMarkedTensors M

theorem mem_of_eq' {n : ℕ} {f g : (Fin n → C) → K} (hf : f ∈ Vals n) (e : ∀ p, g p = f p) :
    g ∈ Vals n := by
  rwa [show g = f from funext e]

/-! ### Primitives -/

theorem edgePow_mem (k : ℕ) : (fun p : Fin 2 → C => M (p 0) (p 1) ^ k) ∈ Vals 2 :=
  ordinaryBoundaryEdgePower_actual M k

theorem edgePowRev_mem (k : ℕ) : (fun p : Fin 2 → C => M (p 1) (p 0) ^ k) ∈ Vals 2 :=
  mem_of_eq' M (reflectBoundaryTensor_actual _ (edgePow_mem M k)) fun _ => rfl

theorem loopPow_mem (l : ℕ) : (fun p : Fin 1 → C => M (p 0) (p 0) ^ l) ∈ Vals 1 :=
  ordinaryLoopPower_actual M l

theorem one_mem : (fun _ : Fin 1 → C => (1 : K)) ∈ Vals 1 :=
  mem_of_eq' M (loopPow_mem M 0) fun _ => by simp

/-- Summing over the colour of the last terminal. -/
theorem sumLast_mem {a : ℕ} {f : (Fin (a + 1) → C) → K} (hf : f ∈ Vals (a + 1)) :
    (fun p : Fin a → C => ∑ c, f (Fin.append p (fun _ : Fin 1 => c))) ∈ Vals a := by
  have h := ordinaryBoundaryGraphValues_joinSeam {M} (a := a) (b := 1) (c := 0) hf (one_mem M)
  refine mem_of_eq' M h fun p => ?_
  simp only [boundarySeamContraction, mul_one]
  refine (Fintype.sum_equiv (Equiv.funUnique (Fin 1) C).symm _ _ fun c => ?_)
  congr 1

/-- Identifying the last two terminals. -/
theorem gatherLast_mem {a : ℕ} {f : (Fin (a + 2) → C) → K} (hf : f ∈ Vals (a + 2)) :
    (fun p : Fin (a + 1) → C => f (Fin.append (p ∘ Fin.castAdd 1) (fun _ : Fin 2 => p (Fin.last a))))
      ∈ Vals (a + 1) :=
  copyGatherTensor_actual (a := a) (b := 1) {M} hf

/-- Rotating the boundary: the new first terminal is the old last one. -/
theorem rotate_mem {a : ℕ} {f : (Fin (a + 2) → C) → K} (hf : f ∈ Vals (a + 2)) :
    (fun p : Fin (a + 2) → C => f (p ∘ finRotate (a + 2))) ∈ Vals (a + 2) :=
  rotateBoundaryTensor_actual {M} hf

theorem reflect_mem {a : ℕ} {f : (Fin a → C) → K} (hf : f ∈ Vals a) :
    (fun p : Fin a → C => f (p ∘ Fin.rev)) ∈ Vals a :=
  reflectBoundaryTensor_actual {M} hf

theorem juxtapose_mem {a b : ℕ} {f : (Fin a → C) → K} {g : (Fin b → C) → K} (hf : f ∈ Vals a)
    (hg : g ∈ Vals b) :
    (fun p : Fin (a + b) → C => f (p ∘ Fin.castAdd b) * g (p ∘ Fin.natAdd a)) ∈ Vals (a + b) :=
  juxtaposeBoundaryTensors_actual {M} hf hg

/-! ### Fans: a vertex with a loop, joined to terminals, itself the last terminal -/

/-- A vertex with `l` loops, the only terminal. -/
theorem fan0_mem (l : ℕ) : (fun p : Fin 1 → C => M (p 0) (p 0) ^ l) ∈ Vals 1 := loopPow_mem M l

/-- Terminal `0` joined by `k` edges to terminal `1`, which has `l` loops. -/
theorem fan1_mem (k l : ℕ) :
    (fun p : Fin 2 → C => M (p 0) (p 1) ^ k * M (p 1) (p 1) ^ l) ∈ Vals 2 := by
  have j := juxtapose_mem M (edgePow_mem M k) (loopPow_mem M l)
  have g := gatherLast_mem M (a := 1) j
  exact mem_of_eq' M g fun p => rfl

/-- Two terminals joined to the last one, which has `l` loops. -/
theorem fan2_mem (a b l : ℕ) :
    (fun p : Fin 3 → C => M (p 0) (p 2) ^ a * M (p 1) (p 2) ^ b * M (p 2) (p 2) ^ l) ∈ Vals 3 := by
  have j := juxtapose_mem M (fan1_mem M b l) (edgePowRev_mem M a)
  have r := rotate_mem M (a := 2) j
  have g := gatherLast_mem M (a := 2) r
  refine mem_of_eq' M g fun p => ?_
  show _ = M (p 1) (p 2) ^ b * M (p 2) (p 2) ^ l * M (p 0) (p 2) ^ a
  ring

/-- Three terminals joined to the last one, which has `l` loops. -/
theorem fan3_mem (a b c l : ℕ) :
    (fun p : Fin 4 → C =>
      M (p 0) (p 3) ^ a * M (p 1) (p 3) ^ b * M (p 2) (p 3) ^ c * M (p 3) (p 3) ^ l) ∈ Vals 4 := by
  have j := juxtapose_mem M (fan2_mem M b c l) (edgePowRev_mem M a)
  have r := rotate_mem M (a := 3) j
  have g := gatherLast_mem M (a := 3) r
  refine mem_of_eq' M g fun p => ?_
  show _ = M (p 1) (p 3) ^ b * M (p 2) (p 3) ^ c * M (p 3) (p 3) ^ l * M (p 0) (p 3) ^ a
  ring

/-- Four terminals joined to the last one, which has `l` loops. -/
theorem fan4_mem (a b c d l : ℕ) :
    (fun p : Fin 5 → C => M (p 0) (p 4) ^ a * M (p 1) (p 4) ^ b * M (p 2) (p 4) ^ c *
      M (p 3) (p 4) ^ d * M (p 4) (p 4) ^ l) ∈ Vals 5 := by
  have j := juxtapose_mem M (fan3_mem M b c d l) (edgePowRev_mem M a)
  have r := rotate_mem M (a := 4) j
  have g := gatherLast_mem M (a := 4) r
  refine mem_of_eq' M g fun p => ?_
  show _ = M (p 1) (p 4) ^ b * M (p 2) (p 4) ^ c * M (p 3) (p 4) ^ d * M (p 4) (p 4) ^ l *
    M (p 0) (p 4) ^ a
  ring

/-! ### Stars: an inner vertex with a loop, joined to the terminals -/

theorem star1_mem (a l : ℕ) :
    (fun p : Fin 1 → C => ∑ c, M (p 0) c ^ a * M c c ^ l) ∈ Vals 1 :=
  mem_of_eq' M (sumLast_mem M (fan1_mem M a l)) fun _ => rfl

theorem star2_mem (a b l : ℕ) :
    (fun p : Fin 2 → C => ∑ c, M (p 0) c ^ a * M (p 1) c ^ b * M c c ^ l) ∈ Vals 2 :=
  mem_of_eq' M (sumLast_mem M (fan2_mem M a b l)) fun _ => rfl

theorem star3_mem (a b c l : ℕ) :
    (fun p : Fin 3 → C => ∑ z, M (p 0) z ^ a * M (p 1) z ^ b * M (p 2) z ^ c * M z z ^ l)
      ∈ Vals 3 :=
  mem_of_eq' M (sumLast_mem M (fan3_mem M a b c l)) fun _ => rfl

/-! ### Gluing -/

/-- Two gadgets with three terminals glued along all three, the last one summed. -/
theorem glue3_mem {f g : (Fin 3 → C) → K} (hf : f ∈ Vals 3) (hg : g ∈ Vals 3) :
    (fun p : Fin 2 → C => ∑ z, f ![p 0, p 1, z] * g ![p 0, p 1, z]) ∈ Vals 2 := by
  have s := ordinaryBoundaryGraphValues_joinSeam {M} (a := 2) (b := 1) (c := 2) hf hg
  have r1 := rotate_mem M (a := 2) s
  have g1 := gatherLast_mem M (a := 2) r1
  have r2 := rotate_mem M (a := 1) g1
  have g2 := gatherLast_mem M (a := 1) r2
  have q := reflect_mem M g2
  refine mem_of_eq' M q fun p => ?_
  simp only [boundarySeamContraction]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) C).symm _ _ fun c => ?_
  congr 1
  · congr 1; funext i; fin_cases i <;> rfl
  · congr 1; funext i; fin_cases i <;> rfl

/-- Two gadgets with three terminals glued along the last one, which is summed, and the middle
ones identified: terminals `(p₀, p₁, p₂)` from `f (p₀, p₁, z)` and `g (p₂, p₁, z)`. -/
theorem glueMiddle_mem {f g : (Fin 3 → C) → K} (hf : f ∈ Vals 3) (hg : g ∈ Vals 3) :
    (fun p : Fin 3 → C => ∑ z, f ![p 0, p 1, z] * g ![p 2, p 1, z]) ∈ Vals 3 := by
  have s := ordinaryBoundaryGraphValues_joinSeam {M} (a := 2) (b := 1) (c := 2) hf hg
  have r1 := rotate_mem M (a := 2) s
  have g1 := gatherLast_mem M (a := 2) r1
  have r3 := rotate_mem M (a := 1) g1
  have r4 := rotate_mem M (a := 1) r3
  refine mem_of_eq' M r4 fun p => ?_
  simp only [boundarySeamContraction]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) C).symm _ _ fun c => ?_
  congr 1
  · congr 1; funext i; fin_cases i <;> rfl
  · congr 1; funext i; fin_cases i <;> rfl

theorem mul2_mem {f g : (Fin 2 → C) → K} (hf : f ∈ Vals 2) (hg : g ∈ Vals 2) :
    (fun p => f p * g p) ∈ Vals 2 :=
  mul_mem_orderedBoundaryGraphValues_two {M} hf hg

/-! ### The gadgets -/

theorem bridgeValue_mem (a b c d e l l' : ℕ) : bridgeValue M a b c d e l l' ∈ Vals 2 :=
  mem_of_eq' M (glue3_mem M (star3_mem M a c e l) (fan2_mem M b d l')) fun _ => rfl

theorem wheelValue_mem (m01 m03 m04 m12 m14 m23 m24 m34 : ℕ) :
    wheelValue M m01 m03 m04 m12 m14 m23 m24 m34 ∈ Vals 2 := by
  have b := glueMiddle_mem M (fan2_mem M m03 m34 0) (star3_mem M m12 m24 m23 0)
  have b' := rotate_mem M (a := 1) b
  have q := glue3_mem M b' (fan2_mem M m14 m04 0)
  have q' := reflect_mem M q
  have w := mul2_mem M (edgePow_mem M m01) q'
  refine mem_of_eq' M w fun x => ?_
  rfl

/-! ### Paths along the boundary -/

/-- A path `p₁ p₂ p₀` with all three vertices terminals. -/
theorem path2_mem (b c : ℕ) :
    (fun p : Fin 3 → C => M (p 1) (p 2) ^ b * M (p 2) (p 0) ^ c) ∈ Vals 3 := by
  have j := juxtapose_mem M (edgePow_mem M b) (edgePow_mem M c)
  have r := rotate_mem M (a := 2) j
  have g := gatherLast_mem M (a := 2) r
  exact mem_of_eq' M g fun p => rfl

/-- A path `p₂ p₃ p₁ p₀` with all four vertices terminals. -/
theorem path3_mem (a b c : ℕ) :
    (fun p : Fin 4 → C => M (p 2) (p 3) ^ a * (M (p 0) (p 1) ^ b * M (p 1) (p 3) ^ c)) ∈ Vals 4 := by
  have j := juxtapose_mem M (edgePow_mem M a) (path2_mem M b c)
  have r1 := rotate_mem M (a := 3) j
  have r2 := rotate_mem M (a := 3) r1
  have g := gatherLast_mem M (a := 3) r2
  exact mem_of_eq' M g fun p => rfl

/-! ### Ladders -/

theorem sum_funUnique {D : Type} [Fintype D] (F : (Fin 1 → C) → D → K) (d : D) :
    ∑ z : Fin 1 → C, F z d = ∑ c, F (fun _ => c) d :=
  (Fintype.sum_equiv (Equiv.funUnique (Fin 1) C).symm _ _ fun _ => rfl).symm

/-- The third terminal replaced by a new vertex joined to it by `b` edges, with `l` loops; the old
terminal is summed. -/
theorem replaceThird_mem {f : (Fin 4 → C) → K} (hf : f ∈ Vals 4) (b l : ℕ) :
    (fun p : Fin 4 → C => ∑ t, f ![p 1, p 2, t, p 0] * (M t (p 3) ^ b * M (p 3) (p 3) ^ l))
      ∈ Vals 4 := by
  have r := rotate_mem M (a := 2) hf
  have s := ordinaryBoundaryGraphValues_joinSeam {M} (a := 3) (b := 1) (c := 1) r
    (mem_of_eq' M (reflect_mem M (fan1_mem M b l)) fun _ => rfl)
  refine mem_of_eq' M s fun p => ?_
  simp only [boundarySeamContraction]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) C).symm _ _ fun c => ?_
  congr 1
  · congr 1; funext i; fin_cases i <;> rfl

/-- A new last terminal joined to the first terminal, which is summed, by `a` edges, and to the
last terminal by `e` edges, with `l` loops. -/
theorem attach_mem {f : (Fin 4 → C) → K} (hf : f ∈ Vals 4) (a e l : ℕ) :
    (fun p : Fin 4 → C => ∑ u, f ![u, p 0, p 1, p 2] *
      (M (p 2) (p 3) ^ e * M u (p 3) ^ a * M (p 3) (p 3) ^ l)) ∈ Vals 4 := by
  have r1 := rotate_mem M (a := 2) hf
  have r2 := rotate_mem M (a := 2) r1
  have r3 := rotate_mem M (a := 2) r2
  have h := mem_of_eq' M (rotate_mem M (a := 1) (fan2_mem M e a l)) fun _ => rfl
  have s := ordinaryBoundaryGraphValues_joinSeam {M} (a := 3) (b := 1) (c := 2) r3 h
  have q1 := rotate_mem M (a := 3) s
  have g := gatherLast_mem M (a := 3) q1
  have g1 := rotate_mem M (a := 2) g
  have g2 := rotate_mem M (a := 2) g1
  have g3 := rotate_mem M (a := 2) g2
  refine mem_of_eq' M g3 fun p => ?_
  simp only [boundarySeamContraction]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) C).symm _ _ fun c => ?_
  congr 1
  · congr 1; funext i; fin_cases i <;> rfl

/-- One step of a ladder: the last two terminals `t₁, t₀` are summed and replaced by a new rung
`s₁ s₀`, with `t₁ s₁`, `t₀ s₀` and `s₁ s₀` of multiplicities `b`, `a`, `e`, and `l₁`, `l₀` loops
at `s₁`, `s₀`. -/
theorem ladderStep_mem {f : (Fin 4 → C) → K} (hf : f ∈ Vals 4) (a b e l₀ l₁ : ℕ) :
    (fun p : Fin 4 → C => ∑ t₀, (∑ t₁, f ![p 0, p 1, t₁, t₀] * (M t₁ (p 2) ^ b * M (p 2) (p 2) ^ l₁)) *
      (M (p 2) (p 3) ^ e * M t₀ (p 3) ^ a * M (p 3) (p 3) ^ l₀)) ∈ Vals 4 :=
  mem_of_eq' M (attach_mem M (replaceThird_mem M hf b l₁) a e l₀) fun _ => rfl

/-- An edge of multiplicity `k` between the last and the first terminal. -/
theorem edgeLastFirst_mem {f : (Fin 4 → C) → K} (hf : f ∈ Vals 4) (k : ℕ) :
    (fun p : Fin 4 → C => f ![p 0, p 1, p 2, p 3] * M (p 3) (p 0) ^ k) ∈ Vals 4 := by
  have j := juxtapose_mem M hf (edgePow_mem M k)
  have r := rotate_mem M (a := 4) j
  have g := gatherLast_mem M (a := 4) r
  have r1 := rotate_mem M (a := 3) g
  have r2 := rotate_mem M (a := 3) r1
  have r3 := rotate_mem M (a := 3) r2
  have g' := gatherLast_mem M (a := 3) r3
  have r4 := rotate_mem M (a := 2) g'
  refine mem_of_eq' M r4 fun p => ?_
  congr 1
  · congr 1; funext i; fin_cases i <;> rfl

theorem rot4_mem {f : (Fin 4 → C) → K} (hf : f ∈ Vals 4) :
    (fun p : Fin 4 → C => f ![p 1, p 2, p 3, p 0]) ∈ Vals 4 := by
  refine mem_of_eq' M (rotate_mem M (a := 2) hf) fun p => ?_
  congr 1; funext i; fin_cases i <;> rfl

theorem rot3_mem {f : (Fin 3 → C) → K} (hf : f ∈ Vals 3) :
    (fun p : Fin 3 → C => f ![p 1, p 2, p 0]) ∈ Vals 3 := by
  refine mem_of_eq' M (rotate_mem M (a := 1) hf) fun p => ?_
  congr 1; funext i; fin_cases i <;> rfl

/-- `l` loops at the last terminal. -/
theorem loopLast4_mem {f : (Fin 4 → C) → K} (hf : f ∈ Vals 4) (l : ℕ) :
    (fun p : Fin 4 → C => f ![p 0, p 1, p 2, p 3] * M (p 3) (p 3) ^ l) ∈ Vals 4 := by
  have j := juxtapose_mem M hf (loopPow_mem M l)
  have g := gatherLast_mem M (a := 3) j
  refine mem_of_eq' M g fun p => ?_
  congr 1
  · congr 1; funext i; fin_cases i <;> rfl

/-- An edge of multiplicity `k` between the first two terminals. -/
theorem edgeFirst_mem {f : (Fin 4 → C) → K} (hf : f ∈ Vals 4) (k : ℕ) :
    (fun p : Fin 4 → C => f ![p 0, p 1, p 2, p 3] * M (p 0) (p 1) ^ k) ∈ Vals 4 := by
  have h := rot4_mem M (rot4_mem M (rot4_mem M hf))
  have e := rot4_mem M (edgeLastFirst_mem M h k)
  exact mem_of_eq' M e fun p => rfl

theorem startValue_mem (a e b l : ℕ) : startValue M a e b l ∈ Vals 4 := by
  have P := rot3_mem M (rot3_mem M (path2_mem M b e))
  have J := juxtapose_mem M (one_mem M) P
  have J' : (fun p : Fin 4 → C => M (p 1) (p 2) ^ b * M (p 2) (p 3) ^ e) ∈ Vals 4 :=
    mem_of_eq' (n := 4) M J fun p => (one_mul _).symm
  have E := edgeLastFirst_mem M J' a
  have L := loopLast4_mem M E l
  exact mem_of_eq' M L fun p => rfl

theorem ladderValue_mem {f : (Fin 4 → C) → K} (hf : f ∈ Vals 4) (a b e l₀ l₁ : ℕ) :
    ladderValue M f a b e l₀ l₁ ∈ Vals 4 :=
  ladderStep_mem M hf a b e l₀ l₁

/-- Identifying the second and third terminals, and the fourth and first. -/
theorem closeRung_mem {f : (Fin 4 → C) → K} (hf : f ∈ Vals 4) :
    (fun p : Fin 2 → C => f ![p 0, p 1, p 1, p 0]) ∈ Vals 2 := by
  have r := rotate_mem M (a := 2) hf
  have g := gatherLast_mem M (a := 2) r
  have r' := rotate_mem M (a := 1) g
  have g' := gatherLast_mem M (a := 1) r'
  have q := reflect_mem M g'
  refine mem_of_eq' M q fun p => ?_
  congr 1; funext i; fin_cases i <;> rfl

/-- Closing a face: edges `p₃ p₀` and `p₁ p₂` of multiplicities `a, b`, then the second and the
fourth terminals summed. -/
theorem closeFace_mem {f : (Fin 4 → C) → K} (hf : f ∈ Vals 4) (a b : ℕ) :
    (fun x : Fin 2 → C => ∑ u, ∑ w, f ![x 0, u, x 1, w] * M w (x 0) ^ a * M u (x 1) ^ b)
      ∈ Vals 2 := by
  have e1 := edgeLastFirst_mem M hf a
  have h := rot4_mem M (rot4_mem M e1)
  have e2 := edgeLastFirst_mem M h b
  have h' := rot4_mem M (rot4_mem M e2)
  have s1 := sumLast_mem M (a := 3) h'
  have r := rot3_mem M s1
  have s2 := sumLast_mem M (a := 2) r
  have q := reflect_mem M s2
  refine mem_of_eq' M q fun x => ?_
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
  rfl

theorem cubeAdjacentValue_mem (l : ℕ) : cubeAdjacentValue M l ∈ Vals 2 :=
  mul2_mem M (edgePow_mem M 1)
    (mem_of_eq' M (closeRung_mem M (ladderValue_mem M (ladderValue_mem M (ladderValue_mem M
      (startValue_mem M 1 1 1 l) 1 1 1 0 0) 1 1 1 0 0) 1 1 0 0 0)) fun _ => rfl)
    |> fun h => mem_of_eq' M h fun x => by simp [cubeAdjacentValue]

theorem cubeFaceValue_mem : cubeFaceValue M ∈ Vals 2 :=
  closeFace_mem M (ladderValue_mem M (ladderValue_mem M (edgeFirst_mem M (startValue_mem M 1 1 1 0) 1)
    1 1 1 0 1) 1 1 3 0 0) 1 3

end SymPlGH.Paper.OrderEightFamily
