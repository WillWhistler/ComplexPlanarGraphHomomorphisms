module

public import SymPlGH.Evaluation.Odd.Typed.Coherence
public import SymPlGH.Evaluation.Frames.Projections

/-!
# The typed actual class of a residue palette and its whole finite type

Lemma 15.6 (the actual class: gadgets with their adjoints, and whole finite type at every typed boundary).

The actual class is generated, on typed words of letters (shore, current), by the matrices of
the marked operators of the palette (`typedAlphabet`), under composition, tensor product,
adjoint and the coherence maps (`Decision.Spaces.Diagram`). Its maps are typed: a map is
composed only with maps on the same word, so shores and currents always match where two
operators are sewn.

* `exists_read_eq_smul_readTable`: every generated map is a multiple of the matrix of one
  marked operator. Strands are theta wires, sewing is serial composition, placing side by
  side is the parallel product, and the adjoint is the placed mirror with conjugate labels.
* `actualRays_finite`: if the boundary rays of the palette are finite at every word, the
  generated maps between two typed words lie on finitely many projective rays.
* `finitePowerRays_read`: the powers of a generated endomorphism lie on finitely many rays.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Typed

open SymPlGH.TwoSorted SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open scoped BigOperators Kronecker Matrix

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

variable (R) in
/-- The typed alphabet of a residue palette: letters are shores with currents, every letter
has `q` colours, and the specified maps are the matrices of marked operators. -/
abbrev typedAlphabet (emb : P.field.K →+* ℂ) : Alphabet (Letter R) where
  dim _ := q
  Gen X Y := Op X Y
  read G := readTable emb G

variable (emb : P.field.K →+* ℂ)

/-- The placed mirror of the palette with the conjugate edge and field weights in `ℂ`. -/
structure ComplexMirror (R : ResiduePalette P) (emb : P.field.K →+* ℂ) where
  placement : MarkedMirrorPlacement R
  edge : ∀ x y, emb (P.block x y ^ (placement.period - 1)) = star (emb (P.block x y))
  left : ∀ m x, emb (P.leftFields.get (placement.leftLabel m) x) = star (emb (P.leftFields.get m x))
  right : ∀ m y, emb (P.rightFields.get (placement.rightLabel m) y) = star (emb (P.rightFields.get m y))

/-- **Every generated map is a multiple of the matrix of one marked operator** (Lemma 15.6). -/
theorem exists_read_eq_smul_readTable (T : ThetaData R emb) (M : ComplexMirror R emb)
    {X Y : Word (Letter R)} (D : Diagram (typedAlphabet R emb).Gen X Y) :
    ∃ (G : Op X Y) (c : ℂ), (typedAlphabet R emb).read' D = c • readTable emb G := by
  induction D with
  | gen g => exact ⟨g, 1, (one_smul _ _).symm⟩
  | id X =>
    obtain ⟨G, κ, κne, read⟩ := exists_wireOp emb T X
    refine ⟨G, κ⁻¹, ?_⟩
    change (1 : Mat (fun _ => q) X X) = _
    rw [read, smul_smul, inv_mul_cancel₀ κne, one_smul]
  | assoc X Y Z => exact exists_assocOp emb T X Y Z
  | unitL X => exact exists_unitLeftOp emb T X
  | unitR X => exact exists_unitRightOp emb T X
  | comp g h ihg ihh =>
    obtain ⟨G, c, eg⟩ := ihg
    obtain ⟨H, d, eh⟩ := ihh
    refine ⟨G.series H, d * c, ?_⟩
    change (typedAlphabet R emb).read' h * (typedAlphabet R emb).read' g = _
    rw [eg, eh, readTable_series, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  | tensor g h ihg ihh =>
    obtain ⟨G, c, eg⟩ := ihg
    obtain ⟨H, d, eh⟩ := ihh
    refine ⟨tensorOp G H, c * d, ?_⟩
    change (typedAlphabet R emb).read' g ⊗ₖ (typedAlphabet R emb).read' h = _
    rw [eg, eh, readTable_tensorOp, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
  | adjoint g ih =>
    obtain ⟨G, c, eg⟩ := ih
    refine ⟨G.adjoint M.placement, star c, ?_⟩
    change ((typedAlphabet R emb).read' g)ᴴ = _
    rw [eg, readTable_adjoint emb G M.placement M.edge M.left M.right, Matrix.conjTranspose_smul]

/-- The projective rays of the generated maps between two typed words. -/
def actualRays (X Y : Word (Letter R)) : Set (Submodule ℂ (Mat (fun _ => q) X Y)) :=
  projectiveRay ℂ '' Set.range (fun D : Diagram (typedAlphabet R emb).Gen X Y => (typedAlphabet R emb).read' D)

/-- Proportional tensors give proportional matrices. -/
theorem readTable_smul_of_tensor {X Y : Word (Letter R)} (G G' : Op X Y) (u : P.field.K)
    (h : u • G'.gadget.tensor = G.gadget.tensor) :
    readTable emb G = emb u • readTable emb G' := by
  funext y x
  simp only [readTable, Matrix.smul_apply, smul_eq_mul]
  change emb (G.gadget.tensor _) = emb u * emb (G'.gadget.tensor _)
  rw [← h, Pi.smul_apply, smul_eq_mul, map_mul]

/-- The matrix of an operator with vanishing tensor vanishes. -/
theorem readTable_eq_zero {X Y : Word (Letter R)} (G : Op X Y) (h : G.gadget.tensor = 0) :
    readTable emb G = 0 := by
  funext y x
  simp only [readTable]
  change emb (G.gadget.tensor _) = 0
  rw [h, Pi.zero_apply, map_zero]

/-- The rays of the matrices of marked operators between two words are finite when the boundary
rays of the palette at the operator contour are finite. -/
theorem operatorRays_finite (X Y : Word (Letter R))
    (finite : (ResidueBoundaryGadget.rays R (operatorContour (shores X) (shores Y))).Finite) :
    (Set.range fun G : Op X Y => projectiveRay ℂ (readTable emb G)).Finite := by
  classical
  let φ : Submodule P.field.K ((Fin (len X + len Y) → Fin q ⊕ Fin q) → P.field.K) →
      Submodule ℂ (Mat (fun _ => q) X Y) := fun r =>
    if h : ∃ G : Op X Y, projectiveRay P.field.K G.gadget.tensor = r then
      projectiveRay ℂ (readTable emb (Classical.choose h)) else ⊥
  apply ((finite.image φ).insert ⊥).subset
  rintro _ ⟨G, rfl⟩
  by_cases zero : G.gadget.tensor = 0
  · left
    dsimp only
    rw [readTable_eq_zero emb G zero, projectiveRay_zero]
  · right
    refine ⟨projectiveRay P.field.K G.gadget.tensor, ⟨G.gadget, zero, rfl⟩, ?_⟩
    have h : ∃ G' : Op X Y, projectiveRay P.field.K G'.gadget.tensor =
        projectiveRay P.field.K G.gadget.tensor := ⟨G, rfl⟩
    simp only [φ, h, ↓reduceDIte]
    obtain ⟨u, hu⟩ := (projectiveRay_eq_iff P.field.K _ _).mp (Classical.choose_spec h)
    have read := readTable_smul_of_tensor emb G (Classical.choose h) (u : P.field.K) hu
    rw [read, projectiveRay_smul_nonzero ℂ _ ((map_ne_zero emb).mpr u.ne_zero)]

/-- **Whole finite type of the typed actual class** (Lemma 15.6): if the boundary rays of the
palette are finite at every word, the generated maps between two typed words lie on finitely
many projective rays. -/
theorem actualRays_finite (T : ThetaData R emb) (M : ComplexMirror R emb)
    (finite : ∀ {n : ℕ} (w : Fin n → Bool), (ResidueBoundaryGadget.rays R w).Finite)
    (X Y : Word (Letter R)) : (actualRays emb X Y).Finite := by
  apply ((operatorRays_finite emb X Y (finite _)).insert ⊥).subset
  rintro _ ⟨_, ⟨D, rfl⟩, rfl⟩
  obtain ⟨G, c, hD⟩ := exists_read_eq_smul_readTable emb T M D
  dsimp only
  rw [hD]
  by_cases hc : c = 0
  · left
    rw [hc, zero_smul, projectiveRay_zero]
  · right
    exact ⟨G, (projectiveRay_smul_nonzero ℂ c hc _).symm⟩

/-- The serial powers of a generated endomorphism. -/
def powDiagram {X : Word (Letter R)} (D : Diagram (typedAlphabet R emb).Gen X X) :
    ℕ → Diagram (typedAlphabet R emb).Gen X X
  | 0 => D
  | j + 1 => .comp (powDiagram D j) D

/-- The reading of the power diagram is the power of the reading. -/
theorem read_powDiagram {X : Word (Letter R)} (D : Diagram (typedAlphabet R emb).Gen X X) (j : ℕ) :
    (typedAlphabet R emb).read' (powDiagram emb D j) = (typedAlphabet R emb).read' D ^ (j + 1) := by
  induction j with
  | zero => simp [powDiagram]
  | succ j ih =>
    change (typedAlphabet R emb).read' D * (typedAlphabet R emb).read' (powDiagram emb D j) = _
    rw [ih, ← pow_succ']

/-- **The powers rule input** (Section 13): the powers of a generated endomorphism of a typed
word lie on finitely many rays. -/
theorem finitePowerRays_read (T : ThetaData R emb) (M : ComplexMirror R emb)
    (finite : ∀ {n : ℕ} (w : Fin n → Bool), (ResidueBoundaryGadget.rays R w).Finite)
    {X : Word (Letter R)} (D : Diagram (typedAlphabet R emb).Gen X X) :
    SymPlGH.Evaluation.Frames.FinitePowerRays ((typedAlphabet R emb).read' D) := by
  apply (actualRays_finite emb T M finite X X).subset
  rintro _ ⟨j, rfl⟩
  exact ⟨_, ⟨powDiagram emb D j, rfl⟩, by dsimp only; rw [read_powDiagram]⟩

end SymPlGH.Evaluation.Odd.Typed
