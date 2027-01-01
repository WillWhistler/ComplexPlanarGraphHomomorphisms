module

public import SymPlGH.Problem.Ordinary.OrdinaryRectangularParallel
public import SymPlGH.Problem.Ordinary.OrdinaryRectangularTurn

/-!
# Scaled ordinary placements on ordered cuts

Each table retains an actual graph in the original edge palette.
Series, parallel and arity transport track the exact multiplier
of the chosen complex matrix read.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open scoped Matrix Classical Kronecker

variable {C K : Type} [Fintype C] [Field K] {a b c d : ℕ}

/-- A physical table over the source field, with its nonzero
normalization in the chosen complex coordinates. -/
structure PlacedRectangular (L : OrderedTensorLibrary C K) (embed : K →+* ℂ)
    (M : Matrix (Fin b → C) (Fin a → C) ℂ) where
  table : Matrix (Fin b → C) (Fin a → C) K
  actual : L.Rectangular table
  scale : ℂ
  nonzero : scale ≠ 0
  read : table.map embed = scale • M

namespace PlacedRectangular

variable {L : OrderedTensorLibrary C K} {embed : K →+* ℂ}
  {A : Matrix (Fin b → C) (Fin a → C) ℂ}

/-- Change the normalized matrix read by an exact identity,
keeping the actual table and its scalar. -/
def congr {B : Matrix (Fin b → C) (Fin a → C) ℂ}
    (F : PlacedRectangular L embed A) (same : A = B) :
    PlacedRectangular L embed B :=
  ⟨F.table, F.actual, F.scale, F.nonzero, F.read.trans (congrArg (F.scale • ·) same)⟩

/-- The ordered sewing sums exactly over the shared physical slots. -/
def series {B : Matrix (Fin c → C) (Fin b → C) ℂ}
    (F : PlacedRectangular L embed A) (G : PlacedRectangular L embed B) :
    PlacedRectangular L embed (B * A) where
  table := G.table * F.table
  actual := L.series F.actual G.actual
  scale := G.scale * F.scale
  nonzero := mul_ne_zero G.nonzero F.nonzero
  read := by
    rw [Matrix.map_mul, G.read, F.read, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-- Parallel placement concatenates the original input and output slots. -/
def parallel {B : Matrix (Fin d → C) (Fin c → C) ℂ}
    (F : PlacedRectangular L embed A) (G : PlacedRectangular L embed B) :
    PlacedRectangular L embed
      ((A ⊗ₖ B).submatrix (Fin.appendEquiv b d).symm (Fin.appendEquiv a c).symm) where
  table := (F.table ⊗ₖ G.table).submatrix (Fin.appendEquiv b d).symm (Fin.appendEquiv a c).symm
  actual := L.parallel F.actual G.actual
  scale := F.scale * G.scale
  nonzero := mul_ne_zero F.nonzero G.nonzero
  read := by
    ext y x
    let r := (Fin.appendEquiv b d).symm y
    let s := (Fin.appendEquiv a c).symm x
    have left := congrArg (fun M : Matrix (Fin b → C) (Fin a → C) ℂ => M r.1 s.1) F.read
    have right := congrArg (fun M : Matrix (Fin d → C) (Fin c → C) ℂ => M r.2 s.2) G.read
    change embed (F.table r.1 s.1) = F.scale * A r.1 s.1 at left
    change embed (G.table r.2 s.2) = G.scale * B r.2 s.2 at right
    change embed (F.table r.1 s.1 * G.table r.2 s.2) =
      (F.scale * G.scale) * (A r.1 s.1 * B r.2 s.2)
    rw [map_mul, left, right]
    ring

/-- Retype equal cut lengths while keeping every numbered position. -/
def castArity {a' b' : ℕ} (F : PlacedRectangular L embed A)
    (input : a = a') (output : b = b') :
    PlacedRectangular L embed
      (A.submatrix (fun y : Fin b' → C => y ∘ Fin.cast output)
        (fun x : Fin a' → C => x ∘ Fin.cast input)) := by
  subst a'
  subst b'
  have same : A.submatrix (fun y : Fin b → C => y ∘ Fin.cast rfl)
      (fun x : Fin a → C => x ∘ Fin.cast rfl) = A := by
    ext y x
    rfl
  exact same.symm ▸ F

/-- Bend the ordinary ordered rectangle by interchanging its two cuts. -/
def transpose (F : PlacedRectangular L embed A) :
    PlacedRectangular L embed Aᵀ where
  table := F.tableᵀ
  actual := L.transpose F.actual
  scale := F.scale
  nonzero := F.nonzero
  read := by
    ext x y
    exact congrArg (fun M : Matrix (Fin b → C) (Fin a → C) ℂ => M y x) F.read

end PlacedRectangular

/-- The ordinary unweighted specialization keeps its original table
and multiplier. -/
abbrev OrdinaryScaledPlacement (tables : Set (Matrix C C K)) (embed : K →+* ℂ)
    (M : Matrix (Fin b → C) (Fin a → C) ℂ) :=
  PlacedRectangular (OrderedTensorLibrary.ordinary tables) embed M

namespace OrdinaryScaledPlacement

variable {tables : Set (Matrix C C K)} {embed : K →+* ℂ}
  {A : Matrix (Fin b → C) (Fin a → C) ℂ}

/-- An ordinary scaled placement transported along an equality of matrices. -/
def congr {B : Matrix (Fin b → C) (Fin a → C) ℂ}
    (F : OrdinaryScaledPlacement tables embed A) (same : A = B) :
    OrdinaryScaledPlacement tables embed B := PlacedRectangular.congr F same

/-- The series composition of ordinary scaled placements, placing the product matrix. -/
def series {B : Matrix (Fin c → C) (Fin b → C) ℂ}
    (F : OrdinaryScaledPlacement tables embed A) (G : OrdinaryScaledPlacement tables embed B) :
    OrdinaryScaledPlacement tables embed (B * A) := PlacedRectangular.series F G

/-- The parallel composition of ordinary scaled placements, placing the Kronecker product. -/
def parallel {B : Matrix (Fin d → C) (Fin c → C) ℂ}
    (F : OrdinaryScaledPlacement tables embed A) (G : OrdinaryScaledPlacement tables embed B) :
    OrdinaryScaledPlacement tables embed
      ((A ⊗ₖ B).submatrix (Fin.appendEquiv b d).symm (Fin.appendEquiv a c).symm) :=
  PlacedRectangular.parallel F G

/-- An ordinary scaled placement transported along equalities of its input and output arities. -/
def castArity {a' b' : ℕ} (F : OrdinaryScaledPlacement tables embed A)
    (input : a = a') (output : b = b') :
    OrdinaryScaledPlacement tables embed
      (A.submatrix (fun y : Fin b' → C => y ∘ Fin.cast output)
        (fun x : Fin a' → C => x ∘ Fin.cast input)) :=
  PlacedRectangular.castArity F input output

/-- The transpose of an ordinary scaled placement. -/
def transpose (F : OrdinaryScaledPlacement tables embed A) :
    OrdinaryScaledPlacement tables embed Aᵀ := PlacedRectangular.transpose F

variable {M : Matrix C C K}

/-- Conjugation is realized projectively by positive source-edge
bundles. The scaling retains the literal original edge count. -/
theorem exists_adjoint_hadamard (F : OrdinaryScaledPlacement {M} embed A)
    (m : ℂ) (live : m ≠ 0) (H : Matrix C C ℂ) {period : ℕ} (large : 2 ≤ period)
    (block : ∀ i j, embed (M i j) = m * H i j) (torsion : ∀ i j, H i j ^ period = 1) :
    ∃ (G : OrdinaryScaledPlacement {M} embed Aᴴ) (edges : ℕ),
      G.scale = (m^(period-1) / star m)^edges * star F.scale := by
  have source : IsOrdinaryRectangularValue {M} F.table := F.actual
  obtain ⟨T, actual, edges, h⟩ :=
    source.exists_adjoint_hadamard embed m live H large block torsion
  let factor := (m^(period-1) / star m)^edges
  have factorLive : factor ≠ 0 := pow_ne_zero _ (div_ne_zero (pow_ne_zero _ live) (star_ne_zero.mpr live))
  refine ⟨⟨T, actual, factor * star F.scale, mul_ne_zero factorLive (star_ne_zero.mpr F.nonzero), ?_⟩,
    edges, rfl⟩
  rw [h, F.read, Matrix.conjTranspose_smul, smul_smul]

end OrdinaryScaledPlacement

end SymPlGH
