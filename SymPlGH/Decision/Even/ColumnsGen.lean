module

public import SymPlGH.Decision.Even.EndReads

/-!
# The interval columns of trees are generated

Section 42 (unitary decompositions of every old letter `X` and every pair of
names are used, and all elementary and initial old maps belong after encoding; the old letters of a piece are
decomposed independently, their names concatenated with the children's interval names in
contour order, and each concatenation compressed by successive `d^*`). If the columns of the
decompositions of the old letters are readings of generated maps (`OldRealization`) and so are the
columns of the decompositions of the name products (`NamesGenerated`), then so are the columns of the
interval decomposition of every tree of pieces (`PieceTree.columnsGenerated`) and of both intervals of
every marked tree (`MTree.columnsGeneratedB`, `MTree.columnsGeneratedA`): the column of a concatenation
is the Kronecker product of the columns followed by a column of `d`, the reading of the composite of
the corresponding generated maps (`columnsGenerated_prod`). The words and enumerations of the intervals
are built along the tree (`PieceTree.bw`, `PieceTree.benc`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal Matrix
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open scoped Kronecker

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {κ Λ : Type} {R : κ → C} {D : Λ → C} {d : MonoidalDagger C} {r : FlatCat d}
variable (h : EvenFlat r R D) (P : LetterPassages κ Λ R D) (E : Decompositions κ Λ R D)
  (hP : P.Unitary d) (hE : E.Isometric d)
  {G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)}

/-- The enumeration of a pair of assignments by the assignments of the tensor product of words. -/
def prodEnc {Ya Yb : Type} {Wa Wb : Word (Λ ⊕ κ)} (ea : Ya ≃ Fin (r.osz (real (gl R D) Wa)))
    (eb : Yb ≃ Fin (r.osz (real (gl R D) Wb))) : Ya × Yb ≃ Fin (r.osz (real (gl R D) (.tensor Wa Wb))) :=
  (ea.prodCongr eb).trans (finProdFinEquiv.trans (finCongr (osz_tensor r _ _).symm))

variable (G) in
/-- The columns of the decompositions of the name products are readings of generated maps. -/
def NamesGenerated : Prop :=
  ∀ i j, ColumnsGenerated r G ((wordNames r h P E hP hE).dec i j) (.tensor (wordOf i) (wordOf j))
    (pairEquiv r i j)

include h in
/-- The matrix of a tensor of maps at a product index is the product of the matrices. -/
theorem matOf_tensor_prodEnc {Wa Wb Xa Xb : Word (Λ ⊕ κ)} (ca : real (gl R D) Xa ⟶ real (gl R D) Wa)
    (cb : real (gl R D) Xb ⟶ real (gl R D) Wb) {Ya Yb : Type} (ea : Ya ≃ Fin (r.osz (real (gl R D) Wa)))
    (eb : Yb ≃ Fin (r.osz (real (gl R D) Wb))) (ya : Ya) (yb : Yb) (p : Fin (r.osz (real (gl R D) Xa)) ×
      Fin (r.osz (real (gl R D) Xb))) :
    matOf r (ca ⊗ₘ cb) (prodEnc ea eb (ya, yb)) (Fin.cast (osz_tensor r _ _).symm (finProdFinEquiv p)) =
      matOf r ca (ea ya) p.1 * matOf r cb (eb yb) p.2 := by
  rw [matOf_tensor r h.fP]
  simp [prodEnc, Matrix.reindex_apply, Matrix.submatrix_apply, kroneckerMap_apply]

/-- **The columns of a concatenation are generated** (Section 42: each concatenation is compressed by
successive `d^*`). -/
theorem columnsGenerated_prod (hN : NamesGenerated h P E hP hE G) {Ya Yb : Type} [Fintype Ya] [DecidableEq Ya]
    [Fintype Yb] [DecidableEq Yb] (Δa : Decomposition (K := ℂ) (NameCol r R D) Ya)
    (Δb : Decomposition (K := ℂ) (NameCol r R D) Yb) {Wa Wb : Word (Λ ⊕ κ)}
    (ea : Ya ≃ Fin (r.osz (real (gl R D) Wa))) (eb : Yb ≃ Fin (r.osz (real (gl R D) Wb)))
    (ha : ColumnsGenerated r G Δa Wa ea) (hb : ColumnsGenerated r G Δb Wb eb) :
    ColumnsGenerated r G (Δa.prod Δb (wordNames r h P E hP hE).dec) (.tensor Wa Wb) (prodEnc ea eb) := by
  rintro ⟨⟨b, c⟩, f⟩
  obtain ⟨ca, hca, va⟩ := ha b
  obtain ⟨cb, hcb, vb⟩ := hb c
  obtain ⟨cd, hcd, vd⟩ := hN (Δa.name b) (Δb.name c) f
  refine ⟨cd ≫ (ca ⊗ₘ cb), Generated.comp hcd (Generated.tensor hca hcb), fun ⟨ya, yb⟩ x => ?_⟩
  refine Eq.trans ?_ (congrFun (congrFun (matOf_comp r cd (ca ⊗ₘ cb)).symm _) x)
  show ∑ p, (Δa.col b ⊗ₖ Δb.col c) (ya, yb) p * ((wordNames r h P E hP hE).dec _ _).col f p x =
    ∑ k, matOf r (ca ⊗ₘ cb) (prodEnc ea eb (ya, yb)) k * matOf r cd k x
  rw [← (pairEquiv r (Λ := Λ) (R := R) (D := D) (Δa.name b) (Δb.name c)).sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [vd p x, kroneckerMap_apply, va, vb]
  congr 1
  exact (matOf_tensor_prodEnc h ca cb ea eb ya yb p).symm

include h in
/-- The realized empty word has size one. -/
theorem osz_empty' : r.osz (real (gl R D) (.empty : Word (Λ ⊕ κ))) = 1 := h.sym .empty

/-- The enumeration of the one assignment of the empty word. -/
def unitEnc (h : EvenFlat r R D) : Unit ≃ Fin (r.osz (real (gl R D) (.empty : Word (Λ ⊕ κ)))) where
  toFun _ := ⟨0, by rw [osz_empty' h]; omega⟩
  invFun _ := ()
  left_inv _ := rfl
  right_inv x := Fin.ext (by have h1 := osz_empty' h; have h2 := x.isLt; show 0 = x.val; omega)

/-- The decomposition of the one-point interval has a generated column. -/
theorem columnsGenerated_unit :
    ColumnsGenerated r G (unitDec (wordNames r h P E hP hE)) .empty (unitEnc h) := by
  intro b
  refine ⟨𝟙 _, Generated.id .empty, fun y x => ?_⟩
  have : Unique (Fin (r.osz (real (gl R D) (.empty : Word (Λ ⊕ κ))))) := (finCongr (osz_empty' h)).unique
  show (1 : ℂ) = matOf r (𝟙 (real (gl R D) (.empty : Word (Λ ⊕ κ)))) (unitEnc h y) x
  rw [matOf_id r h, Subsingleton.elim (unitEnc h y) x]
  exact (Matrix.one_apply_eq (α := ℂ) x).symm

variable {A : PieceAlphabet ℂ (NameCol r R D)}

mutual
/-- The word of the interval of a tree. -/
def PieceTree.bw (wordO : A.Old → Word (Λ ⊕ κ)) : {l : Option A.Kind} → PieceTree A l → Word (Λ ⊕ κ)
  | _, .node _ f => f.bw wordO
/-- The word of the intervals of a fill. -/
def PieceFill.bw (wordO : A.Old → Word (Λ ⊕ κ)) : {s : List (A.Kind ⊕ A.Old)} → PieceFill A s → Word (Λ ⊕ κ)
  | _, .nil => .empty
  | _, .old o rest => .tensor (wordO o) (rest.bw wordO)
  | _, .child t rest => .tensor (t.bw wordO) (rest.bw wordO)
end

mutual
/-- The enumeration of the interval of a tree. -/
def PieceTree.benc (h : EvenFlat r R D) (wordO : A.Old → Word (Λ ⊕ κ))
    (encO : ∀ o, A.OA o ≃ Fin (r.osz (real (gl R D) (wordO o)))) : {l : Option A.Kind} → (t : PieceTree A l) →
    t.Y ≃ Fin (r.osz (real (gl R D) (t.bw wordO)))
  | _, .node _ f => f.benc h wordO encO
/-- The enumeration of the intervals of a fill. -/
def PieceFill.benc (h : EvenFlat r R D) (wordO : A.Old → Word (Λ ⊕ κ))
    (encO : ∀ o, A.OA o ≃ Fin (r.osz (real (gl R D) (wordO o)))) : {s : List (A.Kind ⊕ A.Old)} → (f : PieceFill A s) →
    f.Y ≃ Fin (r.osz (real (gl R D) (f.bw wordO)))
  | _, .nil => unitEnc h
  | _, .old o rest => prodEnc (encO o) (rest.benc h wordO encO)
  | _, .child t rest => prodEnc (t.benc h wordO encO) (rest.benc h wordO encO)
end

variable (wordO : A.Old → Word (Λ ⊕ κ)) (encO : ∀ o, A.OA o ≃ Fin (r.osz (real (gl R D) (wordO o))))
  (hN : NamesGenerated h P E hP hE G) (hO : ∀ o, ColumnsGenerated r G (A.odec o) (wordO o) (encO o))

include hN hO

mutual
/-- **The interval columns of every tree are generated.** -/
theorem PieceTree.columnsGenerated : ∀ {l : Option A.Kind} (t : PieceTree A l),
    ColumnsGenerated r G (t.dec (wordNames r h P E hP hE)) (t.bw wordO) (t.benc h wordO encO)
  | _, .node _ f => PieceFill.columnsGenerated f
/-- The interval columns of every fill are generated. -/
theorem PieceFill.columnsGenerated : ∀ {s : List (A.Kind ⊕ A.Old)} (f : PieceFill A s),
    ColumnsGenerated r G (f.dec (wordNames r h P E hP hE)) (f.bw wordO) (f.benc h wordO encO)
  | _, .nil => columnsGenerated_unit h P E hP hE
  | _, .old o rest => columnsGenerated_prod h P E hP hE hN _ _ _ _ (hO o) (PieceFill.columnsGenerated rest)
  | _, .child t rest => columnsGenerated_prod h P E hP hE hN _ _ _ _ (PieceTree.columnsGenerated t)
      (PieceFill.columnsGenerated rest)
end

section Marked

variable {mk : A.Kind}

omit hN hO

mutual
/-- The word of the interval of a marked tree before the mark. -/
def MTree.bwB (wordO : A.Old → Word (Λ ⊕ κ)) : {l : Option A.Kind} → MTree A mk l → Word (Λ ⊕ κ)
  | _, .node _ f => f.bwB wordO
/-- The word of the interval of a marked fill before the mark. -/
def MFill.bwB (wordO : A.Old → Word (Λ ⊕ κ)) : {s : List (A.Kind ⊕ A.Old)} → MFill A mk s → Word (Λ ⊕ κ)
  | _, .mark _ => .empty
  | _, .old o rest => .tensor (wordO o) (rest.bwB wordO)
  | _, .childU t rest => .tensor (t.bw wordO) (rest.bwB wordO)
  | _, .childM t _ => t.bwB wordO
end

mutual
/-- The word of the interval of a marked tree after the mark. -/
def MTree.bwA (wordO : A.Old → Word (Λ ⊕ κ)) : {l : Option A.Kind} → MTree A mk l → Word (Λ ⊕ κ)
  | _, .node _ f => f.bwA wordO
/-- The word of the interval of a marked fill after the mark. -/
def MFill.bwA (wordO : A.Old → Word (Λ ⊕ κ)) : {s : List (A.Kind ⊕ A.Old)} → MFill A mk s → Word (Λ ⊕ κ)
  | _, .mark rest => rest.bw wordO
  | _, .old _ rest => rest.bwA wordO
  | _, .childU _ rest => rest.bwA wordO
  | _, .childM t rest => .tensor (t.bwA wordO) (rest.bw wordO)
end

mutual
/-- The enumeration of the interval of a marked tree before the mark. -/
def MTree.encB (h : EvenFlat r R D) (wordO : A.Old → Word (Λ ⊕ κ))
    (encO : ∀ o, A.OA o ≃ Fin (r.osz (real (gl R D) (wordO o)))) : {l : Option A.Kind} → (t : MTree A mk l) →
    t.Yb ≃ Fin (r.osz (real (gl R D) (t.bwB wordO)))
  | _, .node _ f => f.encB h wordO encO
/-- The enumeration of the interval of a marked fill before the mark. -/
def MFill.encB (h : EvenFlat r R D) (wordO : A.Old → Word (Λ ⊕ κ))
    (encO : ∀ o, A.OA o ≃ Fin (r.osz (real (gl R D) (wordO o)))) : {s : List (A.Kind ⊕ A.Old)} →
    (f : MFill A mk s) → f.Yb ≃ Fin (r.osz (real (gl R D) (f.bwB wordO)))
  | _, .mark _ => unitEnc h
  | _, .old o rest => prodEnc (encO o) (rest.encB h wordO encO)
  | _, .childU t rest => prodEnc (t.benc h wordO encO) (rest.encB h wordO encO)
  | _, .childM t _ => t.encB h wordO encO
end

mutual
/-- The enumeration of the interval of a marked tree after the mark. -/
def MTree.encA (h : EvenFlat r R D) (wordO : A.Old → Word (Λ ⊕ κ))
    (encO : ∀ o, A.OA o ≃ Fin (r.osz (real (gl R D) (wordO o)))) : {l : Option A.Kind} → (t : MTree A mk l) →
    t.Ya ≃ Fin (r.osz (real (gl R D) (t.bwA wordO)))
  | _, .node _ f => f.encA h wordO encO
/-- The enumeration of the interval of a marked fill after the mark. -/
def MFill.encA (h : EvenFlat r R D) (wordO : A.Old → Word (Λ ⊕ κ))
    (encO : ∀ o, A.OA o ≃ Fin (r.osz (real (gl R D) (wordO o)))) : {s : List (A.Kind ⊕ A.Old)} →
    (f : MFill A mk s) → f.Ya ≃ Fin (r.osz (real (gl R D) (f.bwA wordO)))
  | _, .mark rest => rest.benc h wordO encO
  | _, .old _ rest => rest.encA h wordO encO
  | _, .childU _ rest => rest.encA h wordO encO
  | _, .childM t rest => prodEnc (t.encA h wordO encO) (rest.benc h wordO encO)
end

include hN hO

mutual
/-- **The columns of the interval before the mark are generated.** -/
theorem MTree.columnsGeneratedB : ∀ {l : Option A.Kind} (t : MTree A mk l),
    ColumnsGenerated r G (t.Db (wordNames r h P E hP hE)) (t.bwB wordO) (t.encB h wordO encO)
  | _, .node _ f => MFill.columnsGeneratedB f
/-- The columns of the `B` side of every marked fill are generated. -/
theorem MFill.columnsGeneratedB : ∀ {s : List (A.Kind ⊕ A.Old)} (f : MFill A mk s),
    ColumnsGenerated r G (f.Db (wordNames r h P E hP hE)) (f.bwB wordO) (f.encB h wordO encO)
  | _, .mark _ => columnsGenerated_unit h P E hP hE
  | _, .old o rest => columnsGenerated_prod h P E hP hE hN _ _ _ _ (hO o) (MFill.columnsGeneratedB rest)
  | _, .childU t rest => columnsGenerated_prod h P E hP hE hN _ _ _ _
      (PieceTree.columnsGenerated h P E hP hE wordO encO hN hO t) (MFill.columnsGeneratedB rest)
  | _, .childM t _ => MTree.columnsGeneratedB t
end

mutual
/-- **The columns of the interval after the mark are generated.** -/
theorem MTree.columnsGeneratedA : ∀ {l : Option A.Kind} (t : MTree A mk l),
    ColumnsGenerated r G (t.Da (wordNames r h P E hP hE)) (t.bwA wordO) (t.encA h wordO encO)
  | _, .node _ f => MFill.columnsGeneratedA f
/-- The columns of the `A` side of every marked fill are generated. -/
theorem MFill.columnsGeneratedA : ∀ {s : List (A.Kind ⊕ A.Old)} (f : MFill A mk s),
    ColumnsGenerated r G (f.Da (wordNames r h P E hP hE)) (f.bwA wordO) (f.encA h wordO encO)
  | _, .mark rest => PieceFill.columnsGenerated h P E hP hE wordO encO hN hO rest
  | _, .old _ rest => MFill.columnsGeneratedA rest
  | _, .childU _ rest => MFill.columnsGeneratedA rest
  | _, .childM t rest => columnsGenerated_prod h P E hP hE hN _ _ _ _ (MTree.columnsGeneratedA t)
      (PieceFill.columnsGenerated h P E hP hE wordO encO hN hO rest)
end

end Marked

end SymPlGH.Decision.Even
