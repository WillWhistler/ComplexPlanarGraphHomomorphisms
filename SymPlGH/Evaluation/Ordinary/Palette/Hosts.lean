module

public import SymPlGH.Evaluation.Ordinary.Palette.Tildes
public import SymPlGH.Evaluation.Ordinary.OddChartPlace
public import SymPlGH.Evaluation.Ordinary.ClassStarPlace
public import SymPlGH.Evaluation.Ordinary.ClassLineChargeDual
public import SymPlGH.Evaluation.Ordinary.ClassWeights
public import SymPlGH.Evaluation.Ordinary.OddExtrasHZ
public import SymPlGH.Evaluation.Ordinary.OddStrand

@[expose] public section

attribute [local simp] Function.swap

/-!
# The host maps of the physical palette

Lemmas 17.7, 17.8 and 17.9 and Theorem 17.23. The
host map of a generator of the typed parity palette is its map between even words, of which the
generator is the compression by the charts of the odd strand (`j`, `jᵛ`) and of the code
(`codeIso`). Besides the structural tildes of `Palette/Tildes.lean` they are:

* the oriented cup `A → Xᵛ X`: the left action on `Xᵛ` applied to the pure oriented cup
  (`cupDualM`);
* the even weight of an even residue on `A` (`diagW`) and the odd lines `j W(r)`, `jᵛ W(r)` of an
  odd residue (`lineOdd`, `lineOddDual`): multiples of the placed even weight, odd line and dual
  odd line (`diagW_rep`, `lineOdd_rep`, `lineOddDual_rep`);
* the reader of the grade on `A` with its code leg on the left, the bent code projection
  `x ↦ Σ_t e_t ⊗ P_t x` (`readAM`), and the action of the code on the strand, the adjacent cap
  (`actM`);
* the group-law coupon of the code (`addM`, Lemma 17.8: the fusion table of Lemma 17.15 with its
  middle tag routed through the code passage): COPY of a strand, the two code legs acting on the
  two copies after the second is passed across the first copy by the cabled four-cycle, the COPY
  product, bent to a vector of the pair;
* the reader of the total grade of the pair (`readXM`, Lemma 17.8 `Π_k`): the two grade readers,
  the second code leg passed back across the first strand, and the group-law coupon;
* the cabled passage of a pair past a pair (`crossPairM`).
Every host map is represented in the class library of an ordinary sheet (`*_rep`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.Palette

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Structural
open PlanarHom SymPlGH SymPlGH.Assembly
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

local notation "Ast" => (Word.letter () : Word Unit)
local notation "Pr" => (Word.tensor (Word.letter ()) (Word.letter ()) : Word Unit)

section Generic

variable {n : ℕ} (D : TriangleData n) (φ : Fin n → ℂ)

/-- The oriented cup `A → Xᵛ X` in host coordinates: the left action on `Xᵛ` applied to the pure
oriented cup, `(λ̃ᵛ ⊗ 1) α⁻¹ (1 ⊗ Ω) ρ⁻¹`. -/
def cupDualM : Matrix ((Fin n × Fin n) × (Fin n × Fin n)) (Fin n) ℂ :=
  (leftActDualTilde D φ ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) *
    ((ofEquiv (Equiv.prodAssoc (Fin n) (Fin n × Fin n) (Fin n × Fin n)))ᴴ *
      (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ nestedCupDual (n := n)) *
        (ofEquiv (Equiv.prodUnique (Fin n) Unit))ᴴ))

/-- The dual cup map is the planar dual cup. -/
theorem cupDualM_eq : cupDualM D φ = cupDualPlane D φ := by
  ext ⟨⟨b', a'⟩, ⟨c, d⟩⟩ C
  rw [cupDualPlane_generated]
  simp only [cupDualM, Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    ofEquiv_adj, ofEquiv_apply, Matrix.one_apply, Equiv.prodAssoc_symm_apply,
    Equiv.prodUnique_symm_apply, Prod.mk.injEq, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
    mul_zero, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.univ_unique, Finset.sum_singleton]

/-- The code acting on the strand: the adjacent cap, `vec Z ⊗ x ↦ Z x`. -/
def actM : Matrix (Fin n) ((Fin n × Fin n) × Fin n) ℂ :=
  ofEquiv (Equiv.prodUnique (Fin n) Unit) *
    (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (classDiag (n := n))ᴴ) *
      ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)))

/-- The reordering `((k₁, k₂), ((u₁, u₂), u')) ↦ (k₁, ((k₂, u₁), (u₂, u')))` (flat ports kept). -/
def addEq₁ : ((Fin n × Fin n) × (Fin n × Fin n)) × ((Fin n × Fin n) × Fin n) ≃
    (Fin n × Fin n) × (((Fin n × Fin n) × Fin n) × (Fin n × Fin n)) where
  toFun x := (x.1.1, ((x.1.2, x.2.1.1), (x.2.1.2, x.2.2)))
  invFun y := ((y.1, y.2.1.1), ((y.2.1.2, y.2.2.1), y.2.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The reordering `(k₁, ((u₁, k₂), (u₂, u'))) ↦ (((k₁, u₁), (k₂, u₂)), u')` (flat ports kept). -/
def addEq₂ : (Fin n × Fin n) × ((Fin n × (Fin n × Fin n)) × (Fin n × Fin n)) ≃
    (((Fin n × Fin n) × Fin n) × ((Fin n × Fin n) × Fin n)) × Fin n where
  toFun x := (((x.1, x.2.1.1), (x.2.1.2, x.2.2.1)), x.2.2.2)
  invFun y := (y.1.1.1, ((y.1.1.2, y.1.2.1), (y.1.2.2, y.2)))
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The group-law coupon of the code** (for Lemma 17.16), in host coordinates: the cup `Ω` of a
strand, COPY of its first leg, the second code leg passed across the first copy by the cabled
four-cycle, each code leg acting on its copy, the COPY product. -/
def addM : Matrix (Fin n × Fin n) ((Fin n × Fin n) × (Fin n × Fin n)) ℂ :=
  ((copyMatrix (Fin n))ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
    (((actM (n := n) ⊗ₖ actM (n := n)) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
      (ofEquiv (addEq₂ (n := n)) *
        (((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ
            (pairCrossM D ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ))) *
          (ofEquiv (addEq₁ (n := n)) *
            (((1 : Matrix ((Fin n × Fin n) × (Fin n × Fin n)) ((Fin n × Fin n) × (Fin n × Fin n)) ℂ) ⊗ₖ
                (copyMatrix (Fin n) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) *
              (((1 : Matrix ((Fin n × Fin n) × (Fin n × Fin n)) ((Fin n × Fin n) × (Fin n × Fin n)) ℂ) ⊗ₖ
                  classDiag (n := n)) *
                (ofEquiv (Equiv.prodUnique ((Fin n × Fin n) × (Fin n × Fin n)) Unit))ᴴ))))))

/-- The cabled passage of a pair past a pair, `(k, (a, b)) ↦ ((a, b), k)`. -/
def crossPairM : Matrix ((Fin n × Fin n) × (Fin n × Fin n)) ((Fin n × Fin n) × (Fin n × Fin n)) ℂ :=
  (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n × Fin n)))ᴴ *
    (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ pairCrossM D) *
      (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n × Fin n) (Fin n)) *
        ((pairCrossM D ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
          (ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n) (Fin n)))ᴴ)))

/-- The even weight of residue `r` as a diagonal binary of the strand. -/
def diagW (w : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ := fun y x => if y = x then w x else 0

end Generic

section Code

variable {n : ℕ} (D : TriangleData n) (C : CodeAtoms (Fin n))

/-- **The reader of the grade on `A`, code leg on the left**: the code projection with its second
input bent up, `x ↦ √d Σ_t e_t ⊗ P_t x` with `e_t = vec P_t / √d`. -/
def readAM : Matrix ((Fin n × Fin n) × Fin n) (Fin n) ℂ :=
  (codePK C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
    ((ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)))ᴴ *
      (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ classDiag (n := n)) *
        (ofEquiv (Equiv.prodUnique (Fin n) Unit))ᴴ))

/-- The reordering `((k₁, a'), (k₂, b')) ↦ (k₁, ((a', k₂), b'))` (flat ports kept). -/
def readEq₁ : ((Fin n × Fin n) × Fin n) × ((Fin n × Fin n) × Fin n) ≃
    (Fin n × Fin n) × ((Fin n × (Fin n × Fin n)) × Fin n) where
  toFun x := (x.1.1, ((x.1.2, x.2.1), x.2.2))
  invFun y := ((y.1, y.2.1.1), (y.2.1.2, y.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The reordering `(k₁, ((k₂, a'), b')) ↦ ((k₁, k₂), (a', b'))` (flat ports kept). -/
def readEq₂ : (Fin n × Fin n) × (((Fin n × Fin n) × Fin n) × Fin n) ≃
    ((Fin n × Fin n) × (Fin n × Fin n)) × (Fin n × Fin n) where
  toFun x := ((x.1, x.2.1.1), (x.2.1.2, x.2.2))
  invFun y := (y.1.1, ((y.1.2, y.2.1), y.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The reader of the total grade of the pair** (for Lemma 17.16): the grade readers on both strands,
the second code leg passed back across the first strand, and the group-law coupon. -/
def readXM : Matrix ((Fin n × Fin n) × (Fin n × Fin n)) (Fin n × Fin n) ℂ :=
  (addM D ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) *
    (ofEquiv (readEq₂ (n := n)) *
      (((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ
          ((pairCrossM D)ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) *
        (ofEquiv (readEq₁ (n := n)) * (readAM C ⊗ₖ readAM C))))

end Code

/-! ## Representation in the class library -/

section Rep

variable {n : ℕ} {D : TriangleData n} {Lib : OrderedTensorLibrary (Fin n) ℂ} (ok : StructOK D Lib)
include ok

/-- The action map of the host is represented in the library. -/
theorem actM_rep : LibRep Lib (X := .tensor Pr Ast) (Y := Ast) (actM (n := n)) :=
  ((LibRep.assoc Ast Ast Ast).comp ((LibRep.one Ast).kron (classDiag_rep ok).adj)).comp
    (LibRep.unitR Ast)

/-- The addition map of the host is a multiple of a library reading. -/
theorem addM_rep : LibRep Lib (X := .tensor Pr Pr) (Y := Pr) (addM D) := by
  have e₁ : LibRep Lib (X := .tensor (.tensor Pr Pr) (.tensor Pr Ast))
      (Y := .tensor Pr (.tensor (.tensor Pr Ast) Pr)) (ofEquiv (addEq₁ (n := n))) :=
    LibRep.ofEquiv_flat ok.toLibOK _ rfl fun x => by
      funext i; fin_cases i <;> rfl
  have e₂ : LibRep Lib (X := .tensor Pr (.tensor (.tensor Ast Pr) Pr))
      (Y := .tensor (.tensor (.tensor Pr Ast) (.tensor Pr Ast)) Ast) (ofEquiv (addEq₂ (n := n))) :=
    LibRep.ofEquiv_flat ok.toLibOK _ rfl fun x => by
      funext i; fin_cases i <;> rfl
  exact (((((((LibRep.unitR (.tensor Pr Pr)).adj.comp
    ((LibRep.one (.tensor Pr Pr)).kron (classDiag_rep ok))).comp
    ((LibRep.one (.tensor Pr Pr)).kron ((copy_rep ok).kron (LibRep.one Ast)))).comp e₁).comp
    ((LibRep.one Pr).kron ((pairCrossM_rep ok).kron (LibRep.one Pr)))).comp e₂).comp
    (((actM_rep ok).kron (actM_rep ok)).kron (LibRep.one Ast))).comp
    ((copy_rep ok).adj.kron (LibRep.one Ast))

/-- The pair crossing map of the host is a multiple of a library reading. -/
theorem crossPairM_rep : LibRep Lib (X := .tensor Pr Pr) (Y := .tensor Pr Pr) (crossPairM D) :=
  (((((LibRep.assoc Pr Ast Ast).adj.comp ((pairCrossM_rep ok).kron (LibRep.one Ast))).comp
    (LibRep.assoc Ast Pr Ast)).comp ((LibRep.one Ast).kron (pairCrossM_rep ok))).comp
    (LibRep.assoc Ast Ast Pr).adj)

/-- If the line map is represented in the library, so is the dual cup map. -/
theorem cupDualM_rep {φ : Fin n → ℂ}
    (hL : LibRep Lib (X := .tensor Ast Pr) (Y := Pr) (leftActDualTilde D φ)) :
    LibRep Lib (X := Ast) (Y := .tensor Pr Pr) (cupDualM D φ) :=
  ((((LibRep.unitR Ast).adj.comp ((LibRep.one Ast).kron (nestedCupDual_rep ok))).comp
    (LibRep.assoc Ast Pr Pr).adj).comp (hL.kron (LibRep.one Pr)))

/-- If the code projection is represented in the library, so is the atom reader. -/
theorem readAM_rep {C : CodeAtoms (Fin n)}
    (hP : LibRep Lib (X := Pr) (Y := Pr) (codePK C)) :
    LibRep Lib (X := Ast) (Y := .tensor Pr Ast) (readAM C) :=
  ((((LibRep.unitR Ast).adj.comp ((LibRep.one Ast).kron (classDiag_rep ok))).comp
    (LibRep.assoc Ast Ast Ast).adj).comp (hP.kron (LibRep.one Ast)))

/-- If the code projection is represented in the library, so is the cross reader. -/
theorem readXM_rep {C : CodeAtoms (Fin n)}
    (hP : LibRep Lib (X := Pr) (Y := Pr) (codePK C)) :
    LibRep Lib (X := Pr) (Y := .tensor Pr Pr) (readXM D C) := by
  have e₁ : LibRep Lib (X := .tensor (.tensor Pr Ast) (.tensor Pr Ast))
      (Y := .tensor Pr (.tensor (.tensor Ast Pr) Ast)) (ofEquiv (readEq₁ (n := n))) :=
    LibRep.ofEquiv_flat ok.toLibOK _ rfl fun x => by
      funext i; fin_cases i <;> rfl
  have e₂ : LibRep Lib (X := .tensor Pr (.tensor (.tensor Pr Ast) Ast))
      (Y := .tensor (.tensor Pr Pr) (.tensor Ast Ast)) (ofEquiv (readEq₂ (n := n))) :=
    LibRep.ofEquiv_flat ok.toLibOK _ rfl fun x => by
      funext i; fin_cases i <;> rfl
  exact (((((readAM_rep ok hP).kron (readAM_rep ok hP)).comp e₁).comp
    ((LibRep.one Pr).kron ((pairCrossM_rep ok).adj.kron (LibRep.one Ast)))).comp e₂).comp
    ((addM_rep ok).kron (LibRep.one Pr))

end Rep

end SymPlGH.Evaluation.Ordinary.Palette
