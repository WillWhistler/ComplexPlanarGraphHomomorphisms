module

public import SymPlGH.Evaluation.Ordinary.Palette.LibRep
public import SymPlGH.Evaluation.Ordinary.OddReads
public import SymPlGH.Evaluation.Structural.CodeMul

@[expose] public section

attribute [local simp] Function.swap

/-!
# The structural tildes of the parity palette are represented

Theorem 17.5 and Lemmas 17.7 and 17.9. In an ordered
tensor library holding the wire, the unit, COPY and the four-cycle of a normalized core and closed
under conjugation (`StructOK`), every structural map of the odd strand is a multiple of the reading
of a diagram of the library alphabet: COPY, its unit and the four-cycle (`copy_rep`, `unit_rep`,
`four_rep`), the class cup (`classDiag_rep`), COPY on the class strand of `Xᵛ`
(`splitDualTilde_rep`), the nested cups and caps (`cupTilde_rep`, `capTilde_rep`,
`capDualTilde_rep`, `nestedCupDual_rep`), the host product and the host state `R* Ω_A`
(`hostMul_rep`, `hostUnitCol_rep`), the edge on both orientations (`edgeTilde_rep`,
`edgeDualTilde_rep`), the cabled four-cycle of the pair past the strand (`pairCrossM_rep`) and the
matrix product of the pair (`matProd_rep`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.Palette

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Frames PlanarHom SymPlGH
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

local notation "Ast" => (Word.letter () : Word Unit)
local notation "Pr" => (Word.tensor (Word.letter ()) (Word.letter ()) : Word Unit)

variable {n : ℕ} (D : TriangleData n) (Lib : OrderedTensorLibrary (Fin n) ℂ)

/-- The library holds the wire, the unit, COPY and the four-cycle of `D`, and is closed under
conjugation. -/
structure StructOK : Prop extends LibOK Lib where
  copy : (fun y : Fin 3 → Fin n => if y 1 = y 0 ∧ y 2 = y 0 then (1 : ℂ) else 0) ∈ Lib.values 3
  four : (fun y : Fin 4 → Fin n => D.H (y 2) (y 3) * D.H (y 1) (y 0) *
    star (D.H (y 2) (y 1)) * star (D.H (y 3) (y 0))) ∈ Lib.values 4

variable {D Lib} (ok : StructOK D Lib)
include ok

/-- The copy map is represented in the library. -/
theorem copy_rep : LibRep Lib (X := Ast) (Y := Pr) (copyMatrix (Fin n)) :=
  LibRep.gen ⟨copyPlace D ok.copy⟩

/-- The unit is represented in the library. -/
theorem unit_rep : LibRep Lib (X := .empty) (Y := Ast) (unitMatrix (n := n)) :=
  LibRep.gen ⟨unitStructPlace D ok.unit⟩

/-- The four-cycle is represented in the library. -/
theorem four_rep : LibRep Lib (X := Pr) (Y := Pr) (fourCycle D) :=
  LibRep.gen ⟨fourPlace D ok.pos ok.four⟩

/-- The class diagonal is represented in the library. -/
theorem classDiag_rep : LibRep Lib (X := .empty) (Y := Pr) (classDiag (n := n)) := by
  have e : classDiag (n := n) = copyMatrix (Fin n) * unitMatrix (n := n) := by
    ext p u
    read_simp [classDiag]
    split_ifs <;> simp_all
  rw [e]; exact (unit_rep ok).comp (copy_rep ok)

/-- The dual split tilde is represented in the library. -/
theorem splitDualTilde_rep :
    LibRep Lib (X := Pr) (Y := .tensor Pr Ast) (splitDualTilde (n := n)) := by
  have e : splitDualTilde (n := n) = (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)))ᴴ *
      ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ copyMatrix (Fin n)) := by
    ext ⟨⟨b', c'⟩, e⟩ ⟨b, c⟩
    read_simp [splitDualTilde, ofEquiv_adj]
  rw [e]; exact ((LibRep.one Ast).kron (copy_rep ok)).comp (LibRep.assoc Ast Ast Ast).adj

/-- The cap tilde is represented in the library. -/
theorem capTilde_rep :
    LibRep Lib (X := .tensor Pr Pr) (Y := .empty) (capTilde (n := n)) := by
  have e : capTilde (n := n) = (classDiag (n := n))ᴴ *
      (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ ofEquiv (Equiv.uniqueProd (Fin n) Unit)) *
        (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ ((classDiag (n := n))ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) *
          (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)))ᴴ) *
            ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n × Fin n))))) := by
    ext u ⟨⟨a, b⟩, ⟨b', c⟩⟩
    read_simp [capTilde, classDiag, ofEquiv_adj, Equiv.coe_uniqueProd]
    split_ifs <;> simp_all
  rw [e]
  have cap := (classDiag_rep ok).adj
  exact ((((LibRep.assoc Ast Ast Pr).comp ((LibRep.one Ast).kron (LibRep.assoc Ast Ast Ast).adj)).comp
    ((LibRep.one Ast).kron (cap.kron (LibRep.one Ast)))).comp
    ((LibRep.one Ast).kron (LibRep.unitL Ast))).comp cap

/-- The dual cap tilde is represented in the library. -/
theorem capDualTilde_rep :
    LibRep Lib (X := .tensor Pr Pr) (Y := .empty) (capDualTilde (n := n)) := by
  rw [capDualTilde_eq]; exact capTilde_rep ok

/-- The nested dual cup is represented in the library. -/
theorem nestedCupDual_rep :
    LibRep Lib (X := .empty) (Y := .tensor Pr Pr) (nestedCupDual (n := n)) := by
  have e : nestedCupDual (n := n) = (capDualTilde (n := n))ᴴ := by
    ext ⟨⟨a, b⟩, ⟨b', c⟩⟩ u
    simp only [nestedCupDual, capDualTilde, Matrix.conjTranspose_apply]
    split_ifs <;> simp
  rw [e]; exact (capDualTilde_rep ok).adj

/-- The cup tilde is represented in the library. -/
theorem cupTilde_rep :
    LibRep Lib (X := Ast) (Y := .tensor Pr Pr) (cupTilde (n := n)) := by
  have e : cupTilde (n := n) = (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n × Fin n)))ᴴ *
      (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n))) *
        (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (classDiag (n := n) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) *
          (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (ofEquiv (Equiv.uniqueProd (Fin n) Unit))ᴴ) *
            copyMatrix (Fin n)))) := by
    ext ⟨⟨a, b⟩, ⟨b', c⟩⟩ C
    read_simp [cupTilde, classDiag, ofEquiv_adj, Equiv.coe_uniqueProd]
    have hU : ((Equiv.uniqueProd (Fin n) Unit).symm C).2 = C := rfl
    simp only [hU]
    split_ifs <;> simp_all
  rw [e]
  exact ((((copy_rep ok).comp ((LibRep.one Ast).kron (LibRep.unitL Ast).adj)).comp
    ((LibRep.one Ast).kron ((classDiag_rep ok).kron (LibRep.one Ast)))).comp
    ((LibRep.one Ast).kron (LibRep.assoc Ast Ast Ast))).comp (LibRep.assoc Ast Ast Pr).adj

/-- The host multiplication is represented in the library. -/
theorem hostMul_rep :
    LibRep Lib (X := .tensor Pr Pr) (Y := Pr) (hostMul D) := by
  have e : hostMul D = ((copyMatrix (Fin n))ᴴ ⊗ₖ (copyMatrix (Fin n))ᴴ) *
      ((ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n × Fin n)))ᴴ *
        (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n))) *
          (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ ((fourCycle D)ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) *
            (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)))ᴴ) *
              ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n × Fin n)))))) := by
    ext ⟨o₁, o₂⟩ ⟨⟨p, q⟩, ⟨a, b⟩⟩
    read_simp [hostMul, ofEquiv_adj]
    split_ifs <;> simp_all
  rw [e]
  exact (((((LibRep.assoc Ast Ast Pr).comp ((LibRep.one Ast).kron (LibRep.assoc Ast Ast Ast).adj)).comp
    ((LibRep.one Ast).kron ((four_rep ok).adj.kron (LibRep.one Ast)))).comp
    ((LibRep.one Ast).kron (LibRep.assoc Ast Ast Ast))).comp (LibRep.assoc Ast Ast Pr).adj).comp
    ((copy_rep ok).adj.kron (copy_rep ok).adj)

/-- The host unit column is represented in the library. -/
theorem hostUnitCol_rep :
    LibRep Lib (X := .empty) (Y := Pr) (hostUnitCol D) := by
  have e : hostUnitCol D = (fourCycle D)ᴴ * classDiag (n := n) := by
    ext x u
    read_simp [hostUnitCol, hostUnitState, classDiag]
  rw [e]; exact (classDiag_rep ok).comp (four_rep ok).adj

/-- The edge tilde is represented in the library. -/
theorem edgeTilde_rep :
    LibRep Lib (X := Pr) (Y := Pr) (edgeTilde D) := by
  have e : edgeTilde D = D.scale • (hostMul D * ((hostUnitCol D ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) *
      (ofEquiv (Equiv.uniqueProd (Fin n × Fin n) Unit))ᴴ)) := by
    rw [edgeTilde_eq_hostMul]
    ext ⟨o₁, o₂⟩ ⟨a, b⟩
    have hU : ∀ x : Fin n × Fin n, ((Equiv.uniqueProd (Fin n × Fin n) Unit).symm x).2 = x := fun _ => rfl
    read_simp [hostUnitCol, ofEquiv_adj, Matrix.smul_apply, smul_eq_mul, hU]
  rw [e]
  exact (((LibRep.unitL Pr).adj.comp ((hostUnitCol_rep ok).kron (LibRep.one Pr))).comp
    (hostMul_rep ok)).smul _

/-- The dual edge tilde is represented in the library. -/
theorem edgeDualTilde_rep :
    LibRep Lib (X := Pr) (Y := Pr) (edgeDualTilde D) := by
  have e : edgeDualTilde D = ofEquiv (Equiv.uniqueProd (Fin n × Fin n) Unit) *
      ((capTilde (n := n) ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) *
        ((ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n × Fin n) (Fin n × Fin n)))ᴴ *
          (((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ
              (edgeTilde D ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ))) *
            (((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ nestedCupDual (n := n)) *
              (ofEquiv (Equiv.prodUnique (Fin n × Fin n) Unit))ᴴ)))) := by
    ext ⟨o₁, o₂⟩ ⟨a, b⟩
    have hU : ∀ x : Fin n × Fin n, ((Equiv.prodUnique (Fin n × Fin n) Unit).symm x).1 = x := fun _ => rfl
    read_simp [edgeDualTilde, capTilde, nestedCupDual, ofEquiv_adj, Equiv.coe_uniqueProd, hU]
  rw [e]
  exact (((((LibRep.unitR Pr).adj.comp ((LibRep.one Pr).kron (nestedCupDual_rep ok))).comp
    ((LibRep.one Pr).kron ((edgeTilde_rep ok).kron (LibRep.one Pr)))).comp
    (LibRep.assoc Pr Pr Pr).adj).comp ((capTilde_rep ok).kron (LibRep.one Pr))).comp
    (LibRep.unitL Pr)

omit ok in
/-- The cabled four-cycle of the pair past the strand, `c_(C,V)` Lemma 17.3:
`((b₁, b₂), y₀) ↦ (y, (a₁, a₂))` with weight `Σ_{y''} R((y, a₁), (b₁, y'')) R((y'', a₂), (b₂, y₀))`. -/
def pairCrossM (D : TriangleData n) : Matrix (Fin n × (Fin n × Fin n)) ((Fin n × Fin n) × Fin n) ℂ :=
  fun o p => ∑ y'', fourCycle D (o.1, o.2.1) (p.1.1, y'') * fourCycle D (y'', o.2.2) (p.1.2, p.2)

/-- The pair crossing is represented in the library. -/
theorem pairCrossM_rep :
    LibRep Lib (X := .tensor Pr Ast) (Y := .tensor Ast Pr) (pairCrossM D) := by
  have e : pairCrossM D = ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)) *
      ((fourCycle D ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
        ((ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)))ᴴ *
          (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ fourCycle D) *
            ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n))))) := by
    ext ⟨y, a₁, a₂⟩ ⟨⟨b₁, b₂⟩, y₀⟩
    read_simp [pairCrossM, ofEquiv_adj]
  rw [e]
  exact ((((LibRep.assoc Ast Ast Ast).comp ((LibRep.one Ast).kron (four_rep ok))).comp
    (LibRep.assoc Ast Ast Ast).adj).comp ((four_rep ok).kron (LibRep.one Ast))).comp
    (LibRep.assoc Ast Ast Ast)

/-- The matrix product on the pair is represented in the library. -/
theorem matProd_rep :
    LibRep Lib (X := .tensor Pr Pr) (Y := Pr)
      (SymPlGH.Evaluation.Structural.matProd (n := n)) := by
  have e : (SymPlGH.Evaluation.Structural.matProd (n := n)) =
      ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ ofEquiv (Equiv.uniqueProd (Fin n) Unit)) *
        (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ ((classDiag (n := n))ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) *
          (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)))ᴴ) *
            ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n × Fin n)))) := by
    ext ⟨x, y⟩ ⟨⟨x₁, y₁⟩, x₂, y₂⟩
    read_simp [SymPlGH.Evaluation.Structural.matProd, classDiag, ofEquiv_adj, Equiv.coe_uniqueProd]
    split_ifs <;> simp_all
  rw [e]
  exact (((LibRep.assoc Ast Ast Pr).comp ((LibRep.one Ast).kron (LibRep.assoc Ast Ast Ast).adj)).comp
    ((LibRep.one Ast).kron ((classDiag_rep ok).adj.kron (LibRep.one Ast)))).comp
    ((LibRep.one Ast).kron (LibRep.unitL Ast))

end SymPlGH.Evaluation.Ordinary.Palette
