module

public import SymPlGH.Problem.Native.NativeCodeDiagramPlacement
public import SymPlGH.Problem.Native.NativeCodePairInclusions
public import SymPlGH.Core.OrderedCodePassageSquares

/-!
# The code chart of each original one-site class strand

Each tensor power keeps the original singleton physical port
in the same order. The two- and one-slot numbered tables
are the ones used by the literal class generators.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted

open SymPlGH CopyPartition Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix Kronecker

variable {l r : ℕ} {I : Type}
local notation "Colour" => Fin l ⊕ Fin r

def siteAssignments (n : ℕ) : (Fin (1*n) → Colour) ≃ (Fin n → Fin 1 → Colour) :=
  (Equiv.arrowCongr (finCongr (Nat.one_mul n)) (Equiv.refl Colour)).trans
    (Equiv.piCongrRight (fun _ => (Equiv.funUnique (Fin 1) Colour).symm))

private theorem siteAssignments_at (n : ℕ) (x : Fin (1*n) → Colour) (i : Fin n) (j : Fin 1) :
    siteAssignments n x i j = x (Fin.cast (Nat.one_mul n).symm i) := rfl

/-- Tensor powers of the original one-site inclusion. -/
def codeSiteInclusion (J : Matrix (Fin 1 → Colour) I ℂ) (n : ℕ) :
    Matrix (Fin (1*n) → Colour) (CodeWordIndex I n) ℂ :=
  Matrix.of fun x a => ∏ i, J (siteAssignments n x i) (a i)

variable [DecidableEq I]

/-- Tensoring the class chart preserves its occupied isometry. -/
theorem codeSiteInclusion_isometric (J : Matrix (Fin 1 → Colour) I ℂ) [Fintype I]
    (iso : Jᴴ*J=1) (n : ℕ) : (codeSiteInclusion J n)ᴴ * codeSiteInclusion J n = 1 := by
  ext a b
  calc
    _ = ∑ x : Fin n → Fin 1 → Colour, ∏ i, star (J (x i) (a i)) * J (x i) (b i) := by
      rw [Matrix.mul_apply]
      apply Fintype.sum_equiv (siteAssignments n) _ _
      intro x
      simp only [Matrix.conjTranspose_apply,codeSiteInclusion,Matrix.of_apply,star_prod,Finset.prod_mul_distrib]
    _ = ∏ i, (Jᴴ*J) (a i) (b i) :=
      (Fintype.prod_sum (fun (i : Fin n) (u : Fin 1 → Colour) => star (J u (a i)) * J u (b i))).symm
    _ = _ := by
      rw [iso]
      by_cases same : a = b
      · subst b; simp
      · obtain ⟨i,diff⟩ : ∃ i, a i ≠ b i := by
          by_contra! no
          exact same (funext no)
        rw [Matrix.one_apply_ne same]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne diff)

omit [DecidableEq I] in
/-- The two words concatenate in the original ordered physical
and code coordinates. -/
theorem codeSiteInclusion_concatenate (J : Matrix (Fin 1 → Colour) I ℂ) (a b : ℕ) :
    concatenateInclusions (width := 1) (codeSiteInclusion J a) (codeSiteInclusion J b) =
      codeSiteInclusion J (a+b) := by
  ext x v
  let p := (Fin.appendEquiv (1*a) (1*b)).symm (x ∘ Fin.cast (Nat.mul_add 1 a b).symm)
  let q := (Fin.appendEquiv a b).symm v
  have physical : Fin.append p.1 p.2 = x ∘ Fin.cast (Nat.mul_add 1 a b).symm :=
    (Fin.appendEquiv (1*a) (1*b)).apply_symm_apply _
  have logical : Fin.append q.1 q.2 = v := (Fin.appendEquiv a b).apply_symm_apply _
  change (∏ i, J (siteAssignments a p.1 i) (q.1 i)) * (∏ i, J (siteAssignments b p.2 i) (q.2 i)) =
    ∏ i, J (siteAssignments (a+b) x i) (v i)
  rw [Fin.prod_univ_add]
  refine congrArg₂ (· * ·) ?_ ?_
  · apply Finset.prod_congr rfl
    intro i _
    refine congrArg₂ (fun row col => J row col) ?_ ?_
    · funext j
      have h := congrFun physical (Fin.castAdd (1*b) (Fin.cast (Nat.one_mul a).symm i))
      rw [Fin.append_left,Function.comp_apply] at h
      rw [siteAssignments_at,siteAssignments_at,h]
      congr 1
    · exact (Fin.append_left q.1 q.2 i).symm.trans (congrFun logical (Fin.castAdd b i))
  · apply Finset.prod_congr rfl
    intro i _
    refine congrArg₂ (fun row col => J row col) ?_ ?_
    · funext j
      have h := congrFun physical (Fin.natAdd (1*a) (Fin.cast (Nat.one_mul b).symm i))
      rw [Fin.append_right,Function.comp_apply] at h
      rw [siteAssignments_at,siteAssignments_at,h]
      congr 1
      apply Fin.ext
      simp only [Fin.val_cast,Fin.val_natAdd,Nat.one_mul]
    · exact (Fin.append_right q.1 q.2 i).symm.trans (congrFun logical (Fin.natAdd a i))

omit [DecidableEq I] in
/-- The code site inclusion at one site is the chart restricted to the one-site code index. -/
theorem codeSiteInclusion_one (J : Matrix (Fin 1 → Colour) I ℂ) :
    codeSiteInclusion J 1 = J.submatrix id (oneCodeIndex I) := by
  ext x v
  change (∏ i : Fin 1, J (siteAssignments 1 x i) (v i)) = J x (v 0)
  rw [Fin.prod_univ_one]
  have row : siteAssignments 1 x 0 = x := by
    funext j
    fin_cases j
    rfl
  rw [row]

omit [DecidableEq I] in
/-- The code site inclusion at two sites is the ordered product chart restricted to the two-site
    code index. -/
theorem codeSiteInclusion_two (J : Matrix (Fin 1 → Colour) I ℂ) :
    codeSiteInclusion J 2 = (orderedProductChart J J).submatrix id (twoCodeIndex I) := by
  rw [← codeSiteInclusion_concatenate J 1 1,codeSiteInclusion_one]
  rfl

namespace NativeCodeDiagramPlacement

variable {P : Presentation l r} {R : ResiduePalette P} {side : Bool} {emb : P.field.K →+* ℂ}
  [Fintype I] {S : CodeDiagramSeed I}

def codeSiteEmpty (J : Matrix (Fin 1 → Colour) I ℂ) :
    SupportedNeutralOperator (R := R) (side := side) emb
      (codeSiteInclusion J 0) (codeSiteInclusion J 0) (1 : CodeWordMatrix I 0 0) where
  placed := UniformNeutralMarkedOperator.empty R side
  scale := 1
  nonzero := one_ne_zero
  read := by
    let : Unique (CodeWordIndex I 0) := ⟨⟨Fin.elim0⟩, fun _ => funext fun i => i.elim0⟩
    ext y x
    change emb ((UniformNeutralMarkedOperator.empty R side).table y x) =
      (1 : ℂ) • (codeSiteInclusion J 0 * (1 : CodeWordMatrix I 0 0) * (codeSiteInclusion J 0)ᴴ) y x
    rw [UniformNeutralMarkedOperator.table_empty,map_one,one_smul,Matrix.mul_one,Matrix.mul_apply,Fintype.sum_unique]
    simp [codeSiteInclusion]

/-- Keep the literal one-site chart and the actual same-chart
generators in all finite words. -/
def ofOneSiteInclusion (J : Matrix (Fin 1 → Colour) I ℂ) (iso : Jᴴ * J = 1)
    (projector : SupportedNeutralOperator (R := R) (side := side) emb
      (codeSiteInclusion J 1) (codeSiteInclusion J 1) 1)
    (mul : SupportedNeutralOperator (R := R) (side := side) emb
      (codeSiteInclusion J 2) (codeSiteInclusion J 1) S.mul)
    (unit : SupportedNeutralOperator (R := R) (side := side) emb
      (codeSiteInclusion J 0) (codeSiteInclusion J 1) S.unit)
    (vacuum : SupportedNeutralOperator (R := R) (side := side) emb
      (codeSiteInclusion J 0) (codeSiteInclusion J 1) S.vacuum)
    (exchange : SupportedNeutralOperator (R := R) (side := side) emb
      (codeSiteInclusion J 2) (codeSiteInclusion J 2) S.exchange) :
    NativeCodeDiagramPlacement R side 1 emb S where
  inclusion := codeSiteInclusion J
  isometric := codeSiteInclusion_isometric J iso
  concatenate := codeSiteInclusion_concatenate J
  empty := codeSiteEmpty J
  projector := projector
  mul := mul
  unit := unit
  vacuum := vacuum
  exchange := exchange

end NativeCodeDiagramPlacement
end SymPlGH.TwoSorted
