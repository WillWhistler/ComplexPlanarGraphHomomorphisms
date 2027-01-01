module

public import SymPlGH.Problem.Paid.PaidActualGridGadget
public import SymPlGH.Problem.NonnegativeConstantDiagonalForm
public import SymPlGH.Problem.RealNonnegativePublicDichotomy
public import SymPlGH.Problem.Public.PublicMixedFiniteQuery
public import SymPlGH.Problem.Public.PublicFiniteQueryDescent

/-!
# A positive actual grid graph has a strict Ising chart

The grid lift pays the graph along with the old labels. Collapsing
physical fibres gives the public positive symmetric problem, so the
Liu–Meng class theorem applies in its exact presentation.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement
open PlanarHom.Boolean (Cube tensor tensor_diag tensor_unitBit unitBit)
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.FiniteLanguageAliases
open scoped Classical Matrix

variable {I : Type} [Fintype I] [Nonempty I]

omit [Fintype I] in
private theorem pureTensor_of_positiveUniformClass
    (M : Matrix I I ℝ) (form : UniformPositiveTensorClass M 1)
    (positive : ∀ x y, 0 < M x y) (off : ∀ x y, x ≠ y → M x y < 1) :
    ∃ (d : ℕ) (σ : I ≃ Cube d) (ρ : Fin d → ℝ),
      (∀ i, 0 < ρ i ∧ ρ i < 1) ∧ ∀ x y, M x y = tensor ρ (σ x) (σ y) := by
  obtain ⟨num,part,_,cross,shape⟩ := form
  let root : I := Classical.choice inferInstance
  let r := part root
  have all (x : I) : part x = r := by
    by_contra different
    have h := positive x root
    rw [cross x root different] at h
    exact (lt_irrefl 0) h
  let place : I ≃ {x : I // part x = r} := {
    toFun x := ⟨x,all x⟩
    invFun x := x.val
    left_inv _ := rfl
    right_inv _ := rfl }
  obtain ⟨k,d,kpos,ρ,ρpos,coords,read⟩ := shape r
  let index := place.trans coords
  let project (x : I) := (index x).2
  have e (x y : I) : M x y = tensor ρ (project x) (project y) := by
    have same := read (place x) (place y)
    change M x y = 1 * tensor ρ (project x) (project y) at same
    simpa only [one_mul] using same
  have scatter : Function.Surjective project := by
    intro z
    exact ⟨index.symm (⟨0,kpos⟩,z),by simp [project]⟩
  have separated : Function.Injective project := by
    intro x y eq
    by_contra different
    exact (ne_of_lt (off x y different)) (by rw [e,eq,tensor_diag])
  let σ := Equiv.ofBijective project ⟨separated,scatter⟩
  refine ⟨d,σ,ρ,fun j => ⟨ρpos j,?_⟩,e⟩
  let zero : Cube d := fun _ => false
  let x := σ.symm zero
  let y := σ.symm (unitBit j)
  have different : x ≠ y := by
    intro eq
    have same := congrFun (σ.symm.injective eq) j
    simp [zero,unitBit] at same
  have exactRead : M x y = ρ j := by
    rw [e]
    change tensor ρ (σ x) (σ y) = _
    rw [show σ x = zero from σ.apply_symm_apply _,show σ y = unitBit j from σ.apply_symm_apply _]
    exact tensor_unitBit ρ j
  exact exactRead ▸ off x y different

variable {q b u dt n hostSize : ℕ}

set_option backward.isDefEq.respectTransparency false in
/-- Strictly positive symmetric unit-diagonal actual tables with
subunit off-diagonal entries have a pure tensor chart under public
nonhardness of the host problem. -/
theorem actualGrid_strictTensor_of_notHard
    (host : SymPlGH.GHStatement.Presentation hostSize) (notHard : ¬ IsTuringHard host)
    (F : ExactFieldPresentation)
    (M : Fin b → Matrix (Fin q) (Fin q) F.K) (U : Fin u → Fin q → F.K)
    (D : Fin dt → Set (Fin q)) (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (labels : Fin n → Fin b) (tag : Fin dt) (placed : ∀ l, B (labels l) tag tag)
    (projection : D tag → I) (width : ℕ) (positiveWidth : 0 < width)
    (fibres : ∀ i, Nat.card {x : D tag // projection x = i} = width)
    (Y : Fin n → Matrix I I F.K)
    (read : ∀ l (x y : D tag), M (labels l) x.val y.val = Y l (projection x) (projection y))
    (paid : DomainProductQuery F.planarHomBasis M U (fun _ => 1) D B T publicInputBits.toFinEncoding
      (numberFieldEncoding host.field.planarHomBasis).toFinEncoding (value host))
    (Z : Matrix I I F.K) (actual : PlanarBinaryGraphValue (Set.range Y) Z)
    (X : Matrix I I ℝ) (evaluates : ∀ x y, F.complexEmbedding (Z x y) = (X x y : ℂ))
    (symm : ∀ x y, X x y = X y x) (positive : ∀ x y, 0 < X x y)
    (diagonal : ∀ x, X x x = 1) (off : ∀ x y, x ≠ y → X x y < 1) :
    ∃ (d : ℕ) (σ : I ≃ Cube d) (ρ : Fin d → ℝ),
      (∀ j, 0 < ρ j ∧ ρ j < 1) ∧ ∀ x y, X x y = tensor ρ (σ x) (σ y) := by
  obtain ⟨M',_,lastRead,⟨available⟩⟩ := exists_paidActualGridGadget F M U D B T labels tag placed
    projection width positiveWidth fibres Y read paid Z actual
  let policy (x y : Fin dt) := x = tag ∧ y = tag
  let B' := appendOne (appendOne B policy) policy
  let selected := Fin.last (b+1)
  let grid := (Fintype.equivFin I).symm
  let R : SymPlGH.GHStatement.Presentation (Fintype.card I) := {
    field := F
    interaction := {
      table := fun i j => Z (grid i) (grid j)
      symmetric := fun i j => by
        apply F.complexEmbedding.injective
        rw [evaluates,evaluates,symm] } }
  let access := constantDomainClassPaletteStructuredFiniteQuery F.planarHomBasis M' U D B' T
    (fun _ : Fin 1 => selected) tag (fun _ => by simp only [B',selected,appendOne_aux,policy,and_self])
    projection width positiveWidth fibres (fun _ : Fin 1 => Z) (fun _ x y => lastRead x y)
  let rename := PlanarHom.ActualTwins.reindexStructuredFiniteQuery F.planarHomBasis Z (fun _ => 1) grid
  have query : PublicFiniteQuery R host :=
    available.comp (access.comp (rename.comp (publicToOneLabelMixedFiniteQuery R)))
  have notHardR : ¬ IsTuringHard R := notTuringHard_of_publicFiniteQuery R host query notHard
  have readR (i j : Fin (Fintype.card I)) :
      R.field.complexEmbedding (R.interaction.table i j) = (X (grid i) (grid j) : ℂ) := evaluates _ _
  have classifies := realNonnegative_publicClass_of_notHard R
    (fun i j => ⟨X (grid i) (grid j),readR i j⟩)
    (fun i j => by rw [readR,Complex.ofReal_re]; exact (positive _ _).le) notHardR
  simp only [readR,Complex.ofReal_re] at classifies
  have form := nonnegativeClass_uniformPositiveTensor_of_constantDiagonal
    (fun i j => X (grid i) (grid j)) 1 zero_lt_one (fun i => diagonal (grid i)) classifies
  obtain ⟨d,σ,ρ,strict,tensorRead⟩ := pureTensor_of_positiveUniformClass
    (fun i j => X (grid i) (grid j)) form (fun i j => positive _ _) (fun i j ne => off _ _ (grid.injective.ne ne))
  refine ⟨d,grid.symm.trans σ,ρ,strict,fun x y => ?_⟩
  simpa only [Equiv.trans_apply,Equiv.apply_symm_apply] using tensorRead (grid.symm x) (grid.symm y)

end SymPlGH.TwoSorted
