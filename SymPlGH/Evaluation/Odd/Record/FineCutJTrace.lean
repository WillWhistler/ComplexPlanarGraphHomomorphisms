module

public import SymPlGH.Evaluation.Odd.Record.FineCutPartialTrace
public import SymPlGH.Evaluation.Odd.Record.FineCutHostMatrix

@[expose] public section

attribute [local simp] Function.swap

/-!
# The dimension of the cut comparison code on the carriers (Lemma 15.17)

Lemma 15.17 (the host is special with a standard unit).

Closing the positive partial trace `(m ⊗ m)(1 ◁ E ▷ 1)(c ⊗ c)` of an endomorphism `E` of two host letters by the
counits of the host closes `E` on both legs by the cups `c = η m^*`. On passed carriers this closure is
`Tr (Wᴴ E W)` for the matrix `W` of the two cups side by side (`PassedCarrier.mat_pairClosure`), and for the carrier
host, a standard special dagger Frobenius matrix algebra, it is the trace of `E` (`FineCut.pairClosure_trace`).

* `FineCut.cJCutRange_trace_of_gram`: **the trace of the cut range `J` on the carriers is `ρ` times the square of
  the dimension of the host** when the Gram of the product on `J` is `ρ J` (Lemma 15.17: the partial trace of `J`
  is `ρ` times the unit pair, whose closure is the squared norm of the host unit, squared).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record
open scoped Kronecker

attribute [local instance] StrandComponent.positionGroup

namespace PassedCarrier

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} {R : F.SlotResolution sort k} {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  {hV : CornerData R.refAlg V} {hp : V * Vᴴ ∈ R.refAlg}

/-- The two cups side by side, regrouped so that the closed pair sits in the middle. -/
abbrev pairCups {P : PassedCarrier R hV hp} (cu : 𝟙_ (PassedCarrier R hV hp) ⟶ P ⊗ P) :
    𝟙_ (PassedCarrier R hV hp) ⟶ P ⊗ ((P ⊗ P) ⊗ P) :=
  (λ_ (𝟙_ _)).inv ≫ (cu ⊗ₘ cu) ≫ (α_ P P (P ⊗ P)).hom ≫ (P ◁ (α_ P P P).inv)

/-- The matrix of the two cups side by side is the product of the matrices of the two cups. -/
theorem mat_pairCups {P : PassedCarrier R hV hp} (cu : 𝟙_ (PassedCarrier R hV hp) ⟶ P ⊗ P)
    (i j k l : P.Y) (u : Unit) :
    mat (pairCups cu) (i, ((j, k), l)) u = mat cu (i, j) () * mat cu (k, l) () := by
  simp only [pairCups, mat_comp, mat_whiskerLeft, mat_associator_inv, mat_associator_hom, mat_tensorHom,
    mat_leftUnitor_inv]
  rw [Coord.one_kronecker_permMatrix, Matrix.mul_assoc, Matrix.mul_assoc, Coord.permMatrix_mul,
    Coord.permMatrix_mul, Coord.mul_permMatrix]
  rfl

/-- The entry of `vᴴ M v` is the double sum of `star (v x) * M x y * v y`. -/
theorem quad_entry {α : Type} [Fintype α] (v : Matrix α Unit ℂ) (M : Matrix α α ℂ) (u : Unit) :
    (vᴴ * M * v) u u = ∑ x, ∑ y, star (v x u) * M x y * v y u := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Closing `1 ⊗ E ⊗ 1` by a pair of cups with coefficients `c` gives the trace of `E` against the pair cup matrix of
`c`. -/
theorem pairClosure_matrix {Y : Type} [Fintype Y] [DecidableEq Y] (c : Matrix (Y × Y) Unit ℂ)
    (E : Matrix (Y × Y) (Y × Y) ℂ) (v : Matrix (Y × ((Y × Y) × Y)) Unit ℂ)
    (hv : ∀ i j k l, v (i, ((j, k), l)) () = c (i, j) () * c (k, l) ()) :
    (vᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ (E ⊗ₖ (1 : Matrix Y Y ℂ))) * v) () () =
      ((pairCupMatrix c)ᴴ * E * pairCupMatrix c).trace := by
  rw [quad_entry]
  simp only [Fintype.sum_prod_type, hv, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    mul_ite, mul_zero, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, pairCupMatrix, Matrix.of_apply,
    Matrix.conjTranspose_apply, star_mul', Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have collapse : ∀ j k l : Y, (∑ i' : Y, ∑ j' : Y, ∑ k' : Y,
      if i = i' then star (c (i, j) ()) * star (c (k, l) ()) * E (j, k) (j', k') * (c (i', j') () * c (k', l) ())
      else 0) = ∑ j' : Y, ∑ k' : Y,
        star (c (i, j) ()) * star (c (k, l) ()) * E (j, k) (j', k') * (c (i, j') () * c (k', l) ()) := by
    intro j k l
    rw [Finset.sum_eq_single i]
    · simp only [ite_true]
    · intro b _ hb
      simp only [Ne.symm hb, ite_false, Finset.sum_const_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  simp only [collapse]
  calc ∑ j : Y, ∑ k : Y, ∑ l : Y, ∑ j' : Y, ∑ k' : Y,
        star (c (i, j) ()) * star (c (k, l) ()) * E (j, k) (j', k') * (c (i, j') () * c (k', l) ())
      = ∑ j : Y, ∑ l : Y, ∑ k : Y, ∑ j' : Y, ∑ k' : Y,
        star (c (i, j) ()) * star (c (k, l) ()) * E (j, k) (j', k') * (c (i, j') () * c (k', l) ()) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ l : Y, ∑ j : Y, ∑ k : Y, ∑ j' : Y, ∑ k' : Y,
        star (c (i, j) ()) * star (c (k, l) ()) * E (j, k) (j', k') * (c (i, j') () * c (k', l) ()) :=
        Finset.sum_comm
    _ = ∑ l : Y, ∑ j : Y, ∑ j' : Y, ∑ k : Y, ∑ k' : Y,
        star (c (i, j) ()) * star (c (k, l) ()) * E (j, k) (j', k') * (c (i, j') () * c (k', l) ()) :=
        Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ l : Y, ∑ j' : Y, ∑ j : Y, ∑ k : Y, ∑ k' : Y,
        star (c (i, j) ()) * star (c (k, l) ()) * E (j, k) (j', k') * (c (i, j') () * c (k', l) ()) :=
        Finset.sum_congr rfl fun l _ => Finset.sum_comm
    _ = ∑ l : Y, ∑ j' : Y, ∑ j : Y, ∑ k' : Y, ∑ k : Y,
        star (c (i, j) ()) * star (c (k, l) ()) * E (j, k) (j', k') * (c (i, j') () * c (k', l) ()) :=
        Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_comm
    _ = ∑ l : Y, ∑ j' : Y, ∑ k' : Y, ∑ j : Y, ∑ k : Y,
        star (c (i, j) ()) * star (c (k, l) ()) * E (j, k) (j', k') * (c (i, j') () * c (k', l) ()) :=
        Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j' _ => Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun k' _ => ?_
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        ring

/-- The adjoint of a composite is the composite of the adjoints in the opposite order. -/
theorem adj_comp' {P Q S : PassedCarrier R hV hp} (f : P ⟶ Q) (g : Q ⟶ S) : adj (f ≫ g) = adj g ≫ adj f :=
  hom_ext (by simp only [mat_adj, mat_comp, Matrix.conjTranspose_mul])

/-- The adjoint is an involution. -/
theorem adj_adj' {P Q : PassedCarrier R hV hp} (f : P ⟶ Q) : adj (adj f) = f :=
  hom_ext (by simp only [mat_adj, Matrix.conjTranspose_conjTranspose])

/-- The adjoint of a tensor product of maps is the tensor product of the adjoints. -/
alias adj_tensorHom' := SymPlGH.Evaluation.Odd.Fine.PassedCarrier.adj_tensorHom

/-- The adjoint of a left whiskering is the left whiskering of the adjoint. -/
theorem adj_whiskerLeft' (P : PassedCarrier R hV hp) {Q S : PassedCarrier R hV hp} (f : Q ⟶ S) :
    adj (P ◁ f) = P ◁ adj f :=
  hom_ext (by
    simp only [mat_adj, mat_whiskerLeft]
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul', Matrix.one_apply]
    by_cases h : a = a'
    · subst h; simp
    · simp [h, Ne.symm h])

/-- The adjoint of the associator is its inverse. -/
theorem adj_associator_hom' (P Q S : PassedCarrier R hV hp) : adj (α_ P Q S).hom = (α_ P Q S).inv :=
  hom_ext (by simp only [mat_adj, mat_associator_hom, mat_associator_inv, Coord.permMatrix_conjTranspose])

/-- The adjoint of the inverse associator is the associator. -/
theorem adj_associator_inv' (P Q S : PassedCarrier R hV hp) : adj (α_ P Q S).inv = (α_ P Q S).hom :=
  hom_ext (by simp only [mat_adj, mat_associator_hom, mat_associator_inv, Coord.permMatrix_conjTranspose,
    Equiv.symm_symm])

/-- The adjoint of the inverse left unitor is the left unitor. -/
theorem adj_leftUnitor_inv' (P : PassedCarrier R hV hp) : adj (λ_ P).inv = (λ_ P).hom :=
  hom_ext (by simp only [mat_adj, mat_leftUnitor_hom, mat_leftUnitor_inv, Coord.permMatrix_conjTranspose,
    Equiv.symm_symm])

/-- The adjoint of the two cups side by side. -/
theorem adj_pairCups {P : PassedCarrier R hV hp} (cu : 𝟙_ (PassedCarrier R hV hp) ⟶ P ⊗ P) :
    adj (pairCups cu) = (P ◁ (α_ P P P).hom) ≫ (α_ P P (P ⊗ P)).inv ≫ (adj cu ⊗ₘ adj cu) ≫ (λ_ (𝟙_ _)).hom := by
  simp only [pairCups, adj_comp', adj_whiskerLeft', adj_associator_inv', adj_associator_hom', adj_tensorHom',
    adj_leftUnitor_inv', Category.assoc]

/-- **The partial trace closed by the counits is the closure by two cups side by side**, on passed carriers. -/
theorem pairPartialTrace_closure {P : PassedCarrier R hV hp} (m : P ⊗ P ⟶ P) (η : 𝟙_ (PassedCarrier R hV hp) ⟶ P)
    (E : P ⊗ P ⟶ P ⊗ P) :
    pairPartialTrace (η ≫ adj m) m E ≫ (adj η ⊗ₘ adj η) ≫ (λ_ (𝟙_ _)).hom =
      pairCups (η ≫ adj m) ≫ (P ◁ (E ▷ P)) ≫ adj (pairCups (η ≫ adj m)) := by
  have hc : m ≫ adj η = adj (η ≫ adj m) := by rw [adj_comp', adj_adj']
  rw [adj_pairCups, ← hc]
  simp only [pairPartialTrace, pairCups, Category.assoc, tensorHom_comp_tensorHom_assoc]

/-- **The closure of an endomorphism of two letters by two cups side by side**, read on passed carriers:
`Tr (Wᴴ E W)` for the matrix `W` of the cups. -/
theorem mat_pairClosure {P : PassedCarrier R hV hp} (cu : 𝟙_ (PassedCarrier R hV hp) ⟶ P ⊗ P)
    (E : P ⊗ P ⟶ P ⊗ P) :
    mat (pairCups cu ≫ (P ◁ (E ▷ P)) ≫ adj (pairCups cu)) () () =
      ((pairCupMatrix (mat cu))ᴴ * mat E * pairCupMatrix (mat cu)).trace := by
  rw [mat_comp, mat_comp, mat_adj]
  exact pairClosure_matrix (mat cu) (mat E) (mat (pairCups cu)) (fun i j k l => mat_pairCups cu i j k l ())

/-- The closure of a pair of states by their adjoints, read on the unit. -/
theorem unitPair_closure_entry {Y : Type} [Fintype Y] (u : Matrix Y Unit ℂ) (ρ : ℂ) :
    (Coord.permMatrix (Equiv.punitProd Unit) * (uᴴ ⊗ₖ uᴴ) *
      (ρ • ((u ⊗ₖ u) * Coord.permMatrix (Equiv.punitProd Unit).symm))) () () = ρ * ((uᴴ * u) () ()) ^ 2 := by
  rw [Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_assoc, ← Matrix.mul_assoc (uᴴ ⊗ₖ uᴴ),
    ← Matrix.mul_kronecker_mul, Coord.permMatrix_mul, Coord.mul_permMatrix]
  simp only [Matrix.submatrix_apply, id, Matrix.kroneckerMap_apply, smul_eq_mul]
  rw [sq]

end PassedCarrier

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCut

variable {d : FineCodeData X CR CL} (c : FineCut d)

/-- **Closing an endomorphism of two host letters by the cups of the carrier host on both sides is its trace**
(Lemma 15.17): the partial trace closed by the counits. -/
theorem pairClosure_trace (E : c.cHost ⊗ c.cHost ⟶ c.cHost ⊗ c.cHost) :
    PassedCarrier.mat (pairPartialTrace c.cHostCup c.cHostMul E ≫
      (PassedCarrier.adj c.cHostUnit ⊗ₘ PassedCarrier.adj c.cHostUnit) ≫ (λ_ (𝟙_ _)).hom) () () =
      (PassedCarrier.mat E).trace := by
  have e := PassedCarrier.pairPartialTrace_closure c.cHostMul c.cHostUnit E
  unfold cHostCup
  refine (congrArg (fun f => PassedCarrier.mat f () ()) e).trans ?_
  rw [PassedCarrier.mat_pairClosure]
  exact frobeniusPairClosure_trace c.cHost_matrixLaws c.cHostUnit_normSq (PassedCarrier.mat E)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ι → (𝟙_ _ ⟶ c.strands.hostObj)}
  {cp : ι → (c.cw .empty ⟶ c.cHost)}

end FineCut

end SymPlGH.Evaluation.Odd.Fine
