module

public import SymPlGH.Structure.Rectangular.BinaryColumnSums
public import SymPlGH.Problem.Source.SourceTypedTransposeGramBatch
public import SymPlGH.Problem.Paid.PaidSameShorePublicQuery

@[expose] public section

attribute [local simp] Function.swap

/-!
# Joint insertion of a positive Gram deformation

Section 18 (joint insertion of available labels) as used in
Lemma 6.5: for an ordinary presentation `P`, a zero-free
two-mark tensor `t` and a zero-preserving specialization `B` of `t`, the
deformation `M ∘ (B Bᵀ)` reduces to `P` by one public finite query.

The labels are appended in the paid symmetric language of `P` in order:
`t` (an actual plane gadget), `B` (Section 18), `Bᵀ` (a reversed edge),
the Gram `B Bᵀ` (a two-edge path), and the Hadamard product with the
original edge (a parallel word). Numbering the full domain turns the last
label into the public problem of `deformPresentation`.

* `deformPublicFiniteQuery`: the query.
* `scalarInsertion`: the proposition `ScalarInsertion` of
  `ScalarTheorem`. Neither nonhardness, positivity of `B` nor zero-freeness
  of `t` is needed for the reduction itself.
-/

noncomputable section

namespace SymPlGH.Structure.Rectangular

open SymPlGH.Assembly SymPlGH.FiniteType SymPlGH.Structure.Tools SymPlGH.Hardness.Ordinary
open PlanarCounting.Statement SymPlGH.GHStatement
open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains PlanarHom.FiniteLanguageAliases
open scoped BigOperators Classical Matrix

/-- **(for Corollary 31.5), joint insertion** of `M ∘ (B Bᵀ)`: a public finite query
from the deformed presentation to `P`. -/
theorem deformPublicFiniteQuery {q : ℕ} (P : Presentation q)
    {t : (Fin 2 → Fin q) → P.field.K}
    (ht : t ∈ ordinaryMarkedTensors (Matrix.of P.interaction.table) 2)
    (B : Fin q × Fin q → ℚ)
    (special : IsZeroPreservingSpecialization (fun p : Fin q × Fin q => t ![p.1, p.2])
      (fun p => (B p : P.field.K))) :
    Nonempty (PublicFiniteQuery (deformPresentation P (gramQ B) (gramQ_symm B)) P) := by
  let : CharZero P.field.K := P.field.charZero
  let basis := P.field.planarHomBasis
  let Dm := symmetricFullDomain q
  let M0 : Fin 1 → Matrix (Fin q) (Fin q) P.field.K := fun _ => P.interaction.table
  let tM : Matrix (Fin q) (Fin q) P.field.K := fun x z => t ![x, z]
  let M1 := appendOne M0 tM
  let B1 := appendOne SymmetricPlacement (fun (_ _ : Fin 1) => True)
  obtain ⟨q1⟩ := twoMarkAppendQuery P ht
  -- the specialization `B`
  let N : Fin 1 → Matrix (Fin q) (Fin q) P.field.K := fun _ x z => (B (x, z) : P.field.K)
  have tLast : M1 (Fin.last 1) = tM := appendOne_aux _ _
  let q2 := domainAppendSpecializedProductStructuredFiniteQuery basis M1
    (Fin.elim0 : Fin 0 → Fin q → P.field.K) (fun _ => 1) Dm B1 NoUnaryPlacement N
    (fun _ => Fin.last 1) (fun _ _ => True)
    (fun _ x z _ => by
      change appendOne SymmetricPlacement (fun (_ _ : Fin 1) => True) (Fin.last 1) x z
      rw [appendOne_aux]; trivial)
    (fun _ x z zero => special.1 (x, z) (by rw [tLast] at zero; exact zero))
    (fun _ => by
      rw [tLast]
      exact hasProductMaps_of_specialization _ _ special)
    q1
  let bM : Matrix (Fin q) (Fin q) P.field.K := fun x z => (B (x, z) : P.field.K)
  have prodOne : (fun x z => ∏ i : Fin 1, N i x z) = bM := by
    funext x z
    simp [N, bM]
  rw [prodOne] at q2
  let M2 := appendOne M1 bM
  let B2 := appendOne B1 (fun (_ _ : Fin 1) => True)
  have bLast : M2 (Fin.last 2) = bM := appendOne_aux _ _
  -- the transpose `Bᵀ`
  let q3 := q2.comp (SymPlGH.TypedPendant.transposeAppendStructuredFiniteQuery basis M2
    (Fin.elim0 : Fin 0 → Fin q → P.field.K) Dm B2 NoUnaryPlacement (Fin.last 2) 0)
  let M3 := appendOne M2 (M2 (Fin.last 2))ᵀ
  let B3 := appendOne B2 (fun x y => B2 (Fin.last 2) y x)
  -- the Gram `B Bᵀ`
  let old : Fin 4 := Fin.castAdd 1 (Fin.last 2)
  have old_read : M3 old = bM :=
    (appendOne_old (α := Matrix (Fin q) (Fin q) P.field.K) _ _ _).trans bLast
  have revRead : M3 (Fin.last 3) = (M3 old)ᵀ := by
    rw [old_read, ← bLast]
    exact appendOne_aux _ _
  have oldPlaced : B3 old 0 0 := by
    change appendOne B2 _ (Fin.castAdd 1 (Fin.last 2)) 0 0
    rw [appendOne_old]
    change appendOne B1 (fun (_ _ : Fin 1) => True) (Fin.last 2) 0 0
    rw [appendOne_aux]; trivial
  have revPlaced : B3 (Fin.last 3) 0 0 := by
    change appendOne B2 (fun x y => B2 (Fin.last 2) y x) (Fin.last 3) 0 0
    rw [appendOne_aux]
    change appendOne B1 (fun (_ _ : Fin 1) => True) (Fin.last 2) 0 0
    rw [appendOne_aux]; trivial
  let q4 := q3.comp (SymPlGH.TypedPendant.restrictedGramAppendStructuredFiniteQuery basis M3
    (Fin.elim0 : Fin 0 → Fin q → P.field.K) Dm B3 NoUnaryPlacement old (Fin.last 3) 0 0
    oldPlaced revPlaced revRead)
  let gram := SymPlGH.TypedPendant.restrictedGramTable (M3 old) (Dm 0)
  let M4 := appendOne M3 gram
  let B4 := appendOne B3 (fun x y : Fin 1 => x = 0 ∧ y = 0)
  -- the Hadamard product with the original edge
  let pair : Fin 2 → Fin 5 := ![Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd 1 0))),
    Fin.last 4]
  let NP : Fin 2 → Matrix (Fin q) (Fin q) P.field.K := fun i => M4 (pair i)
  let q5 := domainAppendSpecializedProductStructuredFiniteQuery basis M4
    (Fin.elim0 : Fin 0 → Fin q → P.field.K) (fun _ => 1) Dm B4 NoUnaryPlacement NP
    pair (fun _ _ => True)
    (fun i x z _ => by
      have hx : x = 0 := Subsingleton.elim _ _
      have hz : z = 0 := Subsingleton.elim _ _
      subst hx hz
      fin_cases i
      · change appendOne B3 _ (Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd 1 0)))) 0 0
        rw [appendOne_old]
        change appendOne B2 _ (Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd 1 0))) 0 0
        rw [appendOne_old]
        change appendOne B1 _ (Fin.castAdd 1 (Fin.castAdd 1 0)) 0 0
        rw [appendOne_old]
        change appendOne SymmetricPlacement _ (Fin.castAdd 1 0) 0 0
        rw [appendOne_old]
        trivial
      · change appendOne B3 (fun x y : Fin 1 => x = 0 ∧ y = 0) (Fin.last 4) 0 0
        rw [appendOne_aux]
        exact ⟨rfl, rfl⟩)
    (fun _ _ _ zero => zero)
    (fun i => hasProductMaps_of_specialization _ _ (IsZeroPreservingSpecialization.refl _))
    q4
  let C : Matrix (Fin q) (Fin q) P.field.K := fun x z => ∏ i, NP i x z
  have origRead : M4 (pair 0) = P.interaction.table :=
    (appendOne_old (α := Matrix (Fin q) (Fin q) P.field.K) _ _ _).trans
      ((appendOne_old (α := Matrix (Fin q) (Fin q) P.field.K) _ _ _).trans
        ((appendOne_old (α := Matrix (Fin q) (Fin q) P.field.K) _ _ _).trans
          (appendOne_old (α := Matrix (Fin q) (Fin q) P.field.K) _ _ _)))
  have gramRead : M4 (pair 1) = gram := appendOne_aux _ _
  have Cread (x z : Fin q) :
      C x z = P.interaction.table x z * ((gramQ B x z : ℚ) : P.field.K) := by
    simp only [C, Fin.prod_univ_two, NP]
    rw [origRead, gramRead]
    congr 1
    simp only [gram, SymPlGH.TypedPendant.restrictedGramTable, old_read, gramQ, bM, Dm,
      indicator, Set.mem_univ, ite_true, one_mul]
    push_cast
    rfl
  let M5 := appendOne M4 C
  let B5 := appendOne B4 (fun (_ _ : Fin 1) => True)
  have selRead : M5 (Fin.last 5) = C := appendOne_aux _ _
  have selPlaced : B5 (Fin.last 5) 0 0 := by
    change appendOne B4 (fun (_ _ : Fin 1) => True) (Fin.last 5) 0 0
    rw [appendOne_aux]; trivial
  have symmetric : ∀ i j : Dm 0, M5 (Fin.last 5) i.val j.val = M5 (Fin.last 5) j.val i.val := by
    intro i j
    rw [selRead, Cread, Cread, P.interaction.symmetric, gramQ_symm]
  let colours : Fin q ≃ Dm 0 := (Equiv.Set.univ (Fin q)).symm
  have query := sameShorePublicFiniteQuery P.field Dm 0 colours P M5
    (Fin.elim0 : Fin 0 → Fin q → P.field.K) B5 NoUnaryPlacement (Fin.last 5) selPlaced symmetric
    q5
  have same : sameShorePublicPresentation P.field Dm 0 colours (M5 (Fin.last 5)) symmetric =
      deformPresentation P (gramQ B) (gramQ_symm B) := by
    unfold sameShorePublicPresentation deformPresentation
    congr 2
    funext x z
    rw [selRead, Cread]
    rfl
  rw [same] at query
  exact ⟨query⟩

/-- **ScalarInsertion** (Section 18, joint insertion; Lemma 31.4). -/
theorem scalarInsertion : ScalarInsertion := by
  intro q P notHard t ht _ B _ special
  obtain ⟨query⟩ := deformPublicFiniteQuery P ht B special
  exact notTuringHard_of_publicFiniteQuery _ P query notHard

end SymPlGH.Structure.Rectangular
