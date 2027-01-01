module

public import SymPlGH.Decision.ReplicaDatum.MixedCyclic

/-!
# The mixed replica datum of Sections 41 and 42 in one statement

Section 41, the synchronised power, and Section 42, the replica of a cyclic datum. `mixedReplicaAtRoots_spec`
collects the properties of the mixed replica at roots `C.mixedReplicaAtRoots λ` of a cyclic datum `C`, at digit
exponents `λ` coprime to the tag period `h`, used by the decision branches: a frame with a conjugation and the square
roots `√n`, `n ≤ q ^ d`; the matrix `⊗_i σ_{λ_i}(H)` (its complex entries are the digit products of the `λ_i`-th
powers); the normalized edge `q^{-d/2} ⊗_i σ_{λ_i}H`; field sets consisting of the mixed replicas of the original
fields with the original grades, in both directions; the same tag period, framed orders and even datum; finite raw
type passed to the replica; and the mixed synchronized replica structure over the datum (`MixedReplicaOver`).
Quantities in different fields are compared in `ℂ`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.FramedCyclicPresentation

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Decision.ReplicaDatum
open scoped BigOperators

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R} {period : ℕ}

/-- **The mixed synchronized replica at roots of a cyclic datum** (Section 42, the replica of a cyclic datum),
at digit exponents coprime to the tag period, with a conjugation and the square roots in the field of its
frame (Section 14): the period `h`, the residues and both core indices are kept at the replica `D'`, with
`H_λ = ⊗_i σ_{λ_i}(H)`, `U_λ = q^{-d/2} H_λ`, `f_λ = R_λ(f)`, and finite type passes to the replica at every
fixed boundary. The replica is the frame `D.replicaBy (C.rootDigits λ hpos)` with the cyclic datum
`C.mixedReplicaAtRoots λ hcop hpos`. -/
theorem mixedReplicaAtRoots_spec (C : FramedCyclicPresentation D period) {d : ℕ} (hd : 0 < d) (lam : Fin d → ℕ)
    (hcop : ∀ i, (lam i).Coprime C.tagPeriod) (hpos : ∀ i, lam i ≠ 0) :
    (D.replicaBy (C.rootDigits lam hpos)).ConjugationRoots ∧
    (∀ x y, (C.rootField d).complexEmbedding ((D.replicaBy (C.rootDigits lam hpos)).presentation.block x y) =
      ∏ i, P.field.complexEmbedding (D.gaugedBlock (digits q d x i) (digits q d y i)) ^ lam i) ∧
    (∀ x y, (C.mixedReplicaAtRoots lam hcop hpos).field.complexEmbedding
        ((((D.replicaBy (C.rootDigits lam hpos)).presentation.coefficientExtend
          (C.mixedReplicaAtRoots lam hcop hpos).embed.toRingHom).edgeScaled
          (C.mixedReplicaAtRoots lam hcop hpos).root⁻¹).block x y) =
      ∏ i, (Real.sqrt q : ℂ)⁻¹ * P.field.complexEmbedding (D.gaugedBlock (digits q d x i) (digits q d y i)) ^ lam i) ∧
    (∀ μ, ∃ ν, D.residuePalette.left_grade ν = (D.replicaBy (C.rootDigits lam hpos)).residuePalette.left_grade μ ∧
      (D.replicaBy (C.rootDigits lam hpos)).presentation.leftFields.get μ =
        repTableBy (C.rootDigits lam hpos) (D.presentation.leftFields.get ν)) ∧
    (∀ ν, ∃ μ, (D.replicaBy (C.rootDigits lam hpos)).residuePalette.left_grade μ = D.residuePalette.left_grade ν ∧
      (D.replicaBy (C.rootDigits lam hpos)).presentation.leftFields.get μ =
        repTableBy (C.rootDigits lam hpos) (D.presentation.leftFields.get ν)) ∧
    (∀ μ, ∃ ν, D.residuePalette.right_grade ν = (D.replicaBy (C.rootDigits lam hpos)).residuePalette.right_grade μ ∧
      (D.replicaBy (C.rootDigits lam hpos)).presentation.rightFields.get μ =
        repTableBy (C.rootDigits lam hpos) (D.presentation.rightFields.get ν)) ∧
    (∀ ν, ∃ μ, (D.replicaBy (C.rootDigits lam hpos)).residuePalette.right_grade μ = D.residuePalette.right_grade ν ∧
      (D.replicaBy (C.rootDigits lam hpos)).presentation.rightFields.get μ =
        repTableBy (C.rootDigits lam hpos) (D.presentation.rightFields.get ν)) ∧
    (C.mixedReplicaAtRoots lam hcop hpos).tagPeriod = C.tagPeriod ∧
    (D.replicaBy (C.rootDigits lam hpos)).leftFramedOrder = D.leftFramedOrder ∧
    (D.replicaBy (C.rootDigits lam hpos)).rightFramedOrder = D.rightFramedOrder ∧
    (IsEvenDatum D period → IsEvenDatum (D.replicaBy (C.rootDigits lam hpos)) period) ∧
    (C.HasFiniteRawType → (C.mixedReplicaAtRoots lam hcop hpos).HasFiniteRawType) ∧
    Nonempty (MixedReplicaOver D (D.replicaBy (C.rootDigits lam hpos)) lam rfl) := by
  refine ⟨C.mixedReplicaAtRoots_conjugationRoots lam hpos, fun x y => ?_, fun x y => ?_,
    D.exists_replicaByLeftOrigin _, D.exists_replicaByLeftLabel _, D.exists_replicaByRightOrigin _,
    D.exists_replicaByRightLabel _, rfl, rfl, rfl, isEvenDatum_replicaBy hd _,
    C.hasFiniteRawType_of_replicaBy hd lam hcop (fun i => Nat.pos_of_ne_zero (hpos i)) (C.rootDigits_read lam hpos) _,
    ⟨mixedReplicaOver D (C.rootDigits lam hpos) lam (C.rootDigits_read lam hpos)⟩⟩
  · rw [D.replicaBy_presentation_block_apply _ x y, map_prod]
    exact Finset.prod_congr rfl fun i _ => C.rootDigits_read lam hpos i _
  · exact C.replicaThroughBy_normalizedEntry lam hcop (C.rootDigits lam hpos) (C.rootField d)
      (AlgHom.id ℚ (C.rootField d).K) (C.rootLift d) (C.rootDigits_read lam hpos) (fun _ => rfl)
      (C.rootLift_spec d).1 x y

end SymPlGH.TwoSorted.FramedCyclicPresentation
