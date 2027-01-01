module

public import SymPlGH.Decision.ReplicaDatum.MixedGadget
public import SymPlGH.Decision.Mixed.Pass

/-!
# The two-port tables of a mixed replica of a cyclic datum

Lemma 41.2 (every new diagram comes from an old one with the same incidences, and the replica table of a table
`f` at any typed boundary is `R_λ(f)(x_1,…,x_d) = ∏_i σ_{λ_i}(f(x_i))`) and Section 42 (at finite type every
such native span in the replica passes the linear test of Theorem 41.3, since each contributing original
diagram has a table in the entry field up to scale and has torsion ratios by parallel powers at the two bare
terminals).

* `MixedReplicaOver D₀ D λ hq`: `D` is a mixed synchronized replica of `D₀` at the digit exponents `λ`, with
  `q = q₀ ^ d` colours: digit maps `ψ` reading as the `λ_i`-th powers of the complex reading, along which the block of
  `D` and every field of `D` are the digit products of the block of `D₀` and of an original field of the same grade,
  with the same residue orders (the original label choice in every digit); `mixedReplicaOver` for the mixed replica frame
  `FramedProductData.replicaBy`.
* `MixedReplicaOver.exists_origin`: every gadget of `D` has an original gadget of `D₀` whose twisted field readings
  give its complex tensor.
* `MixedReplicaOver.twoPort_replica`: at replica colours a two-port tensor of `D` reads the mixed replica of the field
  representative of a two-port table of `D₀` (`mixedReplica`), and that representative lies in the field
  representatives of the native two-port tables of `D₀` (`twoPort_fieldRep`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.ReplicaDatum

open SymPlGH.TwoSorted SymPlGH SymPlGH.Decision.Arithmetic SymPlGH.Decision.Replica
open scoped BigOperators

section Over

variable {q₀ q : ℕ} {Po : Presentation q₀ q₀} {Ro : ResiduePalette Po} {P₀ : Presentation q q}
  {R₀ : ResiduePalette P₀}

/-- **A mixed synchronized replica at the digit exponents `λ` over `q₀` colours** (for Theorem 41.3): digit maps whose
complex readings are the `λ_i`-th powers of the complex reading, along which the block of `D` is the digit product of
the block of `D₀`, and every field of `D` is the digit product of an original field of `D₀` of the same grade, with
the same residue orders. -/
structure MixedReplicaOver (D₀ : FramedProductData Po Ro) (D : FramedProductData P₀ R₀) {d : ℕ} (lam : Fin d → ℕ)
    (hq : q₀ ^ d = q) where
  ψ : Fin d → D₀.presentation.field.K →*₀ D.presentation.field.K
  read : ∀ i z, D.presentation.field.complexEmbedding (ψ i z) = D₀.presentation.field.complexEmbedding z ^ lam i
  block : ∀ x y, D.presentation.block x y =
    ∏ i, ψ i (D₀.presentation.block (digits q₀ d (Fin.cast hq.symm x) i) (digits q₀ d (Fin.cast hq.symm y) i))
  σL : Fin D.presentation.leftFields.length → Fin D₀.presentation.leftFields.length
  σR : Fin D.presentation.rightFields.length → Fin D₀.presentation.rightFields.length
  fieldL : ∀ μ x, D.presentation.leftFields.get μ x =
    ∏ i, ψ i (D₀.presentation.leftFields.get (σL μ) (digits q₀ d (Fin.cast hq.symm x) i))
  fieldR : ∀ μ y, D.presentation.rightFields.get μ y =
    ∏ i, ψ i (D₀.presentation.rightFields.get (σR μ) (digits q₀ d (Fin.cast hq.symm y) i))
  orderL : D.residuePalette.leftOrder = D₀.residuePalette.leftOrder
  orderR : D.residuePalette.rightOrder = D₀.residuePalette.rightOrder
  gradeL : ∀ μ, D₀.residuePalette.left_grade (σL μ) = D.residuePalette.left_grade μ
  gradeR : ∀ μ, D₀.residuePalette.right_grade (σR μ) = D.residuePalette.right_grade μ

variable {N : ℕ}

/-- **Every gadget of the mixed replica has an original** (for Theorem 41.3): its complex tensor is the product over
the coordinates of the twists of the field readings of the tensor of the original. -/
theorem MixedReplicaOver.exists_origin {D₀ : FramedProductData Po Ro} {D : FramedProductData P₀ R₀} {d : ℕ}
    {lam : Fin d → ℕ} {hq : q₀ ^ d = q} (rep : MixedReplicaOver D₀ D lam hq) (hP : RootsAt D₀.presentation N)
    (hcop : ∀ i, (lam i).Coprime N) (hpos : ∀ i, 0 < lam i) (hd : 0 < d) {n : ℕ} {word : Fin n → Bool}
    (H : ResidueBoundaryGadget D.residuePalette word) :
    ∃ G : ResidueBoundaryGadget D₀.residuePalette word, ∀ c : Fin n → Fin q ⊕ Fin q,
      D.presentation.field.complexEmbedding (H.tensor c) =
        ∏ i, ((cycTwist N (lam i) (fieldTensor D₀.presentation.field.complexEmbedding hP G (repCoord hq i ∘ c)) :
          cycField N) : ℂ) := by
  subst hq
  exact ⟨originGadget rep.σL rep.σR rep.orderL rep.orderR rep.gradeL rep.gradeR H, fun c =>
    tensor_originGadgetBy rep.ψ D₀.presentation.field.complexEmbedding D.presentation.field.complexEmbedding hP lam
      rep.read hcop hpos hd rep.block rep.σL rep.σR rep.fieldL rep.fieldR rep.orderL rep.orderR rep.gradeL rep.gradeR
      H c⟩

/-- **A two-port tensor of the mixed replica at replica colours** reads the mixed replica of the field reading of a
two-port table of the original. -/
theorem MixedReplicaOver.twoPort_replica {D₀ : FramedProductData Po Ro} {D : FramedProductData P₀ R₀} {d : ℕ}
    {lam : Fin d → ℕ} {hq : q₀ ^ d = q} (rep : MixedReplicaOver D₀ D lam hq) (hP : RootsAt D₀.presentation N)
    (hcop : ∀ i, (lam i).Coprime N) (hpos : ∀ i, 0 < lam i) (hd : 0 < d) {word : Fin 2 → Bool}
    (H : ResidueBoundaryGadget D.residuePalette word) :
    ∃ (G : ResidueBoundaryGadget D₀.residuePalette word) (g : Fin q₀ × Fin q₀ → cycField N),
      (∀ a b, (g (a, b) : ℂ) = D₀.presentation.field.complexEmbedding (G.tensor ![.inl a, .inl b])) ∧
      ∀ X Y : Fin d → Fin q₀,
        D.presentation.field.complexEmbedding
            (H.tensor ![.inl (Fin.cast hq (finFunctionFinEquiv X)), .inl (Fin.cast hq (finFunctionFinEquiv Y))]) =
          mixedReplica N lam g (fun i => (X i, Y i)) := by
  obtain ⟨G, hG⟩ := rep.exists_origin hP hcop hpos hd H
  refine ⟨G, fun p => fieldTensor D₀.presentation.field.complexEmbedding hP G ![.inl p.1, .inl p.2],
    fun a b => rfl, fun X Y => ?_⟩
  rw [hG, mixedReplica_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 3
  funext j
  fin_cases j <;> simp [repCoord, digits]

/-- **The field reading of an original two-port table is a field representative of the native two-port
tables.** -/
theorem twoPort_fieldRep {D₀ : FramedProductData Po Ro} {word : Fin 2 → Bool}
    (G : ResidueBoundaryGadget D₀.residuePalette word) {g : Fin q₀ × Fin q₀ → cycField N}
    (hg : ∀ a b, (g (a, b) : ℂ) = D₀.presentation.field.complexEmbedding (G.tensor ![.inl a, .inl b])) :
    g ∈ fieldReps N (twoPortNative D₀) :=
  mem_fieldReps_of_read (mem_twoPortNative G) fun p => hg p.1 p.2

end Over

section OfReplica

variable {q₀ : ℕ} {Po : Presentation q₀ q₀} {Ro : ResiduePalette Po}

/-- **The mixed replica frame is a mixed synchronized replica** (Section 41), with the chosen original labels. -/
def mixedReplicaOver (D₀ : FramedProductData Po Ro) {d : ℕ} {F : PlanarCounting.Statement.ExactFieldPresentation}
    (ψ : Fin d → Po.field.K →*₀ F.K) (lam : Fin d → ℕ)
    (read : ∀ i z, F.complexEmbedding (ψ i z) = Po.field.complexEmbedding z ^ lam i) :
    MixedReplicaOver D₀ (D₀.replicaBy ψ) lam rfl where
  ψ := ψ
  read := read
  block x y := by
    rw [D₀.replicaBy_presentation_block ψ x y]
    rfl
  σL := D₀.replicaByLeftOrigin ψ
  σR := D₀.replicaByRightOrigin ψ
  fieldL μ x := by
    rw [(D₀.replicaByLeftOrigin_spec ψ μ).2]
    rfl
  fieldR μ y := by
    rw [(D₀.replicaByRightOrigin_spec ψ μ).2]
    rfl
  orderL := rfl
  orderR := rfl
  gradeL μ := (D₀.replicaByLeftOrigin_spec ψ μ).1
  gradeR μ := (D₀.replicaByRightOrigin_spec ψ μ).1

end OfReplica

end SymPlGH.Decision.ReplicaDatum
