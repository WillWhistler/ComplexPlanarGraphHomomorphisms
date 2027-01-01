module

public import SymPlGH.Paper.Section13StepsFamilyNumbering
public import SymPlGH.Evaluation.Frames.SlotResolutionPassage

/-!
# A family of label wires whose wires a passed wire permutes: the passage of the list wire
# (Lemma 14.26, clauses (i) and (ii)(a), (b), (e))

Let `F` be a family of label wires (`CodeFamily σ`) and `π` a permutation of its wires such that
`L_{π(s)}` has the labels of `L_s`. The family *passes a wire `Y` with the permutation `π`* if for
every `s` a passage `f_s : L_s ⊗ Y → Y ⊗ L_{π(s)}` is given, unitary with a magic array of entries,
and the relation (14.ybperm) holds for every two wires. Read on the points `Σ s, X s` of all the
wires (the fused code, Frames/FusedCode), the passages `f_s` are the blocks of one passage of the fused
code through `Y` which carries a point of `L_s` to points of `L_{π(s)}` (`PermPasses`), and (14.ybperm)
is the half-braid of the fused code through `Y`.

The list wire of the family is the sector of `sort` of the fused frame of `n + 2` slots. Its passage
through `Y` lets the factors pass `Y` one after the other, each by its `f_s` (the cable `cable`),
and then brings the blocks of the wires `L_{π(s)}` that come out into the order of the list wire by
the passages among the wires (the coherent exchange `ρ_τ` of the fused code, `reorder`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsPermuted

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Opened Equiv
open SymPlGH.Paper.StepsNumberedAlgebra SymPlGH.Paper.StepsFamilyNumbering
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) (π : Equiv.Perm σ)

/-- **A family that passes a wire `Y` with the permutation `π`**: a passage of the fused code through
`Y` (unitary, with a magic array of entries, and the half-braid of the fused code with itself through
`Y`, which is (14.ybperm) for every two wires), whose entries carry a point of the wire `L_s` to points
of `L_{π(s)}` only. Its blocks from `L_s` to `L_{π(s)}` are the passages `f_s`. -/
structure PermPasses (Y : Type) [Fintype Y] [DecidableEq Y] where
  C : F.fused.Carrier Y
  shift : ∀ a c : F.Pt, a.1 ≠ π c.1 → passageBlock (C.pass ()) a c = 0

variable {F π} {Y : Type} [Fintype Y] [DecidableEq Y] (K : PermPasses F π Y)

namespace PermPasses

/-- The passage of the fused code through `Y`, on the points `Σ s, X s`. -/
def fpass : Matrix (Y × F.Pt) (F.Pt × Y) ℂ := K.C.pass ()

theorem fpass_magic : CheckerboardBlockProjections K.fpass := K.C.magic ()

theorem fpass_braid : ProbeHalfBraid F.fusedCross K.fpass K.fpass := K.C.braid () ()

theorem fpass_shift (a c : F.Pt) (h : a.1 ≠ π c.1) : passageBlock K.fpass a c = 0 := K.shift a c h

/-- The passage `f_s` of the wire `L_s` through `Y`, read as a map to `Y ⊗ L_{π(s)}`. -/
def fBlock (s : σ) (b : F.X (π s)) (a : F.X s) : Matrix Y Y ℂ :=
  passageBlock K.fpass ⟨π s, b⟩ ⟨s, a⟩

/-- **The cable**: the factors of the list wire pass `Y` one after the other, each by its `f_s`. -/
abbrev cable (n : ℕ) : Matrix (Y × (Fin (n + 2) → F.Pt)) ((Fin (n + 2) → F.Pt) × Y) ℂ :=
  orderedCablePassage K.fpass (n + 2)

theorem cable_apply (n : ℕ) (y : Y) (v w : Fin (n + 2) → F.Pt) (z : Y) :
    K.cable n (y, v) (w, z) = cableBlocks (fun _ : Fin (n + 2) => K.fpass) v w y z := rfl

theorem permCable_unitary (n : ℕ) : (K.cable n)ᴴ * K.cable n = 1 ∧ K.cable n * (K.cable n)ᴴ = 1 :=
  orderedCablePassage_unitary _ K.fpass_magic.unitary.1 K.fpass_magic.unitary.2 (n + 2)

theorem cable_regular (n : ℕ) :
    K.cable n * (F.fQ n ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ F.fQ n) * K.cable n :=
  F.fused.cable_regular () K.C n

theorem cable_exchange (n : ℕ) (τ : Perm (Fin (n + 2))) :
    K.cable n * (F.fρ n τ ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ F.fρ n τ) * K.cable n :=
  physicalExchangeRepresentation_passNatural F.fR F.fR_square F.fR_braid (K.cable n)
    (fun i => K.fpass_braid.ordered_exchange_square.localize_adjacent_wire_ports K.fpass F.fR i) τ

/-- The cable carries the points of the wires `L_s` to points of `L_{π(s)}`. -/
theorem cableBlocks_ne_zero : ∀ {k : ℕ} (a c : Fin k → F.Pt) (y z : Y),
    cableBlocks (fun _ : Fin k => K.fpass) a c y z ≠ 0 → ∀ i, (a i).1 = π (c i).1
  | 0, a, c, y, z, _ => fun i => i.elim0
  | k + 1, a, c, y, z, h => by
    rw [cableBlocks_succ, Matrix.mul_apply] at h
    obtain ⟨w, _, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h1 : passageBlock K.fpass (a 0) (c 0) y w ≠ 0 := left_ne_zero_of_mul hw
    have h2 := cableBlocks_ne_zero (fun i => a i.succ) (fun i => c i.succ) w z
      (right_ne_zero_of_mul hw)
    intro i
    refine Fin.cases ?_ (fun j => h2 j) i
    by_contra hne
    exact h1 (by rw [K.fpass_shift _ _ hne]; rfl)

/-- **The cable moves the sectors**: a list of the sorts `w` comes out with the sorts `π ∘ w`. -/
theorem cable_sector (n : ℕ) (w : Fin (n + 2) → σ) :
    K.cable n * (F.sortProjection w ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ F.sortProjection (fun i => π (w i))) * K.cable n := by
  ext ⟨y, v⟩ ⟨u, z⟩
  simp only [Matrix.mul_apply, kronecker_apply, Matrix.one_apply, sortProjection, diagonal_apply,
    Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases h : K.cable n (y, v) (u, z) = 0
  · simp [h]
  · have hs := K.cableBlocks_ne_zero v u y z h
    have e : (∀ i, (u i).1 = w i) ↔ (∀ i, (v i).1 = π (w i)) := by
      constructor
      · intro hw i; rw [hs i, hw]
      · intro hv i; have := hv i; rw [hs i] at this; exact π.injective this
    simp only [e]
    split_ifs <;> simp

/-- **The unit of the frame passes the cable**: `∑_t c((y', v), (t, y)) = [y' = y]`. -/
theorem cable_unit (n : ℕ) (y' : Y) (v : Fin (n + 2) → F.Pt) (y : Y) :
    ∑ t, K.cable n (y', v) (t, y) = if y' = y then 1 else 0 := by
  have h := cableBlocks_rowSum (fun _ : Fin (n + 2) => K.fpass)
    (fun _ a => K.fpass_magic.rowSum a) v
  have := congrFun (congrFun h y') y
  rw [Matrix.sum_apply] at this
  simp only [cable_apply]
  rw [this, Matrix.one_apply]

/-- **The cable respects the product of the fused frame**. -/
theorem cable_mul (n : ℕ) :
    MatrixPassNatural (successiveCablePassage (K.cable n) (K.cable n)) (K.cable n) (F.fusedMul (n + 2)) := by
  rw [matrixPassNatural_iff_block]
  rintro a ⟨x, y⟩
  have h := F.fused.frameMul_cable (pass := fun _ => K.C.pass ()) (fun _ => K.C.magic ())
    (fun _ _ => K.C.braid () ()) (fun _ : Fin (n + 2) => ()) a x y
  rw [Fintype.sum_prod_type]
  exact h

/-- **A slot point passes the cable** by the blocks of the passage of its point. -/
theorem cable_slotPoint (n : ℕ) (c : F.Pt) (i : Fin (n + 2)) (e : Matrix Y Unit ℂ) :
    K.cable n * (F.fusedSlotPoint (n := n) c i ⊗ₖ e) =
      ∑ b, (passageBlock K.fpass b c * e) ⊗ₖ F.fusedSlotPoint (n := n) b i := by
  have h := passNatural_mul_kronecker (F.fused.slotMap_passNatural () K.C n i)
    (oneWireBasisPoint (fun _ : Fin 1 => c)) e
  erw [cable_one_basisPoint (K.C.pass ()) c e, one_kronecker_mul_sum] at h
  exact h

/-! ### The reorder of the blocks and the passage of the list wire, uncompressed -/

variable {n : ℕ}

/-- **The passage of the list wire through `Y`, on the fused frame**: the cable, followed by the
coherent exchange `ρ_τ` that brings the blocks into the order of the list wire. -/
def listCable (n : ℕ) (τ : Perm (Fin (n + 2))) :
    Matrix (Y × (Fin (n + 2) → F.Pt)) ((Fin (n + 2) → F.Pt) × Y) ℂ :=
  ((1 : Matrix Y Y ℂ) ⊗ₖ F.fρ n τ) * K.cable n

theorem fρ_unitary (τ : Perm (Fin (n + 2))) : (F.fρ n τ)ᴴ * F.fρ n τ = 1 ∧ F.fρ n τ * (F.fρ n τ)ᴴ = 1 :=
  ⟨mul_eq_one_comm.mp (F.fusedExchange_unitary n τ), F.fusedExchange_unitary n τ⟩

theorem listCable_unitary (τ : Perm (Fin (n + 2))) :
    (K.listCable n τ)ᴴ * K.listCable n τ = 1 ∧ K.listCable n τ * (K.listCable n τ)ᴴ = 1 := by
  obtain ⟨c1, c2⟩ := K.permCable_unitary n
  obtain ⟨r1, r2⟩ := fρ_unitary (F := F) τ
  have k1 : ((1 : Matrix Y Y ℂ) ⊗ₖ F.fρ n τ)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ F.fρ n τ) = 1 := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, r1, Matrix.one_kronecker_one]
  have k2 : ((1 : Matrix Y Y ℂ) ⊗ₖ F.fρ n τ) * ((1 : Matrix Y Y ℂ) ⊗ₖ F.fρ n τ)ᴴ = 1 := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, r2, Matrix.one_kronecker_one]
  unfold listCable
  constructor
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (K.cable n), k1,
      Matrix.one_mul, c1]
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (K.cable n), c2,
      Matrix.one_mul, k2]

variable (sort : Fin (n + 2) → σ) {τ : Perm (Fin (n + 2))}

/-- **The list wire passes `Y` sector to sector**: with `sort ∘ τ = π ∘ sort`, the cable carries the
sector of `sort` to that of `π ∘ sort`, and `ρ_τ` carries it back. -/
theorem listCable_sector (hτ : ∀ i, sort (τ i) = π (sort i)) :
    K.listCable n τ * (F.sortProjection sort ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ F.sortProjection sort) * K.listCable n τ := by
  have hρ : F.fρ n τ * F.sortProjection (fun i => π (sort i)) = F.sortProjection sort * F.fρ n τ := by
    rw [F.fusedExchange_sortProjection n τ]
    congr 2
    funext i
    have := hτ (τ⁻¹ i)
    rw [show τ (τ⁻¹ i) = i from τ.apply_symm_apply i] at this
    exact this.symm
  unfold listCable
  rw [Matrix.mul_assoc, K.cable_sector, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hρ,
    ← Matrix.one_mul (1 : Matrix Y Y ℂ), Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc]

theorem listCable_regular (τ : Perm (Fin (n + 2))) :
    K.listCable n τ * (F.fQ n ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ F.fQ n) * K.listCable n τ := by
  have hρ : F.fρ n τ * F.fQ n = F.fQ n * F.fρ n τ :=
    physicalDistinctTupleProjection_commute F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix
      F.fR_natural τ
  unfold listCable
  rw [Matrix.mul_assoc, K.cable_regular, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hρ,
    ← Matrix.one_mul (1 : Matrix Y Y ℂ), Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc]

theorem oneKron_mul_entry {T U V : Type} [Fintype T] (A : Matrix U T ℂ)
    (c : Matrix (Y × T) (V × Y) ℂ) (y : Y) (u : U) (u' : V) (z : Y) :
    (((1 : Matrix Y Y ℂ) ⊗ₖ A) * c) (y, u) (u', z) = ∑ a, A u a * c (y, a) (u', z) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single y]
  · simp
  · intro y₀ _ hy; simp [Matrix.one_apply, Ne.symm hy]
  · simp

/-- **The unit passes the list wire**: `∑_t P((y', v), (t, y)) = [y' = y]`. -/
theorem listCable_unit (τ : Perm (Fin (n + 2))) (y' : Y) (v : Fin (n + 2) → F.Pt) (y : Y) :
    ∑ t, K.listCable n τ (y', v) (t, y) = if y' = y then 1 else 0 := by
  set ρ : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ := F.fρ n τ with hρ
  have hu : ∑ w, ρ v w = 1 := by
    have := congrFun (F.fusedExchange_unit n τ) v
    simpa [Matrix.mulVec, dotProduct] using this
  unfold listCable
  simp only [oneKron_mul_entry]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, K.cable_unit, mul_ite, mul_one, mul_zero]
  by_cases h : y' = y
  · simp only [h, ite_true]; exact hu
  · simp [h]

theorem kron_succ_cable {T : Type} [Fintype T] [DecidableEq T] (A B : Matrix T T ℂ)
    (c c' : Matrix (Y × T) (T × Y) ℂ) :
    ((1 : Matrix Y Y ℂ) ⊗ₖ (A ⊗ₖ B)) * successiveCablePassage c c' =
      successiveCablePassage (((1 : Matrix Y Y ℂ) ⊗ₖ A) * c) (((1 : Matrix Y Y ℂ) ⊗ₖ B) * c') := by
  ext p q
  obtain ⟨y, u, v⟩ := p
  obtain ⟨⟨u', v'⟩, z⟩ := q
  have hb : ∀ (M : Matrix T T ℂ) (d : Matrix (Y × T) (T × Y) ℂ) (a a' : T),
      passageBlock (((1 : Matrix Y Y ℂ) ⊗ₖ M) * d) a a' = ∑ x, M a x • passageBlock d x a' := by
    intro M d a a'
    ext y₀ z₀
    simp only [passageBlock, oneKron_mul_entry, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  calc (((1 : Matrix Y Y ℂ) ⊗ₖ (A ⊗ₖ B)) * successiveCablePassage c c') (y, (u, v)) ((u', v'), z)
      = ∑ a, ∑ b, (A u a * B v b) * (passageBlock c a u' * passageBlock c' b v') y z := by
        rw [oneKron_mul_entry, Fintype.sum_prod_type]
        rfl
    _ = (passageBlock (((1 : Matrix Y Y ℂ) ⊗ₖ A) * c) u u' *
          passageBlock (((1 : Matrix Y Y ℂ) ⊗ₖ B) * c') v v') y z := by
        rw [hb, hb, Finset.sum_mul_sum]
        simp only [Matrix.sum_apply, smul_mul_smul_comm, Matrix.smul_apply, smul_eq_mul]
    _ = _ := rfl

/-- **The list wire passes `Y` respecting the product of the fused frame.** -/
theorem listCable_mul (τ : Perm (Fin (n + 2))) :
    MatrixPassNatural (successiveCablePassage (K.listCable n τ) (K.listCable n τ)) (K.listCable n τ)
      (F.fusedMul (n + 2)) := by
  have h := K.cable_mul n
  unfold MatrixPassNatural at h ⊢
  unfold listCable
  rw [← kron_succ_cable, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, ← F.fusedMul_exchange n τ, ← Matrix.mul_assoc, ← Matrix.one_mul (1 : Matrix Y Y ℂ),
    Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- **A slot point passes the list wire** by the blocks of its point, arriving at the slot `τ i`. -/
theorem listCable_slotPoint (τ : Perm (Fin (n + 2))) (c : F.Pt) (i : Fin (n + 2)) (e : Matrix Y Unit ℂ) :
    K.listCable n τ * (F.fusedSlotPoint (n := n) c i ⊗ₖ e) =
      ∑ b, (passageBlock K.fpass b c * e) ⊗ₖ F.fusedSlotPoint (n := n) b (τ i) := by
  unfold listCable
  rw [Matrix.mul_assoc, K.cable_slotPoint, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  congr 1
  exact RegularMoves.exchange_slotPoint F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix
    F.fR_natural F.fR_flip τ (oneWireBasisPoint (fun _ => b)) i

/-! ### Compressing a passage to coordinates of a subspace it preserves -/

section Compression

variable {T Kc : Type} [Fintype T] [DecidableEq T] [Fintype Kc] [DecidableEq Kc]

theorem conj_apply (A : Matrix Kc T ℂ) (c : Matrix (Y × T) (T × Y) ℂ) (B : Matrix T Kc ℂ) (y : Y)
    (u u' : Kc) (z : Y) :
    (((1 : Matrix Y Y ℂ) ⊗ₖ A) * c * (B ⊗ₖ (1 : Matrix Y Y ℂ))) (y, u) (u', z) =
      ∑ a, ∑ b, A u a * c (y, a) (b, z) * B b u' := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [kronecker_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [oneKron_mul_entry, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem passageBlock_conj (A : Matrix Kc T ℂ) (c : Matrix (Y × T) (T × Y) ℂ) (B : Matrix T Kc ℂ) (u u' : Kc) :
    passageBlock (((1 : Matrix Y Y ℂ) ⊗ₖ A) * c * (B ⊗ₖ (1 : Matrix Y Y ℂ))) u u' =
      ∑ a, ∑ b, (A u a * B b u') • passageBlock c a b := by
  ext y z
  simp only [passageBlock, conj_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The successive passage of two compressed passages is the compression of the successive
passage. -/
theorem succ_conj (A : Matrix Kc T ℂ) (c : Matrix (Y × T) (T × Y) ℂ) (B : Matrix T Kc ℂ) :
    successiveCablePassage (((1 : Matrix Y Y ℂ) ⊗ₖ A) * c * (B ⊗ₖ (1 : Matrix Y Y ℂ)))
        (((1 : Matrix Y Y ℂ) ⊗ₖ A) * c * (B ⊗ₖ (1 : Matrix Y Y ℂ))) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ (A ⊗ₖ A)) * successiveCablePassage c c * ((B ⊗ₖ B) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  ext p q
  obtain ⟨y, u, v⟩ := p
  obtain ⟨⟨u', v'⟩, z⟩ := q
  rw [conj_apply]
  change (passageBlock (((1 : Matrix Y Y ℂ) ⊗ₖ A) * c * (B ⊗ₖ (1 : Matrix Y Y ℂ))) u u' *
      passageBlock (((1 : Matrix Y Y ℂ) ⊗ₖ A) * c * (B ⊗ₖ (1 : Matrix Y Y ℂ))) v v') y z = _
  rw [passageBlock_conj, passageBlock_conj, Finset.sum_mul]
  simp only [Finset.mul_sum, Finset.sum_mul, smul_mul_smul_comm, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Fintype.sum_prod_type, kronecker_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
  show _ = A u a * A v a' * ((passageBlock c a b * passageBlock c a' b') y z) * (B b u' * B b' v')
  ring

theorem succ_right (B : Matrix T T ℂ) (c : Matrix (Y × T) (T × Y) ℂ) :
    successiveCablePassage (c * (B ⊗ₖ (1 : Matrix Y Y ℂ))) (c * (B ⊗ₖ (1 : Matrix Y Y ℂ))) =
      successiveCablePassage c c * ((B ⊗ₖ B) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  have h := succ_conj (1 : Matrix T T ℂ) c B
  simp only [Matrix.one_kronecker_one, Matrix.one_mul] at h
  exact h

theorem succ_comm (Q : Matrix T T ℂ) (c : Matrix (Y × T) (T × Y) ℂ)
    (hQ : c * (Q ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ Q) * c) :
    successiveCablePassage c c * ((Q ⊗ₖ Q) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ (Q ⊗ₖ Q)) * successiveCablePassage c c := by
  rw [← succ_right, hQ, kron_succ_cable]

/-- **The product law of a compressed passage**: if `c` respects the product `M` and commutes with the
range projection of `E`, and the range is closed under the product, then the compression
`(1 ⊗ Eᴴ) c (E ⊗ 1)` respects the compressed product `Eᴴ M (E ⊗ E)`. -/
theorem compress_mul (c : Matrix (Y × T) (T × Y) ℂ) (E : Matrix T Kc ℂ) (M : Matrix T (T × T) ℂ)
    (iso : Eᴴ * E = 1) (hc : MatrixPassNatural (successiveCablePassage c c) c M)
    (hQ : c * ((E * Eᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ (E * Eᴴ)) * c)
    (clos : E * Eᴴ * M * (E ⊗ₖ E) = M * (E ⊗ₖ E)) :
    MatrixPassNatural
      (successiveCablePassage (((1 : Matrix Y Y ℂ) ⊗ₖ Eᴴ) * c * (E ⊗ₖ (1 : Matrix Y Y ℂ)))
        (((1 : Matrix Y Y ℂ) ⊗ₖ Eᴴ) * c * (E ⊗ₖ (1 : Matrix Y Y ℂ))))
      (((1 : Matrix Y Y ℂ) ⊗ₖ Eᴴ) * c * (E ⊗ₖ (1 : Matrix Y Y ℂ))) (Eᴴ * M * (E ⊗ₖ E)) := by
  unfold MatrixPassNatural at hc ⊢
  have ko : ∀ {U V W : Type} [Fintype V] (X : Matrix U V ℂ) (Z : Matrix V W ℂ),
      (X ⊗ₖ (1 : Matrix Y Y ℂ)) * (Z ⊗ₖ (1 : Matrix Y Y ℂ)) = (X * Z) ⊗ₖ (1 : Matrix Y Y ℂ) := by
    intros; rw [← mul_kronecker_mul, Matrix.one_mul]
  have ok : ∀ {U V W : Type} [Fintype V] (X : Matrix U V ℂ) (Z : Matrix V W ℂ),
      ((1 : Matrix Y Y ℂ) ⊗ₖ X) * ((1 : Matrix Y Y ℂ) ⊗ₖ Z) = (1 : Matrix Y Y ℂ) ⊗ₖ (X * Z) := by
    intros; rw [← mul_kronecker_mul, Matrix.one_mul]
  have hQE : E * Eᴴ * E = E := by rw [Matrix.mul_assoc, iso, Matrix.mul_one]
  have hEE : (E ⊗ₖ E) * (Eᴴ ⊗ₖ Eᴴ) = (E * Eᴴ) ⊗ₖ (E * Eᴴ) := by rw [← mul_kronecker_mul]
  have hQQE : ((E * Eᴴ) ⊗ₖ (E * Eᴴ)) * (E ⊗ₖ E) = E ⊗ₖ E := by rw [← mul_kronecker_mul, hQE]
  rw [succ_conj]
  calc ((1 : Matrix Y Y ℂ) ⊗ₖ Eᴴ) * c * (E ⊗ₖ (1 : Matrix Y Y ℂ)) * ((Eᴴ * M * (E ⊗ₖ E)) ⊗ₖ (1 : Matrix Y Y ℂ))
      = ((1 : Matrix Y Y ℂ) ⊗ₖ Eᴴ) * (c * (M ⊗ₖ (1 : Matrix Y Y ℂ))) * ((E ⊗ₖ E) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
        rw [Matrix.mul_assoc _ (E ⊗ₖ _), ko, ← Matrix.mul_assoc E, ← Matrix.mul_assoc E, clos, ← ko]
        simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix Y Y ℂ) ⊗ₖ (Eᴴ * M)) * (successiveCablePassage c c * ((E ⊗ₖ E) ⊗ₖ (1 : Matrix Y Y ℂ))) := by
        rw [hc, ← ok]; simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix Y Y ℂ) ⊗ₖ (Eᴴ * M)) * (successiveCablePassage c c *
          ((((E * Eᴴ) ⊗ₖ (E * Eᴴ)) * (E ⊗ₖ E)) ⊗ₖ (1 : Matrix Y Y ℂ))) := by rw [hQQE]
    _ = ((1 : Matrix Y Y ℂ) ⊗ₖ (Eᴴ * M)) * ((1 : Matrix Y Y ℂ) ⊗ₖ ((E * Eᴴ) ⊗ₖ (E * Eᴴ))) *
          successiveCablePassage c c * ((E ⊗ₖ E) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
        rw [← ko, ← Matrix.mul_assoc (successiveCablePassage c c), succ_comm _ c hQ]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [ok, ← hEE]
        simp only [← Matrix.mul_assoc, ok]

/-- **The unit law of a compressed passage**: if `c (q ⊗ e) = e ⊗ q` for a vector `q`, and `c`
commutes with the range projection of `E`, then the compression carries `Eᴴ q` across. -/
theorem compress_unit (c : Matrix (Y × T) (T × Y) ℂ) (E : Matrix T Kc ℂ) (iso : Eᴴ * E = 1)
    (hQ : c * ((E * Eᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ (E * Eᴴ)) * c)
    (q : Matrix T Unit ℂ) (hq : ∀ e : Matrix Y Unit ℂ, c * (q ⊗ₖ e) = e ⊗ₖ q) (e : Matrix Y Unit ℂ) :
    ((1 : Matrix Y Y ℂ) ⊗ₖ Eᴴ) * c * (E ⊗ₖ (1 : Matrix Y Y ℂ)) * ((Eᴴ * q) ⊗ₖ e) = e ⊗ₖ (Eᴴ * q) := by
  calc ((1 : Matrix Y Y ℂ) ⊗ₖ Eᴴ) * c * (E ⊗ₖ (1 : Matrix Y Y ℂ)) * ((Eᴴ * q) ⊗ₖ e)
      = ((1 : Matrix Y Y ℂ) ⊗ₖ Eᴴ) * (c * ((E * Eᴴ) ⊗ₖ (1 : Matrix Y Y ℂ))) * (q ⊗ₖ e) := by
        rw [Matrix.mul_assoc _ (E ⊗ₖ _), ← mul_kronecker_mul, Matrix.one_mul, ← Matrix.mul_assoc,
          show (E * Eᴴ * q) ⊗ₖ e = ((E * Eᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * (q ⊗ₖ e) by
            rw [← mul_kronecker_mul, Matrix.one_mul]]
        simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix Y Y ℂ) ⊗ₖ (Eᴴ * (E * Eᴴ))) * (c * (q ⊗ₖ e)) := by
        rw [hQ, ← Matrix.mul_assoc ((1 : Matrix Y Y ℂ) ⊗ₖ Eᴴ), ← mul_kronecker_mul, Matrix.one_mul,
          Matrix.mul_assoc]
    _ = _ := by
        rw [hq, ← Matrix.mul_assoc, iso, Matrix.one_mul, ← mul_kronecker_mul, Matrix.one_mul]

end Compression

/-! ### The passage of the list wire, in the coordinates of the algebra of numberings -/

section ListWire

variable (sort : Fin (n + 2) → σ) {k : ℕ} (R : F.SlotResolution sort k)
  (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (eX : ∀ s, F.X s ≃ F.X (π s))

include full eX in
/-- The wire `L_{π(s)}` has as many numbers as `L_s`. -/
theorem slotCount_perm (s : σ) : F.slotCount sort s = F.slotCount sort (π s) := by
  rw [full, full]; exact Fintype.card_congr (eX s)

/-- **The permutation acts on the numbers**: the number `j` of `L_s` goes to the number `j` of
`L_{π(s)}`. -/
def numShift (s : σ) : Fin (F.slotCount sort s) → Fin (F.slotCount sort (π s)) :=
  Fin.cast (slotCount_perm sort full eX s)

/-- **The reorder of the slots**: the slot of the number `j` of `L_s` goes to the slot of the number
`j` of `L_{π(s)}`; the blocks of the wires `L_{π(s)}` that leave the cable are brought by it into the
order of the list wire, the order inside each block being kept. -/
def tau : Perm (Fin (n + 2)) :=
  (slotSigma sort).trans ((Equiv.sigmaCongr π (fun s => finCongr (slotCount_perm sort full eX s))).trans
    (slotSigma sort).symm)

theorem tau_slotAt (s : σ) (j : Fin (F.slotCount sort s)) :
    tau sort full eX (F.slotAt sort s j) = F.slotAt sort (π s) (numShift sort full eX s j) := by
  simp [tau, slotAt, numShift, Equiv.sigmaCongr]

theorem sort_tau (i : Fin (n + 2)) : sort (tau sort full eX i) = π (sort i) := by
  simp only [tau, Equiv.trans_apply]
  rw [slotSigma_symm_sort sort]
  simp [Equiv.sigmaCongr, slotSigma_fst]

/-- The coordinates of the algebra of numberings in the fused frame: `E = J ι`. -/
def listCoords : Matrix (Fin (n + 2) → F.Pt) (Fin k) ℂ := F.sectorMat sort * R.ι

theorem E_iso : (listCoords sort R)ᴴ * listCoords sort R = 1 := by
  rw [listCoords, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (F.sectorMat sort)ᴴ,
    F.sectorMat_iso sort, Matrix.one_mul, R.iso]

theorem E_range : listCoords sort R * (listCoords sort R)ᴴ =
    F.sortProjection sort * F.fQ n * F.sortProjection sort := by
  rw [listCoords, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc R.ι, R.range_fused,
    ← F.sectorMat_range sort]
  simp only [Matrix.mul_assoc]

theorem listCable_range :
    K.listCable n (tau sort full eX) * ((listCoords sort R * (listCoords sort R)ᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ (listCoords sort R * (listCoords sort R)ᴴ)) * K.listCable n (tau sort full eX) := by
  have ko : ∀ (X Z : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ),
      (X * Z) ⊗ₖ (1 : Matrix Y Y ℂ) = (X ⊗ₖ (1 : Matrix Y Y ℂ)) * (Z ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    intros; rw [← mul_kronecker_mul, Matrix.one_mul]
  have ok : ∀ (X Z : Matrix (Fin (n + 2) → F.Pt) (Fin (n + 2) → F.Pt) ℂ),
      (1 : Matrix Y Y ℂ) ⊗ₖ (X * Z) = ((1 : Matrix Y Y ℂ) ⊗ₖ X) * ((1 : Matrix Y Y ℂ) ⊗ₖ Z) := by
    intros; rw [← mul_kronecker_mul, Matrix.one_mul]
  have hs := K.listCable_sector sort (sort_tau sort full eX)
  have hr := K.listCable_regular (tau sort full eX)
  rw [E_range, ko, ko, ok, ok]
  simp only [← Matrix.mul_assoc]
  rw [hs, Matrix.mul_assoc _ (K.listCable n _), hr, ← Matrix.mul_assoc, Matrix.mul_assoc _ (K.listCable n _),
    hs]
  simp only [Matrix.mul_assoc]

/-- **The passage `P_{NY}` of the list wire through `Y`, restricted to the algebra of numberings**:
the factors pass `Y` one after the other, each by its `f_s`, the blocks are reordered by the passages
among the wires, and the result is read in the coordinates of `N`. -/
def Pn : Matrix (Y × Fin k) (Fin k × Y) ℂ :=
  ((1 : Matrix Y Y ℂ) ⊗ₖ (listCoords sort R)ᴴ) * K.listCable n (tau sort full eX) * (listCoords sort R ⊗ₖ (1 : Matrix Y Y ℂ))

theorem Pn_unitary : (K.Pn sort R full eX)ᴴ * K.Pn sort R full eX = 1 ∧
    K.Pn sort R full eX * (K.Pn sort R full eX)ᴴ = 1 :=
  compressedPass_unitary _ _ (E_iso sort R) (K.listCable_unitary _) (K.listCable_range sort R full eX)

theorem sortProjection_idem' : F.sortProjection sort * F.sortProjection sort = F.sortProjection sort := by
  rw [← F.sectorMat_range sort, Matrix.mul_assoc, ← Matrix.mul_assoc (F.sectorMat sort)ᴴ,
    F.sectorMat_iso sort, Matrix.one_mul]

theorem E_adj_sort : (listCoords sort R)ᴴ * F.sortProjection sort = (listCoords sort R)ᴴ := by
  rw [listCoords, Matrix.conjTranspose_mul, Matrix.mul_assoc, sectorMat_adj_sort]

/-- The constant vector of the fused frame. -/
def onesCol : Matrix (Fin (n + 2) → F.Pt) Unit ℂ := Matrix.of fun _ _ => 1

theorem E_adj_ones : (listCoords sort R)ᴴ * onesCol (F := F) (n := n) =
    Matrix.of fun t (_ : Unit) => (R.ιᴴ *ᵥ F.frameUnit sort) t := by
  rw [listCoords, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← F.sectorMat_unit sort]
  ext t u
  simp [onesCol, Matrix.mul_apply, Matrix.mulVec, dotProduct]

theorem listCable_ones (e : Matrix Y Unit ℂ) :
    K.listCable n (tau sort full eX) * (onesCol (F := F) (n := n) ⊗ₖ e) = e ⊗ₖ onesCol (F := F) (n := n) := by
  ext ⟨y', v⟩ ⟨u₁, u₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [kronecker_apply, onesCol, Matrix.of_apply, one_mul, mul_one]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, K.listCable_unit, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

/-- **The unit of `N` passes `Y`** (Lemma 14.26(ii)(a), (ii)(e)). -/
theorem Pn_unit (y' : Y) (v : Fin k) (y : Y) :
    ∑ t, (R.ιᴴ *ᵥ F.frameUnit sort) t * K.Pn sort R full eX (y', v) (t, y) =
      if y' = y then (R.ιᴴ *ᵥ F.frameUnit sort) v else 0 := by
  set e : Matrix Y Unit ℂ := Matrix.of fun y'' _ => if y'' = y then 1 else 0 with he
  have h := compress_unit (K.listCable n (tau sort full eX)) (listCoords sort R) (E_iso sort R)
    (K.listCable_range sort R full eX) onesCol (K.listCable_ones sort full eX) e
  rw [E_adj_ones] at h
  have hv := congrFun (congrFun h (y', v)) ((), ())
  have l : (K.Pn sort R full eX * ((Matrix.of fun t (_ : Unit) => (R.ιᴴ *ᵥ F.frameUnit sort) t) ⊗ₖ e))
      (y', v) ((), ()) = ∑ t, (R.ιᴴ *ᵥ F.frameUnit sort) t * K.Pn sort R full eX (y', v) (t, y) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_eq_single y]
    · simp [he, mul_comm]
    · intro y₀ _ hy; simp [he, hy]
    · simp
  have r : (e ⊗ₖ (Matrix.of fun t (_ : Unit) => (R.ιᴴ *ᵥ F.frameUnit sort) t)) (y', v) ((), ()) =
      if y' = y then (R.ιᴴ *ᵥ F.frameUnit sort) v else 0 := by
    simp [he]
  rw [← l, ← r]
  exact hv

theorem E_compMul : (listCoords sort R)ᴴ * F.fusedMul (n + 2) * (listCoords sort R ⊗ₖ listCoords sort R) = F.compMulOf sort R.ι := by
  rw [R.compMulOf_eq, frameMul_eq_sectorMat, listCoords, Matrix.conjTranspose_mul, mul_kronecker_mul]
  simp only [Matrix.mul_assoc]

theorem E_closure : listCoords sort R * (listCoords sort R)ᴴ * F.fusedMul (n + 2) * (listCoords sort R ⊗ₖ listCoords sort R) =
    F.fusedMul (n + 2) * (listCoords sort R ⊗ₖ listCoords sort R) := by
  have hin : R.ι * F.compMulOf sort R.ι = F.frameMul sort * (R.ι ⊗ₖ R.ι) := by
    ext c ⟨x, z⟩
    rw [Matrix.mul_apply, R.mulIn, Matrix.mul_apply, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by
      rw [kronecker_apply]; ring
  have hJJ : F.sectorMat sort ⊗ₖ F.sectorMat sort =
      (F.sortProjection sort ⊗ₖ F.sortProjection sort) * (F.sectorMat sort ⊗ₖ F.sectorMat sort) := by
    rw [← mul_kronecker_mul, sort_sectorMat]
  calc listCoords sort R * (listCoords sort R)ᴴ * F.fusedMul (n + 2) * (listCoords sort R ⊗ₖ listCoords sort R)
      = F.sectorMat sort * (R.ι * F.compMulOf sort R.ι) := by
        rw [← E_compMul sort R, listCoords]; simp only [Matrix.mul_assoc]
    _ = F.sectorMat sort * (F.sectorMat sort)ᴴ * F.fusedMul (n + 2) *
          ((F.sectorMat sort ⊗ₖ F.sectorMat sort) * (R.ι ⊗ₖ R.ι)) := by
        rw [hin, frameMul_eq_sectorMat]; simp only [Matrix.mul_assoc]
    _ = F.sortProjection sort * (F.fusedMul (n + 2) * ((F.sortProjection sort ⊗ₖ F.sortProjection sort) *
          ((F.sectorMat sort ⊗ₖ F.sectorMat sort) * (R.ι ⊗ₖ R.ι)))) := by
        rw [F.sectorMat_range sort, ← Matrix.mul_assoc (F.sortProjection sort ⊗ₖ _), ← hJJ]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [fusedMul_sort_apply, ← Matrix.mul_assoc, sortProjection_idem', ← fusedMul_sort_apply,
          ← Matrix.mul_assoc (F.sortProjection sort ⊗ₖ _), ← hJJ, listCoords, mul_kronecker_mul]

/-- **The passage of `N` respects its product** (Lemma 14.26(ii)(a)). -/
theorem Pn_mul : MatrixPassNatural (successiveCablePassage (K.Pn sort R full eX) (K.Pn sort R full eX))
    (K.Pn sort R full eX) (F.compMulOf sort R.ι) := by
  rw [← E_compMul sort R]
  exact compress_mul _ _ _ (E_iso sort R) (K.listCable_mul _) (K.listCable_range sort R full eX)
    (E_closure sort R)

/-- **The passages `f_s`, in the basis of `L_{π(s)}` on both sides** (the input label `a` of `L_s` read as
`eX s a`). -/
def passOf (s : σ) : Matrix (Y × F.X (π s)) (F.X (π s) × Y) ℂ :=
  fun p q => K.fpass (p.1, ⟨π s, p.2⟩) (⟨s, (eX s).symm q.1⟩, q.2)

theorem passageBlock_passOf (s : σ) (b : F.X (π s)) (x : F.X s) :
    passageBlock (K.passOf eX s) b (eX s x) = passageBlock K.fpass ⟨π s, b⟩ ⟨s, x⟩ := by
  ext y z
  simp [passOf, passageBlock]

/-- **A numbered label passes `Y`**: the label `x` of `L_s` numbered `j` arrives as the labels of
`L_{π(s)}` numbered `j`, by the blocks of `f_s` (Lemma 14.26(ii)(b), first equation). -/
theorem Pn_slide (s : σ) (j : Fin (F.slotCount sort s)) (x : F.X s) (e : Matrix Y Unit ℂ) :
    K.Pn sort R full eX * (StepsNumberedAlgebra.col (famγ R s j x) ⊗ₖ e) =
      ∑ b, (passageBlock (K.passOf eX s) b (eX s x) * e) ⊗ₖ StepsNumberedAlgebra.col (famγ R (π s) (numShift sort full eX s j) b) := by
  set c : F.Pt := ⟨s, x⟩
  set i := F.slotAt sort s j
  have hcol : StepsNumberedAlgebra.col (famγ R s j x) = (listCoords sort R)ᴴ * F.fusedSlotPoint (n := n) c i := by
    rw [col_famγ, compSlotImage, listCoords, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hcol' : ∀ b : F.X (π s), StepsNumberedAlgebra.col (famγ R (π s) (numShift sort full eX s j) b) =
      (listCoords sort R)ᴴ * F.fusedSlotPoint (n := n) ⟨π s, b⟩ (tau sort full eX i) := by
    intro b
    rw [col_famγ, compSlotImage, listCoords, Matrix.conjTranspose_mul, Matrix.mul_assoc, tau_slotAt]
  have hQ : listCoords sort R * (listCoords sort R)ᴴ * F.fusedSlotPoint (n := n) c i =
      F.sortProjection sort * F.fusedSlotPoint (n := n) c i := by
    rw [E_range, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (F.fQ n),
      F.fusedRegular_sortProjection n sort, Matrix.mul_assoc, F.fusedSlotPoint_supported c i,
      ← Matrix.mul_assoc, sortProjection_idem']
  have hs := K.listCable_sector sort (sort_tau sort full eX)
  calc K.Pn sort R full eX * (StepsNumberedAlgebra.col (famγ R s j x) ⊗ₖ e)
      = ((1 : Matrix Y Y ℂ) ⊗ₖ (listCoords sort R)ᴴ) * (K.listCable n (tau sort full eX) *
          (F.sortProjection sort ⊗ₖ (1 : Matrix Y Y ℂ))) * (F.fusedSlotPoint (n := n) c i ⊗ₖ e) := by
        rw [hcol, Pn, Matrix.mul_assoc _ (listCoords sort R ⊗ₖ _), ← mul_kronecker_mul, Matrix.one_mul,
          ← Matrix.mul_assoc (listCoords sort R), hQ, show (F.sortProjection sort * F.fusedSlotPoint (n := n) c i) ⊗ₖ e =
            (F.sortProjection sort ⊗ₖ (1 : Matrix Y Y ℂ)) * (F.fusedSlotPoint (n := n) c i ⊗ₖ e) by
              rw [← mul_kronecker_mul, Matrix.one_mul]]
        simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix Y Y ℂ) ⊗ₖ (listCoords sort R)ᴴ) * (K.listCable n (tau sort full eX) *
          (F.fusedSlotPoint (n := n) c i ⊗ₖ e)) := by
        rw [hs, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, E_adj_sort, Matrix.mul_assoc]
    _ = ∑ b : F.Pt, (passageBlock K.fpass b c * e) ⊗ₖ
          ((listCoords sort R)ᴴ * F.fusedSlotPoint (n := n) b (tau sort full eX i)) := by
        rw [K.listCable_slotPoint, Matrix.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← mul_kronecker_mul, Matrix.one_mul]
    _ = _ := by
        rw [sum_sigma_eq _ (π s)]
        · refine Finset.sum_congr rfl fun b _ => ?_
          rw [passageBlock_passOf, hcol']
        · intro b hb
          rw [K.fpass_shift b c hb, Matrix.zero_mul, Matrix.zero_kronecker]

/-- **Lemma 14.26(ii)(a), (b), (e) as a passage of the list wire**: for a family that passes `Y` with
the permutation `π`, the passage of the list wire through `Y`, restricted to the algebra of numberings,
is unitary, carries the unit across, respects the product, and carries the label of `L_s` numbered `j`
to the labels of `L_{π(s)}` numbered `j`. -/
def permPass : ListPass (famAlg R) (famWires R full) π eX (numShift sort full eX) Y where
  p := K.passOf eX
  Pn := K.Pn sort R full eX
  proj := by simp [famAlg]
  reg := by simp [famAlg]
  iso := by rw [(K.Pn_unitary sort R full eX).1]; simp [famAlg]
  coiso := by rw [(K.Pn_unitary sort R full eX).2]; simp [famAlg]
  unit := fun y' v y => K.Pn_unit sort R full eX y' v y
  mul := by
    intro y' v x y'' y
    have hm : K.Pn sort R full eX * (F.compMulOf sort R.ι ⊗ₖ (1 : Matrix Y Y ℂ)) =
        ((1 : Matrix Y Y ℂ) ⊗ₖ F.compMulOf sort R.ι) *
          successiveCablePassage (K.Pn sort R full eX) (K.Pn sort R full eX) := K.Pn_mul sort R full eX
    have h := congrFun (congrFun hm (y', v)) ((x, y''), y)
    have l : (K.Pn sort R full eX * (F.compMulOf sort R.ι ⊗ₖ (1 : Matrix Y Y ℂ))) (y', v) ((x, y''), y) =
        ∑ t, K.Pn sort R full eX (y', v) (t, y) * F.compMulOf sort R.ι t (x, y'') := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_eq_single y]
      · simp
      · intro y₀ _ hy; simp [Matrix.one_apply, hy]
      · simp
    have r : (((1 : Matrix Y Y ℂ) ⊗ₖ F.compMulOf sort R.ι) *
        successiveCablePassage (K.Pn sort R full eX) (K.Pn sort R full eX)) (y', v) ((x, y''), y) =
        ∑ y₁, ∑ s', ∑ t, K.Pn sort R full eX (y₁, s') (y'', y) * K.Pn sort R full eX (y', t) (x, y₁) *
          F.compMulOf sort R.ι v (t, s') := by
      rw [oneKron_mul_entry, Fintype.sum_prod_type]
      simp only [successiveCablePassage, passageBlock, Matrix.mul_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl fun t _ => Finset.sum_comm).trans ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y₁ _ => ?_
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    change ∑ t, K.Pn sort R full eX (y', v) (t, y) * F.compMulOf sort R.ι t (x, y'') =
      ∑ y₁, ∑ s', ∑ t, K.Pn sort R full eX (y₁, s') (y'', y) * K.Pn sort R full eX (y', t) (x, y₁) *
        F.compMulOf sort R.ι v (t, s')
    rw [← l, ← r]
    exact h
  slide := fun s j x e => by
    simp only [famWires]
    exact K.Pn_slide sort R full eX s j x e

end ListWire

end PermPasses

end SymPlGH.Paper.StepsPermuted
