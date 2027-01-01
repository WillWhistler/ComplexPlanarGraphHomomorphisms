module

public import SymPlGH.Even.Record.ActionReaderLine

/-!
# The natural action of a code on a letter passes the frame

Section 13 (the action `θ: D_s ⊗ Y → Y` of a code on a letter is
natural), Lemma 13.19.

A reader `ρ : F.Reader P s` is natural for the passage of every code `t` through `Y`: moving a
wire of `t` through `Y` and then reading `Y` by `ρ` equals reading first and passing the wire through
the line of `s` and through `Y` (`Reader.natural`). This file carries the same identity to the cable
of the frame and to its compression on a slot resolution.

* `PassReaderNatural pass line ρ`: the block form of the identity, for a passage `pass` of a code
  through `Y` and its passage `line` through the line of `s`.
* `cablePass_readerNatural`: it holds for the cable of the frame when it holds for every slot.
* `passReaderNatural_iff`: the matrix form `pass (1 ⊗ ρₓ) = ∑ₓ' (ρₓ' ⊗ 1) pass (Lₓ'ₓ ⊗ 1)`.
* `compressed_passReaderNatural`: it passes to the compression by coordinates `ι` of a range
  commuting with the cable.
* `compPass_readerNatural`: for a reader of a carrier, on a slot resolution, the compressed passage
  of the frame through the carrier and through the line of `s`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Even.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Opened
open scoped Matrix Kronecker

section Generic

variable {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

/-- **Naturality of a reader for a passage** (block form of `Reader.natural`): the passage `pass`
of a code through `Y`, followed by the reader `ρ`, is the reader followed by the passage through `Y`
and the passage `line` through the line of the reader. -/
def PassReaderNatural {U : Type} [Fintype U] (pass : Matrix (Y × U) (U × Y) ℂ)
    (line : Matrix (Z × U) (U × Z) ℂ) (ρ : Z → Matrix Y Y ℂ) : Prop :=
  ∀ a c x, passageBlock pass a c * ρ x =
    ∑ b, ∑ x', passageBlock line b c x' x • (ρ x' * passageBlock pass a b)

/-- **Naturality of a reader for the cable**: slotwise naturality gives the naturality for the
cabled passage. -/
theorem cablePass_readerNatural (ρ : Z → Matrix Y Y ℂ) : ∀ {k : ℕ} {C : Fin k → Type}
    [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)] (P : ∀ i, Matrix (Y × C i) (C i × Y) ℂ)
    (L : ∀ i, Matrix (Z × C i) (C i × Z) ℂ), (∀ i, PassReaderNatural (P i) (L i) ρ) →
    PassReaderNatural (cablePass P) (cablePass L) ρ
  | 0, C, _, _, P, L, _ => by
    intro a c x
    have one : ∀ a c : ∀ i : Fin 0, C i, cableBlocks P a c = 1 := fun _ _ => by simp [cableBlocks]
    have oneL : ∀ a c : ∀ i : Fin 0, C i, cableBlocks L a c = 1 := fun _ _ => by simp [cableBlocks]
    simp only [passageBlock_cablePass, one, oneL, Matrix.one_mul, Matrix.mul_one, Matrix.one_apply]
    rw [Fintype.sum_unique]
    simp [ite_smul]
  | k + 1, C, _, _, P, L, nat => by
    intro a c x
    have ih := cablePass_readerNatural ρ (fun i => P i.succ) (fun i => L i.succ) (fun i => nat i.succ)
      (fun i => a i.succ) (fun i => c i.succ)
    have split : ∀ f : (∀ i, C i) → Matrix Y Y ℂ,
        ∑ b, f b = ∑ b₀, ∑ b' : (∀ i : Fin k, C i.succ), f (Fin.cons b₀ b') := by
      intro f
      rw [← (Fin.consEquiv C).sum_comp, Fintype.sum_prod_type]
      rfl
    simp only [passageBlock_cablePass] at ih ⊢
    rw [cableBlocks_succ, Matrix.mul_assoc, ih x, split]
    simp only [cableBlocks_succ, Fin.cons_zero, Fin.cons_succ]
    simp only [Matrix.mul_sum, Matrix.mul_smul, ← Matrix.mul_assoc, nat 0 (a 0) (c 0)]
    simp only [Matrix.sum_mul, Matrix.smul_mul, Finset.smul_sum, smul_smul, Matrix.mul_apply,
      Finset.sum_smul, Matrix.mul_assoc]
    refine (Finset.sum_congr rfl fun b' _ => Finset.sum_comm).trans ?_
    refine Finset.sum_comm.trans ?_
    refine Finset.sum_congr rfl fun b₀ _ => Finset.sum_congr rfl fun b' _ => ?_
    refine Finset.sum_comm.trans ?_
    exact Finset.sum_congr rfl fun x'' _ => Finset.sum_congr rfl fun x' _ => by rw [mul_comm]

/-- The slice of a passage through the line at two points of the line. -/
def lineSlice {U : Type} (line : Matrix (Z × U) (U × Z) ℂ) (x' x : Z) : Matrix U U ℂ :=
  Matrix.of fun b c => line (x', b) (c, x)

/-- **The matrix form of the naturality of a reader**. -/
theorem passReaderNatural_iff {U : Type} [Fintype U] [DecidableEq U] (pass : Matrix (Y × U) (U × Y) ℂ)
    (line : Matrix (Z × U) (U × Z) ℂ) (ρ : Z → Matrix Y Y ℂ) :
    PassReaderNatural pass line ρ ↔ ∀ x, pass * ((1 : Matrix U U ℂ) ⊗ₖ ρ x) =
      ∑ x', (ρ x' ⊗ₖ (1 : Matrix U U ℂ)) * pass * (lineSlice line x' x ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  have lhs : ∀ x (y : Y) (a c : U) (y' : Y), (pass * ((1 : Matrix U U ℂ) ⊗ₖ ρ x)) (y, a) (c, y') =
      (passageBlock pass a c * ρ x) y y' := by
    intro x y a c y'
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, passageBlock, ite_mul]
  have rhs : ∀ x (y : Y) (a c : U) (y' : Y),
      (∑ x', (ρ x' ⊗ₖ (1 : Matrix U U ℂ)) * pass * (lineSlice line x' x ⊗ₖ (1 : Matrix Y Y ℂ))) (y, a) (c, y') =
      (∑ b, ∑ x', passageBlock line b c x' x • (ρ x' * passageBlock pass a b)) y y' := by
    intro x y a c y'
    simp only [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, lineSlice, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, passageBlock,
      mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x' _ => ?_
    simp only [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  constructor
  · intro h x
    ext ⟨y, a⟩ ⟨c, y'⟩
    rw [lhs, rhs, h]
  · intro h a c x
    ext y y'
    rw [← lhs, ← rhs, h]

/-- The slice of a compressed passage is the compressed slice. -/
theorem lineSlice_compress {T K : Type} [Fintype T] [Fintype K] (CL : Matrix (Z × T) (T × Z) ℂ)
    (ι : Matrix T K ℂ) (x' x : Z) :
    lineSlice (((1 : Matrix Z Z ℂ) ⊗ₖ ιᴴ) * CL * (ι ⊗ₖ (1 : Matrix Z Z ℂ))) x' x =
      ιᴴ * lineSlice CL x' x * ι := by
  ext w u
  simp only [lineSlice, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun x₁ _ => Finset.sum_eq_single x' (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
  simp only [ite_true]

/-- **Compression keeps the naturality of a reader**, for coordinates `ι` whose range projection
commutes with the passage through `Y`. -/
theorem compressed_passReaderNatural {T K : Type} [Fintype T] [DecidableEq T] [Fintype K]
    [DecidableEq K] (C : Matrix (Y × T) (T × Y) ℂ) (CL : Matrix (Z × T) (T × Z) ℂ) (ι : Matrix T K ℂ)
    (ρ : Z → Matrix Y Y ℂ) (iso : ιᴴ * ι = 1)
    (comm : C * ((ι * ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ (ι * ιᴴ)) * C)
    (nat : PassReaderNatural C CL ρ) :
    PassReaderNatural (((1 : Matrix Y Y ℂ) ⊗ₖ ιᴴ) * C * (ι ⊗ₖ (1 : Matrix Y Y ℂ)))
      (((1 : Matrix Z Z ℂ) ⊗ₖ ιᴴ) * CL * (ι ⊗ₖ (1 : Matrix Z Z ℂ))) ρ := by
  rw [passReaderNatural_iff] at nat ⊢
  intro x
  simp only [lineSlice_compress]
  have swapIn : (ι ⊗ₖ (1 : Matrix Y Y ℂ)) * ((1 : Matrix K K ℂ) ⊗ₖ ρ x) =
      ((1 : Matrix T T ℂ) ⊗ₖ ρ x) * (ι ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one, Matrix.one_mul]
  have swapOut : ∀ x', ((1 : Matrix Y Y ℂ) ⊗ₖ ιᴴ) * (ρ x' ⊗ₖ (1 : Matrix T T ℂ)) =
      (ρ x' ⊗ₖ (1 : Matrix K K ℂ)) * ((1 : Matrix Y Y ℂ) ⊗ₖ ιᴴ) := by
    intro x'
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one, Matrix.one_mul]
  have absorb : ((1 : Matrix Y Y ℂ) ⊗ₖ ιᴴ) * C * ((ι * ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ ιᴴ) * C := by
    rw [Matrix.mul_assoc, comm, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      ← Matrix.mul_assoc, iso, Matrix.one_mul]
  calc ((1 : Matrix Y Y ℂ) ⊗ₖ ιᴴ) * C * (ι ⊗ₖ (1 : Matrix Y Y ℂ)) * ((1 : Matrix K K ℂ) ⊗ₖ ρ x)
      = ((1 : Matrix Y Y ℂ) ⊗ₖ ιᴴ) * (C * ((1 : Matrix T T ℂ) ⊗ₖ ρ x)) * (ι ⊗ₖ (1 : Matrix Y Y ℂ)) := by
        rw [Matrix.mul_assoc _ (ι ⊗ₖ _), swapIn]
        simp only [Matrix.mul_assoc]
    _ = ∑ x', ((1 : Matrix Y Y ℂ) ⊗ₖ ιᴴ) * ((ρ x' ⊗ₖ (1 : Matrix T T ℂ)) * C *
          (lineSlice CL x' x ⊗ₖ (1 : Matrix Y Y ℂ))) * (ι ⊗ₖ (1 : Matrix Y Y ℂ)) := by
        rw [nat x, Matrix.mul_sum, Matrix.sum_mul]
    _ = _ := by
        refine Finset.sum_congr rfl fun x' _ => ?_
        calc ((1 : Matrix Y Y ℂ) ⊗ₖ ιᴴ) * ((ρ x' ⊗ₖ (1 : Matrix T T ℂ)) * C *
              (lineSlice CL x' x ⊗ₖ (1 : Matrix Y Y ℂ))) * (ι ⊗ₖ (1 : Matrix Y Y ℂ))
            = (ρ x' ⊗ₖ (1 : Matrix K K ℂ)) * (((1 : Matrix Y Y ℂ) ⊗ₖ ιᴴ) * C *
                ((lineSlice CL x' x * ι) ⊗ₖ (1 : Matrix Y Y ℂ))) := by
              simp only [Matrix.mul_assoc]
              rw [kron_mul_left_split (lineSlice CL x' x) ι (1 : Matrix Y Y ℂ),
                ← Matrix.mul_assoc ((1 : Matrix Y Y ℂ) ⊗ₖ ιᴴ), swapOut]
              simp only [Matrix.mul_assoc]
          _ = (ρ x' ⊗ₖ (1 : Matrix K K ℂ)) * (((1 : Matrix Y Y ℂ) ⊗ₖ ιᴴ) * C *
                ((ι * ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * ((lineSlice CL x' x * ι) ⊗ₖ (1 : Matrix Y Y ℂ))) := by
              rw [absorb]
          _ = _ := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
              simp only [Matrix.mul_assoc, Matrix.mul_one]

end Generic

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}

/-- The reader of a carrier is natural for the passage of every code, through the carrier and the
line of its code. -/
theorem reader_passNatural {Y : Type} [Fintype Y] [DecidableEq Y] {P : F.Carrier Y} {s : σ}
    (ρ : F.Reader P s) (t : σ) : PassReaderNatural (P.pass t) ((F.lineCarrier s).pass t) ρ.proj :=
  fun a c x => ρ.natural t a c x

variable {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ} (R : F.SlotResolution sort k)

/-- **The coaction of a natural reader passes the reference** (Lemmas 13.23 and 13.19): on a slot
resolution, the reader of a carrier is natural for the compressed passage of the frame through the
carrier and through the line of its code. -/
theorem compPass_readerNatural {Y : Type} [Fintype Y] [DecidableEq Y] {P : F.Carrier Y} {s : σ}
    (ρ : F.Reader P s) :
    PassReaderNatural (F.compPass P sort R.ι) (F.compPass (F.lineCarrier s) sort R.ι) ρ.proj :=
  compressed_passReaderNatural _ _ R.ι ρ.proj R.iso (R.comm P)
    (cablePass_readerNatural ρ.proj _ _ fun i => reader_passNatural ρ (sort i))

end SymPlGH.Even.Record
