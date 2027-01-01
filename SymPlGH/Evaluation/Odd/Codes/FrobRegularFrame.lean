module

public import SymPlGH.Evaluation.Odd.Codes.FrobFrameCode
public import SymPlGH.Core.HermitianProjectionCoordinates

/-!
# The regular frame of a family of Frobenius codes (Section 13)

Lemma 13.19 (the full frame `A` has `n_s` slots of each sort and multiplies slotwise, using the symmetries to
interleave the factors; in coordinates it is the function algebra on all tuples `u`, with orthonormal point
indicators, a special dagger Frobenius algebra; it splits by the equality patterns, the regular part `K = OA`
consists of bijective lists `u_s : [n_s] → X_s`, and the squared norm of `1_K` counts the regular lists and is
positive).

In the code diagrams of a family of Frobenius codes:

* on any word, the regular part of the slotwise product and of the units, cut by the regular projection, is a special
  dagger Frobenius algebra (`regularFrob`): its reading in coordinates is COPY on the regular points (`read_regMul`,
  `read_regUnit`), whose laws follow from those of COPY since the indicator of the regular points is central for COPY;
  it is a code of Section 13 (`regularCode`);
* the frame word of coordinates `C` lists the sorts of all their points (`frameWord`), so that the slots of a sort are
  indexed by its points (`framePos`); the regular frame is the code on it (`frameCode`); the squared norm of its unit
  counts the regular points (`frameCode_unit_norm`), and is positive since the points in their places form a regular
  point (`regular_framePoint`);
* a resolution of the regular frame is an isometry onto its support (`FrameResolution`), and one exists
  (`exists_frameResolution`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_apply)
open SymPlGH.Record.Direct (copyProduct unitColumn)
open scoped Matrix Kronecker

/-! ### Points with given entries -/

section Points

variable {σ : Type} (X : σ → Type)

/-- The point of a word with given entries of the sorts of its letters. -/
def pointOf : ∀ (w : List σ) (g : Fin w.length → Σ s, X s), (∀ p, (g p).1 = w.get p) → wordOf X w
  | [], _, _ => ()
  | _ :: w, g, hg => (cast (congrArg X (hg ⟨0, Nat.succ_pos _⟩)) (g ⟨0, Nat.succ_pos _⟩).2,
      pointOf w (fun i => g i.succ) fun i => hg i.succ)

/-- The entries of the coordinate built from slot values are those values. -/
theorem entry_pointOf : ∀ (w : List σ) (g : Fin w.length → Σ s, X s) (hg : ∀ p, (g p).1 = w.get p),
    entry X w (pointOf X w g hg) = g
  | [], _, _ => funext fun p => p.elim0
  | c :: w, g, hg => by
      funext p
      cases p using Fin.cases with
      | zero =>
          show (⟨c, cast (congrArg X (hg ⟨0, Nat.succ_pos _⟩)) (g ⟨0, Nat.succ_pos _⟩).2⟩ : Σ s, X s) = g 0
          exact (Sigma.ext (hg 0).symm (cast_heq _ _)).trans rfl
      | succ i =>
          show entry X w (pointOf X w (fun i => g i.succ) fun i => hg i.succ) i = g i.succ
          rw [entry_pointOf w]

end Points

namespace FrobCodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} (C : F.Coords)

/-! ### COPY cut by a central indicator -/

section Literal

variable {Y : Type} [Fintype Y] [DecidableEq Y] (q : Y → Prop) [DecidablePred q]

/-- A diagonal indicator tensored with the identity is the indicator of the first coordinate. -/
theorem dInd_kronecker_one {Z : Type} [Fintype Z] [DecidableEq Z] :
    dInd q ⊗ₖ (1 : Matrix Z Z ℂ) = dInd fun ab : Y × Z => q ab.1 := by
  rw [← diagonal_one, diagonal_kronecker_diagonal]
  congr 1
  funext ab
  rw [mul_one]

/-- The identity tensored with an indicator is the indicator of the second coordinate. -/
theorem one_kronecker_dInd {Z : Type} [Fintype Z] [DecidableEq Z] :
    (1 : Matrix Z Z ℂ) ⊗ₖ dInd q = dInd fun ab : Z × Y => q ab.2 := by
  rw [← diagonal_one, diagonal_kronecker_diagonal]
  congr 1
  funext ab
  rw [one_mul]

/-- The COPY product intertwines an indicator on the first factor with the indicator. -/
theorem copyProduct_mul_dInd_kronecker_one :
    copyProduct Y * (dInd q ⊗ₖ (1 : Matrix Y Y ℂ)) = dInd q * copyProduct Y := by
  rw [dInd_kronecker_one]
  ext z ⟨a, b⟩
  rw [mul_diagonal, diagonal_mul]
  simp only [copyProduct]
  by_cases h : a = z ∧ b = z
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · simp [h]

/-- The COPY product intertwines an indicator on the second factor with the indicator. -/
theorem copyProduct_mul_one_kronecker_dInd :
    copyProduct Y * ((1 : Matrix Y Y ℂ) ⊗ₖ dInd q) = dInd q * copyProduct Y := by
  rw [one_kronecker_dInd]
  ext z ⟨a, b⟩
  rw [mul_diagonal, diagonal_mul]
  simp only [copyProduct]
  by_cases h : a = z ∧ b = z
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · simp [h]

/-- Diagonal indicator matrices are idempotent. -/
theorem dInd_idem : dInd q * dInd q = dInd q := by
  rw [dInd_mul_dInd]
  exact dInd_congr fun _ => and_self_iff

/-- **COPY cut by an indicator is special dagger Frobenius** on the support of the indicator. -/
theorem frobenius_dInd : SpecialDaggerFrobeniusMatrix (dInd q * copyProduct Y) (dInd q * unitColumn Y) (dInd q) :=
  specialDaggerFrobeniusMatrix_project (copyProduct Y) (unitColumn Y) (dInd q) (copyProduct_frobenius Y)
    (dInd_conjTranspose q) (dInd_idem q) (copyProduct_mul_dInd_kronecker_one q) (copyProduct_mul_one_kronecker_dInd q)

/-- An indicator supports the COPY product with the COPY unit. -/
theorem supported_dInd : SupportedUnitalProduct (dInd q) (dInd q * copyProduct Y) (dInd q * unitColumn Y) where
  output := by rw [← Matrix.mul_assoc, dInd_idem]
  left_input := by
    rw [Matrix.mul_assoc, copyProduct_mul_dInd_kronecker_one, ← Matrix.mul_assoc, dInd_idem]
  right_input := by
    rw [Matrix.mul_assoc, copyProduct_mul_one_kronecker_dInd, ← Matrix.mul_assoc, dInd_idem]
  unitSupport := by rw [← Matrix.mul_assoc, dInd_idem]
  leftUnit := (frobenius_dInd q).leftUnit
  rightUnit := (frobenius_dInd q).rightUnit
  assoc := (frobenius_dInd q).assoc

end Literal

/-- The squared norm of the cut constant column counts the points of the cut. -/
theorem literal_unit_norm {Y : Type} [Fintype Y] [DecidableEq Y] (q : Y → Prop) [DecidablePred q] :
    (dInd q * unitColumn Y)ᴴ * (dInd q * unitColumn Y) = (Fintype.card {y // q y} : ℂ) • (1 : Matrix Unit Unit ℂ) := by
  ext ⟨⟩ ⟨⟩
  rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Fintype.card_subtype, Finset.card_filter]
  push_cast
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [conjTranspose_apply, diagonal_mul]
  by_cases h : q y <;> simp [h]

/-- The pair multiplication of a matrix reindexed by the word append equivalence returns the
    matrix. -/
theorem wordPairMul_submatrix {X : σ → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)] {w : List σ}
    (A : Matrix (wordOf X w) (wordOf X w × wordOf X w) ℂ) : wordPairMul (A.submatrix id (wordAppend X w w)) = A := by
  ext z x
  simp

/-! ### The regular frame algebra on a word -/

namespace Coords

/-- **The regular product reads as COPY on the regular points.** -/
theorem read_regMul (w : List σ) :
    C.read (w ++ w) w (F.wordMul w ≫ F.injProj w) =
      (dInd (Regular C.X w) * copyProduct (wordOf C.X w)).submatrix id (wordAppend C.X w w) := by
  rw [C.read_comp, read_injProj, read_wordMul]
  rfl

/-- **The regular unit reads as the indicator of the regular points.** -/
theorem read_regUnit (w : List σ) :
    C.read [] w (F.wordUnit w ≫ F.injProj w) = dInd (Regular C.X w) * unitColumn (wordOf C.X w) := by
  rw [C.read_comp, read_injProj, read_wordUnit]
  rfl

/-- The regular part of a word is a Frobenius word algebra. -/
theorem regular_wordFrob (w : List σ) :
    WordFrob w 1 (C.read w w (F.injProj w)) (C.read (w ++ w) w (F.wordMul w ≫ F.injProj w))
      (C.read [] w (F.wordUnit w ≫ F.injProj w)) := by
  rw [read_injProj, read_regMul, read_regUnit]
  refine WordFrob.of_kron (dInd_idem _) (dInd_conjTranspose _) ?_ ?_
  · rw [wordPairMul_submatrix]
    exact supported_dInd _
  · rw [wordPairMul_submatrix]
    exact frobenius_dInd _

end Coords

/-- **The regular frame algebra on a word** (Section 13): the slotwise product and the units cut by the regular
projection form a special dagger Frobenius algebra in the code diagrams. -/
theorem regularFrob (w : List σ) :
    F.DiagFrob w (F.injProj w) (F.wordMul w ≫ F.injProj w) (F.wordUnit w ≫ F.injProj w) := by
  obtain ⟨C⟩ := F.nonempty_coords
  exact DiagFrob.of_read C (C.regular_wordFrob w)

/-- **The regular frame on a word as a code** (Section 13). -/
def regularCode (w : List σ) : FrobCode := (F.regularFrob w).toFrobCode

namespace Coords

/-- **The squared norm of the regular unit is the number of regular points**, as a closed diagram. -/
theorem regularUnit_norm_diagram (w : List σ) :
    (F.wordUnit w ≫ F.injProj w) ≫ (Diag.monoidalDagger F).adjoint (F.wordUnit w ≫ F.injProj w) =
      (Fintype.card {u // Regular C.X w u} : ℂ) • 𝟙 (⟨[]⟩ : F.Diag) := by
  apply C.read_injective
  rw [C.read_comp, C.read_adjoint, read_regUnit, map_smul, C.read_id]
  exact literal_unit_norm _

/-- **The squared norm of the unit of the regular frame counts the regular points** (Section 13). -/
theorem regularCode_unit_norm (w : List σ) :
    ((F.regularCode w).ηᴴ * (F.regularCode w).η) () () = Fintype.card {u // Regular C.X w u} := by
  have e : (F.regularCode w).ηᴴ * (F.regularCode w).η =
      (Fintype.card {u // Regular C.X w u} : ℂ) • (1 : Matrix Unit Unit ℂ) :=
    congrArg mat (C.regularUnit_norm_diagram w)
  rw [e]
  simp

end Coords

/-! ### The frame word of the coordinates -/

namespace Coords

/-- The points of the coordinates, numbered. -/
def framePoint : Fin (Fintype.card (Σ s, C.X s)) ≃ Σ s, C.X s := (Fintype.equivFin _).symm

/-- **The frame word**: the sorts of all points of the coordinates (Section 13, `n_s = |X_s|` slots of each sort). -/
abbrev frameWord : List σ := List.ofFn fun i => (C.framePoint i).1

/-- **The places of the points in the frame word.** -/
def framePos : (Σ s, C.X s) ≃ Fin C.frameWord.length :=
  C.framePoint.symm.trans (finCongr List.length_ofFn.symm)

/-- The letter of the frame word at the position of a slot is its sort. -/
theorem frameWord_get (a : Σ s, C.X s) : C.frameWord.get (C.framePos a) = a.1 := by
  rw [List.get_ofFn]
  simp [framePos]

/-- **The regular frame** of the codes (Section 13), the code on the frame word. -/
def frameCode : FrobCode := F.regularCode C.frameWord

/-- **The points in their places form a regular point of the frame word.** -/
theorem regular_framePoint :
    Regular C.X C.frameWord (pointOf C.X C.frameWord (fun p => C.framePos.symm p) fun p => by
      rw [← frameWord_get C (C.framePos.symm p), Equiv.apply_symm_apply]) := by
  rw [Regular, entry_pointOf]
  exact C.framePos.symm.injective

/-- **The squared norm of the unit of the regular frame counts the regular points, and is positive** (Section 13). -/
theorem frameCode_unit_norm :
    (C.frameCode.ηᴴ * C.frameCode.η) () () = Fintype.card {u // Regular C.X C.frameWord u} ∧
      0 < Fintype.card {u // Regular C.X C.frameWord u} :=
  ⟨C.regularCode_unit_norm C.frameWord, Fintype.card_pos_iff.2 ⟨⟨_, C.regular_framePoint⟩⟩⟩

/-- **A resolution of the regular frame**: orthonormal coordinates of its support. -/
structure FrameResolution (k : ℕ) where
  ι : Matrix C.frameCode.H (Fin k) ℂ
  iso : ιᴴ * ι = 1
  range : ι * ιᴴ = C.frameCode.P

/-- The regular frame of a code family admits a resolution in orthonormal coordinates. -/
theorem exists_frameResolution : ∃ k, Nonempty (C.FrameResolution k) := by
  obtain ⟨k, E, h1, h2⟩ := hermitianProjection_coordinates C.frameCode.P C.frameCode.idem C.frameCode.adj
  exact ⟨k, ⟨⟨E, h1, h2⟩⟩⟩

end Coords

end FrobCodeFamily

end SymPlGH.Evaluation.Odd.Codes
