module

public import SymPlGH.Evaluation.Frames.CodeLibrary
public import SymPlGH.Core.Code.CodeDiagramWordCrossingMatrix
public import SymPlGH.Core.SuccessiveCarrierPassage
public import SymPlGH.Core.Checkerboard.CheckerboardSourceCubeProduct
public import SymPlGH.Core.ProbeHalfBraidCableNaturality
public import SymPlGH.Core.OrderedCablePassageUnitarity
public import SymPlGH.Core.OrderedBlockExchange
public import SymPlGH.Core.Physical.PhysicalRegularCentralPoints
public import SymPlGH.Evaluation.Frames.PointReader
public import SymPlGH.Core.OneWireCopyPointBasis

/-!
# The frame of a code as a carrier of the code

See Lemma 13.19: the slots of the frame are copies of the code, and the code passes the
frame slot by slot, crossings extending to words by cabling. For one code `s` of a `CodeFamily`,
the passage of one code wire through `q` frame slots is the inverse of the cable of `q` code wires
through one wire, `framePass q = (orderedCablePassage (cross s s) q)ᴴ`. It is unitary, a magic array,
and satisfies the half-braid of the code with itself, so the frame is a carrier of the code
(`CodeFamily.frameCarrier`, a carrier of the single-code family `CodeFamily.single`).

The cable of the `n + 2` frame slots through the frame is the coherent block exchange of the regular
product of `s` (`CodeFamily.physicalCableBlockExchange_eq_frame`, from
`wordCrossing_eq_physicalCableBlockExchange`), and a point carried by the point flips passes the
frame as the identity (`CodeFamily.frame_pointTransparent`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.CopyPartition
open scoped Matrix Kronecker

variable {U A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- The adjoint of a reindexed matrix passage is the reindexed carrier passage of the adjoint. -/
theorem reindexMatrixPassage_conjTranspose {V : Type} (e : V ≃ U) (p : Matrix (A × U) (U × A) ℂ) :
    (reindexMatrixPassage e p)ᴴ = reindexCarrierPassage e pᴴ := by
  simp only [reindexMatrixPassage, reindexCarrierPassage, Matrix.conjTranspose_submatrix]

/-- The blocks of a reindexed carrier passage are the reindexed blocks. -/
theorem passageBlock_reindexCarrier (e : B ≃ A) (p : Matrix (A × U) (U × A) ℂ) (a b : U) :
    passageBlock (reindexCarrierPassage e p) a b = (passageBlock p a b).submatrix e e := rfl

/-- Relabelling the carrier keeps the magic array of a passage. -/
theorem checkerboard_reindexCarrier [Fintype U] [DecidableEq U] (e : B ≃ A)
    {p : Matrix (A × U) (U × A) ℂ} (h : CheckerboardBlockProjections p) :
    CheckerboardBlockProjections (reindexCarrierPassage e p) where
  hermitian a x := by rw [passageBlock_reindexCarrier]; exact (h.hermitian a x).submatrix e
  rowProduct a x z := by
    simp only [passageBlock_reindexCarrier, Matrix.submatrix_mul_equiv, h.rowProduct]
    split_ifs <;> simp
  columnProduct x a c := by
    simp only [passageBlock_reindexCarrier, Matrix.submatrix_mul_equiv, h.columnProduct]
    split_ifs <;> simp
  rowSum a := by
    have := h.rowSum a
    ext i j
    simp only [passageBlock_reindexCarrier, Matrix.sum_apply, Matrix.submatrix_apply]
    rw [← Matrix.sum_apply, this]
    simp only [Matrix.one_apply, e.injective.eq_iff]
  columnSum x := by
    have := h.columnSum x
    ext i j
    simp only [passageBlock_reindexCarrier, Matrix.sum_apply, Matrix.submatrix_apply]
    rw [← Matrix.sum_apply, this]
    simp only [Matrix.one_apply, e.injective.eq_iff]

/-- Relabelling the carrier keeps a half-braid. -/
theorem probeHalfBraid_reindexCarrier {P Q : Type} [Fintype P] [Fintype Q] (e : B ≃ A)
    {C : Matrix (Q × P) (P × Q) ℂ} {p : Matrix (A × P) (P × A) ℂ} {q : Matrix (A × Q) (Q × A) ℂ}
    (h : ProbeHalfBraid C p q) :
    ProbeHalfBraid C (reindexCarrierPassage e p) (reindexCarrierPassage e q) := by
  intro a u b v
  ext i j
  have := congrFun (congrFun (h a u b v) (e i)) (e j)
  simp only [Matrix.sum_apply, Matrix.smul_apply, passageBlock_reindexCarrier,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_apply] at this ⊢
  exact this

namespace CodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) (s : σ)

/-- The family consisting of the single code `s` of `F`. -/
def single : CodeFamily Unit where
  X _ := F.X s
  cross _ _ := F.cross s s
  unitary _ _ := F.unitary s s
  magic _ _ := F.magic s s
  unitFlip _ _ := F.unitFlip s s
  opposite _ _ := F.opposite s s
  braid _ _ _ := F.braid s s s
  fixesCopy _ := F.fixesCopy s

/-- The passage of one wire of the code `s` through `q` frame slots. -/
def framePass (q : ℕ) : Matrix ((Fin q → F.X s) × F.X s) (F.X s × (Fin q → F.X s)) ℂ :=
  (orderedCablePassage (F.cross s s) q)ᴴ

/-- The frame passage is unitary. -/
theorem framePass_unitary (q : ℕ) :
    (F.framePass s q)ᴴ * F.framePass s q = 1 ∧ F.framePass s q * (F.framePass s q)ᴴ = 1 := by
  have h := orderedCablePassage_unitary (F.cross s s) (F.unitary s s).1 (F.unitary s s).2 q
  simp only at h
  refine ⟨?_, ?_⟩
  · rw [framePass, Matrix.conjTranspose_conjTranspose]; exact h.2
  · rw [framePass, Matrix.conjTranspose_conjTranspose]; exact h.1

/-- The frame passage on `q + 1` slots is the successive passage of the frame passage on `q` slots
    and the self-crossing, reindexed. -/
theorem framePass_succ (q : ℕ) :
    F.framePass s (q + 1) = reindexCarrierPassage (Fin.appendEquiv q 1).symm
      (successiveCarrierPassage (F.framePass s q) (F.framePass s 1)) := by
  rw [framePass, orderedCablePassage_append, reindexMatrixPassage_conjTranspose]
  congr 1
  simp only [successiveCarrierPassage, framePass, Matrix.conjTranspose_conjTranspose]

/-- The passage of one wire of `s` through one frame slot is the self-passage of `s`. -/
theorem framePass_one :
    F.framePass s 1 = reindexCarrierPassage (oneCodeIndex (F.X s)) (F.cross s s) := by
  rw [framePass, orderedCablePassage_one, reindexMatrixPassage_conjTranspose, ← F.opposite s s]

/-- The frame passage on `q + 1` slots has checkerboard block projections. -/
theorem framePass_magic (q : ℕ) : CheckerboardBlockProjections (F.framePass s (q + 1)) := by
  induction q with
  | zero => rw [framePass_one]; exact checkerboard_reindexCarrier _ (F.magic s s)
  | succ q ih =>
    rw [framePass_succ]
    refine checkerboard_reindexCarrier _ (ih.successiveCarrier ?_)
    rw [framePass_one]; exact checkerboard_reindexCarrier _ (F.magic s s)

/-- The self-crossing and the frame passage on `q + 1` slots satisfy the probe half-braid relation. -/
theorem framePass_braid (q : ℕ) :
    ProbeHalfBraid (F.cross s s) (F.framePass s (q + 1)) (F.framePass s (q + 1)) := by
  have one : ProbeHalfBraid (F.cross s s) (F.framePass s 1) (F.framePass s 1) := by
    rw [framePass_one]; exact probeHalfBraid_reindexCarrier _ (F.braid s s s)
  induction q with
  | zero => exact one
  | succ q ih =>
    rw [framePass_succ]
    exact probeHalfBraid_reindexCarrier _ (ih.successiveCarrier one)

/-- **The frame is a carrier of its code**: the `n + 2` slots of the frame of `s`, passed by `s`
slot by slot. -/
def frameCarrier (n : ℕ) : (F.single s).Carrier (Fin (n + 2) → F.X s) where
  pass _ := F.framePass s (n + 2)
  unitary _ := F.framePass_unitary s (n + 2)
  magic _ := F.framePass_magic s (n + 1)
  braid _ _ := F.framePass_braid s (n + 1)

/-- The two-site seed whose exchange is the self-passage of `s`. -/
def selfSeed : CodeDiagramSeed (F.X s) where
  mul := 0
  unit := 0
  vacuum := 0
  exchange := F.selfPorts s

/-- The exchange passage of the self seed is the self-crossing of the sort. -/
theorem selfSeed_exchangePassage : (F.selfSeed s).exchangePassage = F.cross s s := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rfl

/-- **The exchange of two frames is the cable of the frame through itself**: the coherent block
exchange of the regular product of `s` is the ordered cable of `n + 2` code wires through the
frame carrier. -/
theorem physicalCableBlockExchange_eq_frame (n : ℕ) :
    physicalCableBlockExchange (n := n) (F.selfPorts s) (F.selfPorts_square s) (F.selfPorts_braid s) =
      orderedCablePassage (F.framePass s (n + 2)) (n + 2) := by
  refine (wordCrossing_eq_physicalCableBlockExchange (F.selfSeed s) (F.selfPorts_square s)
    (F.selfPorts_braid s) (F.selfPorts_adjoint s) n).symm.trans ?_
  simp only [CodeDiagramSeed.wordCrossing, selfSeed_exchangePassage]
  rfl

variable {s} {p : F.X s}

/-- At a point carried by the point flips, the row of the point of the cabled self-passage is
literal. -/
theorem orderedCablePassage_pointRow (flips : F.PointFlips s p) (q : ℕ)
    (u v : Fin q → F.X s) (z : F.X s) :
    orderedCablePassage (F.cross s s) q (p, u) (v, z) = if u = v ∧ z = p then 1 else 0 := by
  induction q generalizing z with
  | zero =>
    rw [orderedCablePassage_zero_eq]
    simp [reindexMatrixPassage, unitCarrierPassage, Subsingleton.elim u v, Matrix.one_apply, eq_comm]
  | succ q ih =>
    rw [orderedCablePassage_append (F.cross s s) q 1]
    obtain ⟨⟨u₀, u₁⟩, rfl⟩ := (Fin.appendEquiv q 1).surjective u
    obtain ⟨⟨v₀, v₁⟩, rfl⟩ := (Fin.appendEquiv q 1).surjective v
    simp only [reindexMatrixPassage, Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map,
      Equiv.coe_refl, id, Equiv.symm_apply_apply, successiveCablePassage, passageBlock,
      Matrix.mul_apply, orderedCablePassage_one]
    simp only [ih, ite_and, ite_mul, one_mul, zero_mul, (Fin.appendEquiv q 1).injective.eq_iff,
      Prod.mk.injEq]
    by_cases h₀ : u₀ = v₀
    · subst h₀
      simp only [↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ, flips s, Prod.mk.injEq,
        (oneCodeIndex (F.X s)).injective.eq_iff]
      by_cases h₁ : u₁ = v₁ <;> by_cases hz : z = p <;> simp [h₁, hz, eq_comm]
    · simp [h₀]

/-- **A point carried by the point flips is transparent to the frame** (Lemma 13.19): the code point
`e_p` passes the frame of `s` as the identity. -/
theorem frame_pointTransparent (flips : F.PointFlips s p) (n : ℕ) :
    MatrixPassNatural unitCarrierPassage (orderedCablePassage (F.framePass s (n + 2)) 1)
      (oneWireBasisPoint (fun _ : Fin 1 => p)) := by
  unfold MatrixPassNatural
  ext ⟨h, w⟩ ⟨⟨⟩, h'⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, oneWireBasisPoint, Matrix.one_apply,
    unitCarrierPassage, orderedCablePassage_one, reindexMatrixPassage, framePass]
  rw [show (oneCodeIndex (F.X s)) (fun _ => p) = p from rfl, F.orderedCablePassage_pointRow flips]
  by_cases hw : w = fun _ => p
  · subst hw
    by_cases hh : h = h' <;> simp [hh, eq_comm, oneCodeIndex]
  · have hw' : (oneCodeIndex (F.X s)) w ≠ p := fun e =>
      hw (funext fun i => by rw [Subsingleton.elim i 0]; exact e)
    simp [hw, hw']

end CodeFamily

end SymPlGH.Evaluation.Frames
