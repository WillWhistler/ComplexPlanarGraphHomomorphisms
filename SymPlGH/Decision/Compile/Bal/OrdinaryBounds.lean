module

public import SymPlGH.Decision.Compile.Bal.OrdinaryFrame
public import SymPlGH.Decision.Compile.Bal.OrdinaryRealization
public import SymPlGH.Decision.Compile.Bal.OrdinaryOrderBound
public import SymPlGH.Decision.Compile.Bal.OrdPal.LiftClasses
public import SymPlGH.Evaluation.Frames.FrameDimensions

/-!
# The dimension bounds of the ordinary branch at the replica

Theorem 43.9: the code has at most `q` points by the rank decomposition of Theorem 17.5.
Thus the regular frame has dimension at most `k = q!` by Lemma 13.28. The bound of Theorem 43.9 is
used with one generator `P` of
dimension at most `p = kq`, `q` the order of the replicated core.

* The copy basis of a code is orthonormal and spans its supported points, which lie in the range of the code
  isometry, so the code has at most as many copy points as atoms, and at most as many atoms as coordinates
  (`CopyCoordinates.k_le_finrank`, `codePK_supported_finrank_le`, `card_atoms_le`); at the replica the copy
  points are at most the order of the replica lift (`replica_k_le`).
* A word of the frame category is realized on `N · |T|` coordinates (`frame_realization_card`); a range of a
  one-summand object of the envelope on at most as many (`envelope_card_one`, `ambient_wordRange_card_le`,
  `ambient_zDetector_card_le`).
* A normal-form lift of a sheet has as many classes as the code (`OrdPal.nCls_eq_order` through the lift of the
  unscaled matrix), so the order of its mixed replica with `ordDeg c` digits is the literal size of the replica of
  the code, at most `ordQ c` (`replica_order_le_ordQ`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

variable (pf : SymPlGH.Decision.Compile.Bal.OrdPal.PeriodFn)

open CategoryTheory Matrix SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Assembly
open SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.FrameCat
open SymPlGH.Evaluation.Frames.CodeOpeningCoordinates SymPlGH.Evaluation.Ordinary SymPlGH.FiniteType
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Run
open SymPlGH.Decision.ReplicaDatum
open Idempotents SymPlGH.CompactOpening SymPlGH.IdempotentCompletion

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

/-! ### The copy points of a code -/

/-- **The copy basis of a code has at most the dimension of its supported points**: it is orthonormal and
spans them. -/
theorem CopyCoordinates.k_le_finrank {F : Alphabet Unit} {T : Passage F} {Kin : CodeOpeningInput T}
    (B : CopyCoordinates Kin) :
    B.k ≤ Module.finrank ℂ (SymPlGH.CopyPartition.frobeniusSupportedPoints Kin.code) := by
  have hli : LinearIndependent ℂ B.e := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have h := congrArg (fun v => ((B.e j)ᴴ * v) () ()) hc
    simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.sum_apply, Matrix.smul_apply, B.orth, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Matrix.mul_zero,
      Matrix.zero_apply] at h
    exact h
  have h := finrank_span_eq_card hli
  rw [B.span, Fintype.card_fin] at h
  exact h.ge

/-- **The supported points of the code projection lie in the range of the code isometry**, of dimension the
number of atoms. -/
theorem codePK_supported_finrank_le {n : ℕ} (C : CodeAtoms (Fin n)) :
    Module.finrank ℂ (SymPlGH.CopyPartition.frobeniusSupportedPoints (codePK C)) ≤ Fintype.card C.A := by
  let φ : Matrix C.A Unit ℂ →ₗ[ℂ] Matrix (Fin n × Fin n) Unit ℂ :=
    { toFun := fun v => codeIso C * v
      map_add' := fun v w => Matrix.mul_add _ _ _
      map_smul' := fun c v => Matrix.mul_smul _ _ _ }
  have hle : SymPlGH.CopyPartition.frobeniusSupportedPoints (codePK C) ≤ LinearMap.range φ := by
    intro a ha
    change codePK C * a = a at ha
    exact ⟨(codeIso C)ᴴ * a, by
      change codeIso C * ((codeIso C)ᴴ * a) = a
      rw [← Matrix.mul_assoc]
      exact ha⟩
  calc Module.finrank ℂ (SymPlGH.CopyPartition.frobeniusSupportedPoints (codePK C))
      ≤ Module.finrank ℂ (LinearMap.range φ) := Submodule.finrank_mono hle
    _ ≤ Module.finrank ℂ (Matrix C.A Unit ℂ) := LinearMap.finrank_range_le φ
    _ = Fintype.card C.A := by simp [Module.finrank_matrix]

/-- A code on `n` coordinates has at most `n` atoms. -/
theorem card_atoms_le {n : ℕ} (C : CodeAtoms (Fin n)) : Fintype.card C.A ≤ n := by
  have h := C.dim
  rw [Fintype.card_fin] at h
  calc Fintype.card C.A ≤ Fintype.card C.A * C.d := Nat.le_mul_of_pos_right _ C.d_pos
    _ = n := h

section Replica

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (Lf : OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
  (frt : OrdinaryFRT M) (R : Lf.ReplicaDigits) {x₀ : Fin (copyCoordinates (replicaKin Lf hdiag scale frt R)).k}
  (Dr : PhysicalRule (replicaKin Lf hdiag scale frt R) _ x₀) (hlin : Dr.IsLinear) (r₀ : ℕ) (c₀ : ℂ)

/-- **The code of the replica has at most as many copy points as the order of the replica lift.** -/
theorem replica_k_le : (replicaFrameInput Lf hdiag scale frt R Dr hlin r₀ c₀).k ≤ (Lf.replicaMat R).order :=
  ((CopyCoordinates.k_le_finrank (copyCoordinates (replicaKin Lf hdiag scale frt R))).trans
    (codePK_supported_finrank_le (liftAtoms (Lf.replicaMat R) (R.frt frt)))).trans
    (card_atoms_le _)

end Replica

/-! ### The realized dimensions of the frame ambient -/

/-- **A word of the frame category is realized on `N · |T|` coordinates.** -/
theorem frame_realization_card (U : FrameCat.Input) (T : Word Unit) :
    Fintype.card ((realization U).obj (ofWord U T)).bim.ι = U.N * Fintype.card (Word.Index U.F₁.dim T) := by
  change Fintype.card (Fin U.N × Word.Index U.F₁.dim T) = _
  rw [Fintype.card_prod, Fintype.card_fin]

/-- The realization of a one-summand object of the envelope is that of its summand. -/
theorem envelope_card_one {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {A : Type} [Ring A] [Algebra ℂ A]
    [StarRing A] {F : RefFrobenius A} (G : BimFunctor d F) (Y : C) :
    Fintype.card (G.envelope.obj ((Mat_.embedding C).obj Y)).bim.ι = Fintype.card (G.obj Y).bim.ι := by
  change Fintype.card (Σ _ : PUnit, (G.obj Y).bim.ι) = _
  rw [Fintype.card_sigma, Finset.univ_unique, Finset.sum_singleton]

/-- **A word of the frame ambient is realized on at most `N · |T|` coordinates.** -/
theorem ambient_wordRange_card_le (U : FrameCat.Input) (S T : Word Unit) :
    Fintype.card ((ambientRealization U S).obj (wordRange U S T)).bim.ι ≤
      U.N * Fintype.card (Word.Index U.F₁.dim T) :=
  (card_robj_le (realization U).envelope (wordRange U S T).obj).trans
    (le_of_eq ((envelope_card_one (realization U) (ofWord U T)).trans (frame_realization_card U T)))

/-- **The detector of the frame ambient is realized on at most `N · |S|` coordinates.** -/
theorem ambient_zDetector_card_le {U : FrameCat.Input} {S : Word Unit} {P : Word.Mat U.F₁.dim S S}
    (hP : P ∈ U.F₁.homSpan S S) (hPP : P * P = P) (hPs : Pᴴ = P) :
    Fintype.card ((ambientRealization U S).obj (zDetector hP hPP hPs).obj).bim.ι ≤
      U.N * Fintype.card (Word.Index U.F₁.dim S) :=
  (card_robj_le (realization U).envelope (zDetector hP hPP hPs).obj.obj).trans
    (le_of_eq ((envelope_card_one (realization U) (ofWord U S)).trans (frame_realization_card U S)))

/-! ### The order of the replica against the code -/

/-- **The replica of a normal-form lift has order at most `ordQ c`**: the lift has as many classes as the code,
so the order of its mixed replica with `ordDeg c` digits is the literal size `qOf c` of the replica of the code. -/
theorem replica_order_le_ordQAt {c : SheetCode} {q : ℕ} {P : SymPlGH.GHStatement.Presentation q}
    (hd : Denotes c (.ordinary P)) {s : P.field.K} (hs : s ≠ 0)
    (Lf : OrdinaryLift fun x y => P.field.complexEmbedding ((s • Matrix.of P.interaction.table) x y))
    (R : Lf.ReplicaDigits) (hR : R.d = OrdPal.ordDegAt pf c) : (Lf.replicaMat R).order ≤ ordQAt pf c := by
  obtain ⟨-, hr, hc, L', hL, he⟩ := hd
  have hμ : P.field.complexEmbedding s ≠ 0 := (map_ne_zero _).mpr hs
  let Lf' := OrdPal.ordinaryLiftSmul Lf (P.field.complexEmbedding s)⁻¹ (inv_ne_zero hμ)
    (D' := fun x y => P.field.complexEmbedding (P.interaction.table x y)) (fun x y => by
      simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, map_mul]
      field_simp)
  have hn : OrdPal.nCls c = Lf'.order := OrdPal.nCls_eq_order Lf' hL hr hc he
  calc (Lf.replicaMat R).order = Lf.order ^ R.d := rfl
    _ = OrdPal.nCls c ^ OrdPal.ordDegAt pf c := by rw [hn, hR]; rfl
    _ = OrdPal.qOfAt pf c := rfl
    _ ≤ ordQAt pf c := le_max_right _ _

end SymPlGH.Decision.Compile.Bal
