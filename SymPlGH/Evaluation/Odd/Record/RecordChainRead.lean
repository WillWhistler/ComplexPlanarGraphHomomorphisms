module

public import SymPlGH.Evaluation.Odd.Record.RecordChainRealize
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedBimHom
public import SymPlGH.Evaluation.Odd.Fine.CmpPairRead

@[expose] public section

attribute [local simp] Function.swap

/-!
# The reading of opened record maps along a column chain (Lemma 15.17)

Lemma 15.17 (the realization `F_B(f)` at the last pair of slots, the base change along the
column chain `K`), Lemma 15.17 (the states of the opened words read in the coordinates of the
codes).

Let the reference of a record datum be the target of a column chain `C` (`Fine.RefChain`, `Kᴴ K = c • 1`) and let
`eu`, `ev` be coordinates of two record words. The **chain wire** `W_u (K ⊗ 1)` carries the opening over the old
reference into the opened record word. A matrix `V` between the opened words is **wired** to `f` when
`V W_u (K ⊗ 1) = W_v (K ⊗ 1) f` (`ChainWired`); the **pullback** `c⁻¹ (W_v (K ⊗ 1))ᴴ V W_u (K ⊗ 1)` (`chainPull`)
then is `f`.

* `chainPull_of_wired`, `chainPull_mul`, `chainPull_conjTranspose`: the pullback recovers the wired map, is
  multiplicative when the right factor is wired, and takes adjoints to adjoints for every matrix (`c` is real, since
  `Kᴴ K` is Hermitian). Hence no wiredness of adjoints is needed for the adjoint law.
* `chainWired_realize`: the realization along the chain of a left-linear map is wired to the map; wiredness is kept
  by products, sums, scalars and the identity.
* `chainRead`: the reading of an opened record map, the reading at the last two slots (`Fine.cmpRead`) of the
  pullback of its value at the unit; `chainRead_eq`, `chainRead_ocomp`, `chainRead_oadj`, `chainRead_realize`: the
  reading of a wired value with a reading, multiplicativity, the adjoint law, and the reading of a realization.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {Rr : RecordDatum L}
  {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ}
  {R : F.SlotResolution sort k} {m' : Matrix (Fin Rr.rdim) (Fin Rr.rdim × Fin Rr.rdim) ℂ}
  {η' : Matrix (Fin Rr.rdim) Unit ℂ} (C : RefChain R m' η')
  {Y Z W : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] [Fintype W] [DecidableEq W]
  {u v w : List (Fin Rr.letters)}

/-- **The chain wire** `W_u (K ⊗ 1)`: the opening over the old reference carried into the opened record word. -/
def chainWireAt (eu : WordIdx Rr.letterDim u ≃ Y) : Matrix (Rr.Reg × WordIdx Rr.letterDim u) (Fin k × Y) ℂ :=
  wordWire eu * (C.K ⊗ₖ (1 : Matrix Y Y ℂ))

/-- The chain wire is an isometry up to the factor `c`. -/
theorem chainWireAt_iso (eu : WordIdx Rr.letterDim u ≃ Y) : (chainWireAt C eu)ᴴ * chainWireAt C eu = C.c • 1 := by
  rw [chainWireAt, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (wordWire eu)ᴴ, wordWire_iso,
    Matrix.one_mul, Matrix.conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul, C.iso,
    Matrix.one_mul, Matrix.smul_kronecker, Matrix.one_kronecker_one]

variable (eu : WordIdx Rr.letterDim u ≃ Y) (ev : WordIdx Rr.letterDim v ≃ Z) (ew : WordIdx Rr.letterDim w ≃ W)

/-- **A matrix between opened record words wired to a map of the openings**: `V W_u (K ⊗ 1) = W_v (K ⊗ 1) f`. -/
def ChainWired (V : Matrix (Rr.Reg × WordIdx Rr.letterDim v) (Rr.Reg × WordIdx Rr.letterDim u) ℂ)
    (f : Matrix (Fin k × Z) (Fin k × Y) ℂ) : Prop :=
  V * chainWireAt C eu = chainWireAt C ev * f

/-- **The pullback along the chain** `c⁻¹ (W_v (K ⊗ 1))ᴴ V W_u (K ⊗ 1)`. -/
def chainPull (V : Matrix (Rr.Reg × WordIdx Rr.letterDim v) (Rr.Reg × WordIdx Rr.letterDim u) ℂ) :
    Matrix (Fin k × Z) (Fin k × Y) ℂ :=
  C.c⁻¹ • ((chainWireAt C ev)ᴴ * V * chainWireAt C eu)

variable {C eu ev ew}

/-- **The pullback of a wired matrix is the map it is wired to.** -/
theorem chainPull_of_wired {V : Matrix (Rr.Reg × WordIdx Rr.letterDim v) (Rr.Reg × WordIdx Rr.letterDim u) ℂ}
    {f : Matrix (Fin k × Z) (Fin k × Y) ℂ} (h : ChainWired C eu ev V f) : chainPull C eu ev V = f := by
  rw [chainPull, Matrix.mul_assoc, h, ← Matrix.mul_assoc, chainWireAt_iso, Matrix.smul_mul, Matrix.one_mul,
    smul_smul, inv_mul_cancel₀ C.c_ne, one_smul]

/-! ### Wired matrices -/

/-! ### Values at the unit -/

variable (laws : Rr.Laws)

/-- The complex unit value is multiplicative. -/
theorem unitValC_ocomp (g : Rr.OMap v w) (f : Rr.OMap u v) :
    Rr.unitValC laws (ocomp laws g f) = Rr.unitValC laws g * Rr.unitValC laws f := by
  rw [unitValC, unitValC, unitValC, ocomp, atUnit_compNode, Matrix.map_mul]

/-- The complex unit value of the adjoint is the conjugate transpose. -/
theorem unitValC_oadj (f : Rr.OMap u v) : Rr.unitValC laws (oadj laws f) = (Rr.unitValC laws f)ᴴ := by
  rw [unitValC, unitValC, atUnit_oadj, laws.map_adj]

/-! ### The reading along the chain -/

variable {Lt : Type} {Yt : Lt → Type} [∀ a, Fintype (Yt a)] [∀ a, DecidableEq (Yt a)] {x y z : Word Lt}

variable (R C) in
/-- **A matrix between opened record words reading as `h`**: it is wired to a compressed frame matrix reading as
`h` at the last two slots. -/
def MatReads (eu : WordIdx Rr.letterDim u ≃ wordTy Yt x) (ev : WordIdx Rr.letterDim v ≃ wordTy Yt y)
    (V : Matrix (Rr.Reg × WordIdx Rr.letterDim v) (Rr.Reg × WordIdx Rr.letterDim u) ℂ)
    (h : Matrix (F.Tup (lastTwo sort) × wordTy Yt y) (F.Tup (lastTwo sort) × wordTy Yt x) ℂ) : Prop :=
  ∃ f, ChainWired C eu ev V f ∧ CmpReads R f h

variable {ex : WordIdx Rr.letterDim u ≃ wordTy Yt x} {ey : WordIdx Rr.letterDim v ≃ wordTy Yt y}
  {ez : WordIdx Rr.letterDim w ≃ wordTy Yt z}

variable (hcard : ∀ s, F.slotCount sort s ≤ Fintype.card (F.X s)) (hA : lastTwo sort 0 ≠ lastTwo sort 1)

include hcard hA

omit hcard hA in
/-- A matrix with a reading has a pullback with that reading. -/
theorem MatReads.pull {V : Matrix (Rr.Reg × WordIdx Rr.letterDim v) (Rr.Reg × WordIdx Rr.letterDim u) ℂ}
    {h : Matrix (F.Tup (lastTwo sort) × wordTy Yt y) (F.Tup (lastTwo sort) × wordTy Yt x) ℂ}
    (r : MatReads R C ex ey V h) : ∃ h, CmpReads R (chainPull C ex ey V) h := by
  obtain ⟨f, wf, rf⟩ := r
  exact ⟨h, by rw [chainPull_of_wired wf]; exact rf⟩

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
