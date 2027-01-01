module

public import SymPlGH.Evaluation.Odd.Record.Lift.LiftRealize

@[expose] public section

attribute [local simp] Function.swap

/-!
# The ranges of the realised projections

Lemma 15.17.

The realised projection of a piece is `w^* w` for the isometric bimodule map `w = π^*(ι) ≫ wire` from the pulled chain
lift into the opened pair word of the piece (`liftWire`, `liftWire_isometry`, `realPhat_range`). Pulling back along
`π` keeps the matrices of maps, so the trace of the reading of an endomorphism of the lift on the range is its trace on
the lift (`trace_liftWire`).

When the lift holds `m` copies of a block (`BimCat.BlockCopies`: isometric bimodule maps `j_i : B → X`, `i < m`, with
orthogonal ranges filling `X`), the opened pair word holds `m` copies of the pulled block: the maps `π^*(j_i) ≫ w` are
isometries with orthogonal ranges whose projections sum to the realised projection (`blockWire_orth`,
`blockWire_total`), and the trace of `T ⊗ 1` on the range is `m` times the trace of `T` on the block
(`trace_blockWire`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Chains.BimCat

open CategoryTheory

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- **The trace of an endomorphism conjugated by an isometry** is its trace. -/
theorem trace_conj_isometry {X Y : BimCat F} (v : X ⟶ Y) (hv : v ≫ adj v = 𝟙 X) (g : X ⟶ X) :
    Matrix.trace (mat (adj v ≫ g ≫ v)) = Matrix.trace (mat g) := by
  have h := congrArg mat hv
  simp only [mat_comp, mat_adj, mat_id] at h
  simp only [mat_comp, mat_adj]
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h, Matrix.one_mul]

/-- **`m` copies of a block filling an object** (Lemma 15.17; in its proof the wire contains `m_x`
copies of its block): isometric bimodule maps `j_i : B → X`, `i < m`, with orthogonal ranges whose projections
sum to the identity. -/
structure BlockCopies (X B : BimCat F) (m : ℕ) where
  /-- The copies of the block. -/
  j : Fin m → (B ⟶ X)
  orth : ∀ i k, j i ≫ adj (j k) = if i = k then 𝟙 B else 0
  total : ∑ i, adj (j i) ≫ j i = 𝟙 X

end SymPlGH.Evaluation.Odd.Chains.BimCat

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum.OpeningWireFamily

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {K' : Type} [Ring K'] [Algebra ℂ K'] [StarRing K'] {Fo : RefFrobenius K'}
  {π : R.refAlgebra laws →⋆ₐ[ℂ] K'} {P : PullSupport (R.refFrobenius laws) Fo π}
  (Wf : OpeningWireFamily laws π P) (hπ : Function.Surjective π)

variable {p : ℕ} {base : Fin p → Fin R.letters} (ic : Fin R.letters → Wf.ι) (hic : ∀ c, Wf.letter (ic c) = c)
  (Xc : Fin p → BimCat Fo) (ιc : ∀ a, Xc a ⟶ Wf.chainWord [ic (base a), ic (R.dual (base a))])
  (hιc : ∀ a, ιc a ≫ BimCat.adj (ιc a) = 𝟙 (Xc a))

/-- **The wire of a chain lift**: the pulled inclusion of the lift followed by the wire of its pair word, a bimodule
map from the pulled chain lift into the opened pair word of the piece. -/
def liftWire (a : Fin p) : pullObj π (Xc a) ⟶ R.openedObj laws [base a, R.dual (base a)] :=
  pullHom (ιc a) ≫ Wf.wireWord hπ [ic (base a), ic (R.dual (base a))] ≫
    eqToHom (congrArg (R.openedObj laws) (Wf.letterWord_ic_pair ic hic _ _))

include hιc in
/-- The wire of a chain lift is an isometry. -/
theorem liftWire_isometry (a : Fin p) :
    Wf.liftWire hπ ic hic Xc ιc a ≫ BimCat.adj (Wf.liftWire hπ ic hic Xc ιc a) = 𝟙 _ := by
  unfold liftWire
  rw [adj_comp_bim', adj_comp_bim', adj_eqToHom_bim, ← pullHom_adj]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [reassoc_of% (Wf.wireWord_isometry hπ _), ← pullHom_comp, hιc a, pullHom_id]

/-- **The realised projection of a piece is the range projection of the wire of its chain lift.** -/
theorem realPhat_range (a : Fin p) :
    Wf.realPhat hπ ic hic Xc ιc a = BimCat.adj (Wf.liftWire hπ ic hic Xc ιc a) ≫ Wf.liftWire hπ ic hic Xc ιc a := by
  unfold realPhat liftWire realize ocastHom chainProj
  rw [adj_comp_bim', adj_comp_bim', adj_eqToHom_bim, ← pullHom_adj, pullHom_comp]
  simp only [Category.assoc]

variable {B : Fin p → BimCat Fo} {m : Fin p → ℕ} (c : ∀ a, BlockCopies (Xc a) (B a) (m a))

end RecordDatum.OpeningWireFamily

end SymPlGH.Evaluation.Odd.Record
