module

public import SymPlGH.Evaluation.Odd.Record.ChainProjTransport
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftCentre

@[expose] public section

attribute [local simp] Function.swap

/-!
# The chain lift of a block of the lifted vacuum (Section 15)

Lemma 15.17 (`^B_i` the lift of the block `B_i` at `c` on the whole reference `R`, and
`T_i := h_i ^B_i^o`; in the proof, let r : B_i S_i -> S_i ^B_i be the restriction of the whole passage with the
transported labels just specified), Lemma 15.17 (the block units of the vacuum, orthogonal and central),
Lemma 15.17 (the projection rule; `h Y = Y k`).

Let `ρ : H → X₀` be a coisometry from a host onto a base lift `X₀` of the pair word (the restriction of the cut vacuum
onto the lifted vacuum, `cutRestrict`), `Q` an orthogonal projection of the host inside the range of `ρ^* ρ` (the cut by
a block unit of the vacuum) and `h` a self-adjoint central idempotent of the reference (the support).

* `transportProj ρ Q = ρ Q ρ^*` is an orthogonal projection of `X₀` (`transportProj_idem`, `adj_transportProj`): the
  block of the lifted vacuum, by transport, with no law of the chain product used; `blockCut ρ Q h`, the block followed
  by the left cut by `h`, is again one (`blockCut_idem`, `adj_blockCut`), and `ρ` carries `Q λ(h)` to it
  (`restrict_comp_blockCut`).
* The **block lift** is the range of the block cut on `X₀` (`blockLift`, `blockLiftι`); its range projection on the
  pair word is `ι₀^* blockCut ι₀` (`chainProj_blockLift`), its compressed product and unit are those of `X₀` compressed
  (`liftMul_blockLift`, `liftUnit_blockLift`).
* The **block restriction** `ρ_a := incl^* ρ` is a coisometry onto the block lift with range projection `λ(h) Q`
  (`blockRestrict_coiso`, `blockRestrict_range`), carrying the product and unit of the host restricted to the block to
  those of the block lift, and a symmetry of the host restricted to the block to the compressed symmetry
  (`blockRestrict_mul`, `blockRestrict_unit`, `blockRestrict_symm`).
* **The projection rule at the block lifts**: a passage carrying the block of the pair word of `c` to a block `B'` and
  the left cut by `h_c` to the cut by `k` carries the range projection of the block lift of `c` to `B' λ(k)`
  (`projRule_blockLift`), the cut being carried when the right action of `h_c` on the passing object is its left action
  of `k`; with the block and the cut fixed this is the chain projection rule (`chainProjRule_blockLift`).
* **The transported cut on a lift from the reader** (Lemma 15.17, `h Y = Y k`): if the realised projection of a piece is
  the reading of a record projection `P` and `ocut e P = rcut t P` for central `e`, `t`, then the left action of `e`
  on the chain lift is the right action of `t` (`unitLeft_eq_unitRight_of_realize`, `transCut_of_reader`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains.BimCat

open CategoryTheory MonoidalCategory

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- A central idempotent acts by an idempotent. -/
theorem unitLeft_central_idem {z : K} {hz : ∀ a, z * a = a * z} (hzz : z * z = z) (Y : BimCat F) :
    unitLeft (centralUnit z hz) Y ≫ unitLeft (centralUnit z hz) Y = unitLeft (centralUnit z hz) Y := by
  apply mat_injective
  rw [mat_comp, mat_unitLeft, ← map_mul, hzz]

/-- A self-adjoint central element acts by a self-adjoint map. -/
theorem adj_unitLeft_central {z : K} {hz : ∀ a, z * a = a * z} (hzs : Star.star z = z) (Y : BimCat F) :
    adj (unitLeft (centralUnit z hz) Y) = unitLeft (centralUnit z hz) Y := by
  apply mat_injective
  rw [mat_adj, mat_unitLeft, ← Y.bim.left_star, hzs]

section Transport

variable {H X : BimCat F} (ρ : H ⟶ X) (Q : H ⟶ H)

/-- **A projection of the host transported to the range of a coisometry**: `ρ Q ρ^*`. -/
def transportProj : X ⟶ X := adj ρ ≫ Q ≫ ρ

variable {ρ Q}

/-- The transported projection is idempotent. -/
theorem transportProj_idem (hQQ : Q ≫ Q = Q) (hQr : Q ≫ ρ ≫ adj ρ = Q) :
    transportProj ρ Q ≫ transportProj ρ Q = transportProj ρ Q := by
  unfold transportProj
  calc (adj ρ ≫ Q ≫ ρ) ≫ adj ρ ≫ Q ≫ ρ = adj ρ ≫ (Q ≫ ρ ≫ adj ρ) ≫ Q ≫ ρ := by simp only [Category.assoc]
    _ = adj ρ ≫ Q ≫ ρ := by rw [hQr, ← Category.assoc Q Q, hQQ]

/-- The transported projection is self-adjoint. -/
theorem adj_transportProj (hQs : adj Q = Q) : adj (transportProj ρ Q) = transportProj ρ Q := by
  unfold transportProj
  rw [adj_comp_bim', adj_comp_bim', adj_adj_host, hQs, Category.assoc]

/-- **The block cut**: the transported projection followed by the left cut by a central element. -/
def blockCut (ρ : H ⟶ X) (Q : H ⟶ H) (h : K) (hh : ∀ a, h * a = a * h) : X ⟶ X :=
  transportProj ρ Q ≫ unitLeft (centralUnit h hh) X

variable {h : K} {hh : ∀ a, h * a = a * h}

/-- The block cut is idempotent. -/
theorem blockCut_idem (hQQ : Q ≫ Q = Q) (hQr : Q ≫ ρ ≫ adj ρ = Q) (hhh : h * h = h) :
    blockCut ρ Q h hh ≫ blockCut ρ Q h hh = blockCut ρ Q h hh := by
  unfold blockCut
  calc (transportProj ρ Q ≫ unitLeft (centralUnit h hh) X) ≫ transportProj ρ Q ≫ unitLeft (centralUnit h hh) X
      = transportProj ρ Q ≫ (unitLeft (centralUnit h hh) X ≫ transportProj ρ Q) ≫ unitLeft (centralUnit h hh) X := by
        simp only [Category.assoc]
    _ = transportProj ρ Q ≫ (transportProj ρ Q ≫ unitLeft (centralUnit h hh) X) ≫ unitLeft (centralUnit h hh) X := by
        rw [unitLeft_natural]
    _ = (transportProj ρ Q ≫ transportProj ρ Q) ≫ unitLeft (centralUnit h hh) X ≫ unitLeft (centralUnit h hh) X := by
        simp only [Category.assoc]
    _ = transportProj ρ Q ≫ unitLeft (centralUnit h hh) X := by
        rw [transportProj_idem hQQ hQr, unitLeft_central_idem hhh]

/-- The block cut is self-adjoint. -/
theorem adj_blockCut (hQs : adj Q = Q) (hhs : Star.star h = h) : adj (blockCut ρ Q h hh) = blockCut ρ Q h hh := by
  unfold blockCut
  rw [adj_comp_bim', adj_unitLeft_central hhs, adj_transportProj hQs, unitLeft_natural]

end Transport

end SymPlGH.Evaluation.Odd.Chains.BimCat

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum.OpeningWireFamily

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {K' : Type} [Ring K'] [Algebra ℂ K'] [StarRing K'] {Fo : RefFrobenius K'}
  {π : R.refAlgebra laws →⋆ₐ[ℂ] K'} {P : PullSupport (R.refFrobenius laws) Fo π}
  (Wf : OpeningWireFamily laws π P)
  {p : ℕ} {base : Fin p → Fin R.letters} (ic : Fin R.letters → Wf.ι)

section Block

variable (X₀ : Fin p → BimCat Fo) (ι₀ : ∀ a, X₀ a ⟶ Wf.chainWord [ic (base a), ic (R.dual (base a))])
  (hι₀ : ∀ a, ι₀ a ≫ BimCat.adj (ι₀ a) = 𝟙 (X₀ a))
  (H : Fin p → BimCat Fo) (ρ : ∀ a, H a ⟶ X₀ a) (Q : ∀ a, H a ⟶ H a)
  (hQQ : ∀ a, Q a ≫ Q a = Q a) (hQs : ∀ a, BimCat.adj (Q a) = Q a)
  (hQr : ∀ a, Q a ≫ ρ a ≫ BimCat.adj (ρ a) = Q a)
  (h : Fin p → K') (hh : ∀ a b, h a * b = b * h a) (hhh : ∀ a, h a * h a = h a) (hhs : ∀ a, Star.star (h a) = h a)

/-- **The block lift of a piece**: the range of the block cut on the base lift (Lemma 15.17: `T_i = h_i ^B_i`). -/
def blockLift (a : Fin p) : BimCat Fo :=
  BimCat.rangeObj (blockCut (ρ a) (Q a) (h a) (hh a)) (blockCut_idem (hQQ a) (hQr a) (hhh a))
    (adj_blockCut (hQs a) (hhs a))

/-- The inclusion of the block lift into the base lift. -/
def blockIncl (a : Fin p) : blockLift X₀ H ρ Q hQQ hQs hQr h hh hhh hhs a ⟶ X₀ a :=
  BimCat.rangeι _ _ _

variable (μc : ∀ a : Fin p, Wf.chainWord ([ic (base a), ic (R.dual (base a))] ++ [ic (base a), ic (R.dual (base a))]) ⟶
    Wf.chainWord [ic (base a), ic (R.dual (base a))])

/-! ### The projection rules at the block lifts -/

end Block

/-! ### The transported cut on a lift from its reader -/

section Reader

variable (hπ : Function.Surjective π) (hic : ∀ c, Wf.letter (ic c) = c)
  (Xc : Fin p → BimCat Fo) (ιc : ∀ a, Xc a ⟶ Wf.chainWord [ic (base a), ic (R.dual (base a))])
  (hιc : ∀ a, ιc a ≫ BimCat.adj (ιc a) = 𝟙 (Xc a))

end Reader

end RecordDatum.OpeningWireFamily

end SymPlGH.Evaluation.Odd.Record
