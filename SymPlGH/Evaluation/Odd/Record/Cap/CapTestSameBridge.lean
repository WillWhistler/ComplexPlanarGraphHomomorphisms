module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowTrace
public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowFibre
public import SymPlGH.Evaluation.Odd.Record.CompiledCapTests
public import SymPlGH.Evaluation.Odd.Record.Cap.CapSameFibre

@[expose] public section

attribute [local simp] Function.swap

/-!
# The kernel test of the local cap order from the window states

See Section 15.

At the root the kernel of the passed states before a cap is the trace of the product of the two window operators
`M = Y Y^*`, `Y = Ccap · sandwich(A L_h)` (`sum_spineK0_eq_trace_spineWin`): the reduced operators summed over the
columns of `L_h` are `M` read in `ℂ` (`sum_reducedOperator_passedState`, `kernY_mul_adj`), and the trace of two positive
operators is nonnegative. When the window operators are positive multiples of the actions of the cuts of uncut neutral
states `B`, `B'` by the members `k`, `k'` reached at the gap of the cap (`CapWindowStates`), the trace vanishes unless
the members and the pieces of the two windows agree (`trace_window_ne_zero_iff`): the actions absorb the projections
onto the pieces of their windows at their members (`pieceProj_comp_act`), and two such projections are orthogonal for
distinct members, whose minimal available projections are orthogonal, and for distinct words of pieces over the same
letters, whose readers differ at a piece (`pieceProj_comp_ocast_eq_zero`). When both agree, the trace is nonzero exactly
when the pairing of the readings of the cuts by the member before the gap is (`trace_window_pair_ne_zero_iff`). These
readings are the reduced densities on the window of the fibre states of the two instances of the cap tests, whose
pairing vanishes exactly when the kernel of the two fibre states on the window does (`fibreKernelC_ne_zero_iff`).
This is the kernel test of the local cap order in the fibre at a member whose component is the root
(`VerificationData.capTestSameBridge_of`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.Overlap
open SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Decision.Spaces
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

/-! ### The kernel at the root as the trace of the window operators -/

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The kernel at a cap layer is the trace of the product of the two window operators at the root** (Lemma 15.23):
the reduced operators of the passed states summed over the columns of `L_h` are the window operator `Y Y^*` read in
`ℂ`, and the trace of two positive operators is nonnegative. -/
theorem sum_layerK0_cap_eq (hs : R.Snake) (hb : R.StandardBends) (hself : R.star R.root = R.root)
    (l u₀ r : List (Fin R.letters)) {v₀ : List (Fin R.letters)} (κ : Expr R.signature u₀ v₀)
    (A A' : Matrix (R.Reg × WordIdx R.letterDim ((l ++ u₀) ++ r)) (R.Reg × WordIdx R.letterDim []) L.K) :
    ∑ s, ∑ s', nnPart (R.layerK0 laws (Expr.tensor (Expr.tensor (Expr.id l) κ) (Expr.id r))
        (A *ᵥ R.rootStart s) (A' *ᵥ R.rootStart s')) =
      L.complexEmbedding (Matrix.trace
        (R.layerWin laws R.root (Expr.tensor (Expr.tensor (Expr.id l) κ) (Expr.id r)) A *
          R.layerWin laws R.root (Expr.tensor (Expr.tensor (Expr.id l) κ) (Expr.id r)) A')) := by
  have hρ : ∀ X : Matrix (R.Reg × WordIdx R.letterDim ((l ++ u₀) ++ r)) (R.Reg × WordIdx R.letterDim []) L.K,
      ∑ s, reducedOperator (R.passedState laws l u₀ r (X *ᵥ R.rootStart s)) =
        (R.kernYAt laws R.root l u₀ r X * R.adj (R.kernYAt laws R.root l u₀ r X)).map L.complexEmbedding := by
    intro X
    ext b b'
    rw [Matrix.sum_apply, Matrix.map_apply, sum_reducedOperator_passedState laws hs hb hself, kernYAt_root,
      kernY_mul_adj laws hself]
  have hmap : ∀ M N : Matrix (R.Reg × WordIdx R.letterDim u₀) (R.Reg × WordIdx R.letterDim u₀) L.K,
      L.complexEmbedding (Matrix.trace (M * N)) =
        Matrix.trace (M.map L.complexEmbedding * N.map L.complexEmbedding) := by
    intro M N
    rw [← Matrix.map_mul]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.map_apply, map_sum]
  show ∑ s, ∑ s', nnPart ((reducedOperator (R.passedState laws l u₀ r (A *ᵥ R.rootStart s)) *
      reducedOperator (R.passedState laws l u₀ r (A' *ᵥ R.rootStart s'))).trace) =
    L.complexEmbedding (Matrix.trace (R.kernYAt laws R.root l u₀ r A * R.adj (R.kernYAt laws R.root l u₀ r A) *
      (R.kernYAt laws R.root l u₀ r A' * R.adj (R.kernYAt laws R.root l u₀ r A'))))
  rw [hmap, ← hρ A, ← hρ A', Finset.sum_mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.trace_sum]
  exact Finset.sum_congr rfl fun s' _ => nnPart_of_nonneg
    (IsGram.trace_mul_nonneg (isGram_reducedOperator _) (isGram_reducedOperator _))

/-- **The kernel at a node of the spine is the trace of the product of the two window operators at the root**
(Lemma 15.23); both vanish away from cap layers. -/
theorem sum_layerK0_eq_trace_layerWin (hs : R.Snake) (hb : R.StandardBends) (hself : R.star R.root = R.root)
    {u v : List (Fin R.letters)} (m : Expr R.signature u v)
    (A A' : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim []) L.K) :
    ∑ s, ∑ s', nnPart (R.layerK0 laws m (A *ᵥ R.rootStart s) (A' *ᵥ R.rootStart s')) =
      L.complexEmbedding (Matrix.trace (R.layerWin laws R.root m A * R.layerWin laws R.root m A')) := by
  cases m
  case tensor f g =>
    cases f
    case tensor f₁ X =>
      cases f₁
      case id l =>
        cases g
        case id r => exact sum_layerK0_cap_eq laws hs hb hself _ _ _ X A A'
        all_goals simp [layerK0, layerWin, nnPart]
      all_goals simp [layerK0, layerWin, nnPart]
    all_goals simp [layerK0, layerWin, nnPart]
  all_goals simp [layerK0, layerWin, nnPart]

/-- **The kernel of the passed states before the `j`-th node of the spine is the trace of the product of the two window
operators at the root** (Lemma 15.23), at labels whose last label of the prefix is `1`. -/
theorem sum_spineK0_eq_trace_spineWin (hs : R.Snake) (hb : R.StandardBends) (hself : R.star R.root = R.root)
    (e : Expr R.signature [] []) (ℓ ℓ' : Expr.Labels R.Perms R.readerCount e) {j : ℕ} (hj : j < R.capCount e)
    (hl : R.lastLab e ℓ j = 1) (hl' : R.lastLab e ℓ' j = 1) :
    ∑ s, ∑ s', R.spineK0 laws e ℓ (R.rootStart s) ℓ' (R.rootStart s') j =
      L.complexEmbedding (Matrix.trace (R.spineWin laws R.root e ℓ j * R.spineWin laws R.root e ℓ' j)) := by
  simp only [spineK0_eq_layer laws e ℓ ℓ', spineMatP_eq_termX laws e ℓ j hj hl, spineMatP_eq_termX laws e ℓ' j hj hl']
  exact sum_layerK0_eq_trace_layerWin laws hs hb hself _ _ _

/-- The window operator of a cap layer is self-adjoint. -/
theorem adj_layerWin_cap (z : R.Reg → L.K) (l u₀ r : List (Fin R.letters)) {v₀ : List (Fin R.letters)}
    (κ : Expr R.signature u₀ v₀)
    (A : Matrix (R.Reg × WordIdx R.letterDim ((l ++ u₀) ++ r)) (R.Reg × WordIdx R.letterDim []) L.K) :
    R.adj (R.layerWin laws z (Expr.tensor (Expr.tensor (Expr.id l) κ) (Expr.id r)) A) =
      R.layerWin laws z (Expr.tensor (Expr.tensor (Expr.id l) κ) (Expr.id r)) A := by
  show R.adj (R.kernYAt laws z l u₀ r A * R.adj (R.kernYAt laws z l u₀ r A)) =
    R.kernYAt laws z l u₀ r A * R.adj (R.kernYAt laws z l u₀ r A)
  rw [R.adj_mul, R.adj_adj laws]

/-- **The window operator at a node of the spine is self-adjoint.** -/
theorem adj_layerWin (z : R.Reg → L.K) {u v : List (Fin R.letters)} (m : Expr R.signature u v)
    (A : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim []) L.K) :
    R.adj (R.layerWin laws z m A) = R.layerWin laws z m A := by
  cases m
  case tensor f g =>
    cases f
    case tensor f₁ X =>
      cases f₁
      case id l =>
        cases g
        case id r => exact adj_layerWin_cap laws z _ _ _ X A
        all_goals simp [layerWin, RecordDatum.adj]
      all_goals simp [layerWin, RecordDatum.adj]
    all_goals simp [layerWin, RecordDatum.adj]
  all_goals simp [layerWin, RecordDatum.adj]

/-- **The window operator before a node of the spine is self-adjoint.** -/
theorem adj_spineWin (z : R.Reg → L.K) (e : Expr R.signature [] []) (ℓ : Expr.Labels R.Perms R.readerCount e)
    (n : ℕ) : R.adj (R.spineWin laws z e ℓ n) = R.spineWin laws z e ℓ n :=
  adj_layerWin laws z _ _

end RecordDatum

/-! ### The window of a cap in the word of the tree state -/

section Window

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The window of a cap lies in the word of the tree state.** -/
theorem capWindowPos_lt {w : List (Fin R.letters)} (m : Expr R.signature [] w) {c : Expr R.signature w []}
    (hc : IsCapSystem c) (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp m c)) (j : ℕ) :
    ∀ p ∈ capWindowPos (Expr.comp m c) ℓ j, p < w.length := by
  intro p hp
  change p ∈ ((capVertices c ℓ.2.2 (List.range w.length))[j]?).elim [] CapVertex.positions at hp
  cases hx : (capVertices c ℓ.2.2 (List.range w.length))[j]? with
  | none => rw [hx] at hp; exact absurd hp List.not_mem_nil
  | some x =>
    rw [hx] at hp
    exact List.mem_range.mp ((capVertices_window hc ℓ.2.2 _ List.pairwise_lt_range (by simp) j x hx).1 p hp)

/-- **The pieces of two words on a window agree exactly when the words agree at every position of the window**, for a
window in both words. -/
theorem filterMap_getElem?_eq_iff {α : Type} {U U' : List α} :
    ∀ Y : List ℕ, (∀ p ∈ Y, p < U.length) → (∀ p ∈ Y, p < U'.length) →
      (Y.filterMap (fun p => U[p]?) = Y.filterMap (fun p => U'[p]?) ↔ ∀ p ∈ Y, U[p]? = U'[p]?)
  | [], _, _ => by simp
  | p :: Y, h, h' => by
    have hp : p < U.length := h p (by simp)
    have hp' : p < U'.length := h' p (by simp)
    have ih := filterMap_getElem?_eq_iff Y (fun q hq => h q (List.mem_cons_of_mem _ hq))
      (fun q hq => h' q (List.mem_cons_of_mem _ hq))
    simp only [List.filterMap_cons, getElem?_pos U p hp, getElem?_pos U' p hp', List.cons.injEq,
      List.forall_mem_cons, Option.some.injEq, ih]

/-- **The letters of an assignment on a window are those of a basis tuple of the pieces of the window.** -/
theorem exists_wordIdx_window {S : SiteAlphabet} (U : List (Fin S.types)) (x : Overlap.Assignment U) :
    ∀ Y : List ℕ, (∀ p ∈ Y, p < U.length) →
      ∃ s : WordIdx S.spin (Y.filterMap fun p => U[p]?), wordIdxNats s = Y.map (Overlap.letterAt x)
  | [], _ => ⟨(), rfl⟩
  | p :: Y, h => by
    have hp : p < U.length := h p (by simp)
    obtain ⟨s, hs⟩ := exists_wordIdx_window U x Y (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have e : (p :: Y).filterMap (fun p => U[p]?) = U[p] :: Y.filterMap (fun p => U[p]?) := by
      simp only [List.filterMap_cons, getElem?_pos U p hp]
    rw [e]
    refine ⟨(x ⟨p, hp⟩, s), ?_⟩
    show (x ⟨p, hp⟩).val :: wordIdxNats s = Overlap.letterAt x p :: Y.map (Overlap.letterAt x)
    rw [hs, Overlap.letterAt, dite_eq_left hp]

end Window

/-! ### The pairing of two window states -/

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerShared R laws)

end VerShared

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

end VerificationData

end SymPlGH.Evaluation.Odd.Record
