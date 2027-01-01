module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowCut
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeKernFamily
public import SymPlGH.Evaluation.Odd.Record.Cap.CapTestKeep

@[expose] public section

attribute [local simp] Function.swap

/-!
# Window operators under orthogonal letter-central projections

Let `c` be a central idempotent passing the letters of a set closed under duals that contains the
letters of a cap layer, and let the prefixes be twisted by `1`. The left multiplication by `c`
slides onto the cut of the bent prefix, `(L_c ⊗ 1) Y_x = Y_{c x}` (`leftMul_kernYAt`). So for a cut
`x` below `c` and a cut `x'` with `c x' = 0`, `Y_x^* Y_{x'} = Y_x^* (L_c ⊗ 1) Y_{x'} = 0`, and the
trace of the product of the two window operators vanishes (`trace_kernYAt_orth`,
`trace_spineWin_orth`). In the second test of Lemma 15.23 this disposes of the pairs of cuts that
lie under different slot translates of the corner.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.SupportTest

open Matrix
open SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open scoped Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws) {ls : Set (Fin R.letters)}

/-- **The slide of a letter-central idempotent onto the cut of a bent prefix**:
`(L_c ⊗ 1) Y_x = Y_{c x}`. -/
theorem leftMul_kernYAt {c : R.Reg → L.K} (hc : R.LetterCentralOn laws ls c) (l u r : List (Fin R.letters))
    (hw : ∀ b ∈ (l ++ u) ++ r, b ∈ ls) (hls : ∀ b ∈ ls, R.dual b ∈ ls)
    {A : Matrix (R.Reg × WordIdx R.letterDim ((l ++ u) ++ r)) (R.Reg × WordIdx R.letterDim []) L.K}
    (hA : R.Twisted laws 1 A) (x : R.Reg → L.K) :
    (R.leftMul c ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) * R.kernYAt laws x l u r A =
      R.kernYAt laws (R.prod c x) l u r A := by
  have hwl : ∀ b ∈ l, b ∈ ls := fun b hb => hw b (List.mem_append_left _ (List.mem_append_left _ hb))
  have hwd : ∀ b ∈ R.revDual l, b ∈ ls := by
    intro b hb
    simp only [revDual, List.mem_reverse, List.mem_map] at hb
    obtain ⟨a, ha, rfl⟩ := hb
    exact hls a (hwl a ha)
  unfold kernYAt
  calc (R.leftMul c ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *
        (R.capsAround l u r * R.sandwich laws (R.revDual l) (R.revDual r) (A * R.cutMat x))
        = R.capsAround l u r * ((R.leftMul c ⊗ₖ (1 : Matrix
            (WordIdx R.letterDim (R.revDual l ++ (((l ++ u) ++ r) ++ R.revDual r)))
            (WordIdx R.letterDim (R.revDual l ++ (((l ++ u) ++ r) ++ R.revDual r))) L.K)) *
            R.sandwich laws (R.revDual l) (R.revDual r) (A * R.cutMat x)) := by
          rw [← Matrix.mul_assoc, ← capsAround_mul_kron, Matrix.mul_assoc]
      _ = R.capsAround l u r * (R.sandwich laws (R.revDual l) (R.revDual r)
            (R.leftMul c ⊗ₖ (1 : Matrix (WordIdx R.letterDim ((l ++ u) ++ r))
              (WordIdx R.letterDim ((l ++ u) ++ r)) L.K)) *
            R.sandwich laws (R.revDual l) (R.revDual r) (A * R.cutMat x)) := by
          rw [sandwich_leftMul_kron laws (R.revDual l) (R.revDual r) ((l ++ u) ++ r)
            (slotComm_word_of_letterCentral hc _ hwd)]
      _ = R.capsAround l u r * R.sandwich laws (R.revDual l) (R.revDual r) (A * R.cutMat (R.prod c x)) := by
          rw [sandwich_mul, ← Matrix.mul_assoc, ← twisted_one_mul_cutMat laws hA c, Matrix.mul_assoc,
            cutMat_mul laws]

/-- **The bent prefix at the zero cut vanishes.** -/
theorem kernYAt_zero (l u r : List (Fin R.letters))
    (A : Matrix (R.Reg × WordIdx R.letterDim ((l ++ u) ++ r)) (R.Reg × WordIdx R.letterDim []) L.K) :
    R.kernYAt laws 0 l u r A = 0 := by
  have h0 : R.cutMat (0 : R.Reg → L.K) = 0 := by
    have := cutMat_smul (R := R) (0 : L.K) (0 : R.Reg → L.K)
    rwa [zero_smul, zero_smul] at this
  unfold kernYAt
  rw [h0, Matrix.mul_zero, R.sandwich_zero laws, Matrix.mul_zero]

/-- **Window operators at cuts under orthogonal letter-central projections pair to zero**: for `x`
below `c` and `c x' = 0`, `Tr(Y_x Y_x^* Y'_{x'} Y'^*_{x'}) = 0`. -/
theorem trace_kernYAt_orth {c : R.Reg → L.K} (hc : R.LetterCentralOn laws ls c) (hcc : R.prod c c = c)
    (l u r : List (Fin R.letters)) (hw : ∀ b ∈ (l ++ u) ++ r, b ∈ ls) (hls : ∀ b ∈ ls, R.dual b ∈ ls)
    {A A' : Matrix (R.Reg × WordIdx R.letterDim ((l ++ u) ++ r)) (R.Reg × WordIdx R.letterDim []) L.K}
    (hA : R.Twisted laws 1 A) (hA' : R.Twisted laws 1 A') {x x' : R.Reg → L.K} (hx : R.prod c x = x)
    (hx' : R.prod c x' = 0) :
    Matrix.trace (R.kernYAt laws x l u r A * R.adj (R.kernYAt laws x l u r A) *
      (R.kernYAt laws x' l u r A' * R.adj (R.kernYAt laws x' l u r A'))) = 0 := by
  have hcs : R.star c = c := star_eq_of_centralIdem laws hc.1 hcc
  have h1 : R.kernYAt laws x l u r A =
      (R.leftMul c ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *
        R.kernYAt laws x l u r A := by
    rw [leftMul_kernYAt laws hc l u r hw hls hA, hx]
  have h2 : (R.leftMul c ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *
      R.kernYAt laws x' l u r A' = 0 := by
    rw [leftMul_kernYAt laws hc l u r hw hls hA', hx', kernYAt_zero]
  have h3 : R.adj (R.kernYAt laws x l u r A) * R.kernYAt laws x' l u r A' = 0 := by
    rw [h1, R.adj_mul, adj_leftMul_kron laws hcs, Matrix.mul_assoc, h2, Matrix.mul_zero]
  rw [show R.kernYAt laws x l u r A * R.adj (R.kernYAt laws x l u r A) *
      (R.kernYAt laws x' l u r A' * R.adj (R.kernYAt laws x' l u r A')) =
      R.kernYAt laws x l u r A * (R.adj (R.kernYAt laws x l u r A) * R.kernYAt laws x' l u r A') *
        R.adj (R.kernYAt laws x' l u r A') by simp only [Matrix.mul_assoc],
    h3, Matrix.mul_zero, Matrix.zero_mul, Matrix.trace_zero]

/-- **The window operators of a node under orthogonal letter-central projections pair to zero.** -/
theorem trace_layerWin_orth {c : R.Reg → L.K} (hc : R.LetterCentralOn laws ls c) (hcc : R.prod c c = c)
    (hls : ∀ b ∈ ls, R.dual b ∈ ls) {x x' : R.Reg → L.K} (hx : R.prod c x = x) (hx' : R.prod c x' = 0)
    {u v : List (Fin R.letters)} (m : Expr R.signature u v) (hw : ∀ b ∈ u, b ∈ ls) :
    ∀ {A A' : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim []) L.K},
      R.Twisted laws 1 A → R.Twisted laws 1 A' →
        Matrix.trace (R.layerWin laws x m A * R.layerWin laws x' m A') = 0 := by
  cases m
  case tensor f g =>
    cases f
    case tensor f₁ X =>
      cases f₁
      case id l =>
        cases g
        case id r =>
          intro A A' hA1 hA1'
          simp only [layerWin]
          exact trace_kernYAt_orth laws hc hcc _ _ _ hw hls hA1 hA1' hx hx'
        all_goals intro A A' _ _; simp [layerWin]
      all_goals intro A A' _ _; simp [layerWin]
    all_goals intro A A' _ _; simp [layerWin]
  all_goals intro A A' _ _; simp [layerWin]

/-- **Window operators along a spine under orthogonal letter-central projections pair to zero**: at
two labellings of top label `1`, for `x` below `c` and `c x' = 0`. -/
theorem trace_spineWin_orth {c : R.Reg → L.K} (hc : R.LetterCentralOn laws ls c) (hcc : R.prod c c = c)
    (hls : ∀ b ∈ ls, R.dual b ∈ ls) {x x' : R.Reg → L.K} (hx : R.prod c x = x) (hx' : R.prod c x' = 0)
    (e : Expr R.signature [] []) (ℓ ℓ' : Expr.Labels R.Perms R.readerCount e) (n : ℕ)
    (hw : ∀ b ∈ (R.spinePrefix e n).1, b ∈ ls) (htop : R.topLabel e ℓ = 1) (htop' : R.topLabel e ℓ' = 1) :
    Matrix.trace (R.spineWin laws x e ℓ n * R.spineWin laws x' e ℓ' n) = 0 :=
  trace_layerWin_orth laws hc hcc hls hx hx' _ hw (twisted_one_spinePrefix laws e ℓ n htop)
    (twisted_one_spinePrefix laws e ℓ' n htop')

end SymPlGH.Paper.SupportTest
