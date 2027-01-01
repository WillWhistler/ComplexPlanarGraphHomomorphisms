module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenMultRows
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedAdjointTensor
public import SymPlGH.Evaluation.Odd.Record.RowsEvalEq

@[expose] public section

attribute [local simp] Function.swap

/-!
# Words of line letters in the bases of all slot choices

Lemma 13.23 (every word of the program is a partial Morita line), Section 12,
Lemma 14.37 (the island coefficient at an outer column is read on the line of the old output),
with Section 14.

The transported readers of a word are orthogonal projections: self-adjoint for the inner product of the opened word
(`RecordDatum.adj_selAt`), so the coefficient of a vector in a selected line does not see the selection
(`RecordDatum.inner_selAt_of_sel`). On a selected word of line letters the multiplicity index at a pair of its partial
bijection is the chain of the blocks of the bijection (`MoritaLines.lineIdx`), and the multiplicity line there is the
line of `WordLines` with the same norm (`MultLines.mline_lineIdx`, `MultLines.norm_lineIdx`). Hence the row of a twisted
node between words of line letters, as the evaluator reads it (`WordLines.trueRow`), is its row in the bases of all slot
choices at these indices (`MultLines.trueRow_eq_trow`). This is the form in which the island coefficient, computed on
words with rails, is handed to the evaluator.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-! ## The transported readers are self-adjoint -/

namespace RecordDatum

variable (R)

/-- **The adjoint for the inner product**: `⟨v, X w⟩ = ⟨X^* v, w⟩`. -/
theorem inner_mulVec_adj (laws : R.Laws) {m n : Type} [Fintype m] [Fintype n] (X : Matrix m n L.K) (v : m → L.K)
    (w : n → L.K) : R.inner v (X *ᵥ w) = R.inner (R.adj X *ᵥ v) w := by
  simp only [RecordDatum.inner, Matrix.mulVec, dotProduct, RecordDatum.adj, Matrix.map_apply, Matrix.transpose_apply,
    map_sum, map_mul, R.conj_conj laws, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The adjoint of a map acting on the first factor acts on the first factor by the adjoint. -/
theorem adj_firstOn {Y W : Type} [DecidableEq Y] [DecidableEq W] (T : Matrix (R.Reg × Y) (R.Reg × Y) L.K) :
    R.adj (firstOn T W) = firstOn (R.adj T) W := by
  ext p q
  simp only [RecordDatum.adj, firstOn, Matrix.map_apply, Matrix.transpose_apply, Matrix.of_apply, map_mul]
  congr 1
  by_cases h : q.2.2 = p.2.2
  · rw [ite_eq_left h, ite_eq_left h.symm, map_one]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), map_zero]

/-- The adjoint of a map passed through a passage is the adjoint passed through it. -/
theorem adj_passOn (laws : R.Laws) {Y W : Type} [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W]
    (P : RefPassage R.Reg Y L.K) (hP : R.Unitary P) (S : Matrix (R.Reg × W) (R.Reg × W) L.K) :
    R.adj (passOn P S) = passOn P (R.adj S) := by
  unfold passOn
  rw [R.adj_mul, R.adj_mul, R.adj_passFirst P hP, R.adj_passFirstInv laws P hP, R.adj_onSecond, Matrix.mul_assoc]

variable {R}

/-- **The transported readers of a word are self-adjoint.** -/
theorem adj_selAt : ∀ (u : List (Fin R.letters)) (p : ℕ → ℕ), R.adj (R.selAt laws u p) = R.selAt laws u p
  | [], _ => R.adj_one
  | a :: u, p => by
      change R.adj (firstOn (R.readerAt a (p 0)) (WordIdx R.letterDim u) *
        passOn (R.refPassage laws a) (R.selAt laws u fun k => p (k + 1))) = _
      have hr : R.adj (R.readerAt a (p 0)) = R.readerAt a (p 0) := by
        unfold RecordDatum.readerAt
        split_ifs
        · exact laws.reader_herm a _
        · ext i j; simp [RecordDatum.adj]
      rw [R.adj_mul, adj_passOn R laws (R.refPassage laws a) (R.unitary_letter laws a), adj_selAt u, adj_firstOn, hr]
      exact (R.firstOn_passOn_comm _ (R.readerAt_rightLin laws a _)
        (fun x => R.selAt_leftLinear laws u _ x)).symm

/-- **The coefficient in a selected vector does not see the selection.** -/
theorem inner_selAt_of_sel (u : List (Fin R.letters)) (p : ℕ → ℕ) (v w : R.Reg × WordIdx R.letterDim u → L.K)
    (hv : R.selAt laws u p *ᵥ v = v) : R.inner v (R.selAt laws u p *ᵥ w) = R.inner v w := by
  rw [R.inner_mulVec_adj laws, adj_selAt, hv]

end RecordDatum

/-! ## The multiplicity index of a word of line letters -/

namespace MoritaLines

variable (M : MoritaLines R laws)

/-- The block to the right of the first letter of a word of line letters at a pair of its partial bijection. -/
theorem leftOf_cons_some {a : Fin R.letters} {i : Fin (R.readerCount a)} {rest : SelWord R} {b c : Fin M.blocks}
    (h : M.leftOf (⟨a, i⟩ :: rest) c = some b) : ∃ c', M.leftOf rest c = some c' ∧ 0 < M.mult a i b c' := by
  classical
  simp only [MoritaLines.leftOf] at h
  cases hr : M.leftOf rest c with
  | none => simp [hr] at h
  | some c' =>
      rw [hr, Option.bind_some] at h
      refine ⟨c', rfl, ?_⟩
      split_ifs at h with hex
      rw [← Option.some.inj h]
      exact Classical.choose_spec hex

/-- **The multiplicity index of a selected word of line letters at a pair of its partial bijection**: the blocks of the
bijection between the letters and the first copy of every letter. -/
def lineIdx : (sw : SelWord R) → (b c : Fin M.blocks) → M.leftOf sw c = some b → M.MIdx sw b c
  | [], _, _, h => ⟨(Option.some.inj h).symm⟩
  | ⟨_, _⟩ :: rest, _, c, h =>
      ⟨Classical.choose (M.leftOf_cons_some h), ⟨0, (Classical.choose_spec (M.leftOf_cons_some h)).2⟩,
        lineIdx rest (Classical.choose (M.leftOf_cons_some h)) c (Classical.choose_spec (M.leftOf_cons_some h)).1⟩

end MoritaLines

namespace MultLines

variable {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize) (W : WordLines M)

omit ML in
/-- **On a word of line letters the multiplicity line at the index of the bijection is the line of `WordLines`.** -/
theorem mline_lineIdx : ∀ (sw : SelWord R) (_hl : ∀ s ∈ sw, M.isLine s.1) (b c : Fin M.blocks)
    (h : M.leftOf sw c = some b) (j : Fin (M.size b)) (k : Fin (M.size c)),
    M.mline hsize sw b c (M.lineIdx sw b c h) j k = W.line sw b c j k
  | [], _, b, c, h, j, k => by
      have hbc : b = c := (Option.some.inj h).symm
      subst hbc
      rw [W.line_nil]
      simp only [↓reduceDIte]
      rfl
  | ⟨a, i⟩ :: rest, hl, b, c, h, j, k => by
      have spec := Classical.choose_spec (M.leftOf_cons_some h)
      rw [W.line_cons a i rest b c j k (Classical.choose (M.leftOf_cons_some h)) (hl _ List.mem_cons_self) spec.1
        (hsize _) ⟨0, spec.2⟩]
      change relTensor R laws a (M.line a i b _ ⟨0, spec.2⟩ j ⟨0, hsize _⟩)
        (M.mline hsize rest _ c (M.lineIdx rest _ c spec.1) ⟨0, hsize _⟩ k) = _
      rw [mline_lineIdx rest (fun s hs => hl s (List.mem_cons_of_mem _ hs))]

include ML in
/-- **The norm of the multiplicity line at the index of the bijection is the norm of `WordLines`.** -/
theorem norm_lineIdx (sw : SelWord R) (hl : ∀ s ∈ sw, M.isLine s.1) (b c : Fin M.blocks) (h : M.leftOf sw c = some b) :
    ML.norm sw b c (M.lineIdx sw b c h) = W.norm sw c := by
  have e1 := ML.line_orth sw b c (M.lineIdx sw b c h) (M.lineIdx sw b c h) ⟨0, hsize b⟩ ⟨0, hsize c⟩ ⟨0, hsize b⟩
    ⟨0, hsize c⟩
  have e2 := W.line_orth sw b c ⟨0, hsize b⟩ ⟨0, hsize c⟩ b c ⟨0, hsize b⟩ ⟨0, hsize c⟩
  simp only [and_self, ↓reduceIte, ↓reduceDIte, h] at e1 e2
  rw [← e1, ← e2, mline_lineIdx W sw hl b c h]

/-- **The row of a twisted node between words of line letters** read by the evaluator is its row in the bases of all
slot choices, at the indices of the partial bijections of the input and output words. -/
theorem trueRow_eq_trow {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e)
    (h : R.Perms) (su sv : SelWord R) (eu : su.letters = u) (ev : sv.letters = v) (hlu : ∀ s ∈ su, M.isLine s.1)
    (hlv : ∀ s ∈ sv, M.isLine s.1) (b c : Fin M.blocks) (hb : M.leftOf su c = some b) (j : Fin (M.size b))
    (b' c' : Fin M.blocks) (hb' : M.leftOf sv c' = some b') (j' : Fin (M.size b')) (k' : Fin (M.size c')) :
    W.trueRow hsize e ℓ h su sv eu ev b c j b' c' j' k' =
      ML.trow e ℓ h ⟨⟨su, eu⟩, b, c, M.lineIdx su b c hb, j, ⟨0, hsize c⟩⟩
        ⟨⟨sv, ev⟩, b', c', M.lineIdx sv b' c' hb', j', k'⟩ := by
  have hin : W.castLine su eu b c j ⟨0, hsize c⟩ = M.basisVec hsize ⟨⟨su, eu⟩, b, c, M.lineIdx su b c hb, j, ⟨0, hsize c⟩⟩ := by
    funext q
    unfold WordLines.castLine MoritaLines.basisVec
    rw [mline_lineIdx W su hlu b c hb]
  have hout : W.castLine sv ev b' c' j' k' = M.basisVec hsize ⟨⟨sv, ev⟩, b', c', M.lineIdx sv b' c' hb', j', k'⟩ := by
    funext q
    unfold WordLines.castLine MoritaLines.basisVec
    rw [mline_lineIdx W sv hlv b' c' hb']
  unfold WordLines.trueRow WordLines.coefOf trow basisRow basisCoef basisNorm
  rw [hin, hout, ← Matrix.mulVec_mulVec]
  simp only
  rw [RecordDatum.inner_selAt_of_sel _ _ _ _ (ML.selAt_basisVec _), ML.norm_lineIdx W sv hlv b' c' hb']

end MultLines

end SymPlGH.Evaluation.Odd.Record
