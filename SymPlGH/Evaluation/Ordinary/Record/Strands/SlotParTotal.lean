module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitRoleParity
public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitGuard
public import SymPlGH.Algebra.Super.Statements
public import SymPlGH.Evaluation.Ordinary.Record.Strands.GradedUnitBasis
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The total slot parity of a block from its parity law

See Lemma 17.27: with homogeneous matrix units a matrix unit has total parity $p_i+p_j+e$; each matrix letter is
homogeneous, so a chosen starting parity determines all parities along a curve.

The operator by position of the parity operators of a parity of the coordinates is the parity operator of the sum of
the parities over the word (`wordPar`, `posOp_gradingOp_apply`). A block commuting with these operators joins tuples
of equal word parity (`wordPar_eq_of_comm`); when the parity of a coordinate is its slot parity plus a correction
that is the same on the sets in which the nonzero entries have their coordinates, the slot parity of the output and
the input together is the same at all nonzero entries (`wordSlotPar_const_of_comm`). The block of a guarded role
commutes with the parity operators of its words when the parity operators commute with the projectors of the tags and
the grade projectors and the coupon family, read in Kronecker coordinates, commutes with them
(`guardBlk_comm_grading`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open Matrix
open SymPlGH.Algebra.Super (gradingOp sgn)
open scoped Matrix BigOperators Kronecker

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs

section Words

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {n : ℕ} {σ : Fin n → L}
  (Γ : ∀ x : Fin n, Fin (pdim Φ σ x) → ZMod 2)

/-- **The parity of a tuple of coordinates of a word**: the sum of the parities of its coordinates. -/
def wordPar : ∀ w : List (Fin n), WordIdx (pdim Φ σ) w → ZMod 2
  | [], _ => 0
  | x :: w, o => Γ x o.1 + wordPar w o.2

/-- The family of the parity operators of the letters at every position. -/
abbrev gradFam : PosFam (pdim Φ σ) := fun _ x => gradingOp (Γ x)

/-- **The parity operator by position is diagonal with the sign of the parity of the tuple.** -/
theorem posOp_gradingOp_apply : ∀ (w : List (Fin n)) (o o' : WordIdx (pdim Φ σ) w),
    posOp w (gradFam Γ) o o' = if o = o' then sgn (wordPar Γ w o) else 0
  | [], o, o' => by
    rw [posOp_nil_apply, ite_eq_left (Subsingleton.elim o o')]
    simp [wordPar, SymPlGH.Algebra.Super.sgn_zero]
  | x :: w, o, o' => by
    rw [show o = (o.1, o.2) from rfl, show o' = (o'.1, o'.2) from rfl, posOp_cons_apply]
    have hsh : PosFam.shift 1 (gradFam Γ) = gradFam Γ := rfl
    rw [hsh, posOp_gradingOp_apply w o.2 o'.2]
    simp only [gradFam, gradingOp, Matrix.diagonal_apply, wordPar, SymPlGH.Algebra.Super.sgn_add, Prod.mk.injEq]
    by_cases h1 : o.1 = o'.1 <;> by_cases h2 : o.2 = o'.2 <;> simp [h1, h2]

/-- **A block commuting with the parity operators joins tuples of equal word parity.** -/
theorem wordPar_eq_of_comm {wo wi : List (Fin n)} (K : Matrix (WordIdx (pdim Φ σ) wo) (WordIdx (pdim Φ σ) wi) ℂ)
    (hcomm : posOp wo (gradFam Γ) * K = K * posOp wi (gradFam Γ)) {o : WordIdx (pdim Φ σ) wo}
    {i : WordIdx (pdim Φ σ) wi} (hne : K o i ≠ 0) : wordPar Γ wo o = wordPar Γ wi i := by
  have e := congrFun (congrFun hcomm o) i
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single o, Finset.sum_eq_single i] at e
  · rw [posOp_gradingOp_apply, posOp_gradingOp_apply, ite_eq_left rfl, ite_eq_left rfl] at e
    have e' : K o i * sgn (wordPar Γ wo o) = K o i * sgn (wordPar Γ wi i) := by
      rw [mul_comm]
      exact e
    exact eq_of_sgn_eq (mul_left_cancel₀ hne e')
  · intro y _ hy
    rw [posOp_gradingOp_apply, ite_eq_right hy, mul_zero]
  · simp
  · intro y _ hy
    rw [posOp_gradingOp_apply, ite_eq_right (Ne.symm hy), zero_mul]
  · simp

variable {k : ℕ} {s : Fin n → ℕ} (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (σ x)) l l' → Fin (s x) → Fin k)
  (parI : Fin k → ZMod 2) (corr : ∀ x : Fin n, Fin (pdim Φ σ x) → ZMod 2)

/-- The word parity of a parity that is the slot parity plus a correction. -/
theorem wordPar_eq_add (hΓ : ∀ x t, Γ x t = coordSlotPar tup parI x t + corr x t) :
    ∀ (w : List (Fin n)) (o : WordIdx (pdim Φ σ) w), wordPar Γ w o = wordSlotPar tup parI w o + wordPar corr w o
  | [], _ => by simp [wordPar, wordSlotPar]
  | x :: w, o => by
    simp only [wordPar, wordSlotPar, hΓ, wordPar_eq_add hΓ w o.2]
    ring

/-- A correction that is the same on the sets of the positions has the same word parity on tuples in the sets. -/
theorem wordPar_eq_of_wordIn : ∀ (w : List (Fin n)) (Q : ℕ → ∀ x : Fin n, Fin (pdim Φ σ x) → Prop)
    (_ : ∀ m x t t', Q m x t → Q m x t' → corr x t = corr x t') (o o' : WordIdx (pdim Φ σ) w),
    WordIn Q w o → WordIn Q w o' → wordPar corr w o = wordPar corr w o'
  | [], _, _, _, _, _, _ => rfl
  | x :: w, Q, hQ, o, o', ho, ho' => by
    simp only [wordPar]
    rw [hQ 0 x _ _ ho.1 ho'.1, wordPar_eq_of_wordIn w (fun m => Q (m + 1)) (fun m => hQ (m + 1)) o.2 o'.2 ho.2 ho'.2]

/-- **The total slot parity of a block from its parity law**: a block commuting with the parity operators of a parity
equal to the slot parity plus a correction that is the same on the sets in which the nonzero entries have their
coordinates has the same slot parity of the output and the input together at all nonzero entries. -/
theorem wordSlotPar_const_of_comm {wo wi : List (Fin n)}
    (K : Matrix (WordIdx (pdim Φ σ) wo) (WordIdx (pdim Φ σ) wi) ℂ)
    (hΓ : ∀ x t, Γ x t = coordSlotPar tup parI x t + corr x t)
    (hcomm : posOp wo (gradFam Γ) * K = K * posOp wi (gradFam Γ))
    (Qo Qi : ℕ → ∀ x : Fin n, Fin (pdim Φ σ x) → Prop)
    (hnz : ∀ o i, K o i ≠ 0 → WordIn Qo wo o ∧ WordIn Qi wi i)
    (hQo : ∀ m x t t', Qo m x t → Qo m x t' → corr x t = corr x t')
    (hQi : ∀ m x t t', Qi m x t → Qi m x t' → corr x t = corr x t') :
    ∀ o i o' i', K o i ≠ 0 → K o' i' ≠ 0 →
      wordSlotPar tup parI wo o + wordSlotPar tup parI wi i =
        wordSlotPar tup parI wo o' + wordSlotPar tup parI wi i' := by
  intro o i o' i' he he'
  have e := wordPar_eq_of_comm Γ K hcomm he
  have e' := wordPar_eq_of_comm Γ K hcomm he'
  rw [wordPar_eq_add Γ tup parI corr hΓ, wordPar_eq_add Γ tup parI corr hΓ] at e e'
  have co := wordPar_eq_of_wordIn corr wo Qo hQo o o' (hnz _ _ he).1 (hnz _ _ he').1
  have ci := wordPar_eq_of_wordIn corr wi Qi hQi i i' (hnz _ _ he).2 (hnz _ _ he').2
  have k : ∀ a b c d c' d' : ZMod 2, a + c = b + d → c = c' → d = d' → a + b = c' + d' := by decide
  have h1 := k _ _ _ _ _ _ e co ci
  have h2 := k _ _ _ _ _ _ e' rfl rfl
  rw [h1, h2]

end Words

section Guard

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {G : Type} [CommGroup G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  (lineR : LineLetter N → Equiv.Perm J₀)
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {σ' : Fin T.letters → ι}
  (Pt Pg : ∀ x : Fin T.letters, Fin d → Matrix (Fin (pdim Φ (someL σ') x)) (Fin (pdim Φ (someL σ') x)) ℂ)
  (Fam : List (Fin d) → ∀ a : RefAtom (withReaders T.signature), ∀ b c : J₀,
    Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
      (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)
  (hPt : ∀ x v s s', Pt x v s s' ≠ 0 → coordLabels Φ (someL σ') x s = coordLabels Φ (someL σ') x s')
  (hPg : ∀ x v s s', Pg x v s s' ≠ 0 → coordLabels Φ (someL σ') x s = coordLabels Φ (someL σ') x s')
  (Γ : ∀ x : Fin T.letters, Fin (pdim Φ (someL σ') x) → ZMod 2)

open scoped Notation.WoK_WiK_etc

omit [CommGroup G] [NeZero d] [MulAction G J₀] in
/-- The parity operators by position keep the labels. -/
theorem labelDiag_gradFam : LabelDiag Φ (someL σ') (gradFam Γ) := by
  intro m x s s' h
  simp only [gradFam, gradingOp, Matrix.diagonal_apply] at h
  split_ifs at h with e
  · rw [e]
  · exact absurd rfl h

omit [CommGroup G] [NeZero d] [MulAction G J₀] in
/-- Operators by position whose matrices commute at every position and letter commute. -/
theorem posOp_comm_of_letterComm (w : List (Fin T.letters)) (Fo : PosFam (pdim Φ (someL σ')))
    (h : LetterComm (fun x => gradingOp (Γ x)) Fo) :
    posOp w (gradFam Γ) * posOp w Fo = posOp w Fo * posOp w (gradFam Γ) := by
  rw [posOp_mul, posOp_mul]
  congr 1
  funext m x
  exact h m x

include hPt hPg in
/-- **The block of a guarded role commutes with the parity operators of its words** when the parity operators commute
with the projectors of the tags and the grade projectors, and the coupon family at the configuration and the label, in
Kronecker coordinates, commutes with them. -/
theorem guardBlk_comm_grading (k : CompiledRole N W) (τ : Config d) (l : J₀)
    (hΓt : ∀ x v, gradingOp (Γ x) * Pt x v = Pt x v * gradingOp (Γ x))
    (hΓg : ∀ x v, gradingOp (Γ x) * Pg x v = Pg x v * gradingOp (Γ x))
    (hΨ : (kronAt Φ (someL σ') WoK l EK)ᴴ * posOp WoK (gradFam Γ) * kronAt Φ (someL σ') WoK l EK * FK =
      FK * ((kronAt Φ (someL σ') WiK l EK)ᴴ * posOp WiK (gradFam Γ) * kronAt Φ (someL σ') WiK l EK)) :
    posOp WoK (gradFam Γ) * guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam k τ l =
      guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam k τ l * posOp WiK (gradFam Γ) := by
  unfold guardBlk
  rw [kron_cfgFamily ρ roleOf Φ (someL σ') _ _ (Fam (cfgList τ)) (labels_ptAt Pt hPt (cfgList τ))
    (labels_ptAt Pg hPg (cfgList τ)) (Fin.castAdd T.letters (ρ.coupon k), refs₀) l EK]
  have hG := labelDiag_gradFam Γ
  have e1 := kronAt_posOp Φ (someL σ') WoK _ hG l EK
  have e2 := kronAt_conj_posOp Φ (someL σ') WiK _ hG l EK
  have hK : posOp WoK (gradFam Γ) * (kronAt Φ (someL σ') WoK l EK * FK * (kronAt Φ (someL σ') WiK l EK)ᴴ) =
      kronAt Φ (someL σ') WoK l EK * FK * (kronAt Φ (someL σ') WiK l EK)ᴴ * posOp WiK (gradFam Γ) := by
    calc posOp WoK (gradFam Γ) * (kronAt Φ (someL σ') WoK l EK * FK * (kronAt Φ (someL σ') WiK l EK)ᴴ)
        = posOp WoK (gradFam Γ) * kronAt Φ (someL σ') WoK l EK * FK * (kronAt Φ (someL σ') WiK l EK)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = kronAt Φ (someL σ') WoK l EK * (kronAt Φ (someL σ') WoK l EK)ᴴ * posOp WoK (gradFam Γ) *
          kronAt Φ (someL σ') WoK l EK * FK * (kronAt Φ (someL σ') WiK l EK)ᴴ := by rw [e1]
      _ = kronAt Φ (someL σ') WoK l EK * ((kronAt Φ (someL σ') WoK l EK)ᴴ * posOp WoK (gradFam Γ) *
          kronAt Φ (someL σ') WoK l EK * FK) * (kronAt Φ (someL σ') WiK l EK)ᴴ := by simp only [Matrix.mul_assoc]
      _ = kronAt Φ (someL σ') WoK l EK * (FK * ((kronAt Φ (someL σ') WiK l EK)ᴴ * posOp WiK (gradFam Γ) *
          kronAt Φ (someL σ') WiK l EK)) * (kronAt Φ (someL σ') WiK l EK)ᴴ := by rw [hΨ]
      _ = kronAt Φ (someL σ') WoK l EK * FK * ((kronAt Φ (someL σ') WiK l EK)ᴴ * posOp WiK (gradFam Γ) *
          (kronAt Φ (someL σ') WiK l EK * (kronAt Φ (someL σ') WiK l EK)ᴴ)) := by simp only [Matrix.mul_assoc]
      _ = kronAt Φ (someL σ') WoK l EK * FK * ((kronAt Φ (someL σ') WiK l EK)ᴴ * posOp WiK (gradFam Γ)) := by
          rw [e2]
      _ = kronAt Φ (someL σ') WoK l EK * FK * (kronAt Φ (someL σ') WiK l EK)ᴴ * posOp WiK (gradFam Γ) := by
          simp only [Matrix.mul_assoc]
  exact sandwich_comm
    (posOp_comm_of_letterComm Γ WoK _ (letterComm_outProj ρ roleOf Φ _ _ _ (fun x => gradingOp (Γ x))
      (comm_ptAt Pt _ hΓt _) (comm_ptAt Pg _ hΓg _) _)) hK
    (posOp_comm_of_letterComm Γ WiK _ (letterComm_inProj roleOf Φ _ _ _ (fun x => gradingOp (Γ x))
      (comm_ptAt Pt _ hΓt _) (comm_ptAt Pg _ hΓg _) _))

end Guard

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
