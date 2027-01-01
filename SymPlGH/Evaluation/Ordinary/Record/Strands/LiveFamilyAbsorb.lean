module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.WordMapKron
public import SymPlGH.Evaluation.Ordinary.Record.Strands.KronCoords

/-!
# Families absorbed by the read projections vanish off the live coordinates

See Lemma 17.27.

Let the operators `Pk` of the letters vanish on the rows and on the columns of the coordinates that are not live. The
Kronecker product of the operators along a word then vanishes on the rows and on the columns of the tuples that are not
tuples of live letters (`posOp_eq_zero_of_dead_row`, `posOp_eq_zero_of_dead_col`), so a matrix that the products absorb
on both sides vanishes off these tuples (`entry_eq_zero_of_absorb`). When the operators of the letters have the fibres
of the maps `M` of the letters as their blocks and commute with the operators of the projector families by position,
and a family is absorbed in the fibre by the word maps of `M` on both sides, the family between the projectors is
absorbed by the products in Kronecker coordinates (`kronFam_projFamily_absorb_out`, `kronFam_projFamily_absorb_in`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record LabelProp CodeLegs
open Matrix
open scoped Matrix Kronecker BigOperators

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

section Dead

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {n : ℕ} (σ : Fin n → L)
  (live : ∀ x, Fin (pdim Φ σ x) → Prop)
  (Pk : ∀ x : Fin n, Matrix (Fin (pdim Φ σ x)) (Fin (pdim Φ σ x)) ℂ)

/-- **The product of the operators along a word vanishes on the rows of a tuple that is not live.** -/
theorem posOp_eq_zero_of_dead_row (hrow : ∀ x t, ¬ live x t → ∀ t', Pk x t t' = 0) :
    ∀ (w : List (Fin n)) (j j' : WordIdx (pdim Φ σ) w), ¬ AllLive (fullCoords Φ σ) live w j →
      posOp w (fun _ => Pk) j j' = 0
  | [], _, _, h => absurd trivial h
  | x :: w, j, j', h => by
    rw [show j = (j.1, j.2) from rfl, show j' = (j'.1, j'.2) from rfl, posOp_cons_apply]
    by_cases ht : live x j.1
    · have hs : ¬ AllLive (fullCoords Φ σ) live w j.2 := fun hs => h ⟨ht, hs⟩
      rw [show (PosFam.shift 1 fun _ => Pk : PosFam (pdim Φ σ)) = fun _ => Pk from rfl,
        posOp_eq_zero_of_dead_row hrow w j.2 j'.2 hs, mul_zero]
    · rw [hrow x j.1 ht j'.1, zero_mul]

/-- **The product of the operators along a word vanishes on the columns of a tuple that is not live.** -/
theorem posOp_eq_zero_of_dead_col (hcol : ∀ x t, ¬ live x t → ∀ t', Pk x t' t = 0) :
    ∀ (w : List (Fin n)) (j j' : WordIdx (pdim Φ σ) w), ¬ AllLive (fullCoords Φ σ) live w j →
      posOp w (fun _ => Pk) j' j = 0
  | [], _, _, h => absurd trivial h
  | x :: w, j, j', h => by
    rw [show j = (j.1, j.2) from rfl, show j' = (j'.1, j'.2) from rfl, posOp_cons_apply]
    by_cases ht : live x j.1
    · have hs : ¬ AllLive (fullCoords Φ σ) live w j.2 := fun hs => h ⟨ht, hs⟩
      rw [show (PosFam.shift 1 fun _ => Pk : PosFam (pdim Φ σ)) = fun _ => Pk from rfl,
        posOp_eq_zero_of_dead_col hcol w j.2 j'.2 hs, mul_zero]
    · rw [hcol x j.1 ht j'.1, zero_mul]

/-- **A matrix absorbed on both sides by the products of the operators vanishes off the tuples of live letters.** -/
theorem entry_eq_zero_of_absorb (hrow : ∀ x t, ¬ live x t → ∀ t', Pk x t t' = 0)
    (hcol : ∀ x t, ¬ live x t → ∀ t', Pk x t' t = 0) {u v : List (Fin n)}
    (M : Matrix (WordIdx (pdim Φ σ) v) (WordIdx (pdim Φ σ) u) ℂ) (ho : posOp v (fun _ => Pk) * M = M)
    (hi : M * posOp u (fun _ => Pk) = M) (j : WordIdx (pdim Φ σ) v) (i : WordIdx (pdim Φ σ) u)
    (h : ¬ AllLive (fullCoords Φ σ) live v j ∨ ¬ AllLive (fullCoords Φ σ) live u i) : M j i = 0 := by
  rcases h with h | h
  · rw [← ho, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun j' _ => by rw [posOp_eq_zero_of_dead_row Φ σ live Pk hrow v j j' h, zero_mul]
  · rw [← hi, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun i' _ => by rw [posOp_eq_zero_of_dead_col Φ σ live Pk hcol u i i' h, mul_zero]

end Dead

section Absorb

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {n : ℕ} (σ : Fin n → L)
  (M : ∀ x : Fin n, Mat F.dim (.letter (σ x)) (.letter (σ x))) (hM : ∀ x, M x ∈ F.homSpan _ _)
  (Pk : ∀ x : Fin n, Matrix (Fin (pdim Φ σ x)) (Fin (pdim Φ σ x)) ℂ)
  (hPk : ∀ x s s', Pk x s s' ≠ 0 → coordLabels Φ σ x s = coordLabels Φ σ x s')
  (hPB : ∀ x a b, (letterCol Φ σ x a b)ᴴ * Pk x * letterCol Φ σ x a b = Φ.map ⟨M x, hM x⟩ a b)
  {A : Type} {inp out : A → List (Fin n)}

/-- The products of the operators of the letters commute with an operator by position when the operators of the
letters commute with its matrices. -/
theorem recWordProj_comm_posOp (Fo : PosFam (pdim Φ σ)) (hc : ∀ m x, Pk x * Fo m x = Fo m x * Pk x)
    (w : List (Fin n)) : recWordProj Pk w * posOp w Fo = posOp w Fo * recWordProj Pk w := by
  rw [recWordProj_eq_posOp, posOp_mul, posOp_mul]
  congr 1
  funext m x
  exact hc m x

include hPk hPB in
/-- **The family between projectors by position is absorbed on the output by the products of the operators** in
Kronecker coordinates, when the family is absorbed in the fibre by the word maps on its output and the operators commute
with the projectors on the output. -/
theorem kronFam_projFamily_absorb_out (Fo Fi : A → PosFam (pdim Φ σ))
    (Ψ : ∀ k (a c : J₀), Matrix (Φ.Idx (ofList σ (out k)) a c) (Φ.Idx (ofList σ (inp k)) a c) ℂ)
    (hc : ∀ k m x, Pk x * Fo k m x = Fo k m x * Pk x)
    (hΨ : ∀ k a c, Φ.map ⟨wordMapOf σ M (out k), wordMapOf_mem F σ M hM _⟩ a c * Ψ k a c = Ψ k a c)
    (k : A) (a c : J₀) :
    posOp (out k) (fun _ => Pk) * kronFam Φ σ (projFamily Φ σ Fo Fi Ψ) k a c =
      kronFam Φ σ (projFamily Φ σ Fo Fi Ψ) k a c := by
  have hW := recWordProj_mul_kronAt Φ σ M hM Pk hPk hPB (out k) a c
  have hWT := kronAt_conjTranspose_mul_recWordProj Φ σ M hM Pk hPk hPB (out k) a c
  have hcomm := recWordProj_comm_posOp Φ σ Pk (Fo k) (hc k) (out k)
  rw [← recWordProj_eq_posOp]
  unfold kronFam projFamily
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (recWordProj Pk (out k)), hW, Matrix.mul_assoc]
  refine congrArg (HMul.hMul _) ?_
  rw [← Matrix.mul_assoc (Φ.map _ a c), ← hWT, Matrix.mul_assoc]
  refine congrArg (HMul.hMul _) ?_
  rw [← Matrix.mul_assoc (recWordProj Pk (out k)), hcomm, Matrix.mul_assoc]
  refine congrArg (HMul.hMul _) ?_
  rw [← Matrix.mul_assoc (recWordProj Pk (out k)), hW, Matrix.mul_assoc]
  refine congrArg (HMul.hMul _) ?_
  rw [← Matrix.mul_assoc, hΨ k a c]

include hPk hPB in
/-- **The family between projectors by position is absorbed on the input by the products of the operators** in
Kronecker coordinates. -/
theorem kronFam_projFamily_absorb_in (Fo Fi : A → PosFam (pdim Φ σ))
    (Ψ : ∀ k (a c : J₀), Matrix (Φ.Idx (ofList σ (out k)) a c) (Φ.Idx (ofList σ (inp k)) a c) ℂ)
    (hc : ∀ k m x, Pk x * Fi k m x = Fi k m x * Pk x)
    (hΨ : ∀ k a c, Ψ k a c * Φ.map ⟨wordMapOf σ M (inp k), wordMapOf_mem F σ M hM _⟩ a c = Ψ k a c)
    (k : A) (a c : J₀) :
    kronFam Φ σ (projFamily Φ σ Fo Fi Ψ) k a c * posOp (inp k) (fun _ => Pk) =
      kronFam Φ σ (projFamily Φ σ Fo Fi Ψ) k a c := by
  have hW := recWordProj_mul_kronAt Φ σ M hM Pk hPk hPB (inp k) a c
  have hWT := kronAt_conjTranspose_mul_recWordProj Φ σ M hM Pk hPk hPB (inp k) a c
  have hcomm := recWordProj_comm_posOp Φ σ Pk (Fi k) (hc k) (inp k)
  rw [← recWordProj_eq_posOp]
  unfold kronFam projFamily
  simp only [Matrix.mul_assoc]
  rw [hWT, ← Matrix.mul_assoc (kronAt Φ σ (inp k) a c) (Φ.map _ a c), ← hW,
    Matrix.mul_assoc (recWordProj Pk (inp k)), ← Matrix.mul_assoc (posOp (inp k) (Fi k)) (recWordProj Pk (inp k)),
    ← hcomm, Matrix.mul_assoc (recWordProj Pk (inp k)) (posOp (inp k) (Fi k)),
    ← Matrix.mul_assoc ((kronAt Φ σ (inp k) a c)ᴴ) (recWordProj Pk (inp k)), hWT, Matrix.mul_assoc (Φ.map _ a c),
    ← Matrix.mul_assoc (Ψ k a c) (Φ.map _ a c), hΨ k a c]

end Absorb

namespace Ribbon

section Commute

variable {N : ℕ} {W : Type} {Lq : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lq}
  (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {Lt : Type} {F : Alphabet Lt} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Lt → Prop} {reader : ∀ W : Word Lt, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) (σL : Fin T.letters → Lt)
  (Pk : ∀ x : Fin T.letters, Matrix (Fin (pdim Φ σL x)) (Fin (pdim Φ σL x)) ℂ)

/-- **The operators of the letters commute with the projectors of a list of reader layers** when they commute with the
projectors of the tags. -/
theorem commute_portProj (P' : ∀ x : Fin T.letters, ℕ → Matrix (Fin (pdim Φ σL x)) (Fin (pdim Φ σL x)) ℂ)
    (hP : ∀ x t, Commute (Pk x) (P' x t)) :
    ∀ (Ls : List (Layer N W)) (tg : ℕ → ℕ) (m : ℕ) (x : Fin T.letters), Commute (Pk x) (portProj P' Ls tg m x)
  | [], _, _, _ => Commute.one_right _
  | ℓ :: Ls, tg, m, x => by
    show Commute (Pk x) (PosFam.single ℓ.pos (projAt P' (tg 0)) m x * portProj P' Ls (fun m => tg (m + 1)) m x)
    refine Commute.mul_right ?_ (commute_portProj P' hP Ls _ m x)
    unfold PosFam.single projAt
    split
    · exact hP x _
    · exact Commute.one_right _

variable (P Pg : ∀ x : Fin T.letters, ℕ → Matrix (Fin (pdim Φ σL x)) (Fin (pdim Φ σL x)) ℂ)

/-- **The operators of the letters commute with the projectors of the output readers of every atom.** -/
theorem commute_outProj (hP : ∀ x t, Commute (Pk x) (P x t)) (hPg : ∀ x t, Commute (Pk x) (Pg x t))
    (a : RefAtom (withReaders T.signature)) (m : ℕ) (x : Fin T.letters) :
    Commute (Pk x) (outProj ρ roleOf Φ σL P Pg a m x) := by
  obtain ⟨i, r⟩ := a
  induction i using Fin.addCases with
  | left c =>
    simp only [outProj, Fin.addCases_left]
    split
    · exact commute_portProj Φ σL Pk _ (roleProj_rec P Pg (Q := fun P' => ∀ x t, Commute (Pk x) (P' x t)) hP hPg _)
        _ _ m x
    · exact Commute.one_right _
  | right y =>
    simp only [outProj, Fin.addCases_right]
    exact Commute.one_right _

/-- **The operators of the letters commute with the projectors of the input readers of every atom.** -/
theorem commute_inProj (hP : ∀ x t, Commute (Pk x) (P x t)) (hPg : ∀ x t, Commute (Pk x) (Pg x t))
    (a : RefAtom (withReaders T.signature)) (m : ℕ) (x : Fin T.letters) :
    Commute (Pk x) (inProj roleOf Φ σL P Pg a m x) := by
  obtain ⟨i, r⟩ := a
  induction i using Fin.addCases with
  | left c =>
    simp only [inProj, Fin.addCases_left]
    split
    · exact commute_portProj Φ σL Pk _ (roleProj_rec P Pg (Q := fun P' => ∀ x t, Commute (Pk x) (P' x t)) hP hPg _)
        _ _ m x
    · split
      · exact commute_portProj Φ σL Pk Pg hPg _ _ m x
      · exact Commute.one_right _
  | right y =>
    simp only [inProj, Fin.addCases_right]
    exact Commute.one_right _

end Commute

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
