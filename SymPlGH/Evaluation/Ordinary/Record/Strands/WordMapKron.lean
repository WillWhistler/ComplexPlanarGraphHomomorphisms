module

public import SymPlGH.Evaluation.Ordinary.Record.RecordTablesAvg
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LegPositions
public import SymPlGH.Evaluation.Ordinary.Record.Strands.ProjectorFamily
public import SymPlGH.Evaluation.Ordinary.Record.Strands.ReaderBlocks
public import SymPlGH.Evaluation.Ordinary.Record.Strands.GaugeTags
public import SymPlGH.Evaluation.Ordinary.Record.FibreMatrix
public import SymPlGH.Evaluation.Ordinary.Record.Bridge

/-!
# The read projections of the words in Kronecker coordinates

See Lemma 17.27: the identity of a range is `p_T`.

The tensor product of maps of the letters along a word (`wordMapOf`) is a map of the palette when they are
(`wordMapOf_mem`). Let operators `Pk` on the coordinates of the letters keep the labels, with the fibres of the maps
of the letters as their blocks. Their Kronecker product on a word (`recWordProj`), an operator by position
(`recWordProj_eq_posOp`), read through the Kronecker embedding at a pair of outer labels is the fibre of the word map
(`kronAt_conj_recWordProj`, by the naturality of `J`), and it intertwines the embeddings with that fibre on either
side (`recWordProj_mul_kronAt`, `kronAt_conjTranspose_mul_recWordProj`, `recWordProj_mul_kron`,
`kron_conjTranspose_mul_recWordProj`). So a coupon matrix of the fibre tables whose coupon map is sandwiched in the
fibre by the word maps of its words is sandwiched by the Kronecker products on its words (`recMat_wordProj`). The
blocks of the Kronecker operator of a family on a letter are the family (`letterCol_conj_recProj`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record LabelProp CodeLegs
open Matrix
open scoped Matrix Kronecker BigOperators

section WordMap

variable {L : Type} {d : L → ℕ} {n : ℕ} (σ : Fin n → L)

/-- **The tensor product of maps of the letters along a word.** -/
def wordMapOf (M : ∀ x : Fin n, Mat d (.letter (σ x)) (.letter (σ x))) :
    ∀ u : List (Fin n), Mat d (ofList σ u) (ofList σ u)
  | [] => 1
  | x :: w => M x ⊗ₖ wordMapOf M w

/-- A predicate holding at every coupon holds at the coupons of every expression. -/
theorem couponsIn_of_forall {S : CouponSignature n} {P : Fin S.coupons → Prop} (h : ∀ k, P k) :
    ∀ {u v : List (Fin n)} (e : Expr S u v), CouponsIn P e
  | _, _, .coupon k => h k
  | _, _, .id _ => trivial
  | _, _, .read _ => trivial
  | _, _, .comp e₁ e₂ => ⟨couponsIn_of_forall h e₁, couponsIn_of_forall h e₂⟩
  | _, _, .tensor e₁ e₂ => ⟨couponsIn_of_forall h e₁, couponsIn_of_forall h e₂⟩

end WordMap

/-- The tensor product of maps of the letters of an alphabet along a word is a map of the alphabet. -/
theorem wordMapOf_mem {L : Type} (F : Alphabet L) {n : ℕ} (σ : Fin n → L)
    (M : ∀ x : Fin n, Mat F.dim (.letter (σ x)) (.letter (σ x))) (hM : ∀ x, M x ∈ F.homSpan _ _) :
    ∀ u : List (Fin n), wordMapOf σ M u ∈ F.homSpan (ofList σ u) (ofList σ u)
  | [] => F.one_mem _
  | x :: w => F.tensor_mem (hM x) (wordMapOf_mem F σ M hM w)

section Kron

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {n : ℕ} (σ : Fin n → L)
  (M : ∀ x : Fin n, Mat F.dim (.letter (σ x)) (.letter (σ x))) (hM : ∀ x, M x ∈ F.homSpan _ _)
  (Pk : ∀ x : Fin n, Matrix (Fin (pdim Φ σ x)) (Fin (pdim Φ σ x)) ℂ)
  (hPk : ∀ x s s', Pk x s s' ≠ 0 → coordLabels Φ σ x s = coordLabels Φ σ x s')
  (hPB : ∀ x a b, (letterCol Φ σ x a b)ᴴ * Pk x * letterCol Φ σ x a b = Φ.map ⟨M x, hM x⟩ a b)

/-- **The Kronecker product of operators of the letters along a word is an operator by position.** -/
theorem recWordProj_eq_posOp : ∀ u : List (Fin n), recWordProj Pk u = posOp u (fun _ => Pk)
  | [] => rfl
  | x :: w => by
    show Pk x ⊗ₖ recWordProj Pk w = Pk x ⊗ₖ posOp w (PosFam.shift 1 fun _ => Pk)
    rw [recWordProj_eq_posOp w]
    rfl

include hPk hPB in
/-- **The Kronecker product of the operators of the letters along a word, read through the Kronecker embedding at a pair
of outer labels, is the fibre of the word map**, when the operators keep the labels and have the fibres of the maps of
the letters as their blocks. -/
theorem kronAt_conj_recWordProj : ∀ (u : List (Fin n)) (a c : J₀),
    (kronAt Φ σ u a c)ᴴ * recWordProj Pk u * kronAt Φ σ u a c =
      Φ.map ⟨wordMapOf σ M u, wordMapOf_mem F σ M hM u⟩ a c
  | [], a, c => by
    show (kronAt Φ σ [] a c)ᴴ * 1 * kronAt Φ σ [] a c = Φ.map ⟨1, F.one_mem _⟩ a c
    rw [Matrix.mul_one, LabelProp.kronAt_gram, Φ.map_one]
  | x :: u, a, c => by
    show (kronAt Φ σ (x :: u) a c)ᴴ * (Pk x ⊗ₖ recWordProj Pk u) * kronAt Φ σ (x :: u) a c =
      Φ.map ⟨M x ⊗ₖ wordMapOf σ M u, F.tensor_mem (hM x) (wordMapOf_mem F σ M hM u)⟩ a c
    rw [kronAt_cons_conj Φ σ x u (Pk x) (hPk x) (recWordProj Pk u) a c]
    have e1 : (fun a b => (letterCol Φ σ x a b)ᴴ * Pk x * letterCol Φ σ x a b) =
        fun a b => Φ.map ⟨M x, hM x⟩ a b := funext fun a => funext fun b => hPB x a b
    have e2 : (fun b c => (kronAt Φ σ u b c)ᴴ * recWordProj Pk u * kronAt Φ σ u b c) =
        fun b c => Φ.map ⟨wordMapOf σ M u, wordMapOf_mem F σ M hM u⟩ b c :=
      funext fun b => funext fun c => kronAt_conj_recWordProj u b c
    rw [e1, e2, ← J_natural_matrix Φ ⟨M x, hM x⟩ ⟨wordMapOf σ M u, wordMapOf_mem F σ M hM u⟩ a c, Matrix.mul_assoc,
      (Φ.j_unitary _ _ a c).2, Matrix.mul_one]

include hPk hPB in
/-- **The Kronecker product of the operators of the letters intertwines the Kronecker embedding with the fibre of the
word map.** -/
theorem recWordProj_mul_kronAt (u : List (Fin n)) (a c : J₀) :
    recWordProj Pk u * kronAt Φ σ u a c =
      kronAt Φ σ u a c * Φ.map ⟨wordMapOf σ M u, wordMapOf_mem F σ M hM u⟩ a c := by
  rw [← kronAt_conj_recWordProj Φ σ M hM Pk hPk hPB u a c, recWordProj_eq_posOp, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc]
  exact (kronAt_posOp Φ σ u (fun _ => Pk) (fun _ x s s' h => hPk x s s' h) a c).symm

include hPk hPB in
/-- **The adjoint of the Kronecker embedding intertwines the Kronecker product of the operators of the letters with the
fibre of the word map.** -/
theorem kronAt_conjTranspose_mul_recWordProj (u : List (Fin n)) (a c : J₀) :
    (kronAt Φ σ u a c)ᴴ * recWordProj Pk u =
      Φ.map ⟨wordMapOf σ M u, wordMapOf_mem F σ M hM u⟩ a c * (kronAt Φ σ u a c)ᴴ := by
  rw [← kronAt_conj_recWordProj Φ σ M hM Pk hPk hPB u a c, recWordProj_eq_posOp,
    Matrix.mul_assoc ((kronAt Φ σ u a c)ᴴ * posOp u fun _ => Pk) (kronAt Φ σ u a c) (kronAt Φ σ u a c)ᴴ]
  exact (kronAt_conj_posOp Φ σ u (fun _ => Pk) (fun _ x s s' h => hPk x s s' h) a c).symm

/-- Two families of label blocks multiply blockwise. -/
theorem BD_mul_BD {A B C : J₀ → J₀ → Type} [∀ a c, Fintype (B a c)] [∀ a c, DecidableEq (B a c)]
    (M : ∀ a c, Matrix (A a c) (B a c) ℂ) (N : ∀ a c, Matrix (B a c) (C a c) ℂ) :
    BD M * BD N = BD fun a c => M a c * N a c :=
  (Matrix.blockDiagonal'_mul _ _).symm

include hPk hPB in
/-- **The Kronecker product of the operators of the letters intertwines the total Kronecker embedding with the block
fibres of the word map.** -/
theorem recWordProj_mul_kron (u : List (Fin n)) :
    recWordProj Pk u * kron Φ σ u =
      kron Φ σ u * BD fun a c => Φ.map ⟨wordMapOf σ M u, wordMapOf_mem F σ M hM u⟩ a c := by
  ext t ⟨⟨a, c⟩, y⟩
  exact (congrFun (congrFun (recWordProj_mul_kronAt Φ σ M hM Pk hPk hPB u a c) t) y).trans
    (congrFun (congrFun (restr_mul_BD Φ (kron Φ σ u)
      (fun a c => Φ.map ⟨wordMapOf σ M u, wordMapOf_mem F σ M hM u⟩ a c) a c).symm t) y)

include hPk hPB in
/-- **The adjoint of the total Kronecker embedding intertwines the Kronecker product of the operators of the letters
with the block fibres of the word map.** -/
theorem kron_conjTranspose_mul_recWordProj (u : List (Fin n)) :
    (kron Φ σ u)ᴴ * recWordProj Pk u =
      (BD fun a c => Φ.map ⟨wordMapOf σ M u, wordMapOf_mem F σ M hM u⟩ a c) * (kron Φ σ u)ᴴ := by
  ext ⟨⟨a, c⟩, y⟩ s
  refine (congrFun (congrFun (kronAt_conjTranspose_mul_recWordProj Φ σ M hM Pk hPk hPB u a c) y) s).trans ?_
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single (a, c)]
  · refine Finset.sum_congr rfl fun y' _ => ?_
    simp only [BD, blockDiagonal'_apply_eq]
    rfl
  · intro p _ hp
    refine Finset.sum_eq_zero fun y' _ => ?_
    simp only [BD]
    rw [blockDiagonal'_apply_ne _ _ _ (fun e => hp e.symm), zero_mul]
  · simp

end Kron

namespace Ribbon

section Tables

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) (σ' : Fin T.letters → ι)

/-- **The blocks of the Kronecker operator of a family on a letter are the family.** -/
theorem letterCol_conj_recProj
    (P : ∀ x : Fin T.letters, ∀ b c : J₀,
      Matrix (Φ.Idx (.letter (someL σ' x)) b c) (Φ.Idx (.letter (someL σ' x)) b c) ℂ)
    (x : Fin T.letters) (a b : J₀) :
    (letterCol Φ (someL σ') x a b)ᴴ * recProj Φ σ' P x * letterCol Φ (someL σ') x a b = P x a b := by
  ext i i'
  rw [letterCol_conj_apply]
  unfold recProj
  rw [readerKron_eq_entry Φ (someL σ') x _ a b _ _ (coordLabels_totEquiv Φ _ x a b i), kronAt_listEndFib,
    letterCol_mul_conj_apply]

variable (M : ∀ x : Fin T.letters, Mat F.dim (.letter (someL σ' x)) (.letter (someL σ' x)))
  (hM : ∀ x, M x ∈ F.homSpan _ _)
  (Pk : ∀ x : Fin T.letters, Matrix (Fin (pdim Φ (someL σ') x)) (Fin (pdim Φ (someL σ') x)) ℂ)
  (hPk : ∀ x s s', Pk x s s' ≠ 0 → coordLabels Φ (someL σ') x s = coordLabels Φ (someL σ') x s')
  (hPB : ∀ x a b, (letterCol Φ (someL σ') x a b)ᴴ * Pk x * letterCol Φ (someL σ') x a b = Φ.map ⟨M x, hM x⟩ a b)
  (gC : ∀ k : Fin T.signature.coupons,
    F.homSpan (ofList (someL σ') (T.signature.input k)) (ofList (someL σ') (T.signature.output k)))
  (sc : Fin T.signature.coupons → ℂ)

include hPk hPB in
/-- **A coupon matrix of the fibre tables is sandwiched by the Kronecker products of the operators of the letters on its
words** when its coupon map is sandwiched in the fibre by the word maps of its words (`hin`, `hout`). -/
theorem recMat_wordProj
    (hin : ∀ k a c, Φ.map (gC k) a c *
      Φ.map ⟨wordMapOf (someL σ') M (T.signature.input k), wordMapOf_mem F (someL σ') M hM _⟩ a c =
        Φ.map (gC k) a c)
    (hout : ∀ k a c,
      Φ.map ⟨wordMapOf (someL σ') M (T.signature.output k), wordMapOf_mem F (someL σ') M hM _⟩ a c *
        Φ.map (gC k) a c = Φ.map (gC k) a c)
    (k : Fin T.signature.coupons) :
    recMat Φ σ' gC sc k * recWordProj Pk (T.signature.input k) =
      recWordProj Pk (T.signature.output k) * recMat Φ σ' gC sc k * recWordProj Pk (T.signature.input k) := by
  have hfi : (fun a c => Φ.map (gC k) a c *
      Φ.map ⟨wordMapOf (someL σ') M (T.signature.input k), wordMapOf_mem F (someL σ') M hM _⟩ a c) =
      fun a c => Φ.map (gC k) a c := funext fun a => funext fun c => hin k a c
  have hfo : (fun a c =>
      Φ.map ⟨wordMapOf (someL σ') M (T.signature.output k), wordMapOf_mem F (someL σ') M hM _⟩ a c *
        Φ.map (gC k) a c) = fun a c => Φ.map (gC k) a c := funext fun a => funext fun c => hout k a c
  have h1 : recMat Φ σ' gC sc k * recWordProj Pk (T.signature.input k) = recMat Φ σ' gC sc k := by
    unfold recMat
    rw [Matrix.smul_mul, Matrix.mul_assoc (kron Φ (someL σ') (T.signature.output k) * BD _),
      kron_conjTranspose_mul_recWordProj Φ (someL σ') M hM Pk hPk hPB, ← Matrix.mul_assoc,
      Matrix.mul_assoc (kron Φ (someL σ') (T.signature.output k)) (BD _) (BD _), BD_mul_BD, hfi]
  have h2 : recWordProj Pk (T.signature.output k) * recMat Φ σ' gC sc k = recMat Φ σ' gC sc k := by
    unfold recMat
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      recWordProj_mul_kron Φ (someL σ') M hM Pk hPk hPB,
      Matrix.mul_assoc (kron Φ (someL σ') (T.signature.output k)) (BD _) (BD _), BD_mul_BD, hfo]
  rw [h1, h2, h1]

end Tables

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
