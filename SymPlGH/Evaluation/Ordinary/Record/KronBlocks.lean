module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreBlocks
public import SymPlGH.Evaluation.Ordinary.Record.Strands.TemplateAtoms
public import SymPlGH.Evaluation.Ordinary.Record.Strands.ReaderKron

/-!
# Kronecker tables of arbitrary label blocks

Lemma 17.27 (`[D] = tr(D) / |J₀|` on unit endomorphisms).

The atoms of a plane expression are read by families of label blocks `Ψ` that need not be fibres of generated maps
(a reader read at a tag is such a family), and by Kronecker matrices `X` on the total fibres of the letters. When the
matrix of every atom intertwines the Kronecker embeddings with its blocks (`KronRel`), the value of the expression
over the matrices intertwines the embeddings with the fibre value `fval` of the blocks (`value_mul_kronAt_fval`): the
tensor step joins the two values by the relative tensor product of `fval`. A source of an empty input word cannot
satisfy `KronRel`; a closed expression made of a source whose matrix is `s • K_w B^⊕ K_∅*` followed by atoms with
`KronRel` has the value `s` times the sum over the labels of its labelled evaluations at the unit coordinates
(`value_comp_kron_closed`).

The matrices of coupons with nonempty input words built from blocks, `s • K_out B^⊕ K_in*`, satisfy `KronRel` with the
blocks `s • B` (`kronRel_kronBD`), and the Kronecker operator of a family on a nonempty word intertwines the embeddings
with the family (`kronTot_mul_kronAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record LabelProp
open Matrix
open scoped Matrix Kronecker BigOperators

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {n : ℕ} (σ : Fin n → L)

/-! ## The joining matrix -/

/-- The joining matrix is an isometry in the fibre. -/
theorem appInv_conjTranspose_mul (u u' : List (Fin n)) (a c : J₀) :
    (Φ.map (appInv (F := F) σ u u') a c)ᴴ * Φ.map (appInv (F := F) σ u u') a c = 1 := by
  refine (map_unitary Φ (appInv (F := F) σ u u') ?_ ?_ a c).1
  · change (ofEquiv (appendEquiv' F σ u u').symm)ᴴ * ofEquiv (appendEquiv' F σ u u').symm = 1
    rw [ofEquiv_adj, Equiv.symm_symm, ofEquiv_mul_symm]
  · change ofEquiv (appendEquiv' F σ u u').symm * (ofEquiv (appendEquiv' F σ u u').symm)ᴴ = 1
    rw [ofEquiv_adj, Equiv.symm_symm, ofEquiv_symm_mul]

/-- **Block matrices in Kronecker coordinates on a nonempty input word intertwine the embeddings with the blocks.** -/
theorem kronBD_mul_kronAt {u v : List (Fin n)} (hu : u ≠ []) (s : ℂ)
    (B : ∀ a c : J₀, Matrix (Φ.Idx (ofList σ v) a c) (Φ.Idx (ofList σ u) a c) ℂ) (a c : J₀) :
    (s • (kron Φ σ v * BD B * (kron Φ σ u)ᴴ)) * kronAt Φ σ u a c = kronAt Φ σ v a c * (s • B a c) := by
  calc (s • (kron Φ σ v * BD B * (kron Φ σ u)ᴴ)) * kronAt Φ σ u a c =
        s • restr Φ (kron Φ σ v * BD B * ((kron Φ σ u)ᴴ * kron Φ σ u)) a c := by
        rw [Matrix.smul_mul, ← restr_kron, ← restr_mul, Matrix.mul_assoc (kron Φ σ v * BD B)]
    _ = kronAt Φ σ v a c * (s • B a c) := by
        rw [kron_gram' Φ σ hu, Matrix.mul_one, restr_mul_BD, restr_kron, Matrix.mul_smul]

/-! ## Expressions over Kronecker matrices of arbitrary blocks -/

section Blocks

variable {A : Type} {inp out : A → List (Fin n)}
  (X : ∀ k, Matrix (WordIdx (pdim Φ σ) (out k)) (WordIdx (pdim Φ σ) (inp k)) ℂ)
  (Ψ : ∀ k (a c : J₀), Matrix (Φ.Idx (ofList σ (out k)) a c) (Φ.Idx (ofList σ (inp k)) a c) ℂ)

/-- **The Kronecker matrix of an atom intertwines the embeddings with its blocks.** -/
def KronRel (k : A) : Prop :=
  ∀ a c, X k * kronAt Φ σ (inp k) a c = kronAt Φ σ (out k) a c * Ψ k a c

/-- The tensor step of `value_mul_kronAt_fval`. -/
theorem value_mul_kronAt_fval_tensor {u v u' v' : List (Fin n)} (f : PExpr A inp out u v)
    (g : PExpr A inp out u' v')
    (IHf : ∀ a c, PExpr.value (pdim Φ σ) X f * kronAt Φ σ u a c = kronAt Φ σ v a c * fval Φ σ Ψ f a c)
    (IHg : ∀ a c, PExpr.value (pdim Φ σ) X g * kronAt Φ σ u' a c = kronAt Φ σ v' a c * fval Φ σ Ψ g a c)
    (a c : J₀) :
    PExpr.value (pdim Φ σ) X (PExpr.tensor f g) * kronAt Φ σ (u ++ u') a c =
      kronAt Φ σ (v ++ v') a c * fval Φ σ Ψ (PExpr.tensor f g) a c := by
  set U := fibreUnitsOf Φ
  set Mu := Φ.map (appInv (F := F) σ u u') a c with hMu
  set Ju := Φ.J (ofList σ u) (ofList σ u') a c with hJu
  set Q := Mu * Ju with hQdef
  have hQ : Q * Qᴴ = 1 := by
    rw [hQdef, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Ju, (Φ.j_unitary _ _ a c).2,
      Matrix.one_mul, hMu, appInv_unitary]
  have hfQ : fval Φ σ Ψ (PExpr.tensor f g) a c * Q =
      Φ.map (appInv (F := F) σ v v') a c * Φ.J (ofList σ v) (ofList σ v') a c *
        relKron Φ (fval Φ σ Ψ f) (fval Φ σ Ψ g) a c := by
    show Φ.map (appInv (F := F) σ v v') a c * Φ.J (ofList σ v) (ofList σ v') a c *
        relKron Φ (fval Φ σ Ψ f) (fval Φ σ Ψ g) a c * Juᴴ * Muᴴ * (Mu * Ju) = _
    rw [Matrix.mul_assoc _ Muᴴ, ← Matrix.mul_assoc Muᴴ, hMu, appInv_conjTranspose_mul, Matrix.one_mul,
      Matrix.mul_assoc _ Juᴴ, hJu, (Φ.j_unitary _ _ a c).1, Matrix.mul_one]
  suffices hcols : PExpr.value (pdim Φ σ) X (PExpr.tensor f g) * kronAt Φ σ (u ++ u') a c * Q =
      kronAt Φ σ (v ++ v') a c * fval Φ σ Ψ (PExpr.tensor f g) a c * Q by
    calc _ = PExpr.value (pdim Φ σ) X (PExpr.tensor f g) * kronAt Φ σ (u ++ u') a c * (Q * Qᴴ) := by
            rw [hQ, Matrix.mul_one]
      _ = kronAt Φ σ (v ++ v') a c * fval Φ σ Ψ (PExpr.tensor f g) a c * (Q * Qᴴ) := by
            rw [← Matrix.mul_assoc, hcols, Matrix.mul_assoc]
      _ = _ := by rw [hQ, Matrix.mul_one]
  rw [Matrix.mul_assoc (kronAt Φ σ (v ++ v') a c), hfQ]
  refine ext_of_mulVec_single fun ⟨b, (y, z)⟩ => ?_
  have hq : Q *ᵥ Pi.single (⟨b, (y, z)⟩ : RelIdx Φ (ofList σ u) (ofList σ u') a c) 1 =
      Mu *ᵥ (Ju *ᵥ relTensorVec (I₁ := fun m => Φ.Idx (ofList σ u) a m)
        (I₂ := fun m => Φ.Idx (ofList σ u') m c) b (Pi.single y 1) (Pi.single z 1)) := by
    rw [relTensorVec_single, hQdef, Matrix.mulVec_mulVec]
  rw [← Matrix.mulVec_mulVec, hq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, relKron_mulVec_single]
  funext r
  rw [show (kronAt Φ σ (u ++ u') a c *ᵥ (Mu *ᵥ (Ju *ᵥ relTensorVec (I₁ := fun m => Φ.Idx (ofList σ u) a m)
      (I₂ := fun m => Φ.Idx (ofList σ u') m c) b (Pi.single y 1) (Pi.single z 1)))) =
      fun i => (kronAt Φ σ u a b *ᵥ Pi.single y 1) (appendEquiv (pdim Φ σ) u u' i).1 *
        (kronAt Φ σ u' b c *ᵥ Pi.single z 1) (appendEquiv (pdim Φ σ) u u' i).2 from
    funext fun i => kron_append' Φ σ U u u' a b c _ _ i]
  show ((PExpr.value (pdim Φ σ) X f ⊗ₖ PExpr.value (pdim Φ σ) X g).submatrix (appendEquiv (pdim Φ σ) v v')
      (appendEquiv (pdim Φ σ) u u') *ᵥ _) r = _
  rw [tensor_mulVec, kron_append' Φ σ U v v' a b c, Matrix.mulVec_mulVec, IHf, Matrix.mulVec_mulVec, IHg,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

/-- **The Kronecker matrices of the atoms compute the fibre value of their blocks** (Lemma 17.27): when the matrix of
every atom of the expression intertwines the embeddings with its blocks, the value of the expression composed with
the embedding of its input word is the embedding of its output word composed with the fibre value, at every pair of
outer labels. -/
theorem value_mul_kronAt_fval : ∀ {u v : List (Fin n)} (e : PExpr A inp out u v),
    (∀ k ∈ PExpr.atoms e, KronRel Φ σ X Ψ k) →
    ∀ a c, PExpr.value (pdim Φ σ) X e * kronAt Φ σ u a c = kronAt Φ σ v a c * fval Φ σ Ψ e a c
  | _, _, .atom k, h, a, c => h k (by simp [PExpr.atoms]) a c
  | _, _, .id w, _, a, c => by
    show (1 : Matrix _ _ ℂ) * kronAt Φ σ w a c = kronAt Φ σ w a c * 1
    rw [Matrix.one_mul, Matrix.mul_one]
  | _, _, .comp f g, h, a, c => by
    show PExpr.value (pdim Φ σ) X g * PExpr.value (pdim Φ σ) X f * _ =
      _ * (fval Φ σ Ψ g a c * fval Φ σ Ψ f a c)
    rw [Matrix.mul_assoc, value_mul_kronAt_fval f (fun k hk => h k (List.mem_append_left _ hk)) a c,
      ← Matrix.mul_assoc, value_mul_kronAt_fval g (fun k hk => h k (List.mem_append_right _ hk)) a c,
      Matrix.mul_assoc]
  | _, _, .tensor f g, h, a, c =>
    value_mul_kronAt_fval_tensor Φ σ X Ψ f g
      (value_mul_kronAt_fval f fun k hk => h k (List.mem_append_left _ hk))
      (value_mul_kronAt_fval g fun k hk => h k (List.mem_append_right _ hk)) a c

/-- **The unit coordinates of a block-diagonal operator on the unit fibres**: read through the row of ones of the
empty word, a family of blocks on the unit fibres gives the sum over the labels of its entries at the unit points. -/
theorem kron_nil_BD_apply (B : ∀ a c : J₀, Matrix (Φ.Idx (ofList σ []) a c) (Φ.Idx (ofList σ []) a c) ℂ) :
    (kron Φ σ [] * BD B * (kron Φ σ [])ᴴ) () () = ∑ x : J₀, B x x (Φ.unitPt x) (Φ.unitPt x) := by
  have hrow : ∀ p : TotW Φ (ofList σ []), kron Φ σ [] () p = 1 := fun _ => rfl
  have hBD : ∀ p : TotW Φ (ofList σ []), (∑ p', BD B p p') = ∑ y', B p.1.1 p.1.2 p.2 y' := by
    rintro ⟨q, y⟩
    rw [Fintype.sum_sigma, Finset.sum_eq_single q]
    · exact Finset.sum_congr rfl fun y' _ => blockDiagonal'_apply_eq _ _ _ _
    · intro q' _ hq'
      exact Finset.sum_eq_zero fun y' _ => blockDiagonal'_apply_ne _ _ _ (Ne.symm hq')
    · simp
  calc (kron Φ σ [] * BD B * (kron Φ σ [])ᴴ) () () = ∑ p, ∑ p', BD B p p' := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hrow, one_mul, star_one, mul_one]
        exact Finset.sum_comm
    _ = ∑ p : TotW Φ (ofList σ []), ∑ y', B p.1.1 p.1.2 p.2 y' := Finset.sum_congr rfl fun p _ => hBD p
    _ = ∑ x, B x x (Φ.unitPt x) (Φ.unitPt x) := by
        rw [Fintype.sum_sigma, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single x]
        · have : Subsingleton (Φ.Idx (ofList σ []) x x) := unit_subsingleton Φ x x
          rw [Fintype.sum_eq_single (Φ.unitPt x) fun y hy => absurd (Subsingleton.elim y _) hy,
            Fintype.sum_eq_single (Φ.unitPt x) fun y hy => absurd (Subsingleton.elim y _) hy]
        · intro c _ hc
          exact Finset.sum_eq_zero fun y _ => absurd (unit_eq_of_idx Φ y) (Ne.symm hc)
        · simp

/-- **The closed value of a source followed by atoms with Kronecker matrices** (Lemma 17.19: the closed fibre value
summed over the labels): when the source from the empty word has the matrix `s • K_w B^⊕ K_∅*` of its fibre value and
every atom of the rest intertwines the embeddings with its blocks, the value of the closed expression is `s` times the
sum over the exterior labels of its labelled evaluation at the unit coordinates. -/
theorem value_comp_kron_closed {w : List (Fin n)} (src : PExpr A inp out [] w) (rest : PExpr A inp out w [])
    (s : ℂ) (hsrc : PExpr.value (pdim Φ σ) X src = s • (kron Φ σ w * BD (fval Φ σ Ψ src) * (kron Φ σ [])ᴴ))
    (hrest : ∀ k ∈ PExpr.atoms rest, KronRel Φ σ X Ψ k) :
    PExpr.value (pdim Φ σ) X (PExpr.comp src rest) () () =
      s * ∑ x : J₀, lvalB (fibreBlkΨ Φ σ Ψ) (PExpr.comp src rest) (atLabel x, ()) (atLabel x, ()) := by
  have hrestK : PExpr.value (pdim Φ σ) X rest * kron Φ σ w = kron Φ σ [] * BD (fval Φ σ Ψ rest) := by
    refine eq_of_restr Φ fun a c => ?_
    rw [restr_mul, restr_kron, value_mul_kronAt_fval Φ σ X Ψ rest hrest a c, restr_mul_BD, restr_kron]
  have hval : PExpr.value (pdim Φ σ) X (PExpr.comp src rest) =
      s • (kron Φ σ [] * BD (fval Φ σ Ψ (PExpr.comp src rest)) * (kron Φ σ [])ᴴ) := by
    show PExpr.value (pdim Φ σ) X rest * PExpr.value (pdim Φ σ) X src = _
    rw [hsrc, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hrestK, Matrix.mul_assoc (kron Φ σ []),
      BD, BD, BD, ← blockDiagonal'_mul]
    rfl
  rw [hval, Matrix.smul_apply, smul_eq_mul, kron_nil_BD_apply]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [lvalB_fibreΨ_closed, mulVec_single_one]
  rfl

end Blocks

/-- **The Kronecker operator of a family of blocks on a nonempty word intertwines the embeddings with the family.** -/
theorem kronTot_mul_kronAt {w : List (Fin n)} (hw : w ≠ [])
    (M : ∀ a c : J₀, Matrix (Φ.Idx (ofList σ w) a c) (Φ.Idx (ofList σ w) a c) ℂ) (a c : J₀) :
    kronTot Φ σ w M * kronAt Φ σ w a c = kronAt Φ σ w a c * M a c := by
  simp only [kronTot, Matrix.sum_mul]
  rw [Finset.sum_eq_single a (fun a' _ ha' => Finset.sum_eq_zero fun c' _ => by
      rw [Matrix.mul_assoc, kronAt_conjTranspose_mul_ne Φ σ hw (fun e => ha' (congrArg Prod.fst e)),
        Matrix.mul_zero]) (by simp),
    Finset.sum_eq_single c (fun c' _ hc' => by
      rw [Matrix.mul_assoc, kronAt_conjTranspose_mul_ne Φ σ hw (fun e => hc' (congrArg Prod.snd e)),
        Matrix.mul_zero]) (by simp),
    Matrix.mul_assoc, kronAt_gram, Matrix.mul_one]


end SymPlGH.Evaluation.Ordinary.TypedRecord
