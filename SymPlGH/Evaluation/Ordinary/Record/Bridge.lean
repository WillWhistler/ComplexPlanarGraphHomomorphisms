module

public import SymPlGH.Evaluation.Ordinary.Record.Coherence

/-!
# The fibre tables of a plane expression

Lemma 17.27 and
Lemma 17.19 (`[D] = tr(D) / |J₀|` on unit endomorphisms).

For a plane expression whose coupons are generated maps, the **fibre tables** (`padMat`) are
the fibre matrices of the coupons written in Kronecker coordinates: on the letters, the total
fibres; on a coupon, `kron_out · F'(coupon) · kron_in*`. Contracting the expression with these
tables computes the fibre: for an expression in which every coupon has a nonempty input word
(`NoSource`), the value composed with the Kronecker embedding of the input is the embedding of
the output composed with the fibre of the composite generated map (`value_mul_kronAt`). For a
closed expression with one source (`comp (coupon s) e`, `s` with empty input), the value of the
fibre tables is `|J₀|` times the physical value (`fibreValue_eq`): the closed fibre value is
the scalar at every label (Lemma 17.16), summed over the labels.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record
open Matrix
open scoped Matrix Kronecker BigOperators

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader)
  {n : ℕ} (σ : Fin n → L)

/-! ## Restriction to one label block -/

/-- The columns of a matrix on a total fibre at the labels `(a, c)`. -/
def restr {R : Type} {W : Word L} (N : Matrix R (TotW Φ W) ℂ) (a c : J₀) :
    Matrix R (Φ.Idx W a c) ℂ :=
  fun r y => N r ⟨(a, c), y⟩

/-- Restriction to a pair of labels commutes with left multiplication. -/
theorem restr_mul {R R' : Type} [Fintype R] {W : Word L} (P : Matrix R' R ℂ)
    (N : Matrix R (TotW Φ W) ℂ) (a c : J₀) : restr Φ (P * N) a c = P * restr Φ N a c := rfl

/-- Restriction of a product with a block-diagonal matrix is the product of the restrictions. -/
theorem restr_mul_BD {R : Type} {W W' : Word L} (N : Matrix R (TotW Φ W') ℂ)
    (M : ∀ a c, Matrix (Φ.Idx W' a c) (Φ.Idx W a c) ℂ) (a c : J₀) :
    restr Φ (N * BD M) a c = restr Φ N a c * M a c := by
  ext r y
  simp only [restr, Matrix.mul_apply, BD]
  rw [Fintype.sum_sigma, Finset.sum_eq_single (a, c)]
  · refine Finset.sum_congr rfl fun y' _ => ?_
    rw [blockDiagonal'_apply_eq]
  · intro p _ hp
    refine Finset.sum_eq_zero fun y' _ => ?_
    rw [blockDiagonal'_apply_ne _ _ _ hp, mul_zero]
  · simp

/-- The restriction of the Kronecker embedding of a word is the Kronecker embedding at those
    labels. -/
theorem restr_kron (w : List (Fin n)) (a c : J₀) : restr Φ (kron Φ σ w) a c = kronAt Φ σ w a c := rfl

/-- The Kronecker embedding of a nonempty word is an isometry. -/
theorem kron_gram' {u : List (Fin n)} (hu : u ≠ []) : (kron Φ σ u)ᴴ * kron Φ σ u = 1 := by
  obtain ⟨x, w, rfl⟩ := List.exists_cons_of_ne_nil hu
  exact kron_gram Φ σ x w

/-! ## The fibre tables -/

variable {S : CouponSignature n}
  (gen : ∀ k, F.homSpan (ofList σ (S.input k)) (ofList σ (S.output k)))

/-- **The fibre tables** in Kronecker coordinates. -/
def padMat (k : Fin S.coupons) :
    Matrix (WordIdx (pdim Φ σ) (S.output k)) (WordIdx (pdim Φ σ) (S.input k)) ℂ :=
  kron Φ σ (S.output k) * BD (fun a c => Φ.map (gen k) a c) * (kron Φ σ (S.input k))ᴴ

/-- Every coupon of the expression has a nonempty input word. -/
def NoSource : ∀ {u v : List (Fin n)}, Expr S u v → Prop
  | _, _, Expr.coupon k => S.input k ≠ []
  | _, _, Expr.id _ => True
  | _, _, Expr.read _ => True
  | _, _, Expr.comp f g => NoSource f ∧ NoSource g
  | _, _, Expr.tensor f g => NoSource f ∧ NoSource g

/-- The relative tensor product is linear in its second vector. -/
theorem relTensorVec_eq_sum {X Y : Word L} {a c : J₀} (b : J₀) (ξ : Φ.Idx X a b → ℂ)
    (η : Φ.Idx Y b c → ℂ) :
    relTensorVec (I₁ := fun m => Φ.Idx X a m) (I₂ := fun m => Φ.Idx Y m c) b ξ η =
      ∑ z, η z • relTensorVec (I₁ := fun m => Φ.Idx X a m) (I₂ := fun m => Φ.Idx Y m c) b ξ
        (Pi.single z 1) := by
  funext ⟨b', y, y'⟩
  by_cases h : b' = b
  · subst h
    simp only [relTensorVec, ↓reduceDIte, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single y']
    · simp [mul_comm]
    · intro z _ hz
      simp [Ne.symm hz]
    · simp
  · simp [relTensorVec, h]

/-- `kron_append` for any second vector. -/
theorem kron_append' (U : FibreUnits Φ) (u u' : List (Fin n)) (a b c : J₀)
    (ξ : Φ.Idx (ofList σ u) a b → ℂ) (η : Φ.Idx (ofList σ u') b c → ℂ)
    (i : WordIdx (pdim Φ σ) (u ++ u')) :
    (kronAt Φ σ (u ++ u') a c *ᵥ (Φ.map (appInv σ u u') a c *ᵥ
        (Φ.J (ofList σ u) (ofList σ u') a c *ᵥ
          relTensorVec (I₁ := fun m => Φ.Idx (ofList σ u) a m) (I₂ := fun m => Φ.Idx (ofList σ u') m c)
            b ξ η))) i =
      (kronAt Φ σ u a b *ᵥ ξ) (appendEquiv (pdim Φ σ) u u' i).1 *
        (kronAt Φ σ u' b c *ᵥ η) (appendEquiv (pdim Φ σ) u u' i).2 := by
  have hi : i = (appendEquiv (pdim Φ σ) u u').symm
      ((appendEquiv (pdim Φ σ) u u' i).1, (appendEquiv (pdim Φ σ) u u' i).2) := by simp
  rw [relTensorVec_eq_sum, Matrix.mulVec_sum, Matrix.mulVec_sum, Matrix.mulVec_sum,
    Finset.sum_apply]
  simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  conv_lhs => arg 2; ext z; rw [hi, kron_append Φ σ U u u' a b c ξ z]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  ring

/-- The Kronecker product of two expressions on a product vector. -/
theorem tensor_mulVec {u v u' v' : List (Fin n)} (A : Matrix (WordIdx (pdim Φ σ) v) (WordIdx (pdim Φ σ) u) ℂ)
    (B : Matrix (WordIdx (pdim Φ σ) v') (WordIdx (pdim Φ σ) u') ℂ) (p : WordIdx (pdim Φ σ) u → ℂ)
    (p' : WordIdx (pdim Φ σ) u' → ℂ) :
    (A ⊗ₖ B).submatrix (appendEquiv (pdim Φ σ) v v') (appendEquiv (pdim Φ σ) u u') *ᵥ
        (fun i => p (appendEquiv (pdim Φ σ) u u' i).1 * p' (appendEquiv (pdim Φ σ) u u' i).2) =
      fun r => (A *ᵥ p) (appendEquiv (pdim Φ σ) v v' r).1 * (B *ᵥ p') (appendEquiv (pdim Φ σ) v v' r).2 := by
  funext r
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  rw [← (appendEquiv (pdim Φ σ) u u').symm.sum_comp]
  simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
  ring

/-- The matrix of `e` times that of `e.symm` is the identity. -/
theorem ofEquiv_mul_symm {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (e : X ≃ Y) : ofEquiv e * ofEquiv e.symm = 1 := by
  rw [ofEquiv_trans, Equiv.symm_trans_self, ofEquiv_refl]

/-- The matrix of `e.symm` times that of `e` is the identity. -/
theorem ofEquiv_symm_mul {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (e : X ≃ Y) : ofEquiv e.symm * ofEquiv e = 1 := by
  rw [ofEquiv_trans, Equiv.self_trans_symm, ofEquiv_refl]

/-- The joining matrix is a unitary in the fibre. -/
theorem appInv_unitary (u u' : List (Fin n)) (a c : J₀) :
    Φ.map (appInv (F := F) σ u u') a c * (Φ.map (appInv (F := F) σ u u') a c)ᴴ = 1 := by
  refine (map_unitary Φ (appInv (F := F) σ u u') ?_ ?_ a c).2
  · change (ofEquiv (appendEquiv' F σ u u').symm)ᴴ * ofEquiv (appendEquiv' F σ u u').symm = 1
    rw [ofEquiv_adj, Equiv.symm_symm, ofEquiv_mul_symm]
  · change ofEquiv (appendEquiv' F σ u u').symm * (ofEquiv (appendEquiv' F σ u u').symm)ᴴ = 1
    rw [ofEquiv_adj, Equiv.symm_symm, ofEquiv_symm_mul]

/-- The value of a tensor expression is the Kronecker product of the values. -/
theorem value_tensor {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v') :
    Expr.value (pdim Φ σ) (padMat Φ σ gen) (Expr.tensor f g) =
      (Expr.value (pdim Φ σ) (padMat Φ σ gen) f ⊗ₖ Expr.value (pdim Φ σ) (padMat Φ σ gen) g).submatrix
        (appendEquiv (pdim Φ σ) v v') (appendEquiv (pdim Φ σ) u u') := rfl

/-- The tensor step of `value_mul_kronAt`. -/
theorem value_mul_kronAt_tensor (U : FibreUnits Φ) {u v u' v' : List (Fin n)} (f : Expr S u v)
    (g : Expr S u' v')
    (IHf : ∀ a c, Expr.value (pdim Φ σ) (padMat Φ σ gen) f * kronAt Φ σ u a c =
      kronAt Φ σ v a c * Φ.map (physMap F σ gen f) a c)
    (IHg : ∀ a c, Expr.value (pdim Φ σ) (padMat Φ σ gen) g * kronAt Φ σ u' a c =
      kronAt Φ σ v' a c * Φ.map (physMap F σ gen g) a c) (a c : J₀) :
    Expr.value (pdim Φ σ) (padMat Φ σ gen) (Expr.tensor f g) * kronAt Φ σ (u ++ u') a c =
      kronAt Φ σ (v ++ v') a c * Φ.map (physMap F σ gen (Expr.tensor f g)) a c := by
    set Q := Φ.map (appInv (F := F) σ u u') a c * Φ.J (ofList σ u) (ofList σ u') a c with hQdef
    have hQ : Q * Qᴴ = 1 := by
      rw [hQdef, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Φ.J _ _ a c),
        (Φ.j_unitary _ _ a c).2, Matrix.one_mul, appInv_unitary]
    have hphys : Φ.map (physMap F σ gen (Expr.tensor f g)) a c * Φ.map (appInv (F := F) σ u u') a c =
        Φ.map (appInv (F := F) σ v v') a c *
          Φ.map ⟨(physMap F σ gen f).1 ⊗ₖ (physMap F σ gen g).1,
            F.tensor_mem (physMap F σ gen f).2 (physMap F σ gen g).2⟩ a c := by
      rw [← Φ.map_comp, ← Φ.map_comp]
      congr 1
      apply Subtype.ext
      change physOf F σ gen (Expr.tensor f g) * ofEquiv (appendEquiv' F σ u u').symm =
        ofEquiv (appendEquiv' F σ v v').symm * (physOf F σ gen f ⊗ₖ physOf F σ gen g)
      rw [physOf_tensor, Matrix.mul_assoc, ofEquiv_mul_symm, Matrix.mul_one]
    suffices hcols : Expr.value (pdim Φ σ) (padMat Φ σ gen) (Expr.tensor f g) *
        kronAt Φ σ (u ++ u') a c * Q =
        kronAt Φ σ (v ++ v') a c * Φ.map (physMap F σ gen (Expr.tensor f g)) a c * Q by
      calc _ = Expr.value (pdim Φ σ) (padMat Φ σ gen) (Expr.tensor f g) *
            kronAt Φ σ (u ++ u') a c * (Q * Qᴴ) := by rw [hQ, Matrix.mul_one]
        _ = kronAt Φ σ (v ++ v') a c * Φ.map (physMap F σ gen (Expr.tensor f g)) a c * (Q * Qᴴ) := by
            rw [← Matrix.mul_assoc, hcols, Matrix.mul_assoc]
        _ = _ := by rw [hQ, Matrix.mul_one]
    refine ext_of_mulVec_single fun ⟨b, (y, z)⟩ => ?_
    have hq : Q *ᵥ Pi.single (⟨b, (y, z)⟩ : RelIdx Φ (ofList σ u) (ofList σ u') a c) 1 =
        Φ.map (appInv (F := F) σ u u') a c *ᵥ (Φ.J (ofList σ u) (ofList σ u') a c *ᵥ
          relTensorVec (I₁ := fun m => Φ.Idx (ofList σ u) a m)
            (I₂ := fun m => Φ.Idx (ofList σ u') m c) b (Pi.single y 1) (Pi.single z 1)) := by
      rw [relTensorVec_single, hQdef, Matrix.mulVec_mulVec]
    set Rv := relTensorVec (I₁ := fun m => Φ.Idx (ofList σ u) a m)
      (I₂ := fun m => Φ.Idx (ofList σ u') m c) b (Pi.single y 1) (Pi.single z 1) with hRv
    have hin : kronAt Φ σ (u ++ u') a c *ᵥ (Φ.map (appInv (F := F) σ u u') a c *ᵥ
          (Φ.J (ofList σ u) (ofList σ u') a c *ᵥ Rv)) =
        fun i => (kronAt Φ σ u a b *ᵥ Pi.single y 1) (appendEquiv (pdim Φ σ) u u' i).1 *
          (kronAt Φ σ u' b c *ᵥ Pi.single z 1) (appendEquiv (pdim Φ σ) u u' i).2 :=
      funext fun i => kron_append' Φ σ U u u' a b c _ _ i
    have hnat := Φ.j_natural (physMap F σ gen f) (physMap F σ gen g) a c b (Pi.single y 1)
      (Pi.single z 1)
    rw [← Matrix.mulVec_mulVec _ _ Q, hq, ← Matrix.mulVec_mulVec _ _ Q, hq,
      ← Matrix.mulVec_mulVec _ (Expr.value _ _ _) (kronAt Φ σ (u ++ u') a c), hin,
      ← Matrix.mulVec_mulVec _ (kronAt Φ σ (v ++ v') a c),
      Matrix.mulVec_mulVec _ (Φ.map (physMap F σ gen (Expr.tensor f g)) a c), hphys,
      ← Matrix.mulVec_mulVec, hnat, value_tensor, tensor_mulVec]
    funext r
    rw [kron_append' Φ σ U v v' a b c, Matrix.mulVec_mulVec, IHf, Matrix.mulVec_mulVec, IHg,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

/-- **The fibre tables compute the fibre** (Lemma 17.27): for an expression without sources,
the value composed with the Kronecker embedding of the input word is the embedding of the
output word composed with the fibre of the composite generated map, at every pair of labels. -/
theorem value_mul_kronAt (U : FibreUnits Φ) : ∀ {u v : List (Fin n)} (e : Expr S u v), NoSource e →
    ∀ a c, Expr.value (pdim Φ σ) (padMat Φ σ gen) e * kronAt Φ σ u a c =
      kronAt Φ σ v a c * Φ.map (physMap F σ gen e) a c
  | _, _, Expr.coupon k, h, a, c => by
    have hmap : physMap F σ gen (Expr.coupon k) = gen k := Subtype.ext (physOf_coupon F σ gen k)
    rw [hmap, ← restr_kron, ← restr_mul]
    change restr Φ (kron Φ σ (S.output k) * BD (fun a c => Φ.map (gen k) a c) *
      (kron Φ σ (S.input k))ᴴ * kron Φ σ (S.input k)) a c = _
    rw [Matrix.mul_assoc, kron_gram' Φ σ h, Matrix.mul_one, restr_mul_BD, restr_kron]
  | _, _, Expr.id w, _, a, c => by
    have hmap : physMap F σ gen (Expr.id (S := S) w) = ⟨1, F.one_mem _⟩ :=
      Subtype.ext (physOf_id F σ gen w)
    rw [hmap, Φ.map_one, Matrix.mul_one]
    exact Matrix.one_mul _
  | _, _, Expr.read x, _, a, c => by
    have hmap : physMap F σ gen (Expr.read (S := S) x) = ⟨1, F.one_mem _⟩ :=
      Subtype.ext (physOf_read F σ gen x)
    rw [hmap, Φ.map_one, Matrix.mul_one]
    exact Matrix.one_mul _
  | _, _, Expr.comp f g, h, a, c => by
    obtain ⟨hf, hg⟩ := h
    have hmap : physMap F σ gen (Expr.comp f g) =
        ⟨(physMap F σ gen g).1 * (physMap F σ gen f).1,
          F.comp_mem (physMap F σ gen f).2 (physMap F σ gen g).2⟩ :=
      Subtype.ext (physOf_comp F σ gen f g)
    rw [hmap, Φ.map_comp]
    change Expr.value _ _ g * Expr.value _ _ f * _ = _
    rw [Matrix.mul_assoc, value_mul_kronAt U f hf, ← Matrix.mul_assoc, value_mul_kronAt U g hg,
      Matrix.mul_assoc]
  | _, _, Expr.tensor f g, h, a, c => by
    obtain ⟨hf, hg⟩ := h
    exact value_mul_kronAt_tensor Φ σ gen U f g (value_mul_kronAt U f hf) (value_mul_kronAt U g hg) a c

/-- Matrices with equal restrictions at all pairs of labels are equal. -/
theorem eq_of_restr {R : Type} {W : Word L} {N N' : Matrix R (TotW Φ W) ℂ}
    (h : ∀ a c, restr Φ N a c = restr Φ N' a c) : N = N' := by
  ext r ⟨⟨a, c⟩, y⟩
  exact congrFun (congrFun (h a c) r) y

/-- **The fibre tables give `|J₀|` times the physical value** (Lemma 17.19: a closed fibre value
is the scalar at every label, and the Kronecker contraction sums over the labels of the
exterior region). The closed expression is a source `src` (an expression from the empty word
whose fibre-table value is its fibre in Kronecker coordinates, as for a coupon with empty input)
followed by an expression without sources. -/
theorem fibreValue_comp (U : FibreUnits Φ) {w : List (Fin n)} (src : Expr S [] w)
    (hsrc : Expr.value (pdim Φ σ) (padMat Φ σ gen) src =
      kron Φ σ w * BD (fun a c => Φ.map (physMap F σ gen src) a c) * (kron Φ σ [])ᴴ)
    (rest : Expr S w []) (hrest : NoSource rest) :
    Expr.value (pdim Φ σ) (padMat Φ σ gen) (Expr.comp src rest) () () =
      (Fintype.card J₀ : ℂ) * Expr.value (physDim F σ) (physMat F σ gen) (Expr.comp src rest) () () := by
  have hrestK : Expr.value (pdim Φ σ) (padMat Φ σ gen) rest * kron Φ σ w =
      kron Φ σ [] * BD (fun a c => Φ.map (physMap F σ gen rest) a c) := by
    refine eq_of_restr Φ fun a c => ?_
    rw [restr_mul, restr_kron, value_mul_kronAt Φ σ gen U rest hrest, restr_mul_BD, restr_kron]
  have hcomp : physMap F σ gen (Expr.comp src rest) =
      ⟨(physMap F σ gen rest).1 * (physMap F σ gen src).1,
        F.comp_mem (physMap F σ gen src).2 (physMap F σ gen rest).2⟩ :=
    Subtype.ext (physOf_comp F σ gen src rest)
  have hval : Expr.value (pdim Φ σ) (padMat Φ σ gen) (Expr.comp src rest) =
      kron Φ σ [] * BD (fun a c => Φ.map (physMap F σ gen (Expr.comp src rest)) a c) *
        (kron Φ σ [])ᴴ := by
    change Expr.value _ _ rest * Expr.value _ _ src = _
    rw [hsrc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hrestK, hcomp, Matrix.mul_assoc (kron Φ σ []),
      BD, BD, BD, ← blockDiagonal'_mul]
    rw [show (fun k : J₀ × J₀ => Φ.map (physMap F σ gen rest) k.1 k.2 * Φ.map (physMap F σ gen src) k.1 k.2) =
        fun k : J₀ × J₀ => Φ.map ⟨(physMap F σ gen rest).1 * (physMap F σ gen src).1,
          F.comp_mem (physMap F σ gen src).2 (physMap F σ gen rest).2⟩ k.1 k.2 from
      funext fun k => (Φ.map_comp _ _ k.1 k.2).symm]
  set z := physOf F σ gen (Expr.comp src rest) () ()
  have hBD : BD (fun a c => Φ.map (physMap F σ gen (Expr.comp src rest)) a c) =
      z • (1 : Matrix (TotW Φ .empty) (TotW Φ .empty) ℂ) := by
    rw [← blockDiagonal'_one, ← blockDiagonal'_smul]
    refine congrArg blockDiagonal' (funext fun p => ?_)
    by_cases hp : p.1 = p.2
    · obtain ⟨a, c⟩ := p
      simp only at hp
      subst hp
      exact Φ.closed _ a
    · have : IsEmpty (Φ.Idx .empty p.1 p.2) := ⟨fun e => hp (unit_eq_of_idx Φ e)⟩
      ext y
      exact isEmptyElim y
  have hcard : Fintype.card (TotW Φ .empty) = Fintype.card J₀ := by
    rw [Fintype.card_sigma, Fintype.sum_prod_type]
    simp only [Φ.unit_dim]
    simp
  have hk : (kron Φ σ [] * (kron Φ σ [])ᴴ) () () = Fintype.card J₀ := by
    rw [Matrix.mul_apply, ← hcard]
    refine (Finset.sum_congr rfl fun x _ => ?_).trans (by simp : ∑ _x : TotW Φ .empty, (1 : ℂ) = _)
    rw [Matrix.conjTranspose_apply]
    simp [kron]
  rw [hval, ← physOf_closed F σ gen, hBD, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.smul_apply, smul_eq_mul, hk, mul_comm]

end SymPlGH.Evaluation.Ordinary.TypedRecord
