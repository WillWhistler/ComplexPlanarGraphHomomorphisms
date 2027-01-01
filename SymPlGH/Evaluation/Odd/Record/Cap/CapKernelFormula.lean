module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapKernelCaps
public import SymPlGH.Evaluation.Odd.Record.Cap.CapLegNorm

@[expose] public section

attribute [local simp] Function.swap

/-!
# The kernel of the local cap order as the scalar of one root term

See Section 15.

The root inserted after `a` in the words `a b`, placed between the identities of `l` and `r`, is the root inserted after
`l a` (`between_rootBetween`), so the composites of record terms, root insertions and adjoints are closed under
placing between outer identities (`RootTermR.between`). At a cap layer `(1_l ⊗ κ) ⊗ 1_r` and two composites `A`, `A'`
from the unit into its words, the kernel `Σ_{s,s'} Tr(M(A L_h e_s) M(A' L_h e_{s'}))` of the reduced operators of the
passed states is `Tr(L_h) ζ(z)` for the value `z` at the unit of the square of the root term
`W = (1_l ⊗ Y^*) ⊗ 1_r · A'`, `Y = Ccap · sandwich_{l^v r^v}(A) · L_h` (`sum_trace_layer_eq`): the reduced operators of the
first, summed over the columns of `L_h`, are the bent operator `Y Y^*`, its trace against the second is the squared
norm of `W` at the columns of `L_h` (`inner_between`), and the scalar assertion at the root applies once, at `W`.

Along the spine of the record expression the kernel before the `j`-th cap is the kernel of the layer at the matrices
of the spine (`spineK0_eq_layer`), the matrix of the spine is the value of the prefix when the last label of the prefix
is `1` (`spineMatP_eq_termX`), so the kernel `capK0Loc` of the local cap order is `Tr(L_h) ζ(z)` for the root term of
the two prefixes at the labels read on the two halves of the legs (`capK0Loc_eq`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.Overlap
open PlanarCounting.Statement (ExactFieldPresentation)

section Abstract

variable {K : Type} [CommRing K] {S Y T : Type} [Fintype S] [Fintype Y] [Fintype T]

/-- The rearrangement of the root inserted after a concatenation. -/
theorem sum_rootInsert_rearrange (α : S → K) (β : S → Y → T → K) (Lm : T → T → K) (γ : S → K)
    (δ : Y → T → S → K) :
    ∑ y₂, ∑ t, ∑ t', (∑ s, α s * β s y₂ t) * Lm t t' * (∑ s', γ s' * δ y₂ t' s') =
      ∑ s, ∑ s', α s * (∑ y₂, ∑ t, ∑ t', β s y₂ t * Lm t t' * δ y₂ t' s') * γ s' := by
  classical
  simp only [Finset.sum_mul, Finset.mul_sum]
  simp only [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (show (Y × T × T × S × S) ≃ (S × S × Y × T × T) from
    ⟨fun p => (p.2.2.2.2, p.2.2.2.1, p.1, p.2.1, p.2.2.1),
      fun q => (q.2.2.1, q.2.2.2.1, q.2.2.2.2, q.2.1, q.1),
      fun p => rfl, fun q => rfl⟩) _ _ fun p => ?_
  simp only [Equiv.coe_fn_mk]
  ring

end Abstract

section Words

variable {n : ℕ} (dim : Fin n → ℕ)

/-- **The coordinates of `(l (a b)) r`, read in `(l a) (b r)`.** -/
theorem capsIdx_between (l a b r : List (Fin n)) (h : (l ++ (a ++ b)) ++ r = (l ++ a) ++ (b ++ r))
    (zl : WordIdx dim l) (za : WordIdx dim a) (zb : WordIdx dim b) (zr : WordIdx dim r) :
    cast (congrArg (WordIdx dim) h) ((appendEquiv dim (l ++ (a ++ b)) r).symm
        ((appendEquiv dim l (a ++ b)).symm (zl, (appendEquiv dim a b).symm (za, zb)), zr)) =
      (appendEquiv dim (l ++ a) (b ++ r)).symm ((appendEquiv dim l a).symm (zl, za), (appendEquiv dim b r).symm (zb, zr)) := by
  have e1 : (l ++ (a ++ b)) ++ r = l ++ ((a ++ b) ++ r) := List.append_assoc _ _ _
  have e2 : (a ++ b) ++ r = a ++ (b ++ r) := List.append_assoc _ _ _
  have e3 : (l ++ a) ++ (b ++ r) = l ++ (a ++ (b ++ r)) := List.append_assoc _ _ _
  have hcast : cast (congrArg (WordIdx dim) h) = cast (congrArg (WordIdx dim) e3.symm) ∘
      cast (congrArg (WordIdx dim) (congrArg (l ++ ·) e2)) ∘ cast (congrArg (WordIdx dim) e1) := by
    funext x
    simp only [Function.comp_apply, cast_cast]
  rw [hcast, Function.comp_apply, Function.comp_apply, capsIdx_assoc dim l (a ++ b) r, capsIdx_right dim l e2,
    capsIdx_assoc dim a b r, capsIdx_assoc_symm dim l a (b ++ r)]

end Words

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-! ### The root between outer identities -/

/-- Entrywise formula for the root insertion. -/
theorem rootInsert_apply (w : List (Fin R.letters)) (g : R.Reg) (z : WordIdx R.letterDim w) (g' : R.Reg)
    (z' : WordIdx R.letterDim w) :
    R.rootInsert laws w (g, z) (g', z') = ∑ y, ∑ t, ∑ t', (wordPassage (R.refPassage laws) w).cinv (g, z) (y, t) *
      R.leftMul R.root t t' * (wordPassage (R.refPassage laws) w).c (y, t') (g', z') := by
  classical
  simp only [rootInsert, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_mul]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_comm]

/-- **The root inserted after `l a`** is the root inserted after `a`, looped through `l`. -/
theorem rootInsert_append (l a : List (Fin R.letters)) (g : R.Reg) (zl : WordIdx R.letterDim l)
    (za : WordIdx R.letterDim a) (g' : R.Reg) (zl' : WordIdx R.letterDim l) (za' : WordIdx R.letterDim a) :
    R.rootInsert laws (l ++ a) (g, (appendEquiv R.letterDim l a).symm (zl, za))
        (g', (appendEquiv R.letterDim l a).symm (zl', za')) =
      ∑ y, ∑ s, ∑ s', (wordPassage (R.refPassage laws) l).cinv (g, zl) (y, s) * R.rootInsert laws a (s, za) (s', za') *
        (wordPassage (R.refPassage laws) l).c (y, s') (g', zl') := by
  classical
  have hc : ∀ (Y : WordIdx R.letterDim (l ++ a)) (t : R.Reg) (x : R.Reg) (Z : WordIdx R.letterDim (l ++ a)),
      (wordPassage (R.refPassage laws) (l ++ a)).c (Y, t) (x, Z) =
        ∑ s, (wordPassage (R.refPassage laws) l).c ((appendEquiv R.letterDim l a Y).1, s)
            (x, (appendEquiv R.letterDim l a Z).1) *
          (wordPassage (R.refPassage laws) a).c ((appendEquiv R.letterDim l a Y).2, t)
            (s, (appendEquiv R.letterDim l a Z).2) := by
    intro Y t x Z
    rw [wordPassage_c, wordPassage_c, wordPassage_c]
    exact wordC_append _ l a Y t x Z
  have hci : ∀ (x : R.Reg) (Z : WordIdx R.letterDim (l ++ a)) (Y : WordIdx R.letterDim (l ++ a)) (t : R.Reg),
      (wordPassage (R.refPassage laws) (l ++ a)).cinv (x, Z) (Y, t) =
        ∑ s, (wordPassage (R.refPassage laws) l).cinv (x, (appendEquiv R.letterDim l a Z).1)
            ((appendEquiv R.letterDim l a Y).1, s) *
          (wordPassage (R.refPassage laws) a).cinv (s, (appendEquiv R.letterDim l a Z).2)
            ((appendEquiv R.letterDim l a Y).2, t) := by
    intro x Z Y t
    rw [R.wordPassage_cinv_eq_adj laws, R.wordPassage_cinv_eq_adj laws, R.wordPassage_cinv_eq_adj laws]
    simp only [RecordDatum.adj, Matrix.map_apply, Matrix.transpose_apply, hc, map_sum, map_mul]
  rw [rootInsert_apply, ← (appendEquiv R.letterDim l a).symm.sum_comp, Fintype.sum_prod_type]
  simp only [hc, hci, Equiv.apply_symm_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [sum_rootInsert_rearrange (α := fun s => (wordPassage (R.refPassage laws) l).cinv (g, zl) (y, s))
    (β := fun s y₂ t => (wordPassage (R.refPassage laws) a).cinv (s, za) (y₂, t))
    (Lm := fun t t' => R.leftMul R.root t t')
    (γ := fun s' => (wordPassage (R.refPassage laws) l).c (y, s') (g', zl'))
    (δ := fun y₂ t' s' => (wordPassage (R.refPassage laws) a).c (y₂, t') (s', za'))]
  simp only [rootInsert_apply]

/-- Reassociating `(l ++ a) ++ (b ++ r)` as `(l ++ (a ++ b)) ++ r`. -/
theorem append_between_eq {α : Type} (l a b r : List α) : (l ++ a) ++ (b ++ r) = (l ++ (a ++ b)) ++ r := by
  simp

/-- **The root inserted after `a` in `a b`, between the identities of `l` and `r`, is the root inserted after
`l a`.** -/
theorem between_rootBetween (l a b r : List (Fin R.letters)) :
    R.between laws l r (R.rootBetween laws a b) =
      castM (append_between_eq l a b r) (append_between_eq l a b r) (R.rootBetween laws (l ++ a) (b ++ r)) := by
  classical
  set E : WordIdx R.letterDim ((l ++ (a ++ b)) ++ r) ≃
      (WordIdx R.letterDim l × (WordIdx R.letterDim a × WordIdx R.letterDim b)) × WordIdx R.letterDim r :=
    (appendEquiv R.letterDim (l ++ (a ++ b)) r).trans (Equiv.prodCongr ((appendEquiv R.letterDim l (a ++ b)).trans
      (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim a b))) (Equiv.refl _)) with hE
  ext ⟨g, z⟩ ⟨g', z'⟩
  obtain ⟨⟨⟨zl, ⟨za, zb⟩⟩, zr⟩, rfl⟩ : ∃ p, E.symm p = z := ⟨E z, E.symm_apply_apply z⟩
  obtain ⟨⟨⟨zl', ⟨za', zb'⟩⟩, zr'⟩, rfl⟩ : ∃ p, E.symm p = z' := ⟨E z', E.symm_apply_apply z'⟩
  have hz : ∀ (zl : WordIdx R.letterDim l) (za : WordIdx R.letterDim a) (zb : WordIdx R.letterDim b)
      (zr : WordIdx R.letterDim r), E.symm ((zl, (za, zb)), zr) = (appendEquiv R.letterDim (l ++ (a ++ b)) r).symm
        ((appendEquiv R.letterDim l (a ++ b)).symm (zl, (appendEquiv R.letterDim a b).symm (za, zb)), zr) := by
    intro zl za zb zr
    rfl
  rw [castM_apply, hz, hz, capsIdx_between R.letterDim l a b r (by simp), capsIdx_between R.letterDim l a b r (by simp)]
  simp only [between, rootBetween, Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id,
    extendRight, Matrix.of_apply, Equiv.apply_symm_apply, R.loopMap_apply, rootInsert_append laws,
    (appendEquiv R.letterDim b r).symm.injective.eq_iff, Prod.mk.injEq]
  by_cases hb : zb = zb' <;> by_cases hr : zr = zr' <;> simp [hb, hr]

/-- **Composites of record terms, root insertions and adjoints placed between outer identities** are such
composites. -/
theorem RootTermR.between (l r : List (Fin R.letters)) {u v : List (Fin R.letters)}
    {X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K} (h : R.RootTermR laws X) :
    R.RootTermR laws (R.between laws l r X) := by
  induction h with
  | term e ℓ =>
    rw [← termX_between l r e ℓ]
    exact RootTermR.term _ _
  | root a b =>
    rw [between_rootBetween laws l a b r]
    exact RootTermR.cast _ _ (RootTermR.root _ _)
  | mul _ _ ihX ihY =>
    rw [← between_mul]
    exact RootTermR.mul ihX ihY
  | cast hu hv _ ih => subst hu hv; exact ih
  | adj _ ih =>
    rw [← adj_between]
    exact RootTermR.adj ih

/-! ### The kernel at a cap layer -/

/-- **The bent prefix of a cap layer**: `Y = Ccap · sandwich_{l^v r^v}(A L_h)`. -/
def kernY (l u r : List (Fin R.letters))
    (A : Matrix (R.Reg × WordIdx R.letterDim ((l ++ u) ++ r)) (R.Reg × WordIdx R.letterDim []) L.K) :
    Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim (R.revDual l ++ ([] ++ R.revDual r))) L.K :=
  R.capsAround l u r * R.sandwich laws (R.revDual l) (R.revDual r) (A * R.rootMat)

/-- **The root term of the kernel at a cap layer**: `W = (1_l ⊗ Y^*) ⊗ 1_r · A'`. -/
def kernW (l u r : List (Fin R.letters))
    (A A' : Matrix (R.Reg × WordIdx R.letterDim ((l ++ u) ++ r)) (R.Reg × WordIdx R.letterDim []) L.K) :
    Matrix (R.Reg × WordIdx R.letterDim ((l ++ (R.revDual l ++ ([] ++ R.revDual r))) ++ r))
      (R.Reg × WordIdx R.letterDim []) L.K :=
  R.between laws l r (R.adj (R.kernY laws l u r A)) * A'

/-- The sandwich of the root matrix is a root record term. -/
theorem rootTermR_sandwich_rootMat (a b : List (Fin R.letters)) :
    R.RootTermR laws (R.sandwich laws a b R.rootMat) := by
  have h := RootTermR.root (R := R) (laws := laws) a b
  rw [← sandwich_rootMat (laws := laws)] at h
  exact h

/-- The kernel map `Y` is a root record term. -/
theorem rootTermR_kernY (l u r : List (Fin R.letters))
    {A : Matrix (R.Reg × WordIdx R.letterDim ((l ++ u) ++ r)) (R.Reg × WordIdx R.letterDim []) L.K}
    (hA : TermR laws A) : R.RootTermR laws (R.kernY laws l u r A) := by
  unfold kernY
  rw [← sandwich_mul]
  exact RootTermR.mul (termR_capsAround laws l u r).root_term_r
    (RootTermR.mul (hA.sandwich laws _ _).root_term_r (rootTermR_sandwich_rootMat laws _ _))

/-- The kernel map `W` is a root record term. -/
theorem rootTermR_kernW (l u r : List (Fin R.letters))
    {A A' : Matrix (R.Reg × WordIdx R.letterDim ((l ++ u) ++ r)) (R.Reg × WordIdx R.letterDim []) L.K}
    (hA : TermR laws A) (hA' : R.RootTermR laws A') : R.RootTermR laws (R.kernW laws l u r A A') :=
  RootTermR.mul (RootTermR.between laws l r (RootTermR.adj (rootTermR_kernY laws l u r hA))) hA'

include laws in
/-- The sum of the conjugated entries of `v` against `B Bᴴ v` is the squared norm of `Bᴴ v`. -/
theorem sum_conj_mul_adj_mulVec {m n : Type} [Fintype m] [Fintype n] (B : Matrix m n L.K) (v : m → L.K) :
    ∑ p, R.conj (v p) * ((B * R.adj B) *ᵥ v) p = R.normSqL (R.adj B *ᵥ v) := by
  classical
  simp only [normSqL, Matrix.mulVec, dotProduct, Matrix.mul_apply, RecordDatum.adj, Matrix.map_apply,
    Matrix.transpose_apply, map_sum, map_mul, R.conj_conj laws, Finset.mul_sum, Finset.sum_mul]
  simp only [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (show (m × m × n) ≃ (n × m × m) from
    ⟨fun p => (p.2.2, p.1, p.2.1), fun q => (q.2.1, q.2.2, q.1), fun p => rfl, fun q => rfl⟩) _ _ fun p => ?_
  simp only [Equiv.coe_fn_mk]
  ring

include laws in
/-- `Y Y^* = Ccap · sandwich(A L_h A^*) · Ccap^*` for the self-adjoint idempotent `L_h`. -/
theorem kernY_mul_adj (hself : R.star R.root = R.root) (l u r : List (Fin R.letters))
    (A : Matrix (R.Reg × WordIdx R.letterDim ((l ++ u) ++ r)) (R.Reg × WordIdx R.letterDim []) L.K) :
    R.kernY laws l u r A * R.adj (R.kernY laws l u r A) =
      R.capsAround l u r * R.sandwich laws (R.revDual l) (R.revDual r) (A * R.rootMat * R.adj A) *
        R.adj (R.capsAround l u r) := by
  unfold kernY
  rw [R.adj_mul, adj_sandwich, Matrix.mul_assoc, ← Matrix.mul_assoc (R.sandwich laws _ _ _), sandwich_mul,
    R.adj_mul, adj_rootMat laws hself, ← Matrix.mul_assoc]
  congr 2
  rw [Matrix.mul_assoc A, ← Matrix.mul_assoc R.rootMat, rootMat_mul_rootMat laws, ← Matrix.mul_assoc]

/-- **The kernel of the reduced operators at a cap layer** (Lemma 15.23): for composites `A`, `A'` of record terms
from the unit into the words of the layer, `Σ_{s,s'} Tr(M(A L_h e_s) M(A' L_h e_{s'})) = Tr(L_h) ζ(z)`, `z` the value
at the unit of the square of `W = kernW A A'`. -/
theorem sum_trace_layer_eq (hs : R.Snake) (hb : R.StandardBends) (hRS : R.RootScalarAt laws)
    (hself : R.star R.root = R.root) (l u r : List (Fin R.letters))
    {A A' : Matrix (R.Reg × WordIdx R.letterDim ((l ++ u) ++ r)) (R.Reg × WordIdx R.letterDim []) L.K}
    (hA : TermR laws A) (hA' : TermR laws A') :
    ∑ s, ∑ s', (reducedOperator (R.passedState laws l u r (A *ᵥ R.rootStart s)) *
        reducedOperator (R.passedState laws l u r (A' *ᵥ R.rootStart s'))).trace =
      L.complexEmbedding (R.rootMat.trace * ∑ i, R.reading i * R.gramValue (R.kernW laws l u r A A') i) := by
  classical
  have h1 : ∀ s', ∑ s, (reducedOperator (R.passedState laws l u r (A *ᵥ R.rootStart s)) *
      reducedOperator (R.passedState laws l u r (A' *ᵥ R.rootStart s'))).trace =
        L.complexEmbedding (∑ p, R.conj ((A' *ᵥ R.rootStart s') p) *
          (R.between laws l r (R.kernY laws l u r A * R.adj (R.kernY laws l u r A)) *ᵥ (A' *ᵥ R.rootStart s')) p) := by
    intro s'
    have hρ : ∑ s, reducedOperator (R.passedState laws l u r (A *ᵥ R.rootStart s)) =
        Matrix.of fun b b' => L.complexEmbedding ((R.capsAround l u r *
          R.sandwich laws (R.revDual l) (R.revDual r) (A * R.rootMat * R.adj A) * R.adj (R.capsAround l u r)) b b') := by
      ext b b'
      rw [Matrix.sum_apply, Matrix.of_apply, ← sum_reducedOperator_passedState laws hs hb hself l u r A b b']
    rw [inner_between, kernY_mul_adj laws hself, ← Matrix.trace_sum, ← Finset.sum_mul, hρ]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun s' _ => h1 s', ← map_sum]
  congr 1
  rw [← sum_normSqL_rootTerm R hRS hself (rootTermR_kernW laws l u r hA hA'.root_term_r)]
  refine Finset.sum_congr rfl fun s' _ => ?_
  rw [← between_mul, ← adj_between, sum_conj_mul_adj_mulVec laws, adj_between, kernW, Matrix.mulVec_mulVec]

/-! ### Along the spine -/

variable (R) in
/-- **The node of the spine at the `j`-th position**, on the word of the prefix before it. -/
def spineNode : ∀ {u v : List (Fin R.letters)} (c : Expr R.signature u v) (j : ℕ),
    Σ v' : List (Fin R.letters), Expr R.signature (R.spinePrefix c j).1 v'
  | _, _, .comp m _, 0 => ⟨_, m⟩
  | _, _, .comp _ rest, j + 1 => spineNode rest j
  | _, _, c, j => ⟨_, .id (R.spinePrefix c j).1⟩

open Classical in
/-- **The matrix of the spine before its `j`-th node**, on the word of the prefix. -/
def spineMatP : ∀ {u v : List (Fin R.letters)} (c : Expr R.signature u v),
    Expr.Labels R.Perms R.readerCount c → ∀ j : ℕ,
      Matrix (R.Reg × WordIdx R.letterDim (R.spinePrefix c j).1) (R.Reg × WordIdx R.letterDim u) L.K
  | _, _, .comp m rest, ℓ, j + 1 =>
      spineMatP rest ℓ.2.2 j * (if R.LayerCond m rest ℓ then R.termX laws m ℓ.2.1 else 0)
  | _, _, .comp (u := u) _ _, _, 0 => (1 : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim u) L.K)
  | _, _, .coupon k, _, _ => (1 : Matrix (R.Reg × WordIdx R.letterDim (R.signature.input k))
      (R.Reg × WordIdx R.letterDim (R.signature.input k)) L.K)
  | _, _, .id w, _, _ => (1 : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K)
  | _, _, .read a, _, _ => (1 : Matrix (R.Reg × WordIdx R.letterDim [a]) (R.Reg × WordIdx R.letterDim [a]) L.K)
  | _, _, .tensor (u := u) (u' := u') _ _, _, _ =>
      (1 : Matrix (R.Reg × WordIdx R.letterDim (u ++ u')) (R.Reg × WordIdx R.letterDim (u ++ u')) L.K)

/-- The layer constant of the identity is zero. -/
theorem layerK0_id (u : List (Fin R.letters)) (x x' : R.Reg × WordIdx R.letterDim u → L.K) :
    R.layerK0 laws (Expr.id (S := R.signature) u) x x' = 0 := rfl

open Classical in
/-- **The kernel of the spine before its `j`-th node is the kernel of that node at the matrices of the spine.** -/
theorem spineK0_eq_layer : ∀ {u v : List (Fin R.letters)} (c : Expr R.signature u v)
    (ℓ ℓ' : Expr.Labels R.Perms R.readerCount c) (x x' : R.Reg × WordIdx R.letterDim u → L.K) (j : ℕ),
    R.spineK0 laws c ℓ x ℓ' x' j = nnPart (R.layerK0 laws (R.spineNode c j).2 (R.spineMatP laws c ℓ j *ᵥ x)
      (R.spineMatP laws c ℓ' j *ᵥ x'))
  | u, _, .comp m rest, ℓ, ℓ', x, x', 0 => by
    show nnPart (R.layerK0 laws m x x') = nnPart (R.layerK0 laws m
      ((1 : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim u) L.K) *ᵥ x)
      ((1 : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim u) L.K) *ᵥ x'))
    rw [Matrix.one_mulVec, Matrix.one_mulVec]
  | _, _, .comp m rest, ℓ, ℓ', x, x', j + 1 => by
    show R.spineK0 laws rest ℓ.2.2 (R.spineNext laws m rest ℓ x) ℓ'.2.2 (R.spineNext laws m rest ℓ' x') j =
      nnPart (R.layerK0 laws (R.spineNode rest j).2
        ((R.spineMatP laws rest ℓ.2.2 j * (if R.LayerCond m rest ℓ then R.termX laws m ℓ.2.1 else 0)) *ᵥ x)
        ((R.spineMatP laws rest ℓ'.2.2 j * (if R.LayerCond m rest ℓ' then R.termX laws m ℓ'.2.1 else 0)) *ᵥ x'))
    rw [spineK0_eq_layer rest ℓ.2.2 ℓ'.2.2 _ _ j, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    congr 3 <;> (unfold spineNext; split_ifs <;> simp)
  | _, _, .coupon k, _, _, _, _, j => by
    show (0 : ℂ) = nnPart (R.layerK0 laws (Expr.id (R.spinePrefix (Expr.coupon (S := R.signature) k) j).1) _ _)
    rw [layerK0_id]
    simp [nnPart]
  | _, _, .id w, _, _, _, _, j => by
    show (0 : ℂ) = nnPart (R.layerK0 laws (Expr.id (R.spinePrefix (Expr.id (S := R.signature) w) j).1) _ _)
    rw [layerK0_id]
    simp [nnPart]
  | _, _, .read a, _, _, _, _, j => by
    show (0 : ℂ) = nnPart (R.layerK0 laws (Expr.id (R.spinePrefix (Expr.read (S := R.signature) a) j).1) _ _)
    rw [layerK0_id]
    simp [nnPart]
  | _, _, .tensor f g, _, _, _, _, j => by
    show (0 : ℂ) = nnPart (R.layerK0 laws (Expr.id (R.spinePrefix (Expr.tensor f g) j).1) _ _)
    rw [layerK0_id]
    simp [nnPart]

open Classical in
/-- **The matrix of the spine is the value of the prefix** when the last label of the prefix is `1`. -/
theorem spineMatP_eq_termX : ∀ {u v : List (Fin R.letters)} (c : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount c) (j : ℕ), j < R.capCount c → R.lastLab c ℓ j = 1 →
      R.spineMatP laws c ℓ j = R.termX laws (R.spinePrefix c j).2 (R.spinePrefixLabels c ℓ j)
  | u, _, .comp m rest, ℓ, 0, _, hℓ => by
    simp only [lastLab] at hℓ
    change (1 : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim u) L.K) =
      R.termX laws (Expr.id (S := R.signature) u) ℓ.1
    rw [R.atUnit_term_id laws]
    simp [hℓ]
  | _, _, .comp m rest, ℓ, j + 1, hj, hℓ => by
    have hj' : j < R.capCount rest := by simpa [capCount] using hj
    have ih := spineMatP_eq_termX rest ℓ.2.2 j hj' hℓ
    have hrest : R.restCond rest ℓ.2.2 := by
      cases rest with
      | comp _ _ => trivial
      | coupon _ => simp [capCount] at hj'
      | id _ => simp [capCount] at hj'
      | read _ => simp [capCount] at hj'
      | tensor _ _ => simp [capCount] at hj'
    change R.spineMatP laws rest ℓ.2.2 j * (if R.LayerCond m rest ℓ then R.termX laws m ℓ.2.1 else 0) =
      R.termX laws (Expr.comp m (R.spinePrefix rest j).2) (ℓ.1, ℓ.2.1, R.spinePrefixLabels rest ℓ.2.2 j)
    rw [R.atUnit_term_comp laws, R.topLabel_spinePrefix, ih]
    simp only [LayerCond, hrest, and_true]
    split_ifs <;> simp
  | _, _, .coupon _, _, _, hj, _ => by simp [capCount] at hj
  | _, _, .id _, _, _, hj, _ => by simp [capCount] at hj
  | _, _, .read _, _, _, hj, _ => by simp [capCount] at hj
  | _, _, .tensor _ _, _, _, hj, _ => by simp [capCount] at hj

/-- **The root term of the kernel at a node of the spine**: `kernW` at a cap layer, zero at any other node. -/
def layerKernW : ∀ {u v : List (Fin R.letters)} (_m : Expr R.signature u v),
    Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim []) L.K →
    Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim []) L.K →
      Σ w : List (Fin R.letters), Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim []) L.K
  | _, _, .tensor (.tensor (.id l) (u' := u₀) _) (.id r), A, A' => ⟨_, R.kernW laws l u₀ r A A'⟩
  | _, _, _, _, _ => ⟨[], 0⟩

/-- **The kernel at a node of the spine** is `Tr(L_h) ζ(z)` for the root term of the node. -/
theorem sum_layerK0_eq (hs : R.Snake) (hb : R.StandardBends) (hRS : R.RootScalarAt laws)
    (hself : R.star R.root = R.root) {u v : List (Fin R.letters)} (m : Expr R.signature u v)
    {A A' : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim []) L.K}
    (hA : TermR laws A) (hA' : TermR laws A') :
    ∑ s, ∑ s', nnPart (R.layerK0 laws m (A *ᵥ R.rootStart s) (A' *ᵥ R.rootStart s')) =
      L.complexEmbedding (R.rootMat.trace * ∑ i, R.reading i * R.gramValue (R.layerKernW laws m A A').2 i) := by
  have h0 : L.complexEmbedding (R.rootMat.trace * ∑ i, R.reading i *
      R.gramValue (0 : Matrix (R.Reg × WordIdx R.letterDim []) (R.Reg × WordIdx R.letterDim []) L.K) i) = 0 := by
    simp [gramValue, RecordDatum.adj]
  cases m
  case tensor f g =>
    cases f
    case tensor f₁ X =>
      cases f₁
      case id l =>
        cases g
        case id r =>
          simp only [layerK0, layerKernW]
          rw [← sum_trace_layer_eq laws hs hb hRS hself _ _ _ hA hA']
          refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => nnPart_of_nonneg
            (IsGram.trace_mul_nonneg (isGram_reducedOperator _) (isGram_reducedOperator _))
        all_goals simp [layerK0, layerKernW, h0, nnPart]
      all_goals simp [layerK0, layerKernW, h0, nnPart]
    all_goals simp [layerK0, layerKernW, h0, nnPart]
  all_goals simp [layerK0, layerKernW, h0, nnPart]

/-- **The kernel of the spine before its `j`-th node**, at labels whose last label of the prefix is `1`, is
`Tr(L_h) ζ(z)` for the root term of the node at the values of the two prefixes. -/
theorem sum_spineK0_eq (hs : R.Snake) (hb : R.StandardBends) (hRS : R.RootScalarAt laws)
    (hself : R.star R.root = R.root) (e : Expr R.signature [] []) (ℓ ℓ' : Expr.Labels R.Perms R.readerCount e)
    {j : ℕ} (hj : j < R.capCount e) (hl : R.lastLab e ℓ j = 1) (hl' : R.lastLab e ℓ' j = 1) :
    ∑ s, ∑ s', R.spineK0 laws e ℓ (R.rootStart s) ℓ' (R.rootStart s') j =
      L.complexEmbedding (R.rootMat.trace * ∑ i, R.reading i * R.gramValue (R.layerKernW laws (R.spineNode e j).2
        (R.termX laws (R.spinePrefix e j).2 (R.spinePrefixLabels e ℓ j))
        (R.termX laws (R.spinePrefix e j).2 (R.spinePrefixLabels e ℓ' j))).2 i) := by
  simp only [spineK0_eq_layer laws e ℓ ℓ', spineMatP_eq_termX laws e ℓ j hj hl, spineMatP_eq_termX laws e ℓ' j hj hl']
  exact sum_layerK0_eq laws hs hb hRS hself _ (TermR.term _ _) (TermR.term _ _)

/-! ### The kernel of the local cap order -/

/-- **The scalar of the kernel before the `j`-th cap** at two labellings: `Tr(L_h) ζ(z)` for the root term of the node
of the cap at the values of the two prefixes. -/
def capKernZ (e : Expr R.signature [] []) (j : ℕ) (ℓ ℓ' : Expr.Labels R.Perms R.readerCount e) : L.K :=
  R.rootMat.trace * ∑ i, R.reading i * R.gramValue (R.layerKernW laws (R.spineNode e (j + 1)).2
    (R.termX laws (R.spinePrefix e (j + 1)).2 (R.spinePrefixLabels e ℓ (j + 1)))
    (R.termX laws (R.spinePrefix e (j + 1)).2 (R.spinePrefixLabels e ℓ' (j + 1)))).2 i

variable {laws}
variable {d q : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (CL : RecordCodeLegs R laws q)

open Classical in
/-- **The kernel of the local cap order** (Lemma 15.23): at the labels read on the two halves of
the legs, with the last label of both prefixes `1` and both roots carrying `1`, the kernel is `Tr(L_h) ζ(z)` for the
root term of the cap at the values of the two prefixes; zero otherwise. -/
theorem capK0Loc_eq (hs : R.Snake) (hb : R.StandardBends) (hRS : R.RootScalarAt laws)
    (hself : R.star R.root = R.root) {e : Expr R.signature [] []} (he : Bend.ReadRecordShape e) {j : ℕ}
    (hj : j < R.capSteps e) (u : Fin (R.legArity laws CL e + R.legArity laws CL e) → Fin q) :
    R.capK0Loc code hr CL e j u =
      match R.capLabels code hr CL e j (fun i => u (Fin.castAdd _ i)),
          R.capLabels code hr CL e j (fun i => u (Fin.natAdd _ i)) with
      | some ℓ, some ℓ' => if (R.lastLab e ℓ (j + 1) = 1 ∧ R.topLabel e ℓ = 1) ∧
            (R.lastLab e ℓ' (j + 1) = 1 ∧ R.topLabel e ℓ' = 1) then
          L.complexEmbedding (R.capKernZ laws e j ℓ ℓ') else 0
      | _, _ => 0 := by
  obtain ⟨w, t, c, rfl, hc, hcount⟩ := R.capCount_of_shape he
  have hj1 : j + 1 < R.capCount (Expr.comp (Bend.readAll t) c) := by
    rw [hcount] at hj; simp only [capCount]; omega
  have hiff : ∀ ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp (Bend.readAll t) c),
      (Expr.encode code hr (Expr.comp (Bend.readAll t) c) ℓ)[R.spineOffset (Expr.comp (Bend.readAll t) c) (j + 1)]? =
        some (code 1) ↔ R.lastLab (Expr.comp (Bend.readAll t) c) ℓ (j + 1) = 1 := by
    intro ℓ
    rw [R.getElem?_encode_eq_some code hr _ ℓ _ (lt_of_lt_of_le (Nat.lt_succ_self _) (R.le_arity_of_spinePrefix hj1)),
      R.encode_getD_spineOffset code hr _ ℓ (j + 1) hj1]
    exact code.injective.eq_iff
  unfold capK0Loc
  rcases R.capLabels code hr CL _ j (fun i => u (Fin.castAdd _ i)) with _ | ℓ
  · rfl
  rcases R.capLabels code hr CL _ j (fun i => u (Fin.natAdd _ i)) with _ | ℓ'
  · rfl
  simp only [hiff]
  split_ifs with h
  · exact sum_spineK0_eq laws hs hb hRS hself _ ℓ ℓ' hj1 h.1.1 h.2.1
  · rfl

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
