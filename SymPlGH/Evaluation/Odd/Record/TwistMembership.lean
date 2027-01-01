module

public import SymPlGH.Evaluation.Odd.Record.TwistCodeLegs
public import SymPlGH.Evaluation.Odd.Record.MaskedRoot
public import SymPlGH.Evaluation.Odd.Record.MirrorDatum
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedReindex
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCalculus
public import SymPlGH.Evaluation.Odd.Record.TwistFiniteType
public import SymPlGH.Evaluation.Odd.Record.RouteTypedCoupons
public import SymPlGH.Evaluation.Odd.Record.LeftLinear
public import SymPlGH.Evaluation.Odd.Record.TermRight
public import SymPlGH.Even.Direct.Route.RouteTypedImage

@[expose] public section

attribute [local simp] Function.swap

/-!
# The lifted records in the family of the labelled frame

Lemmas 13.25, 13.27 and 13.28 (the tensor rule, planar maps with free code legs), Lemmas 15.23 and 15.24
(the mirror half; a slot edge reversed by the new gap uses its inverse twist), Lemma 15.19,
read in the labelled frame of Section 14.

* `Expr.twInvAt`: the labels with the masked edges reversed at the lifts of the reference tree; at a masked node of
  twist `t` the label `g` becomes `t g⁻¹`, the label of the reversed edge on the legs of `g`.
* `LiftedLetters.liftKinds`, `LiftedLetters.liftShape`, `LiftedLetters.liftLabelsEquiv`: the kinds and the shape of
  the labels at the lifts of the reference tree, every reader read at the typed letter of its lift.
* `tensorNodeAt_eq_tensorNode`: the tensor rule at two lifts is the tensor rule at the input lift of the left word
  after the left arm, composed with the completion of the identity between the two lifts of the left word.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix Shape LabShape
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker BigOperators

/-! ## The labels at the lifts of the reference tree -/

namespace Expr

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {G : Type} [Group G] {readers : Fin n → ℕ}

/-- The label of a node, replaced by the label of the reversed edge when the flag is set. -/
def twInvIf (φ : G → G) (b : Bool) (g : G) : G := if b = true then φ g⁻¹ else g

/-- **The labels with the masked edges reversed at the lifts of the reference tree** (Lemma 15.24 and Section 14):
at a masked node of twist `t` the label `g` is replaced by `t g⁻¹`; the positions are counted in the order of
the codes. -/
def twInvAt (σ : Fin n → H) (act : H → G → G) : H → ∀ {u v : List (Fin n)} (e : Expr S u v), (ℕ → Bool) →
    Labels G readers e → Labels G readers e
  | ρ, _, _, coupon k, m, g => twInvIf (act (nodeTwist σ (S.input k) (S.output k) ρ)) (m 0) g
  | ρ, _, _, id w, m, g => twInvIf (act (nodeTwist σ w w ρ)) (m 0) g
  | ρ, _, _, read a, m, ℓ => (twInvIf (act (nodeTwist σ [a] [a] ρ)) (m 0) ℓ.1, ℓ.2)
  | ρ, _, _, comp (u := u) (w := w) f g, m, ℓ => (twInvIf (act (nodeTwist σ u w ρ)) (m 0) ℓ.1,
      twInvAt σ act ρ f (fun j => m (1 + j)) ℓ.2.1, twInvAt σ act ρ g (fun j => m (1 + arity f + j)) ℓ.2.2)
  | ρ, _, _, tensor (u := u) (v := v) (u' := u') (v' := v') f g, m, ℓ =>
      (twInvIf (act (nodeTwist σ (u ++ u') (v ++ v') ρ)) (m 0) ℓ.1,
        twInvAt σ act (leftLift σ v' ρ) f (fun j => m (1 + j)) ℓ.2.1,
        twInvAt σ act ρ g (fun j => m (1 + arity f + j)) ℓ.2.2)

end Expr

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]

namespace LiftedLetters

variable (T : LiftedLetters R n H)

/-- **The kinds of the labels at the lifts of the reference tree**: a slot permutation at every node, a reader slot of
the typed letter of a reader at its lift. -/
def liftKinds : H → ∀ {u v : List (Fin n)}, Expr S u v → List (LabShape R.letters)
  | _, _, _, .coupon _ => [.perm]
  | _, _, _, .id _ => [.perm]
  | ρ, _, _, .read a => [.perm, .reader (T.lo (leftLift T.σ [a] ρ) a)]
  | ρ, _, _, .comp f g => .perm :: (liftKinds ρ f ++ liftKinds ρ g)
  | ρ, _, _, .tensor (v' := v') f g => .perm :: (liftKinds (leftLift T.σ v' ρ) f ++ liftKinds ρ g)

/-- The lift kinds of an expression have one entry per label. -/
theorem length_liftKinds : ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v), (T.liftKinds ρ e).length = Expr.arity e
  | _, _, _, .coupon _ => rfl
  | _, _, _, .id _ => rfl
  | _, _, _, .read _ => rfl
  | ρ, _, _, .comp f g => by
    simp only [liftKinds, Expr.arity, List.length_cons, List.length_append, length_liftKinds ρ f,
      length_liftKinds ρ g]
    omega
  | ρ, _, _, .tensor f g => by
    simp only [liftKinds, Expr.arity, List.length_cons, List.length_append, length_liftKinds _ f,
      length_liftKinds ρ g]
    omega

/-- **The shape of the labels at the lifts of the reference tree**: the shape of the labels of the expression with
every reader read at the typed letter of its lift. -/
def liftShape : H → ∀ {u v : List (Fin n)}, Expr S u v → LabShape R.letters
  | _, _, _, .coupon _ => .perm
  | _, _, _, .id _ => .perm
  | ρ, _, _, .read a => .prod .perm (.reader (T.lo (leftLift T.σ [a] ρ) a))
  | ρ, _, _, .comp f g => .prod .perm (.prod (liftShape ρ f) (liftShape ρ g))
  | ρ, _, _, .tensor (v' := v') f g => .prod .perm (.prod (liftShape (leftLift T.σ v' ρ) f) (liftShape ρ g))

/-- The labels of the lifted shape are the labels of the expression, the reader slots of a typed letter numbered as
those of its untyped letter. -/
def liftLabelsEquiv (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) :
    ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v),
      LabShape.Idx R.Perms R.readerCount (T.liftShape ρ e) ≃ Expr.Labels R.Perms readers e
  | _, _, _, .coupon _ => Equiv.refl _
  | _, _, _, .id _ => Equiv.refl _
  | _, _, _, .read a => Equiv.prodCongr (Equiv.refl _) (finCongr (hreaders _ a))
  | ρ, _, _, .comp f g => Equiv.prodCongr (Equiv.refl _)
      (Equiv.prodCongr (liftLabelsEquiv readers hreaders ρ f) (liftLabelsEquiv readers hreaders ρ g))
  | ρ, _, _, .tensor (v' := v') f g => Equiv.prodCongr (Equiv.refl _)
      (Equiv.prodCongr (liftLabelsEquiv readers hreaders (leftLift T.σ v' ρ) f) (liftLabelsEquiv readers hreaders ρ g))

end LiftedLetters

/-! ## The tensor rule at two lifts -/

section TensorAt

variable {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
variable {Y V Y' V' : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V]
  [Fintype Y'] [DecidableEq Y'] [Fintype V'] [DecidableEq V']

omit [Fintype V] [DecidableEq V] [Fintype Y'] [DecidableEq Y'] [Fintype V'] [DecidableEq V'] in
/-- **The tensor rule at two lifts as the tensor rule at one** (Lemma 13.25): carrying the second branch forward by
`PF` and back by `PB` is carrying it forward and back by `PF` after composing the left arm with the completion of
the identity between the passages `PF` and `PB` of the left word. -/
theorem tensorNodeAt_eq_tensorNode (A : RegAlgebra Λ 𝕜) (PF PB : RefPassage Λ Y 𝕜)
    (Z : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) (X : Matrix (Λ × V') ((Λ × Λ) × Y') 𝕜) :
    tensorNodeAt A PF PB Z X = tensorNode A PF (compNode A Z (completion A PF PB 1)) X := by
  have h : atUnit A (compNode A Z (completion A PF PB 1)) * PF.cinv = atUnit A Z * PB.cinv := by
    rw [atUnit_compNode, completion_eq_leftExtend, atUnit_leftExtend, Matrix.mul_assoc, conjugate_mul_cinv,
      Matrix.one_kronecker_one, Matrix.mul_one]
  unfold tensorNodeAt tensorNode tensorConjAt tensorConj
  rw [h]

end TensorAt

/-! ## The retyping of a word between two lifts -/

namespace LiftedLetters

variable (T : LiftedLetters R n H)

/-- **The retyping of a word between two lifts**: the identity of the untyped coordinates, from the typed word at
`l` to the typed word at `l'`. -/
def retype (u : List (Fin n)) (l l' : H) :
    Matrix (WordIdx R.letterDim (T.word u l')) (WordIdx R.letterDim (T.word u l)) L.K :=
  (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K).submatrix (T.wordEquiv u l') (T.wordEquiv u l)

/-- Retyping the empty word is the identity. -/
theorem retype_nil (l l' : H) :
    @Eq (Matrix (WordIdx R.letterDim []) (WordIdx R.letterDim []) L.K) (T.retype [] l l') 1 := by
  ext ⟨⟩ ⟨⟩
  rfl

/-- The retyping of a word is the retyping of its first letter beside the retyping of the rest. -/
theorem retype_cons (a : Fin n) (u : List (Fin n)) (l l' : H) :
    T.retype (a :: u) l l' = (T.retype [a] l l' ⊗ₖ T.retype u (T.σ a * l) (T.σ a * l')).submatrix
      (appendEquiv R.letterDim [T.lo l' a] (T.word u (T.σ a * l')))
      (appendEquiv R.letterDim [T.lo l a] (T.word u (T.σ a * l))) := by
  ext ⟨y', w'⟩ ⟨y, w⟩
  change (1 : Matrix (Fin (T.dim a) × WordIdx T.dim u) (Fin (T.dim a) × WordIdx T.dim u) L.K)
      (T.letterEquiv l' a y', T.wordEquiv u (T.σ a * l') w') (T.letterEquiv l a y, T.wordEquiv u (T.σ a * l) w) =
    (1 : Matrix (Fin (T.dim a) × Unit) (Fin (T.dim a) × Unit) L.K) (T.letterEquiv l' a y', ())
        (T.letterEquiv l a y, ()) *
      (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K) (T.wordEquiv u (T.σ a * l') w')
        (T.wordEquiv u (T.σ a * l) w)
  simp only [Matrix.one_apply, Prod.mk.injEq, and_true]
  split_ifs <;> simp_all

end LiftedLetters

section Reindex

variable {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ] {Y : Type} [Fintype Y] [DecidableEq Y]

/-- Renumbering the carrier of a passage and renumbering it back gives the passage. -/
theorem RefPassage.reindex_symm_reindex {Y₂ : Type} [Fintype Y₂] [DecidableEq Y₂] (P : RefPassage Λ Y 𝕜)
    (e : Y ≃ Y₂) : (P.reindex e.symm).reindex e = P := by
  refine RefPassage.ext_of ?_ ?_
  · ext ⟨y, r⟩ ⟨r', y'⟩
    simp [RefPassage.reindex]
  · ext ⟨r, y⟩ ⟨y', r'⟩
    simp [RefPassage.reindex]

end Reindex

namespace LiftedLetters

variable (T : LiftedLetters R n H)

open SymPlGH.Record.Direct (idxList idxList_append idxList_injective length_idxList)

/-- The reader of an untyped letter at a lift, in the coordinates of the typed letter, is the reader of the typed
letter. -/
theorem liftedReader_reindex (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) (l : H)
    (a : Fin n) (i : Fin (R.readerCount (T.lo l a))) :
    (T.liftedReader readers hreaders l a (finCongr (hreaders l a) i)).submatrix (renumRow (T.wordEquiv [a] l))
      (renumRow (T.wordEquiv [a] l)) = R.wordReader (T.lo l a) i := by
  ext ⟨r, y⟩ ⟨r', y'⟩
  simp only [liftedReader, Matrix.submatrix_apply, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]
  change R.wordReader (T.lo l a) i (r, (T.wordEquiv [a] l).symm ((T.wordEquiv [a] l) y))
    (r', (T.wordEquiv [a] l).symm ((T.wordEquiv [a] l) y')) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl

/-- **The completion between two lifted words in the coordinates of the typed words** is the completion between the
passages of the typed words. -/
theorem completion_wordPassageAt (laws : R.Laws) (u u' : List (Fin n)) (l l' : H)
    (f : Matrix (WordIdx T.dim u') (WordIdx T.dim u) L.K) :
    (completion (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) u l)
        (wordPassageAt T.σ (T.passage laws) u' l') f).submatrix (renumRow (T.wordEquiv u' l'))
        (renumCol (T.wordEquiv u l)) =
      completion (R.regAlgebra laws) (wordPassage (R.refPassage laws) (T.word u l))
        (wordPassage (R.refPassage laws) (T.word u' l')) (f.submatrix (T.wordEquiv u' l') (T.wordEquiv u l)) := by
  rw [T.wordPassageAt_eq_reindex laws u l, T.wordPassageAt_eq_reindex laws u' l']
  have h := completion_reindex (R.regAlgebra laws) (wordPassage (R.refPassage laws) (T.word u l))
    (wordPassage (R.refPassage laws) (T.word u' l')) (f.submatrix (T.wordEquiv u' l') (T.wordEquiv u l))
    (T.wordEquiv u' l').symm (T.wordEquiv u l).symm
  have hf : (f.submatrix (T.wordEquiv u' l') (T.wordEquiv u l)).submatrix (T.wordEquiv u' l').symm
      (T.wordEquiv u l).symm = f := by
    ext i j
    simp
  rw [hf] at h
  rw [h]
  ext ⟨p₁, p₂⟩ ⟨⟨a, b⟩, q₂⟩
  simp [renumRow, renumCol]

/-- **The tensor rule at two lifts in the coordinates of the typed words** (Lemma 13.25): the left arm composed
with the completion of the retyping of the left word between its two lifts, the tensor rule at the input lift, and
the concatenations of the typed words read as the typed words of the concatenations. -/
theorem typedTensor_eq (laws : R.Laws) {u v u' v' : List (Fin n)} (li lB lv lo lu' lv' : H)
    (Z : Matrix (R.Reg × WordIdx T.dim v) ((R.Reg × R.Reg) × WordIdx T.dim u) L.K)
    (X : Matrix (R.Reg × WordIdx T.dim v') ((R.Reg × R.Reg) × WordIdx T.dim u') L.K)
    (hU : T.word u li ++ T.word u' lu' = T.word (u ++ u') li)
    (hV : T.word v lv ++ T.word v' lv' = T.word (v ++ v') lo) :
    ((tensorNodeAt (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) u li)
        (wordPassageAt T.σ (T.passage laws) u lB) Z X).submatrix
        (Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv T.dim v v'))
        (Equiv.prodCongr (Equiv.refl (R.Reg × R.Reg)) (appendEquiv T.dim u u'))).submatrix
      (renumRow (T.wordEquiv (v ++ v') lo)) (renumCol (T.wordEquiv (u ++ u') li)) =
    ((tensorNode (R.regAlgebra laws) (wordPassage (R.refPassage laws) (T.word u li))
        (compNode (R.regAlgebra laws) (Z.submatrix (renumRow (T.wordEquiv v lv)) (renumCol (T.wordEquiv u lB)))
          (completion (R.regAlgebra laws) (wordPassage (R.refPassage laws) (T.word u li))
            (wordPassage (R.refPassage laws) (T.word u lB)) (T.retype u li lB)))
        (X.submatrix (renumRow (T.wordEquiv v' lv')) (renumCol (T.wordEquiv u' lu')))).submatrix
        (Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv R.letterDim (T.word v lv) (T.word v' lv')))
        (Equiv.prodCongr (Equiv.refl (R.Reg × R.Reg))
          (appendEquiv R.letterDim (T.word u li) (T.word u' lu')))).submatrix
      (renumRow (Equiv.cast (congrArg (WordIdx R.letterDim) hV.symm)))
      (renumCol (Equiv.cast (congrArg (WordIdx R.letterDim) hU.symm))) := by
  rw [tensorNodeAt_eq_tensorNode,
    show T.retype u li lB = (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K).submatrix (T.wordEquiv u lB)
      (T.wordEquiv u li) from rfl, ← T.completion_wordPassageAt laws u u li lB 1, compNode_reindex,
    ← RefPassage.reindex_symm_reindex (wordPassage (R.refPassage laws) (T.word u li)) (T.wordEquiv u li),
    ← T.wordPassageAt_eq_reindex laws u li, tensorNode_reindex]
  simp only [Matrix.submatrix_submatrix]
  congr 1
  · funext ⟨r, y⟩
    exact congrArg (Prod.mk r) (T.wordEquiv_append v v' lo lv lv' hV.symm y)
  · funext ⟨r, y⟩
    exact congrArg (Prod.mk r) (T.wordEquiv_append u u' li li lu' hU.symm y)

variable (laws : R.Laws) (A : H → Matrix R.Reg R.Reg L.K) (act : H → R.Perms → R.Perms)
  (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K) (readers : Fin n → ℕ)
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)

/-- **The lifted term in the coordinates of the typed words** (Section 14): at the right lift `ρ`, the
twisted resolutions on the reference edges with the masked edges reversed, the readers of the typed letters at their
lifts, read in the coordinates of the typed input and output words. -/
def typedTerm (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (m : ℕ → Bool)
    (x : LabShape.Idx R.Perms R.readerCount (T.liftShape ρ e)) :
    Matrix (R.Reg × WordIdx R.letterDim (T.word v (leftLift T.σ v ρ)))
      ((R.Reg × R.Reg) × WordIdx R.letterDim (T.word u (leftLift T.σ u ρ))) L.K :=
  (Expr.liftTerm (R.regAlgebra laws) T.dim T.σ (T.passage laws) mat (twistedResolution R A) readers
      (T.liftedReader readers hreaders) ρ e
      (Expr.twInvAt T.σ act ρ e m (T.liftLabelsEquiv readers hreaders ρ e x))).submatrix
    (renumRow (T.wordEquiv v (leftLift T.σ v ρ))) (renumCol (T.wordEquiv u (leftLift T.σ u ρ)))

/-- The typed term of a coupon is its coupon matrix, reindexed. -/
theorem typedTerm_coupon (ρ : H) (k : Fin S.coupons) (m : ℕ → Bool) :
    T.typedTerm laws A act mat readers hreaders ρ (.coupon k) m = fun g =>
      completion (R.regAlgebra laws)
          (wordPassage (R.refPassage laws) (T.word (S.input k) (leftLift T.σ (S.input k) ρ)))
          (wordPassage (R.refPassage laws) (T.word (S.output k) (leftLift T.σ (S.output k) ρ)))
          ((mat k).submatrix (T.wordEquiv (S.output k) (leftLift T.σ (S.output k) ρ))
            (T.wordEquiv (S.input k) (leftLift T.σ (S.input k) ρ))) *
        (twistedResolution R A (nodeTwist T.σ (S.input k) (S.output k) ρ)
            (Expr.twInvIf (act (nodeTwist T.σ (S.input k) (S.output k) ρ)) (m 0) g) ⊗ₖ
          (1 : Matrix (WordIdx R.letterDim (T.word (S.input k) (leftLift T.σ (S.input k) ρ)))
            (WordIdx R.letterDim (T.word (S.input k) (leftLift T.σ (S.input k) ρ))) L.K)) := by
  funext g
  simp only [typedTerm, Expr.liftTerm]
  rw [← resolve_reindex, T.completion_wordPassageAt laws]
  rfl

/-- The typed term of an identity is the identity, reindexed. -/
theorem typedTerm_id (ρ : H) (w : List (Fin n)) (m : ℕ → Bool) :
    T.typedTerm laws A act mat readers hreaders ρ (.id w) m = fun g =>
      completion (R.regAlgebra laws) (wordPassage (R.refPassage laws) (T.word w (leftLift T.σ w ρ)))
          (wordPassage (R.refPassage laws) (T.word w (leftLift T.σ w ρ))) 1 *
        (twistedResolution R A (nodeTwist T.σ w w ρ) (Expr.twInvIf (act (nodeTwist T.σ w w ρ)) (m 0) g) ⊗ₖ
          (1 : Matrix (WordIdx R.letterDim (T.word w (leftLift T.σ w ρ)))
            (WordIdx R.letterDim (T.word w (leftLift T.σ w ρ))) L.K)) := by
  funext g
  simp only [typedTerm, Expr.liftTerm]
  rw [← resolve_reindex, T.completion_wordPassageAt laws, Matrix.submatrix_one_equiv]
  rfl

/-- The typed term of a reader is the lifted reader, reindexed. -/
theorem typedTerm_read (ρ : H) (a : Fin n) (m : ℕ → Bool) :
    T.typedTerm laws A act mat readers hreaders ρ (.read a) m = fun x =>
      leftExtend (R.regAlgebra laws) (R.wordReader (T.lo (leftLift T.σ [a] ρ) a) x.2) *
        (twistedResolution R A (nodeTwist T.σ [a] [a] ρ) (Expr.twInvIf (act (nodeTwist T.σ [a] [a] ρ)) (m 0) x.1) ⊗ₖ
          (1 : Matrix (WordIdx R.letterDim [T.lo (leftLift T.σ [a] ρ) a])
            (WordIdx R.letterDim [T.lo (leftLift T.σ [a] ρ) a]) L.K)) := by
  funext x
  simp only [typedTerm, Expr.liftTerm]
  rw [← resolve_reindex, ← leftExtend_reindex]
  change leftExtend _ ((T.liftedReader readers hreaders (leftLift T.σ [a] ρ) a
    (finCongr (hreaders (leftLift T.σ [a] ρ) a) x.2)).submatrix _ _) * _ = _
  rw [T.liftedReader_reindex]
  rfl

/-- The typed term of a composite is the product of the typed terms. -/
theorem typedTerm_comp (ρ : H) {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w) (m : ℕ → Bool) :
    T.typedTerm laws A act mat readers hreaders ρ (.comp f g) m = fun x =>
      compNode (R.regAlgebra laws)
          (T.typedTerm laws A act mat readers hreaders ρ g (fun j => m (1 + Expr.arity f + j)) x.2.2)
          (T.typedTerm laws A act mat readers hreaders ρ f (fun j => m (1 + j)) x.2.1) *
        (twistedResolution R A (nodeTwist T.σ u w ρ) (Expr.twInvIf (act (nodeTwist T.σ u w ρ)) (m 0) x.1) ⊗ₖ
          (1 : Matrix (WordIdx R.letterDim (T.word u (leftLift T.σ u ρ)))
            (WordIdx R.letterDim (T.word u (leftLift T.σ u ρ))) L.K)) := by
  funext x
  simp only [typedTerm, Expr.liftTerm]
  rw [← resolve_reindex, compNode_reindex]
  rfl

/-- The typed term of a tensor product is the Kronecker product of the typed terms, reindexed. -/
theorem typedTerm_tensor (ρ : H) {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v') (m : ℕ → Bool)
    (hU : T.word u (leftLift T.σ (u ++ u') ρ) ++ T.word u' (leftLift T.σ u' ρ) =
      T.word (u ++ u') (leftLift T.σ (u ++ u') ρ))
    (hV : T.word v (leftLift T.σ v (leftLift T.σ v' ρ)) ++ T.word v' (leftLift T.σ v' ρ) =
      T.word (v ++ v') (leftLift T.σ (v ++ v') ρ)) :
    T.typedTerm laws A act mat readers hreaders ρ (.tensor f g) m = fun x =>
      ((tensorNode (R.regAlgebra laws) (wordPassage (R.refPassage laws) (T.word u (leftLift T.σ (u ++ u') ρ)))
          (compNode (R.regAlgebra laws)
            (T.typedTerm laws A act mat readers hreaders (leftLift T.σ v' ρ) f (fun j => m (1 + j)) x.2.1)
            (completion (R.regAlgebra laws) (wordPassage (R.refPassage laws) (T.word u (leftLift T.σ (u ++ u') ρ)))
              (wordPassage (R.refPassage laws) (T.word u (leftLift T.σ u (leftLift T.σ v' ρ))))
              (T.retype u (leftLift T.σ (u ++ u') ρ) (leftLift T.σ u (leftLift T.σ v' ρ)))))
          (T.typedTerm laws A act mat readers hreaders ρ g (fun j => m (1 + Expr.arity f + j)) x.2.2)).submatrix
        (Equiv.prodCongr (Equiv.refl R.Reg)
          (appendEquiv R.letterDim (T.word v (leftLift T.σ v (leftLift T.σ v' ρ))) (T.word v' (leftLift T.σ v' ρ))))
        (Equiv.prodCongr (Equiv.refl (R.Reg × R.Reg))
          (appendEquiv R.letterDim (T.word u (leftLift T.σ (u ++ u') ρ)) (T.word u' (leftLift T.σ u' ρ))))).submatrix
        (renumRow (Equiv.cast (congrArg (WordIdx R.letterDim) hV.symm)))
        (renumCol (Equiv.cast (congrArg (WordIdx R.letterDim) hU.symm))) *
      (twistedResolution R A (nodeTwist T.σ (u ++ u') (v ++ v') ρ)
          (Expr.twInvIf (act (nodeTwist T.σ (u ++ u') (v ++ v') ρ)) (m 0) x.1) ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim (T.word (u ++ u') (leftLift T.σ (u ++ u') ρ)))
          (WordIdx R.letterDim (T.word (u ++ u') (leftLift T.σ (u ++ u') ρ))) L.K)) := by
  funext x
  simp only [typedTerm, Expr.liftTerm]
  rw [← resolve_reindex, T.typedTensor_eq laws (leftLift T.σ (u ++ u') ρ) (leftLift T.σ u (leftLift T.σ v' ρ))
    (leftLift T.σ v (leftLift T.σ v' ρ)) (leftLift T.σ (v ++ v') ρ) (leftLift T.σ u' ρ) (leftLift T.σ v' ρ) _ _ hU hV]
  rfl

end LiftedLetters

section TypedCalculus

variable (R) (laws : R.Laws) {q : ℕ} (CL : RecordCodeLegs R laws q) (X : LegGens R q) (T : LiftedLetters R n H)

local notation "⟦" s "⟧" => Shape.Idx R.Reg R.letterDim s

/-- A coupon of the datum is a planar map at its words. -/
theorem holds_coupon (c : Fin R.coupons) :
    (legCalculus R laws CL X).Holds (σ := .unit) (s := .word (R.couponIn c)) (t := .word (R.couponOut c))
      fun _ => R.coupon c := by
  have h : (⟨c.val, by have := c.isLt; change c.val < R.coupons + R.letters + R.letters; omega⟩ :
      Fin R.signature.coupons).val < R.coupons := c.isLt
  exact legCalculus_base R laws CL (recordBase_cast (R.signature_input_lt _ h) (R.signature_output_lt _ h)
    (R.signatureMat_heq_coupon _ h) (RecordBase.coupon _))

/-- The adjoint of a coupon of the datum is a planar map at the exchanged words (the mirror, Lemma 17.24). -/
theorem holds_couponAdj (c : Fin R.coupons) :
    (legCalculus R laws CL X).Holds (σ := .unit) (s := .word (R.couponOut c)) (t := .word (R.couponIn c))
      fun _ => R.adj (R.coupon c) := by
  have h : (⟨c.val, by have := c.isLt; change c.val < R.coupons + R.letters + R.letters; omega⟩ :
      Fin R.signature.coupons).val < R.coupons := c.isLt
  exact legCalculus_base R laws CL (recordBase_cast (R.signature_output_lt _ h) (R.signature_input_lt _ h)
    (R.adj_heq (R.signature_input_lt _ h) (R.signature_output_lt _ h) (R.signatureMat_heq_coupon _ h))
    (RecordBase.couponAdj _))

/-- The index of the cup of a letter among the coupon types. -/
def RecordDatum.cupIndex (b : Fin R.letters) : Fin R.signature.coupons :=
  ⟨R.coupons + b.val, by have := b.isLt; change R.coupons + b.val < R.coupons + R.letters + R.letters; omega⟩

/-- The index of the cap of a letter among the coupon types. -/
def RecordDatum.capIndex (b : Fin R.letters) : Fin R.signature.coupons :=
  ⟨R.coupons + R.letters + b.val, by have := b.isLt; change _ < R.coupons + R.letters + R.letters; omega⟩

/-- The index of the cup of `b` is `coupons + b`. -/
theorem RecordDatum.cupIndex_val (b : Fin R.letters) : (R.cupIndex b).val = R.coupons + b.val := rfl

/-- The index of the cap of `b` is `coupons + letters + b`. -/
theorem RecordDatum.capIndex_val (b : Fin R.letters) : (R.capIndex b).val = R.coupons + R.letters + b.val := rfl

/-- The letter of the cup index of `b` is `b`. -/
theorem RecordDatum.cupIndex_letter (b : Fin R.letters) (h2 : (R.cupIndex b).val < R.coupons + R.letters) :
    (⟨(R.cupIndex b).val - R.coupons, by rw [R.cupIndex_val] at h2 ⊢; omega⟩ : Fin R.letters) = b :=
  Fin.ext (by simp only [R.cupIndex_val]; omega)

/-- The letter of the cap index of `b` is `b`. -/
theorem RecordDatum.capIndex_letter (b : Fin R.letters) (p : (R.capIndex b).val - R.coupons - R.letters < R.letters) :
    (⟨(R.capIndex b).val - R.coupons - R.letters, p⟩ : Fin R.letters) = b :=
  Fin.ext (by simp only [R.capIndex_val]; omega)

/-- The cup of a letter with its dual is a planar map. -/
theorem holds_cup (b : Fin R.letters) :
    (legCalculus R laws CL X).Holds (σ := .unit) (s := .word []) (t := .word [b, R.dual b]) fun _ => R.cup b := by
  have h1 : ¬ (R.cupIndex b).val < R.coupons := by rw [R.cupIndex_val]; omega
  have h2 : (R.cupIndex b).val < R.coupons + R.letters := by rw [R.cupIndex_val]; have := b.isLt; omega
  exact legCalculus_base R laws CL (recordBase_cast (R.signature_input_cup h1 h2)
    (by rw [R.signature_output_cup h1 h2, R.cupIndex_letter b h2])
    ((R.signatureMat_heq_cup _ h1 h2).trans (congr_arg_heq R.cup (R.cupIndex_letter b h2))) (RecordBase.coupon _))

/-- The adjoint of the cup of a letter is a planar map. -/
theorem holds_cupAdj (b : Fin R.letters) :
    (legCalculus R laws CL X).Holds (σ := .unit) (s := .word [b, R.dual b]) (t := .word [])
      fun _ => R.adj (R.cup b) := by
  have h1 : ¬ (R.cupIndex b).val < R.coupons := by rw [R.cupIndex_val]; omega
  have h2 : (R.cupIndex b).val < R.coupons + R.letters := by rw [R.cupIndex_val]; have := b.isLt; omega
  have ho : R.signature.output (R.cupIndex b) = [b, R.dual b] := by
    rw [R.signature_output_cup h1 h2, R.cupIndex_letter b h2]
  exact legCalculus_base R laws CL (recordBase_cast ho (R.signature_input_cup h1 h2)
    (R.adj_heq (R.signature_input_cup h1 h2) ho
      ((R.signatureMat_heq_cup _ h1 h2).trans (congr_arg_heq R.cup (R.cupIndex_letter b h2))))
    (RecordBase.couponAdj _))

/-- The cap of a letter with its dual is a planar map. -/
theorem holds_cap (b : Fin R.letters) :
    (legCalculus R laws CL X).Holds (σ := .unit) (s := .word [R.dual b, b]) (t := .word []) fun _ => R.cap b := by
  have h1 : ¬ (R.capIndex b).val < R.coupons := by rw [R.capIndex_val]; omega
  have h2 : ¬ (R.capIndex b).val < R.coupons + R.letters := by rw [R.capIndex_val]; omega
  have p : (R.capIndex b).val - R.coupons - R.letters < R.letters := by
    rw [R.capIndex_val]; have := b.isLt; omega
  have hi : R.signature.input (R.capIndex b) = [R.dual b, b] := by
    rw [R.signature_input_cap h1 h2, R.capIndex_letter b p]
  exact legCalculus_base R laws CL (recordBase_cast hi (R.signature_output_cap h1 h2)
    ((R.signatureMat_heq_cap _ h1 h2).trans (congr_arg_heq R.cap (R.capIndex_letter b p))) (RecordBase.coupon _))

/-- The adjoint of the cap of a letter is a planar map. -/
theorem holds_capAdj (b : Fin R.letters) :
    (legCalculus R laws CL X).Holds (σ := .unit) (s := .word []) (t := .word [R.dual b, b])
      fun _ => R.adj (R.cap b) := by
  have h1 : ¬ (R.capIndex b).val < R.coupons := by rw [R.capIndex_val]; omega
  have h2 : ¬ (R.capIndex b).val < R.coupons + R.letters := by rw [R.capIndex_val]; omega
  have p : (R.capIndex b).val - R.coupons - R.letters < R.letters := by
    rw [R.capIndex_val]; have := b.isLt; omega
  have hi : R.signature.input (R.capIndex b) = [R.dual b, b] := by
    rw [R.signature_input_cap h1 h2, R.capIndex_letter b p]
  exact legCalculus_base R laws CL (recordBase_cast (R.signature_output_cap h1 h2) hi
    (R.adj_heq hi (R.signature_output_cap h1 h2)
      ((R.signatureMat_heq_cap _ h1 h2).trans (congr_arg_heq R.cap (R.capIndex_letter b p))))
    (RecordBase.couponAdj _))

open SymPlGH.Record.Direct (idxList) in
/-- **A map of the datum read from a table at typed words is, in the coordinates of the typed words, the untyped map
read from the same table**: so the untyped map is a planar map at the typed words when the map of the datum is. -/
theorem holds_of_table {u v : List (Fin n)} {lu lv : H} {tu tv : List (Fin R.letters)} (hu : tu = T.word u lu)
    (hv : tv = T.word v lv) {M : Matrix (WordIdx R.letterDim tv) (WordIdx R.letterDim tu) L.K}
    (hM : (legCalculus R laws CL X).Holds (σ := .unit) (s := .word tu) (t := .word tv) fun _ => M)
    (F : List ℕ → List ℕ → L.K) (hMF : ∀ o i, M o i = F (idxList R.letterDim tv o) (idxList R.letterDim tu i))
    {N : Matrix (WordIdx T.dim v) (WordIdx T.dim u) L.K}
    (hNF : ∀ o i, N o i = F (idxList T.dim v o) (idxList T.dim u i)) :
    (legCalculus R laws CL X).Holds (σ := .unit) (s := .word (T.word u lu)) (t := .word (T.word v lv))
      fun _ => N.submatrix (T.wordEquiv v lv) (T.wordEquiv u lu) := by
  subst hu hv
  have e : N.submatrix (T.wordEquiv v lv) (T.wordEquiv u lu) = M := by
    ext o i
    rw [Matrix.submatrix_apply, hNF, hMF, T.idxList_wordEquiv, T.idxList_wordEquiv]
  rw [e]
  exact hM

/-- A planar map at the typed words of two untyped words is one at equal untyped words, the lifts read from a common
right lift. -/
theorem holds_ofHEq {u u' v v' : List (Fin n)} (hu : u = u') (hv : v = v') {ρ : H}
    {N : Matrix (WordIdx T.dim v) (WordIdx T.dim u) L.K} {N' : Matrix (WordIdx T.dim v') (WordIdx T.dim u') L.K}
    (h : HEq N N')
    (hN' : (legCalculus R laws CL X).Holds (σ := .unit) (s := .word (T.word u' (leftLift T.σ u' ρ)))
      (t := .word (T.word v' (leftLift T.σ v' ρ)))
      fun _ => N'.submatrix (T.wordEquiv v' (leftLift T.σ v' ρ)) (T.wordEquiv u' (leftLift T.σ u' ρ))) :
    (legCalculus R laws CL X).Holds (σ := .unit) (s := .word (T.word u (leftLift T.σ u ρ)))
      (t := .word (T.word v (leftLift T.σ v ρ)))
      fun _ => N.submatrix (T.wordEquiv v (leftLift T.σ v ρ)) (T.wordEquiv u (leftLift T.σ u ρ)) := by
  subst hu hv
  cases h
  exact hN'

omit [Group H] in
/-- **The labelled twisted resolution, reversed at a masked node, holds in the calculus of the labelled frame**:
`Π^t_g` by `twRes t`, `Π^t_(t g⁻¹)` by `twResRev t`. -/
theorem holds_twResolution (A : H → Matrix R.Reg R.Reg L.K) (act : H → R.Perms → R.Perms) (b : Bool) (t : H) :
    (legCalculus R laws CL (TwGens CL A act)).Holds (σ := .perm) (s := .prod .ref .ref) (t := .prod .ref .ref)
      fun g => twistedResolution R A t (Expr.twInvIf (act t) b g) := by
  cases b
  · exact ⟨CL.twRes A t, PlanarHolds.extra _ (TwGens.twRes t), fun g => (CL.twRes_block A t g).symm,
      fun u hu => CL.twRes_off A t u hu⟩
  · exact ⟨CL.twResRev A act t, PlanarHolds.extra _ (TwGens.twResRev t),
      fun g => (CL.twResRev_block A act t g).symm, fun u hu => CL.twResRev_off A act t u hu⟩

/-- **A labelled map between words holds at equal words**, read through the identification of the words. -/
theorem holds_castWords {σ : LabShape R.letters} {w₁ w₁' : List (Fin R.letters)}
    {M : LabShape.Idx R.Perms R.readerCount σ →
      Matrix ⟦.prod .ref (.word w₁')⟧ ⟦.prod (.prod .ref .ref) (.word w₁)⟧ L.K}
    (hM : (legCalculus R laws CL X).Holds M) :
    ∀ {w₂ w₂' : List (Fin R.letters)} (h : w₁ = w₂) (h' : w₁' = w₂'),
      (legCalculus R laws CL X).Holds (s := .prod (.prod .ref .ref) (.word w₂)) (t := .prod .ref (.word w₂'))
        fun x => (M x).submatrix (renumRow (Equiv.cast (congrArg (WordIdx R.letterDim) h'.symm)))
          (renumCol (Equiv.cast (congrArg (WordIdx R.letterDim) h.symm))) := by
  rintro _ _ rfl rfl
  convert hM using 1
  funext x
  ext i j
  rfl

/-- **The completion of the retyping of a word is a planar map**, when the retypings of the letters are planar maps
(each is a coupon of the typed datum with the identity table): the completion of the retyping of `a :: u` is the
tensor rule of the completions of the retypings of `a` and of `u`. -/
theorem holds_retype
    (hret : ∀ (a : Fin n) (l l' : H), (legCalculus R laws CL X).Holds (σ := .unit) (s := .word [T.lo l a])
      (t := .word [T.lo l' a]) fun _ => T.retype [a] l l') :
    ∀ (u : List (Fin n)) (l l' : H), (legCalculus R laws CL X).Holds (σ := .unit)
      (s := .prod (.prod .ref .ref) (.word (T.word u l))) (t := .prod .ref (.word (T.word u l')))
      fun _ => completion (R.regAlgebra laws) (wordPassage (R.refPassage laws) (T.word u l))
        (wordPassage (R.refPassage laws) (T.word u l')) (T.retype u l l')
  | [], l, l' => by
    have h := (legCalculus R laws CL X).holds_completion (sY := .word []) (sV := .word []) (R.regAlgebra laws)
      (legCalculus_base R laws CL RecordBase.mul) _ _ (legCalculus_base R laws CL (RecordBase.passage []))
      (legCalculus_base R laws CL (RecordBase.passageInv [])) (legCalculus R laws CL X).one
    rw [← T.retype_nil l l'] at h
    exact h
  | a :: u, l, l' => by
    have hZ := (legCalculus R laws CL X).holds_completion (sY := .word [T.lo l a]) (sV := .word [T.lo l' a])
      (R.regAlgebra laws) (legCalculus_base R laws CL RecordBase.mul) _ _
      (legCalculus_base R laws CL (RecordBase.passage _)) (legCalculus_base R laws CL (RecordBase.passageInv _))
      (hret a l l')
    have hM := holds_retype hret u (T.σ a * l) (T.σ a * l')
    have hX := (legCalculus R laws CL X).holds_tensorNode (sY := .word [T.lo l a])
      (sY' := .word (T.word u (T.σ a * l))) (sV := .word [T.lo l' a]) (wV' := T.word u (T.σ a * l'))
      (R.regAlgebra laws) (legCalculus_base R laws CL RecordBase.unit) (legCalculus_base R laws CL RecordBase.mul) _
      (legCalculus_base R laws CL (RecordBase.passage [T.lo l a]))
      (legCalculus_base R laws CL (RecordBase.passageInv [T.lo l a])) hZ hM
    have hS := (legCalculus R laws CL X).mul_const ((legCalculus R laws CL X).const_mul
      (legCalculus_base R laws CL (RecordBase.appendRows [T.lo l' a] (T.word u (T.σ a * l')))) hX)
      (legCalculus_base R laws CL (RecordBase.appendCols [T.lo l a] (T.word u (T.σ a * l))))
    rw [← funext fun ℓ => submatrix_eq_mul _ _ _] at hS
    have key : completion (R.regAlgebra laws) (wordPassage (R.refPassage laws) (T.word (a :: u) l))
        (wordPassage (R.refPassage laws) (T.word (a :: u) l')) (T.retype (a :: u) l l') =
        (tensorNode (R.regAlgebra laws) (wordPassage (R.refPassage laws) [T.lo l a])
          (completion (R.regAlgebra laws) (wordPassage (R.refPassage laws) [T.lo l a])
            (wordPassage (R.refPassage laws) [T.lo l' a]) (T.retype [a] l l'))
          (completion (R.regAlgebra laws) (wordPassage (R.refPassage laws) (T.word u (T.σ a * l)))
            (wordPassage (R.refPassage laws) (T.word u (T.σ a * l'))) (T.retype u (T.σ a * l) (T.σ a * l')))).submatrix
          (Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv R.letterDim [T.lo l' a] (T.word u (T.σ a * l'))))
          (Equiv.prodCongr (Equiv.refl (R.Reg × R.Reg))
            (appendEquiv R.letterDim [T.lo l a] (T.word u (T.σ a * l)))) := by
      rw [T.retype_cons a u l l']
      refine (completion_submatrix (R.regAlgebra laws)
        ((wordPassage (R.refPassage laws) [T.lo l a]).cable (wordPassage (R.refPassage laws) (T.word u (T.σ a * l))))
        ((wordPassage (R.refPassage laws) [T.lo l' a]).cable
          (wordPassage (R.refPassage laws) (T.word u (T.σ a * l'))))
        (wordPassage (R.refPassage laws) ([T.lo l a] ++ T.word u (T.σ a * l)))
        (wordPassage (R.refPassage laws) ([T.lo l' a] ++ T.word u (T.σ a * l')))
        (appendEquiv R.letterDim [T.lo l a] (T.word u (T.σ a * l)))
        (appendEquiv R.letterDim [T.lo l' a] (T.word u (T.σ a * l')))
        (Expr.wordPassage_append_c (R.refPassage laws) _ _) (Expr.wordPassage_append_cinv (R.refPassage laws) _ _)
        _).trans ?_
      exact congrArg (fun M => M.submatrix
        ((Equiv.refl R.Reg).prodCongr (appendEquiv R.letterDim [T.lo l' a] (T.word u (T.σ a * l'))))
        ((Equiv.refl (R.Reg × R.Reg)).prodCongr (appendEquiv R.letterDim [T.lo l a] (T.word u (T.σ a * l)))))
        (completion_tensor (R.regAlgebra laws) (wordPassage (R.refPassage laws) [T.lo l a])
          (wordPassage (R.refPassage laws) [T.lo l' a]) (wordPassage (R.refPassage laws) (T.word u (T.σ a * l)))
          (wordPassage (R.refPassage laws) (T.word u (T.σ a * l'))) (T.retype [a] l l')
          (T.retype u (T.σ a * l) (T.σ a * l')))
    have hS' := (legCalculus R laws CL X).relabel (LabShape.Rearr.unitL .unit).symm hS
    rw [key]
    exact hS'

/-- **The lifted term at the labels with the masked edges reversed is a labelled map of the labelled frame**
(Lemmas 15.23 and 15.24 and Section 14): in the coordinates of the typed words, with the typed coupons and the
retypings of the letters planar maps, every node reads the twisted resolution `Π^t_g` (by `twRes t`) or, at a masked
node, `Π^t_(t g⁻¹)` (by `twResRev t`); a reader reads the reader of its typed letter; a tensor product carries the
second branch past the left word at its input lift after composing the left arm with the completion of the retyping
of the left word. -/
theorem holds_typedTerm (A : H → Matrix R.Reg R.Reg L.K) (act : H → R.Perms → R.Perms)
    (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K) (readers : Fin n → ℕ)
    (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)
    (hmat : ∀ (k : Fin S.coupons) (ρ : H), (legCalculus R laws CL (TwGens CL A act)).Holds (σ := .unit)
      (s := .word (T.word (S.input k) (leftLift T.σ (S.input k) ρ)))
      (t := .word (T.word (S.output k) (leftLift T.σ (S.output k) ρ)))
      fun _ => (mat k).submatrix (T.wordEquiv (S.output k) (leftLift T.σ (S.output k) ρ))
        (T.wordEquiv (S.input k) (leftLift T.σ (S.input k) ρ)))
    (hret : ∀ (a : Fin n) (l l' : H), (legCalculus R laws CL (TwGens CL A act)).Holds (σ := .unit)
      (s := .word [T.lo l a]) (t := .word [T.lo l' a]) fun _ => T.retype [a] l l') :
    ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (m : ℕ → Bool),
      (legCalculus R laws CL (TwGens CL A act)).Holds (σ := T.liftShape ρ e)
        (s := .prod (.prod .ref .ref) (.word (T.word u (leftLift T.σ u ρ))))
        (t := .prod .ref (.word (T.word v (leftLift T.σ v ρ))))
        (T.typedTerm laws A act mat readers hreaders ρ e m)
  | ρ, _, _, .coupon k, m => by
    rw [T.typedTerm_coupon]
    exact (legCalculus R laws CL (TwGens CL A act)).const_mul
      ((legCalculus R laws CL (TwGens CL A act)).holds_completion
        (sY := .word (T.word (S.input k) (leftLift T.σ (S.input k) ρ)))
        (sV := .word (T.word (S.output k) (leftLift T.σ (S.output k) ρ))) (R.regAlgebra laws)
        (legCalculus_base R laws CL RecordBase.mul) _ _
        (legCalculus_base R laws CL (RecordBase.passage _)) (legCalculus_base R laws CL (RecordBase.passageInv _))
        (hmat k ρ))
      ((legCalculus R laws CL (TwGens CL A act)).kron_one
        (holds_twResolution R laws CL A act (m 0) (nodeTwist T.σ (S.input k) (S.output k) ρ)))
  | ρ, _, _, .id w, m => by
    rw [T.typedTerm_id]
    exact (legCalculus R laws CL (TwGens CL A act)).const_mul
      ((legCalculus R laws CL (TwGens CL A act)).holds_completion
        (sY := .word (T.word w (leftLift T.σ w ρ))) (sV := .word (T.word w (leftLift T.σ w ρ))) (R.regAlgebra laws)
        (legCalculus_base R laws CL RecordBase.mul) _ _
        (legCalculus_base R laws CL (RecordBase.passage _)) (legCalculus_base R laws CL (RecordBase.passageInv _))
        (legCalculus R laws CL (TwGens CL A act)).one)
      ((legCalculus R laws CL (TwGens CL A act)).kron_one
        (holds_twResolution R laws CL A act (m 0) (nodeTwist T.σ w w ρ)))
  | ρ, _, _, .read a, m => by
    rw [T.typedTerm_read]
    have hR := (legCalculus R laws CL (TwGens CL A act)).kron_one (w := [T.lo (leftLift T.σ [a] ρ) a])
      (holds_twResolution R laws CL A act (m 0) (nodeTwist T.σ [a] [a] ρ))
    have hX := (legCalculus R laws CL (TwGens CL A act)).holds_leftExtend
      (sV := .word [T.lo (leftLift T.σ [a] ρ) a]) (sY := .word [T.lo (leftLift T.σ [a] ρ) a]) (R.regAlgebra laws)
      (legCalculus_base R laws CL RecordBase.mul)
      (show (legCalculus R laws CL (TwGens CL A act)).Holds (σ := .reader (T.lo (leftLift T.σ [a] ρ) a))
          (s := .prod .ref (.word [T.lo (leftLift T.σ [a] ρ) a]))
          (t := .prod .ref (.word [T.lo (leftLift T.σ [a] ρ) a]))
          (R.wordReader (T.lo (leftLift T.σ [a] ρ) a)) from
        ⟨CL.rd _, PlanarHolds.rd _, fun i => (CL.rd_block _ i).symm, fun u hu => CL.rd_off _ u hu⟩)
    exact (legCalculus R laws CL (TwGens CL A act)).relabel
      (LabShape.Rearr.comm .perm (.reader (T.lo (leftLift T.σ [a] ρ) a)))
      ((legCalculus R laws CL (TwGens CL A act)).mul hX hR)
  | ρ, _, _, .comp (u := u) (v := v) (w := w) f g, m => by
    have hf := holds_typedTerm A act mat readers hreaders hmat hret ρ f (fun j => m (1 + j))
    have hg := holds_typedTerm A act mat readers hreaders hmat hret ρ g (fun j => m (1 + Expr.arity f + j))
    have hR := (legCalculus R laws CL (TwGens CL A act)).kron_one (w := T.word u (leftLift T.σ u ρ))
      (holds_twResolution R laws CL A act (m 0) (nodeTwist T.σ u w ρ))
    have hX := (legCalculus R laws CL (TwGens CL A act)).holds_compNode
      (sW := .word (T.word w (leftLift T.σ w ρ))) (sV := .word (T.word v (leftLift T.σ v ρ)))
      (sY := .word (T.word u (leftLift T.σ u ρ))) (R.regAlgebra laws) (legCalculus_base R laws CL RecordBase.unit) hg hf
    rw [T.typedTerm_comp]
    exact (legCalculus R laws CL (TwGens CL A act)).relabel
      ((LabShape.Rearr.comm .perm (.prod (T.liftShape ρ f) (T.liftShape ρ g))).trans
        (LabShape.Rearr.congr (LabShape.Rearr.comm (T.liftShape ρ f) (T.liftShape ρ g)) (LabShape.Rearr.refl .perm)))
      ((legCalculus R laws CL (TwGens CL A act)).mul hX hR)
  | ρ, _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g, m => by
    have hU : T.word u (leftLift T.σ (u ++ u') ρ) ++ T.word u' (leftLift T.σ u' ρ) =
        T.word (u ++ u') (leftLift T.σ (u ++ u') ρ) := by
      rw [T.word_append, wordPerm_mul_leftLift_append]
    have hV : T.word v (leftLift T.σ v (leftLift T.σ v' ρ)) ++ T.word v' (leftLift T.σ v' ρ) =
        T.word (v ++ v') (leftLift T.σ (v ++ v') ρ) := by
      rw [T.word_append, wordPerm_mul_leftLift_append, leftLift_append]
    have hf := holds_typedTerm A act mat readers hreaders hmat hret (leftLift T.σ v' ρ) f (fun j => m (1 + j))
    have hg := holds_typedTerm A act mat readers hreaders hmat hret ρ g (fun j => m (1 + Expr.arity f + j))
    have hr := holds_retype R laws CL (TwGens CL A act) T hret u (leftLift T.σ (u ++ u') ρ)
      (leftLift T.σ u (leftLift T.σ v' ρ))
    have hc := (legCalculus R laws CL (TwGens CL A act)).holds_compNode
      (sW := .word (T.word v (leftLift T.σ v (leftLift T.σ v' ρ))))
      (sV := .word (T.word u (leftLift T.σ u (leftLift T.σ v' ρ))))
      (sY := .word (T.word u (leftLift T.σ (u ++ u') ρ))) (R.regAlgebra laws)
      (legCalculus_base R laws CL RecordBase.unit) hf hr
    have hX := (legCalculus R laws CL (TwGens CL A act)).holds_tensorNode
      (sY := .word (T.word u (leftLift T.σ (u ++ u') ρ))) (sY' := .word (T.word u' (leftLift T.σ u' ρ)))
      (sV := .word (T.word v (leftLift T.σ v (leftLift T.σ v' ρ)))) (wV' := T.word v' (leftLift T.σ v' ρ))
      (R.regAlgebra laws) (legCalculus_base R laws CL RecordBase.unit) (legCalculus_base R laws CL RecordBase.mul)
      (wordPassage (R.refPassage laws) (T.word u (leftLift T.σ (u ++ u') ρ)))
      (legCalculus_base R laws CL (RecordBase.passage (T.word u (leftLift T.σ (u ++ u') ρ))))
      (legCalculus_base R laws CL (RecordBase.passageInv (T.word u (leftLift T.σ (u ++ u') ρ)))) hc hg
    have hS := (legCalculus R laws CL (TwGens CL A act)).mul_const
      ((legCalculus R laws CL (TwGens CL A act)).const_mul
        (legCalculus_base R laws CL (RecordBase.appendRows (T.word v (leftLift T.σ v (leftLift T.σ v' ρ)))
          (T.word v' (leftLift T.σ v' ρ)))) hX)
      (legCalculus_base R laws CL (RecordBase.appendCols (T.word u (leftLift T.σ (u ++ u') ρ))
        (T.word u' (leftLift T.σ u' ρ))))
    rw [← funext fun ℓ => submatrix_eq_mul _ _ _] at hS
    have hC := holds_castWords R laws CL (TwGens CL A act) hS hU hV
    have hR := (legCalculus R laws CL (TwGens CL A act)).kron_one (w := T.word (u ++ u') (leftLift T.σ (u ++ u') ρ))
      (holds_twResolution R laws CL A act (m 0) (nodeTwist T.σ (u ++ u') (v ++ v') ρ))
    rw [T.typedTerm_tensor laws A act mat readers hreaders ρ f g m hU hV]
    exact (legCalculus R laws CL (TwGens CL A act)).relabel
      ((LabShape.Rearr.comm .perm (.prod (T.liftShape (leftLift T.σ v' ρ) f) (T.liftShape ρ g))).trans
        (LabShape.Rearr.congr
          (LabShape.Rearr.congr (LabShape.Rearr.unitR (T.liftShape (leftLift T.σ v' ρ) f)).symm
            (LabShape.Rearr.refl (T.liftShape ρ g)))
          (LabShape.Rearr.refl .perm)))
      ((legCalculus R laws CL (TwGens CL A act)).mul hC hR)

end TypedCalculus

/-! ## The labels at the lifts on blocks of code legs -/

namespace LiftedLetters

variable (T : LiftedLetters R n H) {laws : R.Laws} {q d : ℕ} (CL : RecordCodeLegs R laws q) (code : R.Perms ↪ Fin d)
  (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) (hr : ∀ a, readers a ≤ d)

/-- The code legs of the labels at the lifts are as many as the legs of their kinds. -/
theorem legWidth_liftShape : ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v),
    CL.legWidth (T.liftShape ρ e) = ((T.liftKinds ρ e).map CL.legWidth).sum
  | _, _, _, .coupon _ => by simp [liftShape, liftKinds]
  | _, _, _, .id _ => by simp [liftShape, liftKinds]
  | _, _, _, .read _ => by simp [liftShape, liftKinds, RecordCodeLegs.legWidth]
  | ρ, _, _, .comp f g => by
    simp only [liftShape, liftKinds, RecordCodeLegs.legWidth, List.map_cons, List.map_append, List.sum_cons,
      List.sum_append, legWidth_liftShape ρ f, legWidth_liftShape ρ g]
  | ρ, _, _, .tensor (v' := v') f g => by
    simp only [liftShape, liftKinds, RecordCodeLegs.legWidth, List.map_cons, List.map_append, List.sum_cons,
      List.sum_append, legWidth_liftShape (leftLift T.σ v' ρ) f, legWidth_liftShape ρ g]

include hreaders in
/-- Every code of a label at the lifts is a code of its kind: a reader slot of an untyped letter is a reader slot of
the typed letter at its lift. -/
theorem atomBlock_isSome_lift : ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e),
    ∀ p ∈ (T.liftKinds ρ e).zip (Expr.encode code hr e ℓ), (CL.atomBlock code p.1 p.2).isSome
  | _, _, _, .coupon _, g => by
    simp only [liftKinds, Expr.encode, List.zip_cons_cons, List.zip_nil_right, List.mem_singleton]
    rintro _ rfl
    simp only [RecordCodeLegs.atomBlock, Expr.decodePerm_code]
    rfl
  | _, _, _, .id _, g => by
    simp only [liftKinds, Expr.encode, List.zip_cons_cons, List.zip_nil_right, List.mem_singleton]
    rintro _ rfl
    simp only [RecordCodeLegs.atomBlock, Expr.decodePerm_code]
    rfl
  | ρ, _, _, .read a, ℓ => by
    simp only [liftKinds, Expr.encode, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
      or_false]
    rintro _ (rfl | rfl)
    · simp only [RecordCodeLegs.atomBlock, Expr.decodePerm_code]
      rfl
    · simp only [RecordCodeLegs.atomBlock]
      split
      · rfl
      · rename_i h
        exact absurd (by rw [hreaders]; simp [Expr.readerLetter]) h
  | ρ, _, _, .comp f g, ℓ => by
    intro p hp
    simp only [liftKinds, Expr.encode, List.zip_cons_cons, List.mem_cons] at hp
    rw [List.zip_append (by rw [length_liftKinds, Expr.length_encode])] at hp
    rcases hp with rfl | hp
    · simp only [RecordCodeLegs.atomBlock, Expr.decodePerm_code]
      rfl
    · rcases List.mem_append.mp hp with hp | hp
      · exact atomBlock_isSome_lift ρ f ℓ.2.1 p hp
      · exact atomBlock_isSome_lift ρ g ℓ.2.2 p hp
  | ρ, _, _, .tensor (v' := v') f g, ℓ => by
    intro p hp
    simp only [liftKinds, Expr.encode, List.zip_cons_cons, List.mem_cons] at hp
    rw [List.zip_append (by rw [length_liftKinds, Expr.length_encode])] at hp
    rcases hp with rfl | hp
    · simp only [RecordCodeLegs.atomBlock, Expr.decodePerm_code]
      rfl
    · rcases List.mem_append.mp hp with hp | hp
      · exact atomBlock_isSome_lift (leftLift T.σ v' ρ) f ℓ.2.1 p hp
      · exact atomBlock_isSome_lift ρ g ℓ.2.2 p hp

/-- **The code legs of the labels at the lifts, listed**: the legs of each code, in the order of the codes, a reader
slot on the legs of the reader of the typed letter at its lift. -/
theorem ofFn_legCode_lift : ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e),
    List.ofFn (CL.legCode (T.liftShape ρ e) ((T.liftLabelsEquiv readers hreaders ρ e).symm ℓ)) =
      ((T.liftKinds ρ e).zipWith (CL.atomLegs code) (Expr.encode code hr e ℓ)).flatten
  | _, _, _, .coupon _, g => by
    simp [liftKinds, Expr.encode, liftShape, liftLabelsEquiv, RecordCodeLegs.legCode, RecordCodeLegs.atomLegs,
      RecordCodeLegs.atomBlock, Expr.decodePerm_code]
    rfl
  | _, _, _, .id _, g => by
    simp [liftKinds, Expr.encode, liftShape, liftLabelsEquiv, RecordCodeLegs.legCode, RecordCodeLegs.atomLegs,
      RecordCodeLegs.atomBlock, Expr.decodePerm_code]
    rfl
  | ρ, _, _, .read a, ℓ => by
    have h : (Expr.readerLetter hr ℓ.2).val < R.readerCount (T.lo (leftLift T.σ [a] ρ) a) := by
      rw [hreaders]
      simp [Expr.readerLetter]
    have hb : CL.atomLegs code (.reader (T.lo (leftLift T.σ [a] ρ) a)) (Expr.readerLetter hr ℓ.2) =
        List.ofFn (CL.rdBlock (T.lo (leftLift T.σ [a] ρ) a) ⟨_, h⟩) :=
      CL.atomLegs_of_eq code (by simp [RecordCodeLegs.atomBlock, h])
    have hp : CL.atomLegs code .perm (code ℓ.1) = List.ofFn (CL.resBlock ℓ.1) :=
      CL.atomLegs_of_eq code (by simp only [RecordCodeLegs.atomBlock, Expr.decodePerm_code]; rfl)
    change List.ofFn (Fin.append (CL.resBlock ℓ.1)
        (CL.rdBlock (T.lo (leftLift T.σ [a] ρ) a) (finCongr (hreaders (leftLift T.σ [a] ρ) a).symm ℓ.2))) =
      [CL.atomLegs code .perm (code ℓ.1),
        CL.atomLegs code (.reader (T.lo (leftLift T.σ [a] ρ) a)) (Expr.readerLetter hr ℓ.2)].flatten
    rw [hb, hp, List.ofFn_fin_append]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
    rfl
  | ρ, _, _, .comp f g, ℓ => by
    have hf := ofFn_legCode_lift ρ f ℓ.2.1
    have hg := ofFn_legCode_lift ρ g ℓ.2.2
    simp only [liftKinds, Expr.encode, List.zipWith_cons_cons, List.flatten_cons]
    rw [List.zipWith_append (by rw [length_liftKinds, Expr.length_encode]), List.flatten_append, ← hf, ← hg]
    change List.ofFn (Fin.append (CL.resBlock ℓ.1) (Fin.append _ _)) = _
    rw [List.ofFn_fin_append, List.ofFn_fin_append]
    simp [RecordCodeLegs.atomLegs, RecordCodeLegs.atomBlock, Expr.decodePerm_code]
    rfl
  | ρ, _, _, .tensor (v' := v') f g, ℓ => by
    have hf := ofFn_legCode_lift (leftLift T.σ v' ρ) f ℓ.2.1
    have hg := ofFn_legCode_lift ρ g ℓ.2.2
    simp only [liftKinds, Expr.encode, List.zipWith_cons_cons, List.flatten_cons]
    rw [List.zipWith_append (by rw [length_liftKinds, Expr.length_encode]), List.flatten_append, ← hf, ← hg]
    change List.ofFn (Fin.append (CL.resBlock ℓ.1) (Fin.append _ _)) = _
    rw [List.ofFn_fin_append, List.ofFn_fin_append]
    simp [RecordCodeLegs.atomLegs, RecordCodeLegs.atomBlock, Expr.decodePerm_code]
    rfl

/-- **The coding of the labels of a closed expression at the lifts** (Section 14): the kinds at the lifts,
a reader slot at the typed letter of its lift; the codes of the untyped labels. -/
def liftCoding (ρ : H) (E : Expr S [] []) :
    CL.LegCoding code (T.liftShape ρ E) (Expr.Labels R.Perms readers E) (Expr.arity E) where
  equiv := T.liftLabelsEquiv readers hreaders ρ E
  kind j := (T.liftKinds ρ E).get (Fin.cast (T.length_liftKinds ρ E).symm j)
  codes := Expr.codeTuple code hr E
  codes_injective := Expr.codeTuple_injective code hr E
  isSome ℓ j := by
    have hlen : j.val < ((T.liftKinds ρ E).zip (Expr.encode code hr E ℓ)).length := by
      simp [length_liftKinds, Expr.length_encode]
    have := T.atomBlock_isSome_lift CL code readers hreaders hr ρ E ℓ _ (List.getElem_mem hlen)
    rw [List.getElem_zip] at this
    exact this
  width_eq := by
    rw [T.legWidth_liftShape CL ρ E, ← List.sum_ofFn]
    congr 1
    apply List.ext_getElem
    · simp [length_liftKinds]
    · intro i h1 h2
      simp
  ofFn_legCode ℓ := by
    rw [T.ofFn_legCode_lift CL code readers hreaders hr ρ E ℓ]
    congr 1
    apply List.ext_getElem
    · simp [length_liftKinds, Expr.length_encode]
    · intro i h1 h2
      simp only [List.getElem_ofFn, List.getElem_zipWith]
      rfl

end LiftedLetters

/-! ## The root values of the lifted terms -/

namespace LiftedLetters

variable (T : LiftedLetters R n H) (laws : R.Laws) {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms}

/-- **The root value of a closed lifted term is central** (Lemma 13.28 and Section 14): the lifted term is
left-linear (`liftTerm_leftLinear`) and right-linear at the unit (`liftTerm_rightLin`: the passages of the letters at
the lifts satisfy the product and unit laws, the twists are multiplicative unitaries, the readers are right-linear). -/
theorem rootValue_liftTerm_central (hA : TwistLaws R A act)
    (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K) (readers : Fin n → ℕ)
    (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) (ρ : H) (E : Expr S [] [])
    (ℓ : Expr.Labels R.Perms readers E) :
    R.IsCentral (R.rootValue (Expr.liftTerm (R.regAlgebra laws) T.dim T.σ (T.passage laws) mat (twistedResolution R A)
      readers (T.liftedReader readers hreaders) ρ E ℓ)) :=
  R.rootValue_central_of_linear laws _
    (R.liftTerm_leftLinear laws T.dim T.σ (T.passage laws) mat A readers (T.liftedReader readers hreaders) ρ E ℓ)
    (R.liftTerm_rightLin laws T.dim T.σ (T.passage laws) (T.passLeft_passage laws) (T.passUnit_passage laws) mat A
      hA.mul_hom hA.mul_adj readers (T.liftedReader readers hreaders) (T.rightLin_liftedReader laws readers hreaders)
      ρ E ℓ)

end LiftedLetters

/-! ## The lifted records in the family of the labelled frame -/

section Membership

open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation

variable (R) (laws : R.Laws) {q d : ℕ} (CL : RecordCodeLegs R laws q) (code : R.Perms ↪ Fin d) (T : LiftedLetters R n H)

/-- **The lifted record with the masked edges reversed lies in the family of the labelled frame** (Section 14;
Lemmas 15.23 and 15.19): when the typed coupons and the retypings of the letters are planar maps, the
block record of the lifted record (root lift `1`, twisted resolutions) at the labels with the masked edges reversed,
each label on the code legs of its kind at its lift, is zero or a member of the scaled family of the labelled frame. -/
theorem liftRecord_mem_twPlanarFamily (hrd : ∀ b, R.readerCount b ≤ d) {A : H → Matrix R.Reg R.Reg L.K}
    {act : H → R.Perms → R.Perms} (hA : TwistLaws R A act)
    (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K) (readers : Fin n → ℕ)
    (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)
    (hmat : ∀ (k : Fin S.coupons) (ρ : H), (legCalculus R laws CL (TwGens CL A act)).Holds (σ := .unit)
      (s := .word (T.word (S.input k) (leftLift T.σ (S.input k) ρ)))
      (t := .word (T.word (S.output k) (leftLift T.σ (S.output k) ρ)))
      fun _ => (mat k).submatrix (T.wordEquiv (S.output k) (leftLift T.σ (S.output k) ρ))
        (T.wordEquiv (S.input k) (leftLift T.σ (S.input k) ρ)))
    (hret : ∀ (a : Fin n) (l l' : H), (legCalculus R laws CL (TwGens CL A act)).Holds (σ := .unit)
      (s := .word [T.lo l a]) (t := .word [T.lo l' a]) fun _ => T.retype [a] l l')
    (E : Expr S [] []) (m : ℕ → Bool) :
    blockRecord (fun j => CL.legWidth ((T.liftKinds 1 E).get (Fin.cast (T.length_liftKinds 1 E).symm j)))
        (fun j => CL.atomBlock code ((T.liftKinds 1 E).get (Fin.cast (T.length_liftKinds 1 E).symm j)))
        (Expr.tupleRecord code fun ℓ => Expr.readRoot R.comul R.root R.reading
          (Expr.liftTerm (R.regAlgebra laws) T.dim T.σ (T.passage laws) mat (twistedResolution R A) readers
            (T.liftedReader readers hreaders) 1 E (Expr.twInvAt T.σ act 1 E m ℓ))) = 0 ∨
      blockRecord (fun j => CL.legWidth ((T.liftKinds 1 E).get (Fin.cast (T.length_liftKinds 1 E).symm j)))
          (fun j => CL.atomBlock code ((T.liftKinds 1 E).get (Fin.cast (T.length_liftKinds 1 E).symm j)))
          (Expr.tupleRecord code fun ℓ => Expr.readRoot R.comul R.root R.reading
            (Expr.liftTerm (R.regAlgebra laws) T.dim T.σ (T.passage laws) mat (twistedResolution R A) readers
              (T.liftedReader readers hreaders) 1 E (Expr.twInvAt T.σ act 1 E m ℓ))) ∈
        (twPlanarFamily CL A act).scaled.functions
          (∑ j, CL.legWidth ((T.liftKinds 1 E).get (Fin.cast (T.length_liftKinds 1 E).symm j))) := by
  have hr : ∀ a, readers a ≤ d := fun a => hreaders 1 a ▸ hrd (T.lo 1 a)
  obtain ⟨f, reading⟩ := (T.liftCoding CL code readers hreaders hr 1 E).rootReading
    (T.typedTerm laws A act mat readers hreaders 1 E m)
    (holds_typedTerm R laws CL T A act mat readers hreaders hmat hret 1 E m) fun x => by
      have h := T.rootValue_liftTerm_central laws hA mat readers hreaders 1 E
        (Expr.twInvAt T.σ act 1 E m (T.liftLabelsEquiv readers hreaders 1 E x))
      exact h
  have key := TermGadgets.RootReading.eq_blockRecord (fun j => CL.atomBlock_injective code _) reading
  have key' : f = blockRecord (fun j => CL.legWidth ((T.liftCoding CL code readers hreaders hr 1 E).kind j))
      (fun j => CL.atomBlock code ((T.liftCoding CL code readers hreaders hr 1 E).kind j))
      (Expr.tupleRecord code fun ℓ => Expr.readRoot R.comul R.root R.reading
        (Expr.liftTerm (R.regAlgebra laws) T.dim T.σ (T.passage laws) mat (twistedResolution R A) readers
          (T.liftedReader readers hreaders) 1 E (Expr.twInvAt T.σ act 1 E m ℓ))) := by
    rw [key]
    congr 1
    funext z
    rw [Expr.tupleRecord_eq_sum code hr]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    change Expr.readRoot (dim := R.letterDim) R.comul R.root R.reading ((Expr.liftTerm (R.regAlgebra laws) T.dim T.σ
      (T.passage laws) mat (twistedResolution R A) readers (T.liftedReader readers hreaders) 1 E
        (Expr.twInvAt T.σ act 1 E m
          (T.liftLabelsEquiv readers hreaders 1 E ((T.liftLabelsEquiv readers hreaders 1 E).symm ℓ)))).submatrix
          (renumRow (T.wordEquiv [] (leftLift T.σ [] 1))) (renumCol (T.wordEquiv [] (leftLift T.σ [] 1)))) = _
    rw [Equiv.apply_symm_apply]
    rfl
  rcases reading.member with h0 | hmem
  · left
    rw [key'] at h0
    exact h0
  · right
    rw [key'] at hmem
    exact hmem

end Membership

end SymPlGH.Evaluation.Odd.Record
