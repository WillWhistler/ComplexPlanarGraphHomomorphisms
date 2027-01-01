module

public import SymPlGH.Evaluation.Odd.Record.Member.MemberRootTwist
public import SymPlGH.Evaluation.Odd.Record.Loop
public import SymPlGH.Evaluation.Odd.Record.ChainGrow

@[expose] public section

attribute [local simp] Function.swap

/-!
# Tensor products of terms, realized with no leg

Lemma 13.25 (the tensor rule: `(X_f ⊗ I)(c_u^{-1}(I_u ⊗ X_g)c_u)`).

At a placement of the member frame with an opening `ι` (`LinePlacement.Realized`): the right extension `X ⊗ I` of a
realized map is realized by the map beside the identity of the word (`LinePlacement.realized_extendRight`), the loop
`c_u^{-1}(I_u ⊗ Z)c_u` of a realized map by the realized passages through `u` and the map beside the identity of `u`
(`LinePlacement.realized_loopMap`), and a map read on the coordinates of the joined words `u ++ u'` by splitting and
joining the words (`LinePlacement.realized_reindexAppend`). At the placement of a code family these are instances,
with the passages of the codes.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Decision.Spaces
  SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Fine SymPlGH.CopyPartition
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace LinePlacement

variable {L : ExactFieldPresentation} {D : RecordDatum L} {P : Type} [Fintype P] [DecidableEq P]
  {sortP : P → D.sorts} {T : Type} [Fintype T] [DecidableEq T] {qP : ℕ} {Pr : Presentation qP qP}
  {Rp : ResiduePalette Pr} (Lp : LinePlacement D sortP T (Rp := Rp)) (ι : Matrix T D.Reg ℂ)

/-- **The right extension of a realized map is realized.** -/
theorem realized_extendRight {y v w : List (Fin D.letters)}
    (X : Matrix (D.Reg × WordIdx D.letterDim v) (D.Reg × WordIdx D.letterDim y) L.K)
    (hX : Lp.Realized ι (.prod .ref (.word y)) (.prod .ref (.word v)) (X.map L.complexEmbedding)) :
    Lp.Realized ι (.prod .ref (.prod (.word y) (.word w))) (.prod .ref (.prod (.word v) (.word w)))
      ((D.extendRight X (WordIdx D.letterDim w)).map L.complexEmbedding) := by
  have c := ((Lp.realized_assoc_symm ι .ref (.word y) (.word w)).comp Lp ι
    (hX.kron Lp ι (Realized.one Lp ι (.word w)))).comp Lp ι
    (Lp.realized_assoc ι .ref (.word v) (.word w))
  refine c.congr Lp ι ?_
  ext ⟨r, a, b⟩ ⟨r', a', b'⟩
  rw [submatrixOne_mul_apply]
  simp only [Equiv.prodAssoc_symm_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.submatrix_apply, id,
    Matrix.one_apply, Fintype.sum_prod_type, Equiv.prodAssoc_apply, Prod.mk.injEq, Matrix.map_apply,
    RecordDatum.extendRight, Matrix.of_apply, map_mul, apply_ite L.complexEmbedding, map_one, map_zero]
  rw [Fintype.sum_eq_single r' (fun x hx => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
      simp [hx]),
    Fintype.sum_eq_single a' (fun x hx => Finset.sum_eq_zero fun _ _ => by simp [hx]),
    Fintype.sum_eq_single b' (fun x hx => by simp [hx])]
  simp

variable (laws : D.Laws)

/-- **The passage of the reference through the first word is realized**, when the passage through the word is. -/
theorem realized_passFirst {u : List (Fin D.letters)}
    (hcu : Lp.Realized ι (.prod .ref (.word u)) (.prod (.word u) .ref)
      ((wordPassage (D.refPassage laws) u).c.map L.complexEmbedding)) (w : List (Fin D.letters)) :
    Lp.Realized ι (.prod .ref (.prod (.word u) (.word w))) (.prod (.word u) (.prod .ref (.word w)))
      ((passFirst (wordPassage (D.refPassage laws) u) (WordIdx D.letterDim w)).map L.complexEmbedding) := by
  have c := ((Lp.realized_assoc_symm ι .ref (.word u) (.word w)).comp Lp ι
    (hcu.kron Lp ι (Realized.one Lp ι (.word w)))).comp Lp ι
    (Lp.realized_assoc ι (.word u) .ref (.word w))
  refine c.congr Lp ι ?_
  ext ⟨y, r, b⟩ ⟨r', y', b'⟩
  rw [submatrixOne_mul_apply]
  simp only [Equiv.prodAssoc_symm_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.submatrix_apply, id,
    Matrix.one_apply, Fintype.sum_prod_type, Equiv.prodAssoc_apply, Prod.mk.injEq, Matrix.map_apply,
    passFirst, Matrix.of_apply, map_mul, apply_ite L.complexEmbedding, map_one, map_zero]
  rw [Fintype.sum_eq_single r' (fun x hx => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
      simp [hx]),
    Fintype.sum_eq_single y' (fun x hx => Finset.sum_eq_zero fun _ _ => by simp [hx]),
    Fintype.sum_eq_single b' (fun x hx => by simp [hx])]
  simp

/-- **The inverse passage of the reference through the first word is realized**, when the inverse passage through
the word is. -/
theorem realized_passFirstInv {u : List (Fin D.letters)}
    (hcu : Lp.Realized ι (.prod (.word u) .ref) (.prod .ref (.word u))
      ((wordPassage (D.refPassage laws) u).cinv.map L.complexEmbedding)) (w : List (Fin D.letters)) :
    Lp.Realized ι (.prod (.word u) (.prod .ref (.word w))) (.prod .ref (.prod (.word u) (.word w)))
      ((passFirstInv (wordPassage (D.refPassage laws) u) (WordIdx D.letterDim w)).map L.complexEmbedding) := by
  have c := ((Lp.realized_assoc_symm ι (.word u) .ref (.word w)).comp Lp ι
    (hcu.kron Lp ι (Realized.one Lp ι (.word w)))).comp Lp ι
    (Lp.realized_assoc ι .ref (.word u) (.word w))
  refine c.congr Lp ι ?_
  ext ⟨r, y, b⟩ ⟨y', r', b'⟩
  rw [submatrixOne_mul_apply]
  simp only [Equiv.prodAssoc_symm_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.submatrix_apply, id,
    Matrix.one_apply, Fintype.sum_prod_type, Equiv.prodAssoc_apply, Prod.mk.injEq, Matrix.map_apply,
    passFirstInv, Matrix.of_apply, map_mul, apply_ite L.complexEmbedding, map_one, map_zero]
  rw [Fintype.sum_eq_single y' (fun x hx => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
      simp [hx]),
    Fintype.sum_eq_single r' (fun x hx => Finset.sum_eq_zero fun _ _ => by simp [hx]),
    Fintype.sum_eq_single b' (fun x hx => by simp [hx])]
  simp

/-- **A realized map beside the identity of a word on its left is realized.** -/
theorem realized_onSecond {u w w' : List (Fin D.letters)}
    (Z : Matrix (D.Reg × WordIdx D.letterDim w') (D.Reg × WordIdx D.letterDim w) L.K)
    (hZ : Lp.Realized ι (.prod .ref (.word w)) (.prod .ref (.word w')) (Z.map L.complexEmbedding)) :
    Lp.Realized ι (.prod (.word u) (.prod .ref (.word w))) (.prod (.word u) (.prod .ref (.word w')))
      ((onSecond (WordIdx D.letterDim u) Z).map L.complexEmbedding) := by
  refine ((Realized.one Lp ι (.word u)).kron Lp ι hZ).congr Lp ι ?_
  ext ⟨y, p⟩ ⟨y', q⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.map_apply, onSecond, Matrix.of_apply,
    apply_ite L.complexEmbedding, map_zero]
  split_ifs <;> simp

/-- **The loop `c_u^{-1}(I_u ⊗ Z)c_u` of a realized map is realized**, when the passage through `u` and its inverse
are. -/
theorem realized_loopMap {u w w' : List (Fin D.letters)}
    (hcu : Lp.Realized ι (.prod .ref (.word u)) (.prod (.word u) .ref)
      ((wordPassage (D.refPassage laws) u).c.map L.complexEmbedding))
    (hcuInv : Lp.Realized ι (.prod (.word u) .ref) (.prod .ref (.word u))
      ((wordPassage (D.refPassage laws) u).cinv.map L.complexEmbedding))
    (Z : Matrix (D.Reg × WordIdx D.letterDim w') (D.Reg × WordIdx D.letterDim w) L.K)
    (hZ : Lp.Realized ι (.prod .ref (.word w)) (.prod .ref (.word w')) (Z.map L.complexEmbedding)) :
    Lp.Realized ι (.prod .ref (.prod (.word u) (.word w))) (.prod .ref (.prod (.word u) (.word w')))
      ((D.loopMap (wordPassage (D.refPassage laws) u) Z).map L.complexEmbedding) := by
  refine (((Lp.realized_passFirst ι laws hcu w).comp Lp ι
    (Lp.realized_onSecond ι (u := u) Z hZ)).comp Lp ι
    (Lp.realized_passFirstInv ι laws hcuInv w')).congr Lp ι ?_
  rw [RecordDatum.loopMap, Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc]

variable {ι} in
/-- **A realized map on split words is realized on the joined words.** -/
theorem realized_reindexAppend (hι : ιᴴ * ι = 1) (adj : Rp.AdjointClosed) {u u' v v' : List (Fin D.letters)}
    (Tm : Matrix (D.Reg × (WordIdx D.letterDim v × WordIdx D.letterDim v'))
      (D.Reg × (WordIdx D.letterDim u × WordIdx D.letterDim u')) ℂ)
    (hT : Lp.Realized ι (.prod .ref (.prod (.word u) (.word u'))) (.prod .ref (.prod (.word v) (.word v'))) Tm) :
    Lp.Realized ι (.prod .ref (.word (u ++ u'))) (.prod .ref (.word (v ++ v')))
      (Tm.submatrix (Equiv.prodCongr (Equiv.refl _) (appendEquiv D.letterDim v v'))
        (Equiv.prodCongr (Equiv.refl _) (appendEquiv D.letterDim u u'))) := by
  refine ((((Realized.one Lp ι .ref).kron Lp ι (Lp.realized_append ι u u')).comp Lp ι hT).comp
    Lp ι ((Realized.one Lp ι .ref).kron Lp ι (Lp.realized_append_symm hι adj v v'))).congr Lp ι ?_
  have k1 : ∀ {A X Y : Type} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X] (e : Y ≃ X),
      (1 : Matrix A A ℂ) ⊗ₖ (1 : Matrix X X ℂ).submatrix e id =
        (1 : Matrix (A × X) (A × X) ℂ).submatrix (Equiv.prodCongr (Equiv.refl A) e) id := by
    intro A X Y _ _ _ _ e
    ext ⟨a, y⟩ ⟨a', x⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.submatrix_apply, id, Matrix.one_apply, Equiv.prodCongr_apply,
      Prod.map, Equiv.refl_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  have k2 : ∀ {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] (N : Matrix Z Y ℂ) (e : Y ≃ X),
      N * (1 : Matrix X X ℂ).submatrix e id = N.submatrix id e.symm := by
    intro X Y Z _ _ _ N e
    ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id, Matrix.one_apply, mul_ite, mul_one, mul_zero]
    rw [Fintype.sum_eq_single (e.symm j) (fun k hk => by
      rw [ite_eq_right_iff]; intro h; exact absurd (by rw [← h, Equiv.symm_apply_apply]) hk)]
    simp
  have k3 : ∀ {X Y Z : Type} [Fintype X] [DecidableEq X] (N : Matrix X Z ℂ) (e : Y → X),
      (1 : Matrix X X ℂ).submatrix e id * N = N.submatrix e id := by
    intro X Y Z _ _ N e
    ext i j
    exact submatrixOne_mul_apply e N i j
  rw [k1, k1, k2, k3]
  ext ⟨r, x⟩ ⟨r', x'⟩
  rfl

end LinePlacement

/-! ## At the placement of a code family -/

variable {L : ExactFieldPresentation} {D : RecordDatum L} {F : CodeFamily D.sorts} {n : ℕ}
  (sort : Fin (n + 2) → D.sorts) {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr}
  (S : SlotPlacementData D F (Rp := Rp)) (R : F.SlotResolution sort D.rdim) (laws : D.Laws)

namespace SlotPlacementData

/-- **The right extension of a realized map is realized.** -/
theorem realized_extendRight {y v w : List (Fin D.letters)}
    (X : Matrix (D.Reg × WordIdx D.letterDim v) (D.Reg × WordIdx D.letterDim y) L.K)
    (hX : S.Realized sort R (.prod .ref (.word y)) (.prod .ref (.word v)) (X.map L.complexEmbedding)) :
    S.Realized sort R (.prod .ref (.prod (.word y) (.word w))) (.prod .ref (.prod (.word v) (.word w)))
      ((D.extendRight X (WordIdx D.letterDim w)).map L.complexEmbedding) :=
  (S.toLine sort).realized_extendRight R.ι X hX

variable (P : ∀ a : Fin D.letters, F.Carrier (Fin (D.letterDim a)))
  (hP : ∀ a s, (P a).pass s ∈ Rp.currentCodeMapBank
    (Fin.append (shores (S.codeWord s)) (shores (S.letterWord a)))
    (Fin.append (shores (S.letterWord a)) (shores (S.codeWord s)))
    (Fin.append (currents (S.codeWord s)) (currents (S.letterWord a)))
    (Fin.append (currents (S.letterWord a)) (currents (S.codeWord s)))
    (orderedProductChart (S.codeChart s) (S.letterChart a)) (orderedProductChart (S.letterChart a) (S.codeChart s)))
  (hpass : ∀ (w : List (Fin D.letters)) y'' r r' y,
    L.complexEmbedding ((wordPassage (D.refPassage laws) w).c (y'', r) (r', y)) =
      F.compPass (wordCarrier D F P w) sort R.ι (y'', r) (r', y))
  (adj : Rp.AdjointClosed)

include hP hpass in
/-- **The passage of the reference through the first word is realized.** -/
theorem realized_passFirst (u w : List (Fin D.letters)) :
    S.Realized sort R (.prod .ref (.prod (.word u) (.word w))) (.prod (.word u) (.prod .ref (.word w)))
      ((passFirst (wordPassage (D.refPassage laws) u) (WordIdx D.letterDim w)).map L.complexEmbedding) :=
  (S.toLine sort).realized_passFirst R.ι laws (S.realized_passage sort R P hP laws hpass u) w

include hP hpass adj in
/-- **The inverse passage of the reference through the first word is realized.** -/
theorem realized_passFirstInv (u w : List (Fin D.letters)) :
    S.Realized sort R (.prod (.word u) (.prod .ref (.word w))) (.prod .ref (.prod (.word u) (.word w)))
      ((passFirstInv (wordPassage (D.refPassage laws) u) (WordIdx D.letterDim w)).map L.complexEmbedding) :=
  (S.toLine sort).realized_passFirstInv R.ι laws (S.realized_passageInv sort R P hP laws hpass adj u) w

/-- **A realized map beside the identity of a word on its left is realized.** -/
theorem realized_onSecond {u w w' : List (Fin D.letters)}
    (Z : Matrix (D.Reg × WordIdx D.letterDim w') (D.Reg × WordIdx D.letterDim w) L.K)
    (hZ : S.Realized sort R (.prod .ref (.word w)) (.prod .ref (.word w')) (Z.map L.complexEmbedding)) :
    S.Realized sort R (.prod (.word u) (.prod .ref (.word w))) (.prod (.word u) (.prod .ref (.word w')))
      ((onSecond (WordIdx D.letterDim u) Z).map L.complexEmbedding) :=
  (S.toLine sort).realized_onSecond R.ι Z hZ

include hP hpass adj in
/-- **The loop `c_u^{-1}(I_u ⊗ Z)c_u` of a realized map is realized.** -/
theorem realized_loopMap {u w w' : List (Fin D.letters)}
    (Z : Matrix (D.Reg × WordIdx D.letterDim w') (D.Reg × WordIdx D.letterDim w) L.K)
    (hZ : S.Realized sort R (.prod .ref (.word w)) (.prod .ref (.word w')) (Z.map L.complexEmbedding)) :
    S.Realized sort R (.prod .ref (.prod (.word u) (.word w))) (.prod .ref (.prod (.word u) (.word w')))
      ((D.loopMap (wordPassage (D.refPassage laws) u) Z).map L.complexEmbedding) :=
  (S.toLine sort).realized_loopMap R.ι laws (S.realized_passage sort R P hP laws hpass u)
    (S.realized_passageInv sort R P hP laws hpass adj u) Z hZ

include adj in
/-- **A realized map on split words is realized on the joined words.** -/
theorem realized_reindexAppend {u u' v v' : List (Fin D.letters)}
    (T : Matrix (D.Reg × (WordIdx D.letterDim v × WordIdx D.letterDim v'))
      (D.Reg × (WordIdx D.letterDim u × WordIdx D.letterDim u')) ℂ)
    (hT : S.Realized sort R (.prod .ref (.prod (.word u) (.word u'))) (.prod .ref (.prod (.word v) (.word v'))) T) :
    S.Realized sort R (.prod .ref (.word (u ++ u'))) (.prod .ref (.word (v ++ v')))
      (T.submatrix (Equiv.prodCongr (Equiv.refl _) (appendEquiv D.letterDim v v'))
        (Equiv.prodCongr (Equiv.refl _) (appendEquiv D.letterDim u u'))) :=
  (S.toLine sort).realized_reindexAppend R.iso adj T hT

end SlotPlacementData

end SymPlGH.Evaluation.Odd.Record
