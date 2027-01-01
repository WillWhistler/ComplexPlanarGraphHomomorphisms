module

public import SymPlGH.Evaluation.Odd.Record.LiftedLetters
public import SymPlGH.Evaluation.Odd.Record.ProbeBankFull

/-!
# The terms with lifts are diagrams of the typed datum

Theorem 15.22 (the collection of the datum's tensors), Sections 13 and 14, read in the labelled frame of Section 14 in
global coordinates.

An untyped alphabet is carried by a record datum whose letters are typed (`LiftedLetters`, with its typed words,
passages and readers): the untyped letter `a` at the left lift `l` is the datum letter `lo l a`. The coordinates of a
typed word are identified with the diagrams of the datum (`LiftedLetters.eWord`), and the passage through an untyped
word at a lift, being the passage of the datum through the typed word (`wordPassageAt_eq_reindex`), is a diagram of
the datum (`LiftedLetters.realisedAs_wordPassageAt_c`, `_cinv`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Decision.Spaces
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} (R : RecordDatum L)

/-! ## The constructions of the reference tree at any identification of the words -/

namespace RecordDatum

variable {R}
variable {X X' X'' : R.TWord} {W W' W'' : Type} [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W']
  [Fintype W''] [DecidableEq W'']

variable (R) in
/-- The coordinates of `F(Y)` for any identification of the coordinates of the word. -/
abbrev eFW (eu : R.IX X ≃ W) : R.IX (.tensor (.letter none) X) ≃ R.Reg × W := (R.eRef).prodCongr eu

variable (R) in
/-- The coordinates of `E F(Y)` for any identification of the coordinates of the word. -/
abbrev eEW (eu : R.IX X ≃ W) : R.IX (.tensor (.tensor (.letter none) (.letter none)) X) ≃ (R.Reg × R.Reg) × W :=
  ((R.eRef).prodCongr R.eRef).prodCongr eu

namespace GenFamily

variable (GF : R.GenFamily) (ι : R.datumFamily.Embeds GF)

include ι in
/-- **The left factor multiplied in** (`leftExtend`), at any identification of the words, in any family containing
the datum's generators. -/
theorem realisedAs_leftExtendW (laws : R.Laws) {eu : R.IX X ≃ W} {ev : R.IX X' ≃ W'}
    {M : Matrix (R.Reg × W') (R.Reg × W) L.K} (hM : GF.RealisedAs (R.eFW eu) (R.eFW ev) M) :
    GF.RealisedAs (R.eEW eu) (R.eFW ev) (leftExtend (R.regAlgebra laws) M) := by
  have h1 := (((GF.realisedAs_one (.letter none) R.eRef).tensor hM).wordIn
    (Struct.assoc GF (.letter none) (.letter none) X)).wordOut
    (Struct.assoc GF (.letter none) (.letter none) X').symm
  have h1v := h1.ident_via (eX' := R.eEW eu) (eY' := ((R.eRef).prodCongr R.eRef).prodCongr ev)
    (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm (Equiv.ext fun _ => rfl) (Equiv.ext fun _ => rfl)
  have h2 := ((RecordDatum.realisedAs_mul (R := R)).toFamily ι).tensor (GF.realisedAs_one X' ev)
  refine (h1v.comp h2).congr ?_
  ext ⟨i, y⟩ ⟨⟨a, b⟩, x⟩
  simp [leftExtend, regAlgebra, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type]

include ι in
/-- **A map on `E F(Y)` read at the unit** (`atUnit`), at any identification of the words. -/
theorem realisedAs_atUnitW (laws : R.Laws) {eu : R.IX X ≃ W} {ev : R.IX X' ≃ W'}
    {M : Matrix (R.Reg × W') ((R.Reg × R.Reg) × W) L.K} (hM : GF.RealisedAs (R.eEW eu) (R.eFW ev) M) :
    GF.RealisedAs (R.eFW eu) (R.eFW ev) (atUnit (R.regAlgebra laws) M) := by
  rw [atUnit_eq_mul]
  exact (((RecordDatum.realisedAs_insertUnitLeft (R := R) laws).toFamily ι).tensor (GF.realisedAs_one X eu)).comp hM

variable {GF} in
/-- **A resolution inserted on the reference edge** (`resolve`), for any realised resolution. -/
theorem realisedAs_resolveW {eu : R.IX X ≃ W} {ev : R.IX X' ≃ W'}
    {Pi' : Matrix (R.Reg × R.Reg) (R.Reg × R.Reg) L.K}
    (hPi : GF.RealisedAs (X := .tensor (.letter none) (.letter none)) (Y := .tensor (.letter none) (.letter none))
      ((R.eRef).prodCongr R.eRef) ((R.eRef).prodCongr R.eRef) Pi')
    {M : Matrix (R.Reg × W') ((R.Reg × R.Reg) × W) L.K} (hM : GF.RealisedAs (R.eEW eu) (R.eFW ev) M) :
    GF.RealisedAs (R.eEW eu) (R.eFW ev) (Expr.resolve Pi' M) := by
  unfold Expr.resolve
  exact (hPi.tensor (GF.realisedAs_one X eu)).comp hM

include ι in
/-- **The composition rule** (`compNode`), at any identification of the words. -/
theorem realisedAs_compNodeW (laws : R.Laws) {eu : R.IX X ≃ W} {ev : R.IX X' ≃ W'} {ew : R.IX X'' ≃ W''}
    {Z : Matrix (R.Reg × W'') ((R.Reg × R.Reg) × W') L.K} {M : Matrix (R.Reg × W') ((R.Reg × R.Reg) × W) L.K}
    (hZ : GF.RealisedAs (R.eEW ev) (R.eFW ew) Z) (hM : GF.RealisedAs (R.eEW eu) (R.eFW ev) M) :
    GF.RealisedAs (R.eEW eu) (R.eFW ew) (compNode (R.regAlgebra laws) Z M) := by
  have h1 := (((GF.realisedAs_one (.letter none) R.eRef).tensor (GF.realisedAs_atUnitW ι laws hM)).wordIn
    (Struct.assoc GF (.letter none) (.letter none) X)).wordOut
    (Struct.assoc GF (.letter none) (.letter none) X').symm
  have h1v := h1.ident_via (eX' := R.eEW eu) (eY' := R.eEW ev)
    (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm (Equiv.ext fun _ => rfl) (Equiv.ext fun _ => rfl)
  refine (h1v.comp hZ).congr ?_
  ext ⟨i, y⟩ ⟨⟨a, b⟩, x⟩
  simp [compNode, atUnit, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]

variable {GF} in
/-- **The conjugate `c_V⁻¹ (f ⊗ I) c_Y`** of a realised map by realised passages, at any identification of the
words. -/
theorem realisedAs_conjugateW {eu : R.IX X ≃ W} {ev : R.IX X' ≃ W'} {PY : RefPassage R.Reg W L.K}
    {PV : RefPassage R.Reg W' L.K}
    (hY : GF.RealisedAs (X := .tensor (.letter none) X) (Y := .tensor X (.letter none)) (R.eFW eu)
      (eu.prodCongr R.eRef) PY.c)
    (hV : GF.RealisedAs (X := .tensor X' (.letter none)) (Y := .tensor (.letter none) X') (ev.prodCongr R.eRef)
      (R.eFW ev) PV.cinv)
    {f : Matrix W' W L.K} (hf : GF.RealisedAs eu ev f) :
    GF.RealisedAs (R.eFW eu) (R.eFW ev) (conjugate PY PV f) := by
  unfold conjugate
  rw [Matrix.mul_assoc]
  exact (hY.comp (hf.tensor (GF.realisedAs_one (.letter none) R.eRef))).comp hV

include ι in
/-- **The tensor rule at two lifts is a diagram** (Lemma 13.25 in global coordinates): the left word passes
forward by `PF` at its input word `Xb`, is retyped to the word `Xd` of the left arm by the identity, and passes back
by `PB` at `Xd`. -/
theorem realisedAs_tensorConjAtW (laws : R.Laws) {Xb Xd Xu' Xv Xv' : R.TWord} {Wu Wu' Wv Wv' : Type}
    [Fintype Wu] [DecidableEq Wu] [Fintype Wu'] [DecidableEq Wu'] [Fintype Wv] [DecidableEq Wv]
    [Fintype Wv'] [DecidableEq Wv']
    {eb : R.IX Xb ≃ Wu} {ed : R.IX Xd ≃ Wu} {eu' : R.IX Xu' ≃ Wu'} {ev : R.IX Xv ≃ Wv} {ev' : R.IX Xv' ≃ Wv'}
    {PF PB : RefPassage R.Reg Wu L.K}
    (hF : GF.RealisedAs (X := .tensor (.letter none) Xb) (Y := .tensor Xb (.letter none)) (R.eFW eb)
      (eb.prodCongr R.eRef) PF.c)
    (hB : GF.RealisedAs (X := .tensor Xd (.letter none)) (Y := .tensor (.letter none) Xd) (ed.prodCongr R.eRef)
      (R.eFW ed) PB.cinv)
    (hr : GF.RealisedAs eb ed (1 : Matrix Wu Wu L.K))
    {Z : Matrix (R.Reg × Wv) ((R.Reg × R.Reg) × Wu) L.K} {M : Matrix (R.Reg × Wv') ((R.Reg × R.Reg) × Wu') L.K}
    (hZ : GF.RealisedAs (R.eEW ed) (R.eFW ev) Z) (hM : GF.RealisedAs (R.eEW eu') (R.eFW ev') M) :
    GF.RealisedAs (X := .tensor (.letter none) (.tensor Xb Xu')) (Y := .tensor (.letter none) (.tensor Xv Xv'))
      ((R.eRef).prodCongr (eb.prodCongr eu')) ((R.eRef).prodCongr (ev.prodCongr ev'))
      (tensorConjAt (R.regAlgebra laws) PF PB Z M) := by
  have s1 := ((hF.tensor (GF.realisedAs_one Xu' eu')).wordIn
    (Struct.assoc GF (.letter none) Xb Xu').symm).wordOut (Struct.assoc GF Xb (.letter none) Xu')
  have s1v := s1.ident_via (eX' := (R.eRef).prodCongr (eb.prodCongr eu')) (eY' := eb.prodCongr (R.eFW eu'))
    (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) (Equiv.ext fun _ => rfl) (Equiv.ext fun _ => rfl)
  have s2 := (GF.realisedAs_one Xb eb).tensor (GF.realisedAs_atUnitW ι laws hM)
  have sr := hr.tensor (GF.realisedAs_one (.tensor (.letter none) Xv') (R.eFW ev'))
  have s3 := (((hB.comp (GF.realisedAs_atUnitW ι laws hZ)).tensor (GF.realisedAs_one Xv' ev')).wordIn
    (Struct.assoc GF Xd (.letter none) Xv').symm).wordOut (Struct.assoc GF (.letter none) Xv Xv')
  have s3v := s3.ident_via (eX' := ed.prodCongr (R.eFW ev')) (eY' := (R.eRef).prodCongr (ev.prodCongr ev'))
    (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) (Equiv.ext fun _ => rfl) (Equiv.ext fun _ => rfl)
  refine (((s1v.comp s2).comp sr).comp s3v).congr ?_
  rw [Matrix.one_kronecker_one, Matrix.one_mul]
  ext ⟨i, y, y'⟩ ⟨b, x, x'⟩
  simp only [tensorConjAt, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Matrix.of_apply, Equiv.prodAssoc_symm_apply]
  simp only [mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x₂ _ => ?_
  refine Finset.sum_congr rfl fun x₃ _ => Finset.sum_congr rfl fun x₄ _ => Finset.sum_congr rfl fun x₅ _ => ?_
  ring

end GenFamily

/-- **The left factor multiplied in** (`leftExtend`), at any identification of the words. -/
theorem realisedAs_leftExtendW (laws : R.Laws) {eu : R.IX X ≃ W} {ev : R.IX X' ≃ W'}
    {M : Matrix (R.Reg × W') (R.Reg × W) L.K} (hM : R.RealisedAs (R.eFW eu) (R.eFW ev) M) :
    R.RealisedAs (R.eEW eu) (R.eFW ev) (leftExtend (R.regAlgebra laws) M) :=
  GenFamily.realisedAs_leftExtendW R.datumFamily (GenFamily.Embeds.refl _) laws hM

/-- **A map on `E F(Y)` read at the unit** (`atUnit`), at any identification of the words. -/
theorem realisedAs_atUnitW (laws : R.Laws) {eu : R.IX X ≃ W} {ev : R.IX X' ≃ W'}
    {M : Matrix (R.Reg × W') ((R.Reg × R.Reg) × W) L.K} (hM : R.RealisedAs (R.eEW eu) (R.eFW ev) M) :
    R.RealisedAs (R.eFW eu) (R.eFW ev) (atUnit (R.regAlgebra laws) M) :=
  GenFamily.realisedAs_atUnitW R.datumFamily (GenFamily.Embeds.refl _) laws hM

/-- **A resolution inserted on the reference edge** (`resolve`), for any realised resolution. -/
theorem realisedAs_resolveW {eu : R.IX X ≃ W} {ev : R.IX X' ≃ W'}
    {Pi' : Matrix (R.Reg × R.Reg) (R.Reg × R.Reg) L.K}
    (hPi : R.RealisedAs (X := .tensor (.letter none) (.letter none)) (Y := .tensor (.letter none) (.letter none))
      ((R.eRef).prodCongr R.eRef) ((R.eRef).prodCongr R.eRef) Pi')
    {M : Matrix (R.Reg × W') ((R.Reg × R.Reg) × W) L.K} (hM : R.RealisedAs (R.eEW eu) (R.eFW ev) M) :
    R.RealisedAs (R.eEW eu) (R.eFW ev) (Expr.resolve Pi' M) :=
  GenFamily.realisedAs_resolveW (GF := R.datumFamily) hPi hM

/-- **The composition rule** (`compNode`), at any identification of the words. -/
theorem realisedAs_compNodeW (laws : R.Laws) {eu : R.IX X ≃ W} {ev : R.IX X' ≃ W'} {ew : R.IX X'' ≃ W''}
    {Z : Matrix (R.Reg × W'') ((R.Reg × R.Reg) × W') L.K} {M : Matrix (R.Reg × W') ((R.Reg × R.Reg) × W) L.K}
    (hZ : R.RealisedAs (R.eEW ev) (R.eFW ew) Z) (hM : R.RealisedAs (R.eEW eu) (R.eFW ev) M) :
    R.RealisedAs (R.eEW eu) (R.eFW ew) (compNode (R.regAlgebra laws) Z M) :=
  GenFamily.realisedAs_compNodeW R.datumFamily (GenFamily.Embeds.refl _) laws hZ hM

/-- **The conjugate `c_V⁻¹ (f ⊗ I) c_Y`** of a realised map by realised passages, at any identification of the
words. -/
theorem realisedAs_conjugateW {eu : R.IX X ≃ W} {ev : R.IX X' ≃ W'} {PY : RefPassage R.Reg W L.K}
    {PV : RefPassage R.Reg W' L.K}
    (hY : R.RealisedAs (X := .tensor (.letter none) X) (Y := .tensor X (.letter none)) (R.eFW eu)
      (eu.prodCongr R.eRef) PY.c)
    (hV : R.RealisedAs (X := .tensor X' (.letter none)) (Y := .tensor (.letter none) X') (ev.prodCongr R.eRef)
      (R.eFW ev) PV.cinv)
    {f : Matrix W' W L.K} (hf : R.RealisedAs eu ev f) :
    R.RealisedAs (R.eFW eu) (R.eFW ev) (conjugate PY PV f) :=
  GenFamily.realisedAs_conjugateW (GF := R.datumFamily) hY hV hf

/-- **The tensor rule at two lifts is a diagram** (Lemma 13.25 in global coordinates): the left word passes
forward by `PF` at its input word `Xb`, is retyped to the word `Xd` of the left arm by the identity, and passes back
by `PB` at `Xd`. -/
theorem realisedAs_tensorConjAtW (laws : R.Laws) {Xb Xd Xu' Xv Xv' : R.TWord} {Wu Wu' Wv Wv' : Type}
    [Fintype Wu] [DecidableEq Wu] [Fintype Wu'] [DecidableEq Wu'] [Fintype Wv] [DecidableEq Wv]
    [Fintype Wv'] [DecidableEq Wv']
    {eb : R.IX Xb ≃ Wu} {ed : R.IX Xd ≃ Wu} {eu' : R.IX Xu' ≃ Wu'} {ev : R.IX Xv ≃ Wv} {ev' : R.IX Xv' ≃ Wv'}
    {PF PB : RefPassage R.Reg Wu L.K}
    (hF : R.RealisedAs (X := .tensor (.letter none) Xb) (Y := .tensor Xb (.letter none)) (R.eFW eb)
      (eb.prodCongr R.eRef) PF.c)
    (hB : R.RealisedAs (X := .tensor Xd (.letter none)) (Y := .tensor (.letter none) Xd) (ed.prodCongr R.eRef)
      (R.eFW ed) PB.cinv)
    (hr : R.RealisedAs eb ed (1 : Matrix Wu Wu L.K))
    {Z : Matrix (R.Reg × Wv) ((R.Reg × R.Reg) × Wu) L.K} {M : Matrix (R.Reg × Wv') ((R.Reg × R.Reg) × Wu') L.K}
    (hZ : R.RealisedAs (R.eEW ed) (R.eFW ev) Z) (hM : R.RealisedAs (R.eEW eu') (R.eFW ev') M) :
    R.RealisedAs (X := .tensor (.letter none) (.tensor Xb Xu')) (Y := .tensor (.letter none) (.tensor Xv Xv'))
      ((R.eRef).prodCongr (eb.prodCongr eu')) ((R.eRef).prodCongr (ev.prodCongr ev'))
      (tensorConjAt (R.regAlgebra laws) PF PB Z M) :=
  GenFamily.realisedAs_tensorConjAtW R.datumFamily (GenFamily.Embeds.refl _) laws hF hB hr hZ hM

end RecordDatum

namespace LiftedLetters

open RecordDatum

variable {R} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)

/-- The coordinates of a typed word of the datum alphabet as those of the untyped word. -/
def eWord (w : List (Fin n)) (l : H) : R.IX (listWord (T.word w l)) ≃ WordIdx T.dim w :=
  (R.eWord (T.word w l)).trans (T.wordEquiv w l)

/-- The coordinates of `F(Y)` for a typed word. -/
def eF (w : List (Fin n)) (l : H) : R.IX (.tensor (.letter none) (listWord (T.word w l))) ≃ R.Reg × WordIdx T.dim w :=
  (R.eRef).prodCongr (T.eWord w l)

/-- The coordinates of `E F(Y)` for a typed word. -/
def eE (w : List (Fin n)) (l : H) :
    R.IX (.tensor (.tensor (.letter none) (.letter none)) (listWord (T.word w l))) ≃
      (R.Reg × R.Reg) × WordIdx T.dim w :=
  ((R.eRef).prodCongr R.eRef).prodCongr (T.eWord w l)

/-- **The passage through an untyped word at a lift is a diagram of the datum.** -/
theorem realisedAs_wordPassageAt_c (laws : R.Laws) (w : List (Fin n)) (l : H) :
    R.RealisedAs (X := .tensor (.letter none) (listWord (T.word w l)))
      (Y := .tensor (listWord (T.word w l)) (.letter none))
      (T.eF w l) ((T.eWord w l).prodCongr R.eRef) (wordPassageAt T.σ (T.passage laws) w l).c := by
  have h := (RecordDatum.realisedAs_wordPassage_c (R := R) laws (T.word w l)).reindex
    ((T.wordEquiv w l).prodCongr (Equiv.refl R.Reg)) ((Equiv.refl R.Reg).prodCongr (T.wordEquiv w l))
  rw [wordPassageAt_eq_reindex]
  exact h.congr_eq (Equiv.ext fun _ => rfl) (Equiv.ext fun _ => rfl)

/-- **The inverse passage through an untyped word at a lift is a diagram of the datum.** -/
theorem realisedAs_wordPassageAt_cinv (laws : R.Laws) (w : List (Fin n)) (l : H) :
    R.RealisedAs (X := .tensor (listWord (T.word w l)) (.letter none))
      (Y := .tensor (.letter none) (listWord (T.word w l)))
      ((T.eWord w l).prodCongr R.eRef) (T.eF w l) (wordPassageAt T.σ (T.passage laws) w l).cinv := by
  have h := (RecordDatum.realisedAs_wordPassage_cinv (R := R) laws (T.word w l)).reindex
    ((Equiv.refl R.Reg).prodCongr (T.wordEquiv w l)) ((T.wordEquiv w l).prodCongr (Equiv.refl R.Reg))
  rw [wordPassageAt_eq_reindex]
  exact h.congr_eq (Equiv.ext fun _ => rfl) (Equiv.ext fun _ => rfl)

/-- The coordinates of a typed letter as those of its untyped letter. -/
def eLet (l : H) (a : Fin n) : R.IX (.letter (some (T.lo l a))) ≃ Fin (T.dim a) :=
  (R.eLet (T.lo l a)).trans (T.letterEquiv l a)

/-- The coordinates of the typed word at equal lifts are identified along the equality. -/
theorem eWord_cast (w : List (Fin n)) {l l' : H} (h : l = l') (x : R.IX (listWord (T.word w l))) :
    T.eWord w l' (Equiv.cast (congrArg (fun m => R.IX (listWord (T.word w m))) h) x) = T.eWord w l x := by
  subst h
  rfl

/-- **The coordinates of the typed word of a concatenation as those of the two typed words side by side**, the
second at the lift after the first. -/
def splitEquiv : ∀ (u u' : List (Fin n)) (l l' : H), l' = wordPerm T.σ u * l →
    R.IX (listWord (T.word (u ++ u') l)) ≃ R.IX (.tensor (listWord (T.word u l)) (listWord (T.word u' l')))
  | [], u', l, l', hl =>
      (Equiv.cast (congrArg (fun m => R.IX (listWord (T.word u' m))) (by simpa using hl.symm))).trans
        (Equiv.uniqueProd (R.IX (listWord (T.word u' l'))) Unit).symm
  | a :: u, u', l, l', hl =>
      ((Equiv.refl (R.IX (.letter (some (T.lo l a))))).prodCongr
        (splitEquiv u u' (T.σ a * l) l' (by rw [hl, wordPerm_cons, mul_assoc]))).trans
        (Equiv.prodAssoc _ _ _).symm

/-- **The splitting is compatible with the coordinates of the untyped words**: it is the splitting of the
untyped concatenation. -/
theorem splitEquiv_compat : ∀ (u u' : List (Fin n)) (l l' : H) (hl : l' = wordPerm T.σ u * l)
    (x : R.IX (listWord (T.word (u ++ u') l))),
    ((T.eWord u l).prodCongr (T.eWord u' l')) (T.splitEquiv u u' l l' hl x) =
      appendEquiv T.dim u u' (T.eWord (u ++ u') l x)
  | [], u', l, l', hl, x => by
      have h : l = l' := by simpa using hl.symm
      change ((), T.eWord u' l' (Equiv.cast (congrArg (fun m => R.IX (listWord (T.word u' m))) h) x)) =
        ((), T.eWord u' l x)
      rw [T.eWord_cast u' h x]
  | a :: u, u', l, l', hl, ⟨xa, x⟩ => by
      have ih := splitEquiv_compat u u' (T.σ a * l) l' (by rw [hl, wordPerm_cons, mul_assoc]) x
      change ((T.letterEquiv l a xa, T.eWord u (T.σ a * l) (T.splitEquiv u u' (T.σ a * l) l' _ x).1),
          T.eWord u' l' (T.splitEquiv u u' (T.σ a * l) l' _ x).2) =
        appendEquiv T.dim (a :: u) u' (T.letterEquiv l a xa, T.eWord (u ++ u') (T.σ a * l) x)
      rw [appendEquiv_cons_apply, ← ih]
      rfl

variable {S : CouponSignature n} {G : Type}

/-- **The lifted probe map in the coordinates of the typed words** (Section 14): the value at the unit of a lifted term,
read on the typed input and output words at their left lifts. -/
def typedProbe (laws : R.Laws) (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
    (Pi : H → G → Matrix (R.Reg × R.Reg) (R.Reg × R.Reg) L.K) (readers : Fin n → ℕ)
    (Θ : H → ∀ a, Fin (readers a) → Matrix (R.Reg × WordIdx T.dim [a]) (R.Reg × WordIdx T.dim [a]) L.K)
    (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels G readers e) :
    Matrix (R.Reg × WordIdx R.letterDim (T.word v (leftLift T.σ v ρ)))
      (R.Reg × WordIdx R.letterDim (T.word u (leftLift T.σ u ρ))) L.K :=
  (atUnit (R.regAlgebra laws)
      (Expr.liftTerm (R.regAlgebra laws) T.dim T.σ (T.passage laws) mat Pi readers Θ ρ e ℓ)).submatrix
    (Prod.map id (T.wordEquiv v (leftLift T.σ v ρ))) (Prod.map id (T.wordEquiv u (leftLift T.σ u ρ)))

end LiftedLetters

namespace RecordDatum.GenFamily

open LiftedLetters

variable {R} {n : ℕ} {H : Type} [Group H] (GF : R.GenFamily) (ι : R.datumFamily.Embeds GF) (T : LiftedLetters R n H)

/-- **Retyping a word is a diagram** when retyping its letters is: the identity between the two typed letters of
an untyped letter (physically the identity of the letter) gives the identity between the two typed words. -/
theorem realisedAs_retype
    (hr : ∀ (a : Fin n) (l l' : H),
      GF.RealisedAs (T.eLet l a) (T.eLet l' a) (1 : Matrix (Fin (T.dim a)) (Fin (T.dim a)) L.K)) :
    ∀ (w : List (Fin n)) (l l' : H),
      GF.RealisedAs (T.eWord w l) (T.eWord w l') (1 : Matrix (WordIdx T.dim w) (WordIdx T.dim w) L.K)
  | [], l, _ => GF.realisedAs_one .empty (T.eWord [] l)
  | a :: w, l, l' => by
      have h := (hr a l l').tensor (realisedAs_retype hr w (T.σ a * l) (T.σ a * l'))
      rw [Matrix.one_kronecker_one] at h
      exact h.congr_eq (Equiv.ext fun _ => rfl) (Equiv.ext fun _ => rfl)

/-- A cast along an equality of words is a change of word. -/
theorem struct_cast {X X' : R.TWord} (h : X = X') : GF.Struct (Equiv.cast (congrArg R.IX h)) := by
  subst h
  exact Struct.refl GF X

/-- The splitting of the typed word of a concatenation is a change of word. -/
theorem struct_splitEquiv : ∀ (u u' : List (Fin n)) (l l' : H) (hl : l' = wordPerm T.σ u * l),
    GF.Struct (T.splitEquiv u u' l l' hl)
  | [], u', l, l', hl => by
      have hc := struct_cast GF (congrArg (fun m => listWord (T.word u' m)) (by simpa using hl.symm : l = l'))
      exact hc.trans (Struct.unitL GF (listWord (T.word u' l'))).symm
  | a :: u, u', l, l', hl =>
      ((Struct.refl GF (.letter (some (T.lo l a)))).prod
        (struct_splitEquiv u u' (T.σ a * l) l' (by rw [hl, wordPerm_cons, mul_assoc]))).trans
        (Struct.assoc GF _ _ _).symm

/-- **A change from two typed words side by side to the typed concatenation at the input of `E F(·)`.** -/
theorem realisedAs_appendIn (u u' : List (Fin n)) (l l' : H) (hl : l' = wordPerm T.σ u * l) {Y : R.TWord}
    {β : Type} [Fintype β] [DecidableEq β] {eY : R.IX Y ≃ β}
    {M : Matrix β ((R.Reg × R.Reg) × (WordIdx T.dim u × WordIdx T.dim u')) L.K}
    (hM : GF.RealisedAs (X := .tensor (.tensor (.letter none) (.letter none))
      (.tensor (listWord (T.word u l)) (listWord (T.word u' l'))))
      (R.eEW ((T.eWord u l).prodCongr (T.eWord u' l'))) eY M) :
    GF.RealisedAs (T.eE (u ++ u') l) eY
      (M.submatrix id ((Equiv.refl (R.Reg × R.Reg)).prodCongr (appendEquiv T.dim u u'))) := by
  have h := hM.wordIn ((Struct.refl GF (.tensor (.letter none) (.letter none))).prod
    (struct_splitEquiv GF T u u' l l' hl))
  refine h.ident_via (Equiv.refl _) ((Equiv.refl (R.Reg × R.Reg)).prodCongr (appendEquiv T.dim u u').symm) ?_
    (Equiv.ext fun _ => rfl)
  refine Equiv.ext fun x => ?_
  obtain ⟨r, w⟩ := x
  simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply]
  refine Prod.ext rfl ?_
  change (appendEquiv T.dim u u').symm (((T.eWord u l).prodCongr (T.eWord u' l')) (T.splitEquiv u u' l l' hl w)) =
    T.eWord (u ++ u') l w
  rw [T.splitEquiv_compat u u' l l' hl w, Equiv.symm_apply_apply]

/-- **A change from two typed words side by side to the typed concatenation at the output of `F(·)`.** -/
theorem realisedAs_appendOut (v v' : List (Fin n)) (l l' : H) (hl : l' = wordPerm T.σ v * l) {X : R.TWord}
    {α : Type} [Fintype α] [DecidableEq α] {eX : R.IX X ≃ α}
    {M : Matrix (R.Reg × (WordIdx T.dim v × WordIdx T.dim v')) α L.K}
    (hM : GF.RealisedAs (Y := .tensor (.letter none) (.tensor (listWord (T.word v l)) (listWord (T.word v' l'))))
      eX (R.eFW ((T.eWord v l).prodCongr (T.eWord v' l'))) M) :
    GF.RealisedAs eX (T.eF (v ++ v') l)
      (M.submatrix ((Equiv.refl R.Reg).prodCongr (appendEquiv T.dim v v')) id) := by
  have h := hM.wordOut ((Struct.refl GF (.letter none)).prod (struct_splitEquiv GF T v v' l l' hl)).symm
  refine h.ident_via ((Equiv.refl R.Reg).prodCongr (appendEquiv T.dim v v').symm) (Equiv.refl _)
    (Equiv.ext fun _ => rfl) ?_
  refine Equiv.ext fun x => ?_
  obtain ⟨r, w⟩ := x
  simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, Equiv.symm_symm]
  refine Prod.ext rfl ?_
  change (appendEquiv T.dim v v').symm (((T.eWord v l).prodCongr (T.eWord v' l')) (T.splitEquiv v v' l l' hl w)) =
    T.eWord (v ++ v') l w
  rw [T.splitEquiv_compat v v' l l' hl w, Equiv.symm_apply_apply]

variable {S : CouponSignature n} {G : Type}

include ι in
/-- **Every term with lifts is a diagram of the typed datum** in any family containing the datum's generators
(Theorem 15.22, Sections 13 and 14): when the coupons of the untyped signature at every right lift, the
resolutions at every twist, the readers at every lift and the retypings of the letters are diagrams of the family,
every lifted term at every right lift `ρ` is a diagram, between its input and output at their left lifts. -/
theorem realisedAs_liftTerm (laws : R.Laws)
    (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
    (hmat : ∀ ρ k, GF.RealisedAs (T.eWord (S.input k) (leftLift T.σ (S.input k) ρ))
      (T.eWord (S.output k) (leftLift T.σ (S.output k) ρ)) (mat k))
    (Pi : H → G → Matrix (R.Reg × R.Reg) (R.Reg × R.Reg) L.K)
    (hPi : ∀ t g, GF.RealisedAs (X := .tensor (.letter none) (.letter none))
      (Y := .tensor (.letter none) (.letter none)) ((R.eRef).prodCongr R.eRef) ((R.eRef).prodCongr R.eRef) (Pi t g))
    (readers : Fin n → ℕ)
    (Θ : H → ∀ a, Fin (readers a) → Matrix (R.Reg × WordIdx T.dim [a]) (R.Reg × WordIdx T.dim [a]) L.K)
    (hΘ : ∀ l a i, GF.RealisedAs (T.eF [a] l) (T.eF [a] l) (Θ l a i))
    (hr : ∀ (a : Fin n) (l l' : H),
      GF.RealisedAs (T.eLet l a) (T.eLet l' a) (1 : Matrix (Fin (T.dim a)) (Fin (T.dim a)) L.K)) :
    ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels G readers e),
      GF.RealisedAs (T.eE u (leftLift T.σ u ρ)) (T.eF v (leftLift T.σ v ρ))
        (Expr.liftTerm (R.regAlgebra laws) T.dim T.σ (T.passage laws) mat Pi readers Θ ρ e ℓ)
  | ρ, _, _, .coupon k, _ =>
      realisedAs_resolveW (hPi _ _) (GF.realisedAs_leftExtendW ι laws (realisedAs_conjugateW
        ((T.realisedAs_wordPassageAt_c laws _ _).toFamily ι) ((T.realisedAs_wordPassageAt_cinv laws _ _).toFamily ι)
        (hmat ρ k)))
  | ρ, _, _, .id w, _ =>
      realisedAs_resolveW (hPi _ _) (GF.realisedAs_leftExtendW ι laws (realisedAs_conjugateW
        ((T.realisedAs_wordPassageAt_c laws _ _).toFamily ι) ((T.realisedAs_wordPassageAt_cinv laws _ _).toFamily ι)
        (GF.realisedAs_one _ (T.eWord w (leftLift T.σ w ρ)))))
  | ρ, _, _, .read a, ℓ => realisedAs_resolveW (hPi _ _) (GF.realisedAs_leftExtendW ι laws (hΘ _ a ℓ.2))
  | ρ, _, _, .comp f g, ℓ =>
      realisedAs_resolveW (hPi _ _) (GF.realisedAs_compNodeW ι laws
        (realisedAs_liftTerm laws mat hmat Pi hPi readers Θ hΘ hr ρ g ℓ.2.2)
        (realisedAs_liftTerm laws mat hmat Pi hPi readers Θ hΘ hr ρ f ℓ.2.1))
  | ρ, _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g, ℓ => by
      have hZ := realisedAs_liftTerm laws mat hmat Pi hPi readers Θ hΘ hr (leftLift T.σ v' ρ) f ℓ.2.1
      have hM := realisedAs_liftTerm laws mat hmat Pi hPi readers Θ hΘ hr ρ g ℓ.2.2
      have hC := GF.realisedAs_tensorConjAtW ι laws
        ((T.realisedAs_wordPassageAt_c laws u (leftLift T.σ (u ++ u') ρ)).toFamily ι)
        ((T.realisedAs_wordPassageAt_cinv laws u (leftLift T.σ u (leftLift T.σ v' ρ))).toFamily ι)
        (realisedAs_retype GF T hr u (leftLift T.σ (u ++ u') ρ) (leftLift T.σ u (leftLift T.σ v' ρ))) hZ hM
      have hN := GF.realisedAs_leftExtendW ι laws hC
      have hIn := realisedAs_appendIn GF T u u' (leftLift T.σ (u ++ u') ρ) (leftLift T.σ u' ρ)
        (wordPerm_mul_leftLift_append T.σ u u' ρ).symm hN
      have hOut := realisedAs_appendOut GF T v v' (leftLift T.σ v (leftLift T.σ v' ρ)) (leftLift T.σ v' ρ)
        (wordPerm_mul_leftLift T.σ v (leftLift T.σ v' ρ)).symm hIn
      rw [leftLift_append T.σ v v' ρ]
      refine realisedAs_resolveW (hPi _ _) (hOut.congr ?_)
      rw [Matrix.submatrix_submatrix]
      rfl

include ι in
/-- **The lifted probe map is a diagram** of any family containing the datum's generators (Section 14, the value at the
unit of a lifted term). -/
theorem realisedAs_liftUnit (laws : R.Laws)
    (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
    (hmat : ∀ ρ k, GF.RealisedAs (T.eWord (S.input k) (leftLift T.σ (S.input k) ρ))
      (T.eWord (S.output k) (leftLift T.σ (S.output k) ρ)) (mat k))
    (Pi : H → G → Matrix (R.Reg × R.Reg) (R.Reg × R.Reg) L.K)
    (hPi : ∀ t g, GF.RealisedAs (X := .tensor (.letter none) (.letter none))
      (Y := .tensor (.letter none) (.letter none)) ((R.eRef).prodCongr R.eRef) ((R.eRef).prodCongr R.eRef) (Pi t g))
    (readers : Fin n → ℕ)
    (Θ : H → ∀ a, Fin (readers a) → Matrix (R.Reg × WordIdx T.dim [a]) (R.Reg × WordIdx T.dim [a]) L.K)
    (hΘ : ∀ l a i, GF.RealisedAs (T.eF [a] l) (T.eF [a] l) (Θ l a i))
    (hr : ∀ (a : Fin n) (l l' : H),
      GF.RealisedAs (T.eLet l a) (T.eLet l' a) (1 : Matrix (Fin (T.dim a)) (Fin (T.dim a)) L.K))
    (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels G readers e) :
    GF.RealisedAs (T.eF u (leftLift T.σ u ρ)) (T.eF v (leftLift T.σ v ρ))
      (atUnit (R.regAlgebra laws)
        (Expr.liftTerm (R.regAlgebra laws) T.dim T.σ (T.passage laws) mat Pi readers Θ ρ e ℓ)) :=
  GF.realisedAs_atUnitW ι laws (realisedAs_liftTerm GF ι T laws mat hmat Pi hPi readers Θ hΘ hr ρ e ℓ)

end RecordDatum.GenFamily

namespace LiftedLetters

open RecordDatum

variable {R} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)

/-- **Retyping a word is a diagram** when retyping its letters is: the identity between the two typed letters of
an untyped letter (physically the identity of the letter) gives the identity between the two typed words. -/
theorem realisedAs_retype
    (hr : ∀ (a : Fin n) (l l' : H),
      R.RealisedAs (T.eLet l a) (T.eLet l' a) (1 : Matrix (Fin (T.dim a)) (Fin (T.dim a)) L.K)) :
    ∀ (w : List (Fin n)) (l l' : H),
      R.RealisedAs (T.eWord w l) (T.eWord w l') (1 : Matrix (WordIdx T.dim w) (WordIdx T.dim w) L.K) :=
  GenFamily.realisedAs_retype R.datumFamily T hr

/-- A cast along an equality of words is a change of word. -/
theorem struct_cast {X X' : R.TWord} (h : X = X') : R.Struct (Equiv.cast (congrArg R.IX h)) :=
  GenFamily.struct_cast R.datumFamily h

/-- The splitting of the typed word of a concatenation is a change of word. -/
theorem struct_splitEquiv : ∀ (u u' : List (Fin n)) (l l' : H) (hl : l' = wordPerm T.σ u * l),
    R.Struct (T.splitEquiv u u' l l' hl) :=
  GenFamily.struct_splitEquiv R.datumFamily T

/-- **A change from two typed words side by side to the typed concatenation at the input of `E F(·)`.** -/
theorem realisedAs_appendIn (u u' : List (Fin n)) (l l' : H) (hl : l' = wordPerm T.σ u * l) {Y : R.TWord}
    {β : Type} [Fintype β] [DecidableEq β] {eY : R.IX Y ≃ β}
    {M : Matrix β ((R.Reg × R.Reg) × (WordIdx T.dim u × WordIdx T.dim u')) L.K}
    (hM : R.RealisedAs (X := .tensor (.tensor (.letter none) (.letter none))
      (.tensor (listWord (T.word u l)) (listWord (T.word u' l'))))
      (R.eEW ((T.eWord u l).prodCongr (T.eWord u' l'))) eY M) :
    R.RealisedAs (T.eE (u ++ u') l) eY
      (M.submatrix id ((Equiv.refl (R.Reg × R.Reg)).prodCongr (appendEquiv T.dim u u'))) :=
  GenFamily.realisedAs_appendIn R.datumFamily T u u' l l' hl hM

/-- **A change from two typed words side by side to the typed concatenation at the output of `F(·)`.** -/
theorem realisedAs_appendOut (v v' : List (Fin n)) (l l' : H) (hl : l' = wordPerm T.σ v * l) {X : R.TWord}
    {α : Type} [Fintype α] [DecidableEq α] {eX : R.IX X ≃ α}
    {M : Matrix (R.Reg × (WordIdx T.dim v × WordIdx T.dim v')) α L.K}
    (hM : R.RealisedAs (Y := .tensor (.letter none) (.tensor (listWord (T.word v l)) (listWord (T.word v' l'))))
      eX (R.eFW ((T.eWord v l).prodCongr (T.eWord v' l'))) M) :
    R.RealisedAs eX (T.eF (v ++ v') l)
      (M.submatrix ((Equiv.refl R.Reg).prodCongr (appendEquiv T.dim v v')) id) :=
  GenFamily.realisedAs_appendOut R.datumFamily T v v' l l' hl hM

variable {S : CouponSignature n} {G : Type}

/-- **Every term with lifts is a diagram of the typed datum** (Theorem 15.22, Sections 13 and 14): when the
coupons of the untyped signature at every right lift, the resolutions at every twist, the readers at every lift and
the retypings of the letters are diagrams of the datum, every lifted term at every right lift `ρ` is a diagram,
between its input and output at their left lifts. The passages are those of the typed letters. -/
theorem realisedAs_liftTerm (laws : R.Laws)
    (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
    (hmat : ∀ ρ k, R.RealisedAs (T.eWord (S.input k) (leftLift T.σ (S.input k) ρ))
      (T.eWord (S.output k) (leftLift T.σ (S.output k) ρ)) (mat k))
    (Pi : H → G → Matrix (R.Reg × R.Reg) (R.Reg × R.Reg) L.K)
    (hPi : ∀ t g, R.RealisedAs (X := .tensor (.letter none) (.letter none)) (Y := .tensor (.letter none) (.letter none))
      ((R.eRef).prodCongr R.eRef) ((R.eRef).prodCongr R.eRef) (Pi t g))
    (readers : Fin n → ℕ)
    (Θ : H → ∀ a, Fin (readers a) → Matrix (R.Reg × WordIdx T.dim [a]) (R.Reg × WordIdx T.dim [a]) L.K)
    (hΘ : ∀ l a i, R.RealisedAs (T.eF [a] l) (T.eF [a] l) (Θ l a i))
    (hr : ∀ (a : Fin n) (l l' : H),
      R.RealisedAs (T.eLet l a) (T.eLet l' a) (1 : Matrix (Fin (T.dim a)) (Fin (T.dim a)) L.K)) :
    ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels G readers e),
      R.RealisedAs (T.eE u (leftLift T.σ u ρ)) (T.eF v (leftLift T.σ v ρ))
        (Expr.liftTerm (R.regAlgebra laws) T.dim T.σ (T.passage laws) mat Pi readers Θ ρ e ℓ) :=
  GenFamily.realisedAs_liftTerm R.datumFamily (GenFamily.Embeds.refl _) T laws mat hmat Pi hPi readers Θ hΘ hr

/-- **The lifted probe map is a diagram of the typed datum** (Section 14, the value at the unit of a lifted term). -/
theorem realisedAs_liftUnit (laws : R.Laws)
    (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
    (hmat : ∀ ρ k, R.RealisedAs (T.eWord (S.input k) (leftLift T.σ (S.input k) ρ))
      (T.eWord (S.output k) (leftLift T.σ (S.output k) ρ)) (mat k))
    (Pi : H → G → Matrix (R.Reg × R.Reg) (R.Reg × R.Reg) L.K)
    (hPi : ∀ t g, R.RealisedAs (X := .tensor (.letter none) (.letter none)) (Y := .tensor (.letter none) (.letter none))
      ((R.eRef).prodCongr R.eRef) ((R.eRef).prodCongr R.eRef) (Pi t g))
    (readers : Fin n → ℕ)
    (Θ : H → ∀ a, Fin (readers a) → Matrix (R.Reg × WordIdx T.dim [a]) (R.Reg × WordIdx T.dim [a]) L.K)
    (hΘ : ∀ l a i, R.RealisedAs (T.eF [a] l) (T.eF [a] l) (Θ l a i))
    (hr : ∀ (a : Fin n) (l l' : H),
      R.RealisedAs (T.eLet l a) (T.eLet l' a) (1 : Matrix (Fin (T.dim a)) (Fin (T.dim a)) L.K))
    (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels G readers e) :
    R.RealisedAs (T.eF u (leftLift T.σ u ρ)) (T.eF v (leftLift T.σ v ρ))
      (atUnit (R.regAlgebra laws)
        (Expr.liftTerm (R.regAlgebra laws) T.dim T.σ (T.passage laws) mat Pi readers Θ ρ e ℓ)) :=
  GenFamily.realisedAs_liftUnit R.datumFamily (GenFamily.Embeds.refl _) T laws mat hmat Pi hPi readers Θ hΘ hr ρ e ℓ

end LiftedLetters

end SymPlGH.Evaluation.Odd.Record
