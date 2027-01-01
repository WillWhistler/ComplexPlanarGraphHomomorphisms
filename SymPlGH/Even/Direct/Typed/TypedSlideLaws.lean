module

public import SymPlGH.Core.Code.CodeExchangeTransportTests
public import SymPlGH.Core.Code.CodeProjectionCableNaturality
public import SymPlGH.Core.ProbeExchangeAdjointCopy
public import SymPlGH.Core.SuccessivePassageUnitarity

/-!
# Typed slides of a letter past ordered codes

See Section 13. A typed slide of a
letter `X` past two codes is the equation `F_SQ (C ⊗ 1_X) = (1_X ⊗ T) F_QS` (`TypedReferenceNatural`), with `C` the
exchange of the codes before the letter and `T` the exchange after it.

* `typedReferenceNatural_iff_block`, `TypedReferenceNatural.one`, `.trans`, `.kronecker`, `.reindex`, `.inverse`,
  `.target_unique`: the block form of a slide, the identity slide, composition, the slide past a pair of cables, a
  change of cable indices, the inverse slide, and the uniqueness of the exchange after a unitary passage.
* `TypedReferenceNatural.successiveCable`: two slides of one code past the code `R` give the slide of the ordered
  pair (the two slides of the transport equation of a carry at neighbouring copies).
* `TypedReferenceNatural.transport_square`: an equation between the exchanges before the letter, natural for the
  passages of the letter, holds between the exchanges after it.
* `TypedReferenceNatural.transport_copyFirst`, `.transport_copySecond`: the COPY laws of the two codes survive the
  slide: each side of the input multiplication equation is cabled through the letter Lemma 13.11.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.CopyPartition

open Matrix
open scoped Kronecker

section Slides

variable {X U V S T U' V' : Type*} [Fintype X] [DecidableEq X]

local notation "Id[" W "]" => (1 : Matrix W W ℂ)

/-- **The block form of a typed slide**: the slide holds iff every block of the passage after the exchange,
summed against the exchange before the letter, is the sum of the blocks before, against the exchange after. -/
theorem typedReferenceNatural_iff_block [Fintype U] [Fintype V]
    (first : Matrix (X × U) (U × X) ℂ) (second : Matrix (X × V) (V × X) ℂ) (source target : Matrix V U ℂ) :
    TypedReferenceNatural first second source target ↔
      ∀ v u, (∑ w : V, source w u • passageBlock second v w) = ∑ w : U, target v w • passageBlock first w u := by
  have left (v : V) (u : U) (y z : X) :
      (second * (source ⊗ₖ Id[X])) (y, v) (u, z) = (∑ w : V, source w u • passageBlock second v w) y z := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply,
      mul_ite, mul_one, mul_zero, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, passageBlock]
    apply Finset.sum_congr rfl
    intro w _
    simp [mul_comm]
  have right (v : V) (u : U) (y z : X) :
      ((Id[X] ⊗ₖ target) * first) (y, v) (u, z) = (∑ w : U, target v w • passageBlock first w u) y z := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Matrix.kronecker_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, passageBlock]
    apply Finset.sum_congr rfl
    intro w _
    simp
  constructor
  · intro natural v u
    ext y z
    rw [← left, ← right]
    exact congrFun (congrFun natural (y, v)) (u, z)
  · intro blocks
    unfold TypedReferenceNatural
    ext ⟨y, v⟩ ⟨u, z⟩
    rw [left, right, blocks v u]

/-- The identity slide. -/
theorem TypedReferenceNatural.one [Fintype U] [DecidableEq U] (P : Matrix (X × U) (U × X) ℂ) :
    TypedReferenceNatural P P Id[U] Id[U] := by
  unfold TypedReferenceNatural
  rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.mul_one, Matrix.one_mul]

/-- **Slides compose**: the exchanges before the letter multiply, and so do the exchanges after it. -/
theorem TypedReferenceNatural.trans [Fintype U] [Fintype V] [Fintype S]
    {P₁ : Matrix (X × U) (U × X) ℂ} {P₂ : Matrix (X × V) (V × X) ℂ} {P₃ : Matrix (X × S) (S × X) ℂ}
    {C₁ T₁ : Matrix V U ℂ} {C₂ T₂ : Matrix S V ℂ}
    (first : TypedReferenceNatural P₁ P₂ C₁ T₁) (second : TypedReferenceNatural P₂ P₃ C₂ T₂) :
    TypedReferenceNatural P₁ P₃ (C₂ * C₁) (T₂ * T₁) := by
  unfold TypedReferenceNatural at *
  have left : (C₂ * C₁) ⊗ₖ Id[X] = (C₂ ⊗ₖ Id[X]) * (C₁ ⊗ₖ Id[X]) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have right : Id[X] ⊗ₖ (T₂ * T₁) = (Id[X] ⊗ₖ T₂) * (Id[X] ⊗ₖ T₁) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rw [left, right, ← Matrix.mul_assoc, second, Matrix.mul_assoc, first, ← Matrix.mul_assoc]

/-- **The slide past a pair of cables**: slides past two cables give the slide past their successive passage, with
the tensor products of the exchanges. -/
theorem TypedReferenceNatural.kronecker [Fintype U] [Fintype V] [Fintype S] [Fintype T]
    {sourceL : Matrix (X × U) (U × X) ℂ} {targetL : Matrix (X × V) (V × X) ℂ}
    {sourceR : Matrix (X × S) (S × X) ℂ} {targetR : Matrix (X × T) (T × X) ℂ}
    {M M' : Matrix V U ℂ} {N N' : Matrix T S ℂ}
    (left : TypedReferenceNatural sourceL targetL M M') (right : TypedReferenceNatural sourceR targetR N N') :
    TypedReferenceNatural (successiveCablePassage sourceL sourceR) (successiveCablePassage targetL targetR)
      (M ⊗ₖ N) (M' ⊗ₖ N') := by
  rw [typedReferenceNatural_iff_block] at left right ⊢
  rintro ⟨v, t⟩ ⟨u, s⟩
  change (∑ w : V × T, (M w.1 u * N w.2 s) •
      (passageBlock targetL v w.1 * passageBlock targetR t w.2)) =
    ∑ w : U × S, (M' v w.1 * N' t w.2) • (passageBlock sourceL w.1 u * passageBlock sourceR w.2 s)
  rw [scalar_block_product (fun w : V => M w u) (fun w : T => N w s)
      (passageBlock targetL v) (passageBlock targetR t),
    scalar_block_product (fun w : U => M' v w) (fun w : S => N' t w)
      (fun w => passageBlock sourceL w u) (fun w => passageBlock sourceR w s),
    left v u, right t s]

/-- **A slide is unchanged by a bijection of the cable indices.** -/
theorem TypedReferenceNatural.reindex [Fintype U] [Fintype V] [Fintype U'] [Fintype V']
    {first : Matrix (X × U) (U × X) ℂ} {second : Matrix (X × V) (V × X) ℂ} {source target : Matrix V U ℂ}
    (slide : TypedReferenceNatural first second source target) (a : U' ≃ U) (b : V' ≃ V) :
    TypedReferenceNatural (reindexMatrixPassage a first) (reindexMatrixPassage b second)
      (source.submatrix b a) (target.submatrix b a) := by
  rw [typedReferenceNatural_iff_block] at slide ⊢
  intro v u
  change (∑ k : V', source (b k) (a u) • passageBlock second (b v) (b k)) =
    ∑ k : U', target (b v) (a k) • passageBlock first (a k) (a u)
  calc
    _ = ∑ k : V, source k (a u) • passageBlock second (b v) k :=
      Fintype.sum_equiv b _ _ (fun _ => rfl)
    _ = ∑ k : U, target (b v) k • passageBlock first k (a u) := slide (b v) (a u)
    _ = _ := (Fintype.sum_equiv a _ _ (fun _ => rfl)).symm

/-- **The inverse slide**: a slide with unitary exchanges is a slide back, with the adjoint exchanges. -/
theorem TypedReferenceNatural.inverse [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    {first : Matrix (X × U) (U × X) ℂ} {second : Matrix (X × V) (V × X) ℂ} {source target : Matrix V U ℂ}
    (slide : TypedReferenceNatural first second source target)
    (sourceUnitary : source * sourceᴴ = 1) (targetUnitary : targetᴴ * target = 1) :
    TypedReferenceNatural second first sourceᴴ targetᴴ := by
  unfold TypedReferenceNatural at slide ⊢
  have back : (Id[X] ⊗ₖ targetᴴ) * (Id[X] ⊗ₖ target) = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, targetUnitary, Matrix.one_kronecker_one]
  have forth : (source ⊗ₖ Id[X]) * (sourceᴴ ⊗ₖ Id[X]) = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, sourceUnitary, Matrix.one_kronecker_one]
  calc first * (sourceᴴ ⊗ₖ Id[X])
      = ((Id[X] ⊗ₖ targetᴴ) * (Id[X] ⊗ₖ target)) * first * (sourceᴴ ⊗ₖ Id[X]) := by
        rw [back, Matrix.one_mul]
    _ = (Id[X] ⊗ₖ targetᴴ) * (((Id[X] ⊗ₖ target) * first) * (sourceᴴ ⊗ₖ Id[X])) := by
        simp only [Matrix.mul_assoc]
    _ = (Id[X] ⊗ₖ targetᴴ) * ((second * (source ⊗ₖ Id[X])) * (sourceᴴ ⊗ₖ Id[X])) := by
        rw [← slide]
    _ = (Id[X] ⊗ₖ targetᴴ) * (second * ((source ⊗ₖ Id[X]) * (sourceᴴ ⊗ₖ Id[X]))) := by
        simp only [Matrix.mul_assoc]
    _ = (Id[X] ⊗ₖ targetᴴ) * second := by rw [forth, Matrix.mul_one]

/-- **The exchange after the letter is unique**: two slides with the same exchange before a unitary passage have the
same exchange after it. -/
theorem TypedReferenceNatural.target_unique [Nonempty X] [Fintype U] [DecidableEq U] [Fintype V]
    {first : Matrix (X × U) (U × X) ℂ} {second : Matrix (X × V) (V × X) ℂ} {source target target' : Matrix V U ℂ}
    (slide : TypedReferenceNatural first second source target)
    (slide' : TypedReferenceNatural first second source target') (onto : first * firstᴴ = 1) :
    target = target' := by
  unfold TypedReferenceNatural at slide slide'
  have same : (Id[X] ⊗ₖ target) * first = (Id[X] ⊗ₖ target') * first := slide.symm.trans slide'
  have equal := congrArg (· * firstᴴ) same
  simp only [Matrix.mul_assoc, onto, Matrix.mul_one] at equal
  obtain ⟨x⟩ := ‹Nonempty X›
  ext v u
  simpa only [Matrix.kronecker_apply, Matrix.one_apply_eq, one_mul] using
    congrFun (congrFun equal (x, v)) (x, u)

end Slides

section Successive

variable {X A B C : Type*} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
private theorem assoc_passage
    (P : Matrix (X × A) (A × X) ℂ) (Q : Matrix (X × B) (B × X) ℂ) (R : Matrix (X × C) (C × X) ℂ) :
    reindexMatrixPassage (Equiv.prodAssoc A B C) (successiveCablePassage P (successiveCablePassage Q R)) =
      successiveCablePassage (successiveCablePassage P Q) R := by
  ext ⟨x, ⟨a, b⟩, c⟩ ⟨⟨⟨d, e⟩, f⟩, y⟩
  change (passageBlock P a d * (passageBlock Q b e * passageBlock R c f)) x y =
    ((passageBlock P a d * passageBlock Q b e) * passageBlock R c f) x y
  rw [Matrix.mul_assoc]

omit [DecidableEq X] in
private theorem assocPassage_symm
    (P : Matrix (X × A) (A × X) ℂ) (Q : Matrix (X × B) (B × X) ℂ) (R : Matrix (X × C) (C × X) ℂ) :
    reindexMatrixPassage (Equiv.prodAssoc A B C).symm (successiveCablePassage (successiveCablePassage P Q) R) =
      successiveCablePassage P (successiveCablePassage Q R) := by
  ext ⟨x, a, b, c⟩ ⟨⟨d, e, f⟩, y⟩
  change ((passageBlock P a d * passageBlock Q b e) * passageBlock R c f) x y =
    (passageBlock P a d * (passageBlock Q b e * passageBlock R c f)) x y
  rw [Matrix.mul_assoc]

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]

omit [DecidableEq C] in
/-- **The slide past an ordered pair of codes** (Lemma 14.24, the two slides of a carry at neighbouring
copies): slides of the codes `P`, `Q` past the code `R` give the slide of the pair, with the successive exchanges. -/
theorem TypedReferenceNatural.successiveCable
    {P : Matrix (X × A) (A × X) ℂ} {Q : Matrix (X × B) (B × X) ℂ} {R : Matrix (X × C) (C × X) ℂ}
    {L L' : Matrix (C × A) (A × C) ℂ} {M M' : Matrix (C × B) (B × C) ℂ}
    (left : TypedReferenceNatural (successiveCablePassage P R) (successiveCablePassage R P) L L')
    (right : TypedReferenceNatural (successiveCablePassage Q R) (successiveCablePassage R Q) M M') :
    TypedReferenceNatural (successiveCablePassage (successiveCablePassage P Q) R)
      (successiveCablePassage R (successiveCablePassage P Q)) (successiveCablePassage L M)
      (successiveCablePassage L' M') := by
  have rightPlaced := ((TypedReferenceNatural.one P).kronecker right).reindex
    (Equiv.prodAssoc A B C) (Equiv.refl (A × (C × B)))
  change TypedReferenceNatural
    (reindexMatrixPassage (Equiv.prodAssoc A B C) (successiveCablePassage P (successiveCablePassage Q R)))
    (successiveCablePassage P (successiveCablePassage R Q))
    (((1 : Matrix A A ℂ) ⊗ₖ M).submatrix id (Equiv.prodAssoc A B C))
    (((1 : Matrix A A ℂ) ⊗ₖ M').submatrix id (Equiv.prodAssoc A B C)) at rightPlaced
  rw [assoc_passage] at rightPlaced
  have leftPlaced := (left.kronecker (TypedReferenceNatural.one Q)).reindex
    (Equiv.prodAssoc A C B).symm (Equiv.prodAssoc C A B).symm
  rw [assocPassage_symm, assocPassage_symm] at leftPlaced
  rw [successiveCablePassage_eq_placements L M, successiveCablePassage_eq_placements L' M']
  exact rightPlaced.trans leftPlaced

end Successive

section Transport

variable {X A B A₂ B₂ : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype A₂] [DecidableEq A₂] [Fintype B₂] [DecidableEq B₂]

local notation "Id[" W "]" => (1 : Matrix W W ℂ)

omit [DecidableEq A] [DecidableEq B] [DecidableEq B₂] in
/-- **An equation between exchanges is transported by the letter**: if the exchanges `C₁`, `C₂` before the letter
satisfy `C₁ L = R C₂` for maps `L`, `R` natural for the passages of the letter, then so do the exchanges `T₁`, `T₂`
after it. -/
theorem TypedReferenceNatural.transport_square [Nonempty X]
    {f₁ : Matrix (X × A) (A × X) ℂ} {g₁ : Matrix (X × B) (B × X) ℂ}
    {f₂ : Matrix (X × A₂) (A₂ × X) ℂ} {g₂ : Matrix (X × B₂) (B₂ × X) ℂ}
    {C₁ T₁ : Matrix B A ℂ} {C₂ T₂ : Matrix B₂ A₂ ℂ}
    (slide₁ : TypedReferenceNatural f₁ g₁ C₁ T₁) (slide₂ : TypedReferenceNatural f₂ g₂ C₂ T₂)
    {L : Matrix A A₂ ℂ} {R : Matrix B B₂ ℂ}
    (before : MatrixPassNatural f₂ f₁ L) (after : MatrixPassNatural g₂ g₁ R)
    (onto : f₂ * f₂ᴴ = 1) (test : C₁ * L = R * C₂) : T₁ * L = R * T₂ := by
  change g₁ * (C₁ ⊗ₖ Id[X]) = (Id[X] ⊗ₖ T₁) * f₁ at slide₁
  change g₂ * (C₂ ⊗ₖ Id[X]) = (Id[X] ⊗ₖ T₂) * f₂ at slide₂
  change f₁ * (L ⊗ₖ Id[X]) = (Id[X] ⊗ₖ L) * f₂ at before
  change g₁ * (R ⊗ₖ Id[X]) = (Id[X] ⊗ₖ R) * g₂ at after
  have sandwich : (Id[X] ⊗ₖ (T₁ * L)) * f₂ = (Id[X] ⊗ₖ (R * T₂)) * f₂ := calc
    _ = (Id[X] ⊗ₖ T₁) * ((Id[X] ⊗ₖ L) * f₂) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    _ = g₁ * ((C₁ ⊗ₖ Id[X]) * (L ⊗ₖ Id[X])) := by
      rw [← before, ← Matrix.mul_assoc, ← slide₁, Matrix.mul_assoc]
    _ = g₁ * ((R ⊗ₖ Id[X]) * (C₂ ⊗ₖ Id[X])) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, test]
    _ = (Id[X] ⊗ₖ R) * (g₂ * (C₂ ⊗ₖ Id[X])) := by
      rw [← Matrix.mul_assoc, after, Matrix.mul_assoc]
    _ = _ := by
      rw [slide₂, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have equal := congrArg (· * f₂ᴴ) sandwich
  simp only [Matrix.mul_assoc, onto, Matrix.mul_one] at equal
  obtain ⟨x⟩ := ‹Nonempty X›
  ext b u
  simpa only [Matrix.kronecker_apply, Matrix.one_apply_eq, one_mul] using
    congrFun (congrFun equal (x, b)) (x, u)

/-- **The COPY law of the first code survives the slide** (Lemma 13.11): if the passage of the first code
through the letter is natural for its product and the exchange before the letter is natural for it, so is the exchange
after the letter. -/
theorem TypedReferenceNatural.transport_copyFirst [Nonempty X]
    {f : Matrix (X × A) (A × X) ℂ} {g : Matrix (X × B) (B × X) ℂ} {C T : Matrix (B × A) (A × B) ℂ}
    (slide : TypedReferenceNatural (successiveCablePassage f g) (successiveCablePassage g f) C T)
    (unitF : fᴴ * f = 1 ∧ f * fᴴ = 1) (unitG : gᴴ * g = 1 ∧ g * gᴴ = 1)
    (copyF : MatrixPassNatural (successiveCablePassage f f) f (coordinateCopy (C := A))ᴴ)
    (copyC : MatrixPassNatural (successiveCablePassage C C) C (coordinateCopy (C := A))ᴴ) :
    MatrixPassNatural (successiveCablePassage T T) T (coordinateCopy (C := A))ᴴ := by
  have twice := slide.successiveCable slide
  have before : MatrixPassNatural (successiveCablePassage (successiveCablePassage f f) g)
      (successiveCablePassage f g) ((coordinateCopy (C := A))ᴴ ⊗ₖ Id[B]) :=
    copyF.kronecker (MatrixPassNatural.one g)
  have after : MatrixPassNatural (successiveCablePassage g (successiveCablePassage f f))
      (successiveCablePassage g f) (Id[B] ⊗ₖ (coordinateCopy (C := A))ᴴ) :=
    (MatrixPassNatural.one g).kronecker copyF
  have onto : successiveCablePassage (successiveCablePassage f f) g *
      (successiveCablePassage (successiveCablePassage f f) g)ᴴ = 1 := by
    have ff := successiveCablePassage_unitary f f unitF.1 unitF.2 unitF.1 unitF.2
    exact (successiveCablePassage_unitary _ g ff.1 ff.2 unitG.1 unitG.2).2
  exact slide.transport_square twice before after onto copyC

/-- **The COPY law of the second code survives the slide**: the same transport for the inverse slide, read on the
second axis of the exchange. -/
theorem TypedReferenceNatural.transport_copySecond [Nonempty X]
    {f : Matrix (X × A) (A × X) ℂ} {g : Matrix (X × B) (B × X) ℂ} {C T : Matrix (B × A) (A × B) ℂ}
    (slide : TypedReferenceNatural (successiveCablePassage f g) (successiveCablePassage g f) C T)
    (unitF : fᴴ * f = 1 ∧ f * fᴴ = 1) (unitG : gᴴ * g = 1 ∧ g * gᴴ = 1)
    (coisoC : C * Cᴴ = 1) (isoT : Tᴴ * T = 1) (coisoT : T * Tᴴ = 1)
    (copyG : MatrixPassNatural (successiveCablePassage g g) g (coordinateCopy (C := B))ᴴ)
    (copyC : MatrixPassNatural (successiveCablePassage Cᴴ Cᴴ) Cᴴ (coordinateCopy (C := B))ᴴ)
    (unitT : ∀ u, ∑ v, passageBlock Tᴴ u v = 1) :
    MatrixPassNatural (successiveCablePassage (secondProbeExchange T) (secondProbeExchange T))
      (secondProbeExchange T) (coordinateCopy (C := B))ᴴ := by
  have back := slide.inverse coisoC isoT
  have copyT := back.transport_copyFirst unitG unitF copyG copyC
  have turned := secondProbeExchange_adjoint_copyNatural Tᴴ
    (by rw [Matrix.conjTranspose_conjTranspose]; exact coisoT)
    (by rw [Matrix.conjTranspose_conjTranspose]; exact isoT) copyT unitT
  simpa only [Matrix.conjTranspose_conjTranspose] using turned

end Transport

end SymPlGH.CopyPartition
