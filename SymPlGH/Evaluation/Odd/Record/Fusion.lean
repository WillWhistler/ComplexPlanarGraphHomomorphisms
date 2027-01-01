module

public import SymPlGH.Evaluation.Odd.Record.BendTrace

/-!
# Fusing words of letters into single letters

Lemma 15.17 (every edge is replaced by a word of pairs `V^v ⊗ V` and `V ⊗ V^v`; the readers of a pair are the points
of `J`), Lemma 15.24 (the letter type records the selected piece, its block labels, old slot, centre copy and reader
point).

A record datum whose letters are words of the letters of a given datum: the passage of a fused letter is the cabled
passage of its word (`wordC`), its cup and cap are the nested cup and cap of the word (`cupMat`, `capMat`), its readers
are given on the coordinates of the word, and the coupons are those of the given datum read on the fused words. The
reference, the slot permutations, the root and the reading are those of the given datum.

* `RecordDatum.FuseData R`: the words, their duals (the reversed dual words), the sorts and readers of the fused
  letters, and the coupon words over the fused letters.
* `FuseData.flat`: the word of letters of a word of fused letters; `FuseData.idx`: its coordinates are those of the word
  of fused letters.
* `RecordDatum.fuse R F`: the fused datum.
* `fuse_snake`, `fuse_standardBends`: the snake identities and the standard bends pass to the fused datum.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation}

/-- The word of letters of a word of fused letters: the concatenation of their words. -/
def flatWords {m n : ℕ} (word : Fin n → List (Fin m)) : List (Fin n) → List (Fin m)
  | [] => []
  | k :: U => word k ++ flatWords word U

/-- Flattening a concatenation of fused letters is the concatenation of the flattenings. -/
theorem flatWords_append {m n : ℕ} (word : Fin n → List (Fin m)) :
    ∀ U V : List (Fin n), flatWords word (U ++ V) = flatWords word U ++ flatWords word V
  | [], _ => rfl
  | k :: U, V => by
    change word k ++ flatWords word (U ++ V) = (word k ++ flatWords word U) ++ flatWords word V
    rw [flatWords_append word U V, List.append_assoc]

variable (R : RecordDatum L)

/-- **The data of a fusion** (Lemma 15.17): words of letters fused into single letters, the dual of a fused
letter being the fused reversed dual word, the sorts and readers of the fused letters on the coordinates of their
words,
and the coupons of the datum written on words of fused letters. -/
structure FuseData where
  n : ℕ
  word : Fin n → List (Fin R.letters)
  dual : Fin n → Fin n
  word_dual : ∀ k, word (dual k) = R.revDual (word k)
  sort : Fin n → R.sorts
  /-- The readers of a fused letter with the slot permutations on them: the slots of its sort, or the refined pieces
  of the fused letter (Lemma 15.17). -/
  readerSys : (k : Fin n) → ReaderSystem R.slots (sort k) := fun k => ReaderSystem.ofSort R.slots (sort k)
  reader : ∀ k, Fin (readerSys k).n →
    Matrix (Fin R.rdim × WordIdx R.letterDim (word k)) (Fin R.rdim × WordIdx R.letterDim (word k)) L.K
  couponIn : Fin R.coupons → List (Fin n)
  couponOut : Fin R.coupons → List (Fin n)
  couponIn_flat : ∀ c, flatWords word (couponIn c) = R.couponIn c
  couponOut_flat : ∀ c, flatWords word (couponOut c) = R.couponOut c

namespace FuseData

variable {R} (F : R.FuseData)

/-- The number of readers of a fused letter. -/
abbrev readerCount (k : Fin F.n) : ℕ := (F.readerSys k).n

/-- The slot permutations on the readers of a fused letter. -/
abbrev readerAct (g : R.Perms) (k : Fin F.n) : Equiv.Perm (Fin (F.readerCount k)) := (F.readerSys k).act g

/-- The dimension of a fused letter. -/
def dim (k : Fin F.n) : ℕ := Fintype.card (WordIdx R.letterDim (F.word k))

/-- The coordinates of a fused letter are those of its word. -/
def coord (k : Fin F.n) : Fin (F.dim k) ≃ WordIdx R.letterDim (F.word k) := (Fintype.equivFin _).symm

/-- The word of letters of a word of fused letters. -/
abbrev flat (U : List (Fin F.n)) : List (Fin R.letters) := flatWords F.word U

/-- **The coordinates of a word of fused letters** are those of its word of letters. -/
def idx : ∀ U : List (Fin F.n), WordIdx R.letterDim (F.flat U) ≃ WordIdx F.dim U
  | [] => Equiv.refl Unit
  | k :: U => (appendEquiv R.letterDim (F.word k) (F.flat U)).trans (Equiv.prodCongr (F.coord k).symm (idx U))

/-- The coordinates of the dual of a fused letter are those of the reversed dual word. -/
def dualCoord (k : Fin F.n) : Fin (F.dim (F.dual k)) ≃ WordIdx R.letterDim (R.revDual (F.word k)) :=
  (F.coord (F.dual k)).trans (Equiv.cast (congrArg (WordIdx R.letterDim) (F.word_dual k)))

/-- The coordinates of a coupon word of fused letters are those of the coupon word of the datum. -/
def couponInIdx (c : Fin R.coupons) : WordIdx F.dim (F.couponIn c) ≃ WordIdx R.letterDim (R.couponIn c) :=
  (F.idx (F.couponIn c)).symm.trans (Equiv.cast (congrArg (WordIdx R.letterDim) (F.couponIn_flat c)))

/-- The coordinates of a coupon word of fused letters are those of the coupon word of the datum. -/
def couponOutIdx (c : Fin R.coupons) : WordIdx F.dim (F.couponOut c) ≃ WordIdx R.letterDim (R.couponOut c) :=
  (F.idx (F.couponOut c)).symm.trans (Equiv.cast (congrArg (WordIdx R.letterDim) (F.couponOut_flat c)))

end FuseData

/-- **The fused datum** (Lemma 15.17): the letters are the fused words, with the cabled passages of their
words, the nested cups and caps, the given readers and the coupons read on the fused words; the reference and its
structure are those of `R`. -/
abbrev fuse (F : R.FuseData) : RecordDatum L where
  sorts := R.sorts
  slots := R.slots
  rdim := R.rdim
  mul := R.mul
  unit := R.unit
  slotAction := R.slotAction
  letters := F.n
  letterDim := F.dim
  dual := F.dual
  letterSort := F.sort
  readerSys := F.readerSys
  passage k := Matrix.of fun p q => wordC R.passage (F.word k) (F.coord k p.1, p.2) (q.1, F.coord k q.2)
  reader k i := Matrix.of fun p q => F.reader k i (p.1, F.coord k p.2) (q.1, F.coord k q.2)
  coupons := R.coupons
  couponIn := F.couponIn
  couponOut := F.couponOut
  coupon c := Matrix.of fun y x => R.coupon c (F.couponOutIdx c y) (F.couponInIdx c x)
  cup k := fun x _ => R.cupMat (F.word k) (F.coord k x.1) (F.dualCoord k x.2.1)
  cap k := fun _ y => R.capMat (F.word k) (F.dualCoord k y.1) (F.coord k y.2.1)
  root := R.root
  reading := R.reading
  conj := R.conj

variable {R} (F : R.FuseData)

/-- A fused letter has the dimension of its word. -/
@[simp] theorem fuse_letterDim (k : Fin F.n) : (R.fuse F).letterDim k = F.dim k := rfl

/-- The dual of a fused letter is the fused dual. -/
@[simp] theorem fuse_dual (k : Fin F.n) : (R.fuse F).dual k = F.dual k := rfl

/-- The left snake law for the cup and cap matrices of the word of a fused letter. -/
theorem fuse_snake_left (hs : R.Snake) (k : Fin F.n) (x x' : Fin (F.dim k)) :
    ∑ y : Fin (F.dim (F.dual k)), R.cupMat (F.word k) (F.coord k x) (F.dualCoord k y) *
      R.capMat (F.word k) (F.dualCoord k y) (F.coord k x') = if x = x' then 1 else 0 := by
  rw [Fintype.sum_equiv (F.dualCoord k) _ (fun y => R.cupMat (F.word k) (F.coord k x) y *
      R.capMat (F.word k) y (F.coord k x')) fun y => rfl]
  have h := congrFun (congrFun (R.cupMat_mul_capMat hs (F.word k)) (F.coord k x)) (F.coord k x')
  rw [Matrix.mul_apply] at h
  rw [h, Matrix.one_apply]
  exact if_congr (F.coord k).injective.eq_iff rfl rfl

/-- The right snake law for the cap and cup matrices of the word of a fused letter. -/
theorem fuse_snake_right (hs : R.Snake) (k : Fin F.n) (y y' : Fin (F.dim (F.dual k))) :
    ∑ x : Fin (F.dim k), R.capMat (F.word k) (F.dualCoord k y) (F.coord k x) *
      R.cupMat (F.word k) (F.coord k x) (F.dualCoord k y') = if y = y' then 1 else 0 := by
  rw [Fintype.sum_equiv (F.coord k) _ (fun x => R.capMat (F.word k) (F.dualCoord k y) x *
      R.cupMat (F.word k) x (F.dualCoord k y')) fun x => rfl]
  have h := congrFun (congrFun (R.capMat_mul_cupMat hs (F.word k)) (F.dualCoord k y)) (F.dualCoord k y')
  rw [Matrix.mul_apply] at h
  rw [h, Matrix.one_apply]
  exact if_congr (F.dualCoord k).injective.eq_iff rfl rfl

/-- **The snake identities of the fused datum**: those of the nested cups and caps of the words
(`cupMat_mul_capMat`, `capMat_mul_cupMat`). -/
theorem fuse_snake (hs : R.Snake) : (R.fuse F).Snake where
  snake_left k x x' := fuse_snake_left F hs k x x'
  snake_right k y y' := fuse_snake_right F hs k y y'

/-- **The standard bends pass to the fused datum.** -/
theorem fuse_standardBends (hb : R.StandardBends) : (R.fuse F).StandardBends := fun k y x =>
  R.capMat_eq_conj hb (F.word k) (F.dualCoord k y) (F.coord k x)

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
