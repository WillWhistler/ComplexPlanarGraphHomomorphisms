module

public import SymPlGH.Even.Direct.HostPassage
public import SymPlGH.Even.Direct.Table.TableBlocks
public import SymPlGH.Core.CarrierPassageTensorBlocks
public import SymPlGH.Core.SuccessiveCarrierPassage

/-!
# The passage of a word as one matrix

See Theorem 14.1. The blocks of the passage of a whole word, read on
index lists (`wordBlock`), are the blocks of one matrix on the assignments of the word: the successive
carrier passage of its letters (`successiveCarrierPassage`), on the nested product of the index sets of
the letters. This lets naturality statements proved for successive packet passages be read in the
coordinates of the table.

* `WordAssign dim W`: the assignments of a word as a nested product; `WordAssign.toList`.
* `sumOver_eq_sum_wordAssign`: sums over assignments.
* `letterWordPassage`: the successive passage of the letters of a word.
* `passageBlock_letterWordPassage`: its blocks are the word blocks.
* `isNaturalMap_of_blocks`, `isNaturalState_of_blocks`: matrix naturality gives naturality in the
  coordinates of the table.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition
open scoped BigOperators Matrix Kronecker

/-- **The assignments of a word** as a nested product of the index sets of its letters. -/
def WordAssign (dim : ℕ → ℕ) : Word → Type
  | [] => Unit
  | x :: W => Fin (dim x.1) × WordAssign dim W

/-- The assignments of a word form a finite type. -/
instance instFintypeWordAssign (dim : ℕ → ℕ) : (W : Word) → Fintype (WordAssign dim W)
  | [] => inferInstanceAs (Fintype Unit)
  | x :: W => @instFintypeProd (Fin (dim x.1)) (WordAssign dim W) _ (instFintypeWordAssign dim W)

/-- The assignments of a word have decidable equality. -/
instance instDecidableEqWordAssign (dim : ℕ → ℕ) : (W : Word) → DecidableEq (WordAssign dim W)
  | [] => inferInstanceAs (DecidableEq Unit)
  | x :: W => @instDecidableEqProd (Fin (dim x.1)) (WordAssign dim W) _ (instDecidableEqWordAssign dim W)

/-- The index list of an assignment. -/
def WordAssign.toList {dim : ℕ → ℕ} : (W : Word) → WordAssign dim W → List ℕ
  | [], _ => []
  | _ :: W, t => t.1.val :: WordAssign.toList W t.2

/-- A sum over the valid index lists of a word is a sum over its assignments. -/
theorem sumOver_eq_sum_wordAssign {M : Type} [AddCommMonoid M] (dim : ℕ → ℕ) :
    ∀ (W : Word) (f : List ℕ → M), sumOver dim W f = ∑ t : WordAssign dim W, f (WordAssign.toList W t)
  | [], f => by
      change f [] = ∑ t : Unit, f []
      simp
  | x :: W, f => by
      change ∑ i : Fin (dim x.1), sumOver dim W (fun l => f (i.val :: l)) =
        ∑ t : Fin (dim x.1) × WordAssign dim W, f (t.1.val :: WordAssign.toList W t.2)
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ => sumOver_eq_sum_wordAssign dim W _

/-- The identity passage on the empty word. -/
def emptyLetterPassage (q : ℕ) : Matrix (Unit × Fin q) (Fin q × Unit) ℂ :=
  fun a b => if a.2 = b.1 then 1 else 0

variable {dim : ℕ → ℕ} {q : ℕ}

/-- **The passage of a word** (Theorem 14.1): the successive carrier passage of its letters. -/
def letterWordPassage (P : (x : Letter) → Matrix (Fin (dim x.1) × Fin q) (Fin q × Fin (dim x.1)) ℂ) :
    (W : Word) → Matrix (WordAssign dim W × Fin q) (Fin q × WordAssign dim W) ℂ
  | [] => emptyLetterPassage q
  | x :: W => successiveCarrierPassage (P x) (letterWordPassage P W)

/-- **The blocks of the passage of a word are the word blocks** (Theorem 14.1). -/
theorem passageBlock_letterWordPassage (P : (x : Letter) → Matrix (Fin (dim x.1) × Fin q) (Fin q × Fin (dim x.1)) ℂ) :
    ∀ (W : Word) (j i : Fin q) (t' t : WordAssign dim W),
      passageBlock (letterWordPassage P W) j i t' t =
        wordBlock q (fun x => natBlock (P x)) W j.val i.val (WordAssign.toList W t') (WordAssign.toList W t)
  | [], j, i, t', t => by
      change (if j = i then (1 : ℂ) else 0) = if j.val = i.val then 1 else 0
      simp [Fin.ext_iff]
  | x :: W, j, i, t', t => by
      change passageBlock (successiveCarrierPassage (P x) (letterWordPassage P W)) j i (t'.1, t'.2) (t.1, t.2) = _
      rw [passageBlock_successiveCarrierPassage, Matrix.sum_apply]
      simp only [Matrix.kroneckerMap_apply, WordAssign.toList, wordBlock]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [passageBlock_letterWordPassage P W j k t'.2 t.2, natBlock_lt _ k.isLt i.isLt t'.1.isLt t.1.isLt]

/-- Every valid index list of a word is the list of an assignment. -/
theorem exists_wordAssign_of_valid : ∀ {W : Word} {l : List ℕ}, Valid dim W l →
    ∃ t : WordAssign dim W, WordAssign.toList W t = l
  | [], [], _ => ⟨(), rfl⟩
  | _ :: _, _ :: _, List.Forall₂.cons h rest => by
      obtain ⟨t, ht⟩ := exists_wordAssign_of_valid rest
      exact ⟨(⟨_, h⟩, t), by simp only [WordAssign.toList, ht]⟩

/-- **Naturality in the coordinates of the table from matrix naturality.** A matrix between the
assignments of two words commuting with every block of the passages of the two words is,
read on index lists, a natural open map for the word blocks. -/
theorem isNaturalMap_of_blocks
    (P : (x : Letter) → Matrix (Fin (dim x.1) × Fin q) (Fin q × Fin (dim x.1)) ℂ) (X Y : Word)
    (F : Matrix (WordAssign dim Y) (WordAssign dim X) ℂ) (f : List ℕ → List ℕ → ℂ)
    (read : ∀ y x, f (WordAssign.toList Y y) (WordAssign.toList X x) = F y x)
    (comm : ∀ j i : Fin q,
      passageBlock (letterWordPassage P Y) j i * F = F * passageBlock (letterWordPassage P X) j i) :
    IsNaturalMap dim q (fun x => natBlock (P x)) X Y f := by
  intro i j hi hj y' x hy' hx
  obtain ⟨s', rfl⟩ := exists_wordAssign_of_valid hy'
  obtain ⟨s, rfl⟩ := exists_wordAssign_of_valid hx
  rw [sumOver_eq_sum_wordAssign, sumOver_eq_sum_wordAssign]
  have e := congrFun (congrFun (comm ⟨j, hj⟩ ⟨i, hi⟩) s') s
  simp only [Matrix.mul_apply, passageBlock_letterWordPassage] at e
  simpa only [read] using e

/-- **Natural states in the coordinates of the table from matrix naturality.** A vector on the
assignments of a word on which every block of the passage of the word acts as the identity on
the diagonal and as zero off it is, read on index lists, a natural state. -/
theorem isNaturalState_of_blocks
    (P : (x : Letter) → Matrix (Fin (dim x.1) × Fin q) (Fin q × Fin (dim x.1)) ℂ) (W : Word)
    (v : WordAssign dim W → ℂ) (t : List ℕ → ℂ)
    (read : ∀ s, t (WordAssign.toList W s) = v s)
    (comm : ∀ j i : Fin q, passageBlock (letterWordPassage P W) j i *ᵥ v = if j = i then v else 0) :
    IsNaturalState dim q (fun x => natBlock (P x)) W t := by
  intro i j hi hj y' hy'
  obtain ⟨s', rfl⟩ := exists_wordAssign_of_valid hy'
  rw [sumOver_eq_sum_wordAssign]
  have e := congrFun (comm ⟨j, hj⟩ ⟨i, hi⟩) s'
  simp only [Matrix.mulVec, dotProduct, passageBlock_letterWordPassage] at e
  simp only [read]
  rw [e]
  by_cases h : j = i
  · subst h; simp
  · have : (⟨j, hj⟩ : Fin q) ≠ ⟨i, hi⟩ := fun e => h (congrArg Fin.val e)
    simp [h, this]

end SymPlGH.Record.Direct
