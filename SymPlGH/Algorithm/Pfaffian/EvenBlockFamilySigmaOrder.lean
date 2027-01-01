module

public import SymPlGH.Algorithm.Pfaffian.EvenBlockFamilySigma
/-!
# Numeric order of a dependent Pfaffian block family

The first block occupies the initial numeric segment and the tail
follows it. These laws also cover empty and zero-size blocks.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian
open scoped Classical
variable {K : Type} [Field K]
/-- The index equivalence of a block family sends an index of the first block to that block. -/
theorem evenBlockFamilyIndexEquiv_cons_left
    (block : EvenSkewBlock K) (rest : List (EvenSkewBlock K))
    (i : Fin (2 * block.pairs)) :
    evenBlockFamilyIndexEquiv (block :: rest)
      (Fin.cast (by simp [evenBlockFamilyPairs]; omega :
        2 * block.pairs + 2 * evenBlockFamilyPairs rest =
          2 * evenBlockFamilyPairs (block :: rest))
        (finSumFinEquiv (Sum.inl i))) = Sum.inl i := by
  let hrec : 2 * evenBlockFamilyPairs (block :: rest) =
      2 * block.pairs + 2 * evenBlockFamilyPairs rest := by
    simp only [evenBlockFamilyPairs]
    omega
  change
    ((finCongr hrec).trans
      (finSumFinEquiv.symm.trans
        (Equiv.sumCongr (Equiv.refl _)
          (evenBlockFamilyIndexEquiv rest))))
      (Fin.cast (by simp [evenBlockFamilyPairs]; omega) (finSumFinEquiv (.inl i))) =
      Sum.inl i
  simp [Equiv.trans_apply, finCongr_apply,
    Fin.cast_cast, Fin.cast_eq_self]
/-- The index equivalence of a block family sends an index past the first block into the rest of
    the family. -/
theorem evenBlockFamilyIndexEquiv_cons_right
    (block : EvenSkewBlock K) (rest : List (EvenSkewBlock K))
    (i : Fin (2 * evenBlockFamilyPairs rest)) :
    evenBlockFamilyIndexEquiv (block :: rest)
      (Fin.cast (by simp [evenBlockFamilyPairs]; omega :
        2 * block.pairs + 2 * evenBlockFamilyPairs rest =
          2 * evenBlockFamilyPairs (block :: rest))
        (finSumFinEquiv (Sum.inr i))) =
      Sum.inr (evenBlockFamilyIndexEquiv rest i) := by
  let hrec : 2 * evenBlockFamilyPairs (block :: rest) =
      2 * block.pairs + 2 * evenBlockFamilyPairs rest := by
    simp only [evenBlockFamilyPairs]
    omega
  change
    ((finCongr hrec).trans
      (finSumFinEquiv.symm.trans
        (Equiv.sumCongr (Equiv.refl _)
          (evenBlockFamilyIndexEquiv rest))))
      (Fin.cast (by simp [evenBlockFamilyPairs]; omega) (finSumFinEquiv (.inr i))) =
      Sum.inr (evenBlockFamilyIndexEquiv rest i)
  simp [Equiv.trans_apply, finCongr_apply,
    Fin.cast_cast, Fin.cast_eq_self]
/-- For a family `block :: rest`, the sigma equivalence sends an index `i` of the first block to
    `⟨0, i⟩`. -/
theorem evenBlockFamilySigmaFinEquiv_cons_left
    (block : EvenSkewBlock K) (rest : List (EvenSkewBlock K))
    (i : Fin (2 * block.pairs)) :
    evenBlockFamilySigmaFinEquiv (block :: rest)
      (Fin.cast (by simp [evenBlockFamilyPairs]; omega :
        2 * block.pairs + 2 * evenBlockFamilyPairs rest =
          2 * evenBlockFamilyPairs (block :: rest))
        (finSumFinEquiv (Sum.inl i))) =
      (⟨0, i⟩ : Σ idx : Fin (block :: rest).length,
        Fin (2 * ((block :: rest).get idx).pairs)) := by
  change evenBlockFamilySigmaEquiv (block :: rest)
      (evenBlockFamilyIndexEquiv (block :: rest)
        (Fin.cast (by simp [evenBlockFamilyPairs]; omega)
          (finSumFinEquiv (.inl i)))) = _
  rw [evenBlockFamilyIndexEquiv_cons_left]
  rfl

/-- For a family `block :: rest`, the sigma equivalence sends an index `i` past the first block to
    the image `⟨k, j⟩` of `i` in `rest`, shifted to `⟨k + 1, j⟩`. -/
theorem evenBlockFamilySigmaFinEquiv_cons_right
    (block : EvenSkewBlock K) (rest : List (EvenSkewBlock K))
    (i : Fin (2 * evenBlockFamilyPairs rest)) :
    evenBlockFamilySigmaFinEquiv (block :: rest)
      (Fin.cast (by simp [evenBlockFamilyPairs]; omega :
        2 * block.pairs + 2 * evenBlockFamilyPairs rest =
          2 * evenBlockFamilyPairs (block :: rest))
        (finSumFinEquiv (Sum.inr i))) =
      (let p := evenBlockFamilySigmaFinEquiv rest i
       ⟨p.1.succ, p.2⟩) := by
  change evenBlockFamilySigmaEquiv (block :: rest)
      (evenBlockFamilyIndexEquiv (block :: rest)
        (Fin.cast (by simp [evenBlockFamilyPairs]; omega)
          (finSumFinEquiv (.inr i)))) = _
  rw [evenBlockFamilyIndexEquiv_cons_right]
  rfl

/-- The numeric order of the finite block family is the literal
flattening of its vertex blocks. -/
theorem evenBlockFamilySigmaFinEquiv_word_flatten
    (blocks : List (EvenSkewBlock K))
    {α : Type}
    (f : (Σ index : Fin blocks.length,
      Fin (2 * (blocks.get index).pairs)) → α) :
    List.ofFn (fun i => f (evenBlockFamilySigmaFinEquiv blocks i)) =
      (List.ofFn fun index : Fin blocks.length =>
        List.ofFn fun mode : Fin (2 * (blocks.get index).pairs) =>
          f ⟨index, mode⟩).flatten := by
  induction blocks with
  | nil => simp [evenBlockFamilyPairs]
  | cons block rest ih =>
      let hlen : 2 * evenBlockFamilyPairs (block :: rest) =
          2 * block.pairs + 2 * evenBlockFamilyPairs rest := by
        simp only [evenBlockFamilyPairs]
        omega
      rw [List.ofFn_succ]
      rw [List.ofFn_congr hlen]
      let F : Fin (2 * block.pairs + 2 * evenBlockFamilyPairs rest) → α :=
        fun i => f (evenBlockFamilySigmaFinEquiv (block :: rest)
          (Fin.cast hlen.symm i))
      change List.ofFn F = _
      have hsplit : F = Fin.append
          (fun i : Fin (2 * block.pairs) => F (finSumFinEquiv (.inl i)))
          (fun j : Fin (2 * evenBlockFamilyPairs rest) => F (finSumFinEquiv (.inr j))) := by
        funext i
        obtain ⟨x | x, rfl⟩ := finSumFinEquiv.surjective i
        · simp [Fin.append_left]
        · simp [Fin.append_right]
      rw [hsplit, List.ofFn_fin_append]
      simp only [List.flatten_cons]
      congr 1
      · congr 1
        funext mode
        exact congrArg f
          (evenBlockFamilySigmaFinEquiv_cons_left block rest mode)
      · have htail :
            (fun j : Fin (2 * evenBlockFamilyPairs rest) =>
              F (finSumFinEquiv (.inr j))) =
            (fun j =>
              let p := evenBlockFamilySigmaFinEquiv rest j
              f ⟨p.1.succ, p.2⟩) := by
            funext j
            exact congrArg f
              (evenBlockFamilySigmaFinEquiv_cons_right block rest j)
        rw [htail]
        exact ih (fun p => f ⟨p.1.succ, p.2⟩)
end SymPlGH.Algorithm.Pfaffian
