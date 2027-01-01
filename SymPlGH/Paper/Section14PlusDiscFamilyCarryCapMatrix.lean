module

public import SymPlGH.Paper.Section14PlusDiscFamilyTensorRead
public import SymPlGH.Evaluation.Odd.Record.ProbeForcing
public import SymPlGH.Evaluation.Odd.Record.SelectedComplete

/-!
# The two readers adjacent to a cap

The product of the readers on the two sides of a two-letter word is its
lifted selection. If the cap kills all selections off the diagonal, summing
over the opposite side identifies the two readings.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)
  {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {readers : Fin n → ℕ} (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)

local notation "𝐋" => denReadL R laws T.dim T.σ (T.passage laws) (T.liftedReader readers hreaders)
local notation "𝐑" => denReadR R laws T.dim T.σ (T.passage laws) (T.liftedReader readers hreaders)

/-- The left reader acts on the first factor. -/
theorem denReadL_firstOn (ρ : H) (Y : List (Fin n)) (a : Fin n) (i : Fin (readers a)) :
    𝐋 ρ Y a i =
      (firstOn (T.liftedReader readers hreaders (leftLift T.σ ([a] ++ Y) ρ) a i)
        (WordIdx T.dim Y)).submatrix
      (Equiv.prodCongr (Equiv.refl _) (appendEquiv T.dim [a] Y))
      (Equiv.prodCongr (Equiv.refl _) (appendEquiv T.dim [a] Y)) := by
  simp only [denReadL, leftLift_append, completion_eq_leftExtend, conjugate_one, tensorConjAt_eq,
    atUnit_leftExtend, onSecond_one', Matrix.mul_one, onFirst_mul_passFirst (R := R)]

/-- The right reader is passed through the word on its left. -/
theorem denReadR_passOn (ρ : H) (Y : List (Fin n)) (a : Fin n) (i : Fin (readers a)) :
    𝐑 ρ Y a i =
      (passOn (wordPassageAt T.σ (T.passage laws) Y (leftLift T.σ (Y ++ [a]) ρ))
        (T.liftedReader readers hreaders (leftLift T.σ [a] ρ) a i)).submatrix
      (Equiv.prodCongr (Equiv.refl _) (appendEquiv T.dim Y [a]))
      (Equiv.prodCongr (Equiv.refl _) (appendEquiv T.dim Y [a])) := by
  simp only [denReadR, leftLift_append, completion_eq_leftExtend, conjugate_one, tensorConjAt_eq,
    atUnit_leftExtend, Matrix.one_mul]
  rfl

private theorem submatrix_sum_eq_one {A B : Type} [DecidableEq A] [DecidableEq B] {ι : Type} [Fintype ι]
    (p : A ≃ B) (m : ι → Matrix B B L.K) (hm : ∑ i, m i = 1) :
    ∑ i, (m i).submatrix p p = 1 := by
  rw [← Matrix.submatrix_one_equiv p, ← hm]
  ext x y
  simp [Matrix.sum_apply]

theorem sum_denReadL (ρ : H) (Y : List (Fin n)) (a : Fin n) : ∑ i, 𝐋 ρ Y a i = 1 := by
  simp only [denReadL_firstOn]
  apply submatrix_sum_eq_one (L := L)
  rw [← RecordDatum.firstOn_sum (R := R), T.liftedReader_sum laws readers hreaders,
    RecordDatum.firstOn_one (R := R)]

theorem sum_denReadR (ρ : H) (Y : List (Fin n)) (a : Fin n) : ∑ i, 𝐑 ρ Y a i = 1 := by
  simp only [denReadR_passOn]
  apply submatrix_sum_eq_one (L := L)
  rw [← RecordDatum.passOn_sum (R := R), T.liftedReader_sum laws readers hreaders, passOn_one]

private theorem selAtL_single (l : H) (a : Fin n) (i : Fin (readers a)) :
    T.selAtL laws [a] l (fun _ => i.val) = T.liftedReader readers hreaders l a i := by
  rw [T.selAtL_cons, T.selAtL_nil, passOn_one, Matrix.mul_one, T.liftedReader_eq_readerAtL hreaders]
  ext ⟨r, x, ⟨⟩⟩ ⟨s, y, ⟨⟩⟩
  simp [firstOn]

/-- On a two-letter word the two readings multiply to the lifted selection. -/
theorem denReadL_mul_denReadR (ρ : H) (a b : Fin n) (i : Fin (readers a)) (j : Fin (readers b)) :
    𝐋 ρ [b] a i * 𝐑 ρ [a] b j =
      T.selAtL laws ([a] ++ [b]) (leftLift T.σ ([a] ++ [b]) ρ) (fun k => if k = 0 then i.val else j.val) := by
  have h : R.appendPos (T.word [a] (leftLift T.σ ([a] ++ [b]) ρ)) (fun _ => i.val) (fun _ => j.val) =
      fun k => if k = 0 then i.val else j.val := by
    funext k
    simp only [appendPos, LiftedLetters.word, List.length_cons, List.length_nil]
    cases k <;> rfl
  rw [← h, T.selAtL_append, wordPerm_mul_leftLift_append, selAtL_single laws T hreaders,
    selAtL_single laws T hreaders, denReadL_firstOn, denReadR_passOn, Matrix.submatrix_mul_equiv]

/-- Every matched pair of readers has the same effect before a diagonal cap. -/
theorem denRead_mates (ρ : H) (a b : Fin n) (N : Matrix (R.Reg × WordIdx T.dim [])
    (R.Reg × WordIdx T.dim ([a] ++ [b])) L.K)
    (hN : ∀ i j : ℕ, i ≠ j → N *
      T.selAtL laws ([a] ++ [b]) (leftLift T.σ ([a] ++ [b]) ρ) (fun k => if k = 0 then i else j) = 0)
    (i : Fin (readers a)) (j : Fin (readers b)) (hij : i.val = j.val) :
    N * 𝐑 ρ [a] b j = N * 𝐋 ρ [b] a i := by
  have hz (r : Fin (readers a)) (s : Fin (readers b)) (hne : r.val ≠ s.val) :
      N * (𝐋 ρ [b] a r * 𝐑 ρ [a] b s) = 0 := by
    rw [denReadL_mul_denReadR, hN _ _ hne]
  trans N * (𝐋 ρ [b] a i * 𝐑 ρ [a] b j)
  · calc
      _ = N * ((∑ r, 𝐋 ρ [b] a r) * 𝐑 ρ [a] b j) := by
        rw [sum_denReadL, Matrix.one_mul]
      _ = _ := by
        rw [Matrix.sum_mul, Matrix.mul_sum]
        exact Fintype.sum_eq_single i fun r hr => hz r j fun h => hr (Fin.ext (h.trans hij.symm))
  · symm
    calc
      _ = N * (𝐋 ρ [b] a i * (∑ s, 𝐑 ρ [a] b s)) := by
        rw [sum_denReadR, Matrix.mul_one]
      _ = _ := by
        rw [Matrix.mul_sum, Matrix.mul_sum]
        exact Fintype.sum_eq_single j fun s hs => hz i s fun h => hs (Fin.ext (h.symm.trans hij))

end SymPlGH.Paper.Section14Record
