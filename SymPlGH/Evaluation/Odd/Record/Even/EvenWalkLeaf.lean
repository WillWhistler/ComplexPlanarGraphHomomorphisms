module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkWord
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStrandFlow

/-!
# The occurrences, readers and reader layers read as one block

Lemma 14.37. The evaluator reads an occurrence, a reader and an occurrence read at
its output as one leaf at the selected word of its input; a layer of readers is the tensor product of the leaves of
its readers and of the identity leaf of the empty word, and its output the slots of its readers followed by the rest
of its input. On the slots of the tuple of variables these are folds over the letters of the layer (`selCol`,
`selLetters`): `selCol_eq`, `selLetters_eq`. An occurrence read at its output reads its input only through its
selected word (`leafC_den`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion readsOn)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

section Layer

variable {d : ℕ} (T : EvenTables M hsize Λ val)
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry)

/-- **The column of a layer of readers** at the slots of a tuple and an input word: the leaf of the first reader
tensored with the column of the rest, the empty layer the identity leaf of the empty word. -/
def selCol (h : R.Perms) : List (Fin R.letters) → List (Fin d) → SelWord R → Option (Fin M.blocks → T.Entry)
  | [], _, su => some fun c => leaf (Expr.id ([] : List (Fin R.letters))) (1 : R.Perms) h su c
  | a :: w, t :: ys, su =>
      if ht : t.val < R.readerCount a then
        (selCol h w ys (su.drop 1)).map fun col c =>
          T.tensE (fun c₁ => leaf (Expr.read (S := R.signature) a) ((1 : R.Perms), ⟨t.val, ht⟩) h (su.take 1) c₁)
            (col c)
      else none
  | _ :: _, [], _ => none

/-- **The slots of a layer of readers** at the slots of a tuple. -/
def selLetters : List (Fin R.letters) → List (Fin d) → Option (SelWord R)
  | [], _ => some []
  | a :: w, t :: ys =>
      if ht : t.val < R.readerCount a then (selLetters w ys).map fun s => ⟨a, ⟨t.val, ht⟩⟩ :: s else none
  | _ :: _, [] => none

/-- The labels of the reads of a word read from a tuple have top label `1`. -/
theorem topLabel_readsLabels : ∀ (ls : List (Fin R.letters)) (ys : List (Fin d))
    (ℓ : Expr.Labels R.Perms R.readerCount (readsOn (S := R.signature) ls)), readsLabels ls ys = some ℓ →
    R.topLabel (readsOn (S := R.signature) ls) ℓ = 1
  | [], _, ℓ, h => by
      simp only [readsLabels] at h
      have hℓ := Option.some.inj h
      subst hℓ
      rfl
  | a :: w, t :: ys, ℓ, h => by
      simp only [readsLabels] at h
      split_ifs at h with ht
      obtain ⟨ℓw, _, rfl⟩ := Option.map_eq_some_iff.mp h
      rfl
  | _ :: _, [], _, h => by simp [readsLabels] at h

/-- **The evaluator at a layer of readers is the fold of its readers.** -/
theorem selCol_eq (h : R.Perms) : ∀ (ls : List (Fin R.letters)) (ys : List (Fin d)) (su : SelWord R),
    (readsLabels ls ys).map (fun ℓ c => T.evalE couponOut carries leaf (readsOn ls) ℓ h su c) =
      selCol T leaf h ls ys su
  | [], ys, su => by
      simp only [readsLabels, selCol]
      rfl
  | a :: w, t :: ys, su => by
      simp only [readsLabels, selCol]
      split_ifs with ht
      · rw [← selCol_eq h w ys (su.drop 1)]
        rcases e : readsLabels w ys with _ | ℓw
        · rfl
        · show some _ = some _
          congr 1
          funext c
          change T.tensE (fun c₁ => leaf (Expr.read a) ((1 : R.Perms), ⟨t.val, ht⟩)
            (R.topLabel (readsOn (S := R.signature) w) ℓw * h) (su.take [a].length) c₁)
            (T.evalE couponOut carries leaf (readsOn w) ℓw h (su.drop [a].length) c) = _
          rw [topLabel_readsLabels w ys ℓw e, one_mul]
          rfl
      · rfl
  | _ :: _, [], su => rfl

/-- **The slots of a layer of readers** are its output at the empty word. -/
theorem selLetters_eq : ∀ (ls : List (Fin R.letters)) (ys : List (Fin d)),
    (readsLabels ls ys).map (fun ℓ => outSel couponOut (readsOn ls) ℓ []) = selLetters ls ys
  | [], ys => by simp [readsLabels, selLetters, readsOn, outSel]
  | a :: w, t :: ys => by
      simp only [readsLabels, selLetters]
      split_ifs with ht
      · rw [← selLetters_eq w ys]
        rcases readsLabels w ys with _ | ℓw
        · rfl
        · show some _ = some _
          congr 1
      · rfl
  | _ :: _, [] => rfl

end Layer

section Occ

variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)
  (ws : SymPlGH.Record.Direct.WordProgram) (T : EvenTables M hsize Λ val)
  (leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry)
  (X : CompressedExpansion R.signature)

/-- **An occurrence read at its output reads its input only through its selected word.** -/
theorem leafC_den (A : SelAlg R) (c : CExpr R.signature) (y : List (Fin d)) (h : R.Perms) (σ : A.Sel)
    (col : Fin M.blocks) :
    leafC code hr ws A T leaf X c y h σ col = leafC code hr ws (SelAlg.explicit R) T leaf X c y h (A.den σ) col := by
  unfold leafC
  rfl

end Occ

end SymPlGH.Evaluation.Odd.Record.EvenProg
