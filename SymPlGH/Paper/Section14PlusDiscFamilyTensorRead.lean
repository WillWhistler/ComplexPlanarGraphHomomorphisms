module

public import SymPlGH.Paper.Section14PlusPartialDen
public import SymPlGH.Paper.Section14RecordPlusEntryDecoderLeafBend

/-!
# A prescribed reader tensored with a word (Lemma 14.36)

In the sum at the unit the two matrix factors are a completed identity and
the left extension of the selected reader. The reader on the left uses the
lift across the entire word to its right.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
open scoped BigOperators

variable {L : PlanarCounting.Statement.ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)
  {n : ℕ} {S : CouponSignature n} (dim : Fin n → ℕ) {H : Type} [Group H] (σ : Fin n → H)
  (P : H → ∀ a, RefPassage R.Reg (Fin (dim a)) L.K)
  (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) L.K)
  (B : H → Matrix R.Reg R.Reg L.K) {readers : Fin n → ℕ}
  (Θ : H → ∀ a, Fin (readers a) → Matrix (R.Reg × WordIdx dim [a]) (R.Reg × WordIdx dim [a]) L.K)
  {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, readers a ≤ d)

/-- Reading the last letter beside an identity on the word to its left. -/
def denReadR (ρ : H) (Y : List (Fin n)) (a : Fin n) (i : Fin (readers a)) :
    Matrix (R.Reg × WordIdx dim (Y ++ [a])) (R.Reg × WordIdx dim (Y ++ [a])) L.K :=
  let PY := wordPassageAt σ P Y (leftLift σ Y (leftLift σ [a] ρ))
  (tensorConjAt (R.regAlgebra laws) (wordPassageAt σ P Y (leftLift σ (Y ++ [a]) ρ)) PY
    (completion (R.regAlgebra laws) PY PY 1)
    (leftExtend (R.regAlgebra laws) (Θ (leftLift σ [a] ρ) a i))).submatrix
      (Equiv.prodCongr (Equiv.refl _) (appendEquiv dim Y [a]))
      (Equiv.prodCongr (Equiv.refl _) (appendEquiv dim Y [a]))

/-- Reading the first letter beside an identity on the word to its right. -/
def denReadL (ρ : H) (Y : List (Fin n)) (a : Fin n) (i : Fin (readers a)) :
    Matrix (R.Reg × WordIdx dim ([a] ++ Y)) (R.Reg × WordIdx dim ([a] ++ Y)) L.K :=
  let PY := wordPassageAt σ P Y (leftLift σ Y ρ)
  (tensorConjAt (R.regAlgebra laws) (wordPassageAt σ P [a] (leftLift σ ([a] ++ Y) ρ))
    (wordPassageAt σ P [a] (leftLift σ [a] (leftLift σ Y ρ)))
    (leftExtend (R.regAlgebra laws) (Θ (leftLift σ [a] (leftLift σ Y ρ)) a i))
    (completion (R.regAlgebra laws) PY PY 1)).submatrix
      (Equiv.prodCongr (Equiv.refl _) (appendEquiv dim [a] Y))
      (Equiv.prodCongr (Equiv.refl _) (appendEquiv dim [a] Y))

local notation "𝐃" => partDen R laws dim σ P mat B Θ code hr

theorem partDen_tensor_readR (complete : ∀ t, ∑ g, R.conjResolution (B t) g = 1)
    (readers_complete : ∀ l a, ∑ i, Θ l a i = 1) (ρ : H) (Y : List (Fin n)) (a : Fin n)
    (i : Fin (readers a)) :
    𝐃 ρ (Expr.tensor (Expr.id Y) (Expr.read a))
      (fun j => if j = 3 then some (Expr.readerLetter hr i) else none) =
    denReadR R laws dim σ P Θ ρ Y a i := by
  let c : ℕ → Option (Fin d) := fun j => if j = 3 then some (Expr.readerLetter hr i) else none
  have hL : cArmL (Expr.id (S := S) Y) c = fun _ => none := by
    funext j
    by_cases h : j = 0
    · subst j; rfl
    · change (if j < 1 then c (1 + j) else none) = none
      rw [ite_eq_right (by omega)]
  have hR : ∀ j, 1 < j → cArmR (Expr.id (S := S) Y) c j = none := by
    intro j hj
    simp only [cArmR, Expr.arity, c]
    rw [ite_eq_right (by omega)]
  rw [partDen_tensor R laws dim σ P mat B Θ code hr complete ρ _ _ c rfl, hL,
    partTerm_free code hr _ dim σ P mat _ Θ complete readers_complete,
    partTerm_read code hr _ dim σ P mat _ Θ complete ρ a _ i rfl rfl hR]
  rfl

theorem partDen_tensor_readL (complete : ∀ t, ∑ g, R.conjResolution (B t) g = 1)
    (readers_complete : ∀ l a, ∑ i, Θ l a i = 1) (ρ : H) (Y : List (Fin n)) (a : Fin n)
    (i : Fin (readers a)) :
    𝐃 ρ (Expr.tensor (Expr.read a) (Expr.id Y))
      (fun j => if j = 2 then some (Expr.readerLetter hr i) else none) =
    denReadL R laws dim σ P Θ ρ Y a i := by
  let c : ℕ → Option (Fin d) := fun j => if j = 2 then some (Expr.readerLetter hr i) else none
  have hL : ∀ j, 1 < j → cArmL (Expr.read (S := S) a) c j = none := by
    intro j hj
    change (if j < 2 then c (1 + j) else none) = none
    rw [ite_eq_right (by omega)]
  have hR : cArmR (Expr.read (S := S) a) c = fun _ => none := by
    funext j
    simp only [cArmR, Expr.arity, c]
    rw [ite_eq_right (by omega)]
  rw [partDen_tensor R laws dim σ P mat B Θ code hr complete ρ _ _ c rfl, hR,
    partTerm_free code hr _ dim σ P mat _ Θ complete readers_complete,
    partTerm_read code hr _ dim σ P mat _ Θ complete (leftLift σ Y ρ) a _ i rfl rfl hL]
  rfl

/-- Retyping the output word only reindexes the rows. -/
theorem partDen_castTarget (ρ : H) {u v v' : List (Fin n)} (h : v = v')
    (e : Expr S u v) (c : ℕ → Option (Fin d)) :
    𝐃 ρ (castTarget h e) c =
      (𝐃 ρ e c).submatrix (Prod.map id (cast (congrArg (WordIdx dim) h.symm))) id := by
  subst v'
  rfl


end SymPlGH.Paper.Section14Record
