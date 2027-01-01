module

public import SymPlGH.Paper.Section14WrapCrossDual
public import SymPlGH.Paper.Section14PlusDiscRuleShapesC2CrossLeavesTyped

/-!
# The bent dual colour passing a letter, with two dual colour letters (Lemma 14.51)

In the proof of Lemma 14.51 the crossings of a wrapping letter with the colour wires of the port are unitary and
respect the numbered parts number by number. The dual colour passing a one-letter port is the colour passing the letter
from its right, bent along the cup and the cap of the colour; at a typed datum the dual colour has one letter at the
input and another at the output (`crossDualGX`). Its value is the bent crossing `bentCrossMatG` of the values of its
three pieces (`unitOf_crossDualGX`).

* `bentCrossMatG_letter`: when the cup is left linear, the cap right linear, and the crossing left linear and carries
  the reader of the letter from its first input letter to its last output letter, the bent crossing carries the reader
  of the letter from its last input letter to its first output letter.
* `bentCrossMatG_one_kron`: when the three pieces are `1 ⊗ N`, so is the bent crossing, with `N` the bent crossing of
  the plain matrices (`bentPlainG`).
* `bentPlainG_apply_genuine`, `bentPlainG_mul_conj`: at the genuine cup and cap the plain bent crossing has the entries
  of the crossing with its colour legs exchanged, and it is a coisometry when the crossing is one with its colour legs
  exchanged.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum SymPlGH.Record.Direct
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

section Plain

variable {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]

omit [Fintype Λ] in
/-- The first-factor extension of `1 ⊗ N` is `1 ⊗ (N ⊗ 1)`. -/
theorem firstOnR_oneKron {Y Y' W : Type} [DecidableEq W] (N : Matrix Y Y' 𝕜) :
    firstOnR ((1 : Matrix Λ Λ 𝕜) ⊗ₖ N) W = (1 : Matrix Λ Λ 𝕜) ⊗ₖ (N ⊗ₖ (1 : Matrix W W 𝕜)) := by
  ext ⟨r, y, w⟩ ⟨r', y', w'⟩
  simp only [firstOnR, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  split_ifs <;> ring

/-- `1 ⊗ N` passed through a passage is `1 ⊗ (1 ⊗ N)`. -/
theorem passOnR_oneKron {Y : Type} [Fintype Y] [DecidableEq Y] (P : RefPassage Λ Y 𝕜) {B C : Type} [Fintype B]
    [DecidableEq B] [Fintype C] [DecidableEq C] (N : Matrix B C 𝕜) :
    passOnR P ((1 : Matrix Λ Λ 𝕜) ⊗ₖ N) = (1 : Matrix Λ Λ 𝕜) ⊗ₖ ((1 : Matrix Y Y 𝕜) ⊗ₖ N) := by
  have key : onSecond Y ((1 : Matrix Λ Λ 𝕜) ⊗ₖ N) * passFirst P C =
      passFirst P B * ((1 : Matrix Λ Λ 𝕜) ⊗ₖ ((1 : Matrix Y Y 𝕜) ⊗ₖ N)) := by
    ext ⟨y, r, b⟩ ⟨r', y', c⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, onSecond, passFirst, Matrix.of_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
      Finset.sum_const_zero]
    ring
  unfold passOnR
  rw [Matrix.mul_assoc, key, ← Matrix.mul_assoc, passFirstInv_mul, Matrix.one_mul]

omit [Fintype Λ] in
/-- `1 ⊗ N` read in other coordinates of its second factor is `1 ⊗ N` read there. -/
theorem one_kron_submatrix_prodCongr {Y Y' Z Z' : Type} (N : Matrix Y Y' 𝕜) (e : Z ≃ Y) (e' : Z' ≃ Y') :
    ((1 : Matrix Λ Λ 𝕜) ⊗ₖ N).submatrix (Equiv.prodCongr (Equiv.refl Λ) e) (Equiv.prodCongr (Equiv.refl Λ) e') =
      (1 : Matrix Λ Λ 𝕜) ⊗ₖ N.submatrix e e' := by
  ext ⟨r, z⟩ ⟨r', z'⟩
  simp

end Plain

section Bent

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The bent crossing of the dual colour with two dual colour letters**: the cap of `c'₀ c` beside the identities,
the colour passing the letter from its right between the identities of `c'₀` and `c'₁`, and the cup of `c₁ c'₁` beside
the identities, for the values `Ucup`, `UL`, `Ucap` of the three pieces. -/
def bentCrossMatG {a c c₁ c'₀ c'₁ : Fin R.letters}
    (Ucup : Matrix (R.Reg × WordIdx R.letterDim [c₁, c'₁]) (R.Reg × WordIdx R.letterDim []) L.K)
    (UL : Matrix (R.Reg × WordIdx R.letterDim ([c] ++ [a])) (R.Reg × WordIdx R.letterDim ([] ++ [a, c₁])) L.K)
    (Ucap : Matrix (R.Reg × WordIdx R.letterDim []) (R.Reg × WordIdx R.letterDim [c'₀, c]) L.K) :
    Matrix (R.Reg × WordIdx R.letterDim ([] ++ ([a] ++ [c'₁]))) (R.Reg × WordIdx R.letterDim ([c'₀] ++ ([a] ++ [])))
      L.K :=
  (firstOnR Ucap (WordIdx R.letterDim ([a] ++ [c'₁]))).submatrix (catEquiv [] ([a] ++ [c'₁]))
    (catEquiv [c'₀, c] ([a] ++ [c'₁]))
  * (@id (Matrix (R.Reg × WordIdx R.letterDim ([c'₀, c] ++ ([a] ++ [c'₁])))
      (R.Reg × WordIdx R.letterDim ([c'₀] ++ ([a] ++ [c₁, c'₁]))) L.K) (R.extLR laws [c'₀] [c'₁] UL))
  * (passOnR (wordPassage (R.refPassage laws) [c'₀]) ((passOnR (wordPassage (R.refPassage laws) [a]) Ucup).submatrix
      (catEquiv [a] [c₁, c'₁]) (catEquiv [a] []))).submatrix (catEquiv [c'₀] ([a] ++ [c₁, c'₁]))
      (catEquiv [c'₀] ([a] ++ []))

/-- **The value of the dual colour passing a letter, with two dual colour letters**, is the bent crossing of the values
of its pieces. -/
theorem unitOf_crossDualGX {a c c₁ c'₀ c'₁ : Fin R.letters} (cA : OExpr R.signature [] [c₁, c'₁])
    (Lx : OExpr R.signature ([] ++ [a, c₁]) ([c] ++ [a])) (kA : OExpr R.signature [c'₀, c] [])
    (ℓ : Expr.Labels R.Perms R.readerCount (Section14Record.crossDualGX cA Lx kA))
    (hc : R.ConsistentNode laws (Section14Record.crossDualGX cA Lx kA) ℓ) :
    R.unitOf laws (Section14Record.crossDualGX cA Lx kA) ℓ =
      bentCrossMatG laws (R.unitOf laws cA ℓ.2.1.2.2.2.2) (R.unitOf laws Lx ℓ.2.2.2.1.2.2.2.1)
        (R.unitOf laws kA ℓ.2.2.2.2.2.1) := by
  have hcA := hc.1
  have hcB := hc.2.1.1
  have hcC := hc.2.1.2.1
  have hg1 : R.unitOf laws (Expr.tensor (Expr.id [a]) (Expr.id [c'₁])) ℓ.2.2.2.2.2.2 = 1 := by
    rw [R.unitOf_tensor_id_left laws [a] (Expr.id [c'₁]) _ hcC.2.1, R.unitOf_id laws [c'₁] _ hcC.2.1.2.1, passOnR_one,
      Matrix.submatrix_one_equiv]
  unfold Section14Record.crossDualGX
  rw [R.unitOf_comp laws _ _ ℓ hc]
  erw [R.unitOf_comp laws _ _ ℓ.2.2 hc.2.1]
  erw [R.unitOf_tensor_id_left laws [c'₀] _ ℓ.2.1 hcA, R.unitOf_tensor_id_left laws [a] cA ℓ.2.1.2.2 hcA.2.1,
    R.unitOf_tensor_id_id laws [c'₀] [c'₁] Lx ℓ.2.2.2.1 hcB,
    R.unitOf_tensor_one_right laws kA _ ℓ.2.2.2.2 hcC hg1]
  rfl

/-- Readers multiplying a passed map on the right are readers of the layer. -/
theorem passOnR_mul_sel (w : List (Fin R.letters)) {u v : List (Fin R.letters)} (s : ℕ → Option ℕ)
    (X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) :
    (passOnR (wordPassage (R.refPassage laws) w) (X * R.selAtO laws u s)).submatrix (catEquiv w v) (catEquiv w u) =
      (passOnR (wordPassage (R.refPassage laws) w) X).submatrix (catEquiv w v) (catEquiv w u) *
        R.selAtO laws (w ++ u) (R.appendPosO w (fun _ => none) s) := by
  rw [R.selAtO_append_none_left laws, Matrix.submatrix_mul_equiv, ← passOnR_eq_passOn, passOnR_mul]

/-- **The bent crossing carries the reader of the letter** (Lemma 14.51: the crossings respect the numbered parts
number by number): when the cup is left linear, the cap right linear, and the crossing left linear and carries the
reader of the letter at every slot from its first input letter to its last output letter, the bent crossing carries
the reader of the letter at every slot from its last input letter to its first output letter. -/
theorem bentCrossMatG_letter {a c c₁ c'₀ c'₁ : Fin R.letters}
    (Ucup : Matrix (R.Reg × WordIdx R.letterDim [c₁, c'₁]) (R.Reg × WordIdx R.letterDim []) L.K)
    (UL : Matrix (R.Reg × WordIdx R.letterDim ([c] ++ [a])) (R.Reg × WordIdx R.letterDim ([] ++ [a, c₁])) L.K)
    (Ucap : Matrix (R.Reg × WordIdx R.letterDim []) (R.Reg × WordIdx R.letterDim [c'₀, c]) L.K)
    (hcup : R.LeftLinR laws Ucup)
    (hcap : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) [c'₀, c])
      (wordPassage (R.refPassage laws) []) Ucap)
    (hsq : ∀ n : ℕ, UL * R.selAtO laws ([] ++ [a, c₁]) (optPos [some n, none]) =
      R.selAtO laws ([c] ++ [a]) (optPos [none, some n]) * UL) (n : ℕ) :
    bentCrossMatG laws Ucup UL Ucap * R.selAtO laws ([c'₀] ++ ([a] ++ [])) (optPos [none, some n]) =
      R.selAtO laws ([] ++ ([a] ++ [c'₁])) (optPos [some n, none]) * bentCrossMatG laws Ucup UL Ucap := by
  -- the cup layer
  have hin : (passOnR (wordPassage (R.refPassage laws) [a]) Ucup).submatrix (catEquiv [a] [c₁, c'₁])
        (catEquiv [a] []) * R.selAtO laws ([a] ++ []) (R.appendPosO [a] (optPos [some n]) (fun _ => none)) =
      R.selAtO laws ([a] ++ [c₁, c'₁]) (R.appendPosO [a] (optPos [some n]) (fun _ => none)) *
        (passOnR (wordPassage (R.refPassage laws) [a]) Ucup).submatrix (catEquiv [a] [c₁, c'₁])
          (catEquiv [a] []) :=
    (R.passOnR_reads_left laws [a] Ucup hcup (optPos [some n])).symm
  have hA : (passOnR (wordPassage (R.refPassage laws) [c'₀]) ((passOnR (wordPassage (R.refPassage laws) [a])
        Ucup).submatrix (catEquiv [a] [c₁, c'₁]) (catEquiv [a] []))).submatrix (catEquiv [c'₀] ([a] ++ [c₁, c'₁]))
        (catEquiv [c'₀] ([a] ++ [])) *
        R.selAtO laws ([c'₀] ++ ([a] ++ [])) (R.appendPosO [c'₀] (fun _ => none)
          (R.appendPosO [a] (optPos [some n]) (fun _ => none))) =
      R.selAtO laws ([c'₀] ++ ([a] ++ [c₁, c'₁])) (R.appendPosO [c'₀] (fun _ => none)
          (R.appendPosO [a] (optPos [some n]) (fun _ => none))) *
        (passOnR (wordPassage (R.refPassage laws) [c'₀]) ((passOnR (wordPassage (R.refPassage laws) [a])
          Ucup).submatrix (catEquiv [a] [c₁, c'₁]) (catEquiv [a] []))).submatrix
          (catEquiv [c'₀] ([a] ++ [c₁, c'₁])) (catEquiv [c'₀] ([a] ++ [])) := by
    rw [← passOnR_mul_sel laws, hin, passOnR_sel_mul]
  -- the crossing layer
  have hB : R.extLR laws [c'₀] [c'₁] UL *
        R.selAtO laws ([c'₀] ++ (([] ++ [a, c₁]) ++ [c'₁])) (R.appendPosO [c'₀] (fun _ => none)
          (R.appendPosO ([] ++ [a, c₁]) (optPos [some n, none]) (fun _ => none))) =
      R.selAtO laws ([c'₀] ++ (([c] ++ [a]) ++ [c'₁])) (R.appendPosO [c'₀] (fun _ => none)
          (R.appendPosO ([c] ++ [a]) (optPos [none, some n]) (fun _ => none))) * R.extLR laws [c'₀] [c'₁] UL := by
    rw [← R.extLR_selAtO laws, ← R.extLR_selAtO laws, R.extLR_mul laws, R.extLR_mul laws, hsq n]
  -- the cap layer
  have hC : R.selAtO laws ([] ++ ([a] ++ [c'₁])) (R.appendPosO [] (fun _ => none) (optPos [some n, none])) *
        (firstOnR Ucap (WordIdx R.letterDim ([a] ++ [c'₁]))).submatrix (catEquiv [] ([a] ++ [c'₁]))
          (catEquiv [c'₀, c] ([a] ++ [c'₁])) =
      (firstOnR Ucap (WordIdx R.letterDim ([a] ++ [c'₁]))).submatrix (catEquiv [] ([a] ++ [c'₁]))
          (catEquiv [c'₀, c] ([a] ++ [c'₁])) *
        R.selAtO laws ([c'₀, c] ++ ([a] ++ [c'₁])) (R.appendPosO [c'₀, c] (fun _ => none) (optPos [some n, none])) :=
    R.firstOnR_reads_right laws ([a] ++ [c'₁]) Ucap hcap (optPos [some n, none])
  -- the positions
  have e1 : R.selAtO laws ([c'₀] ++ ([a] ++ [])) (optPos [none, some n]) =
      R.selAtO laws ([c'₀] ++ ([a] ++ [])) (R.appendPosO [c'₀] (fun _ => none)
        (R.appendPosO [a] (optPos [some n]) (fun _ => none))) :=
    R.selAtO_congr laws _ _ _ fun k hk => by
      rcases k with _ | _ | k <;> simp [RecordDatum.appendPosO, optPos] at hk ⊢
  have e2 : R.selAtO laws ([c'₀] ++ ([a] ++ [c₁, c'₁])) (R.appendPosO [c'₀] (fun _ => none)
        (R.appendPosO [a] (optPos [some n]) (fun _ => none))) =
      R.selAtO laws ([c'₀] ++ (([] ++ [a, c₁]) ++ [c'₁])) (R.appendPosO [c'₀] (fun _ => none)
          (R.appendPosO ([] ++ [a, c₁]) (optPos [some n, none]) (fun _ => none))) :=
    R.selAtO_congr laws _ _ _ fun k hk => by
      rcases k with _ | _ | _ | _ | k <;> simp [RecordDatum.appendPosO, optPos] at hk ⊢
  have e3 : R.selAtO laws ([c'₀] ++ (([c] ++ [a]) ++ [c'₁])) (R.appendPosO [c'₀] (fun _ => none)
          (R.appendPosO ([c] ++ [a]) (optPos [none, some n]) (fun _ => none))) =
      R.selAtO laws ([c'₀, c] ++ ([a] ++ [c'₁])) (R.appendPosO [c'₀, c] (fun _ => none) (optPos [some n, none])) :=
    R.selAtO_congr laws _ _ _ fun k hk => by
      rcases k with _ | _ | _ | _ | k <;> simp [RecordDatum.appendPosO, optPos] at hk ⊢
  have e4 : R.selAtO laws ([] ++ ([a] ++ [c'₁])) (optPos [some n, none]) =
      R.selAtO laws ([] ++ ([a] ++ [c'₁])) (R.appendPosO [] (fun _ => none) (optPos [some n, none])) :=
    R.selAtO_congr laws _ _ _ fun k hk => by
      rcases k with _ | _ | k <;> simp [RecordDatum.appendPosO, optPos] at hk ⊢
  unfold bentCrossMatG
  rw [e1, Matrix.mul_assoc, hA, e2, ← Matrix.mul_assoc, Matrix.mul_assoc _ (@id _ _), id, hB, e3, ← Matrix.mul_assoc,
    ← hC, e4]
  simp only [Matrix.mul_assoc]

/-- **The bent crossing of plain matrices**: `bentCrossMatG` of `1 ⊗ cupN`, `1 ⊗ BLN`, `1 ⊗ capN` is `1` beside this
matrix (`bentCrossMatG_one_kron`). -/
def bentPlainG {a c c₁ c'₀ c'₁ : Fin R.letters}
    (cupN : Matrix (WordIdx R.letterDim [c₁, c'₁]) (WordIdx R.letterDim []) L.K)
    (BLN : Matrix (WordIdx R.letterDim ([c] ++ [a])) (WordIdx R.letterDim ([] ++ [a, c₁])) L.K)
    (capN : Matrix (WordIdx R.letterDim []) (WordIdx R.letterDim [c'₀, c]) L.K) :
    Matrix (WordIdx R.letterDim ([] ++ ([a] ++ [c'₁]))) (WordIdx R.letterDim ([c'₀] ++ ([a] ++ []))) L.K :=
  (capN ⊗ₖ (1 : Matrix (WordIdx R.letterDim ([a] ++ [c'₁])) (WordIdx R.letterDim ([a] ++ [c'₁])) L.K)).submatrix
      (appendEquiv R.letterDim [] ([a] ++ [c'₁])) (appendEquiv R.letterDim [c'₀, c] ([a] ++ [c'₁]))
  * (@id (Matrix (WordIdx R.letterDim ([c'₀, c] ++ ([a] ++ [c'₁]))) (WordIdx R.letterDim ([c'₀] ++ ([a] ++ [c₁, c'₁])))
      L.K) (((1 : Matrix (WordIdx R.letterDim [c'₀]) (WordIdx R.letterDim [c'₀]) L.K) ⊗ₖ
        ((BLN ⊗ₖ (1 : Matrix (WordIdx R.letterDim [c'₁]) (WordIdx R.letterDim [c'₁]) L.K)).submatrix
          (appendEquiv R.letterDim ([c] ++ [a]) [c'₁]) (appendEquiv R.letterDim ([] ++ [a, c₁]) [c'₁]))).submatrix
        (appendEquiv R.letterDim [c'₀] (([c] ++ [a]) ++ [c'₁]))
        (appendEquiv R.letterDim [c'₀] (([] ++ [a, c₁]) ++ [c'₁]))))
  * ((1 : Matrix (WordIdx R.letterDim [c'₀]) (WordIdx R.letterDim [c'₀]) L.K) ⊗ₖ
      (((1 : Matrix (WordIdx R.letterDim [a]) (WordIdx R.letterDim [a]) L.K) ⊗ₖ cupN).submatrix
        (appendEquiv R.letterDim [a] [c₁, c'₁]) (appendEquiv R.letterDim [a] []))).submatrix
      (appendEquiv R.letterDim [c'₀] ([a] ++ [c₁, c'₁])) (appendEquiv R.letterDim [c'₀] ([a] ++ []))

/-- **A bent crossing of plain pieces is plain**: when the three pieces are `1 ⊗ N`, the bent crossing is
`1 ⊗ bentPlainG`. -/
theorem bentCrossMatG_one_kron {a c c₁ c'₀ c'₁ : Fin R.letters}
    (cupN : Matrix (WordIdx R.letterDim [c₁, c'₁]) (WordIdx R.letterDim []) L.K)
    (BLN : Matrix (WordIdx R.letterDim ([c] ++ [a])) (WordIdx R.letterDim ([] ++ [a, c₁])) L.K)
    (capN : Matrix (WordIdx R.letterDim []) (WordIdx R.letterDim [c'₀, c]) L.K) :
    bentCrossMatG laws ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ cupN) ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ BLN)
        ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ capN) =
      (1 : Matrix R.Reg R.Reg L.K) ⊗ₖ bentPlainG cupN BLN capN := by
  unfold bentCrossMatG bentPlainG RecordDatum.extLR
  simp only [catEquiv, id, firstOnR_oneKron, passOnR_oneKron, one_kron_submatrix_prodCongr,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- **The entries of the plain bent crossing**: at the output `(a', o)` and the input `(i, a₀)`, the sum over the
colour legs of the cap, the crossing and the cup. -/
theorem bentPlainG_apply {a c c₁ c'₀ c'₁ : Fin R.letters}
    (cupN : Matrix (WordIdx R.letterDim [c₁, c'₁]) (WordIdx R.letterDim []) L.K)
    (BLN : Matrix (WordIdx R.letterDim ([c] ++ [a])) (WordIdx R.letterDim ([] ++ [a, c₁])) L.K)
    (capN : Matrix (WordIdx R.letterDim []) (WordIdx R.letterDim [c'₀, c]) L.K)
    (a' : Fin (R.letterDim a)) (o : Fin (R.letterDim c'₁)) (i : Fin (R.letterDim c'₀)) (a₀ : Fin (R.letterDim a)) :
    bentPlainG cupN BLN capN (a', (o, ())) (i, (a₀, ())) =
      ∑ x : Fin (R.letterDim c), ∑ y : Fin (R.letterDim c₁),
        capN () (i, (x, ())) * BLN (x, (a', ())) (a₀, (y, ())) * cupN (y, (o, ())) () := by
  simp [bentPlainG, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    appendEquiv, Finset.sum_mul, mul_assoc, ite_and, Finset.sum_ite_irrel]
  rw [Finset.sum_comm]

/-- **The plain bent crossing at the genuine cup and cap** has the entries of the crossing with its colour legs
exchanged: at the output `(a', o)` and the input `(i, a₀)`, the entry of the crossing at the output colour `i` and the
input colour `o`. -/
theorem bentPlainG_apply_genuine {a c c₁ c'₀ c'₁ : Fin R.letters}
    (cupN : Matrix (WordIdx R.letterDim [c₁, c'₁]) (WordIdx R.letterDim []) L.K)
    (BLN : Matrix (WordIdx R.letterDim ([c] ++ [a])) (WordIdx R.letterDim ([] ++ [a, c₁])) L.K)
    (capN : Matrix (WordIdx R.letterDim []) (WordIdx R.letterDim [c'₀, c]) L.K)
    (hcup : ∀ y o, cupN (y, (o, ())) () = if y.val = o.val then 1 else 0)
    (hcap : ∀ i x, capN () (i, (x, ())) = if i.val = x.val then 1 else 0)
    (e₀ : R.letterDim c'₀ = R.letterDim c) (e₁ : R.letterDim c'₁ = R.letterDim c₁)
    (a' : Fin (R.letterDim a)) (o : Fin (R.letterDim c'₁)) (i : Fin (R.letterDim c'₀)) (a₀ : Fin (R.letterDim a)) :
    bentPlainG cupN BLN capN (a', (o, ())) (i, (a₀, ())) = BLN (Fin.cast e₀ i, (a', ())) (a₀, (Fin.cast e₁ o, ())) := by
  rw [bentPlainG_apply]
  rw [Finset.sum_eq_single (Fin.cast e₀ i)]
  · rw [Finset.sum_eq_single (Fin.cast e₁ o)]
    · simp [hcup, hcap]
    · intro y _ hy
      have hv : y.val ≠ o.val := fun h => hy (Fin.ext (by simp [h]))
      simp [hcup, hv]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro x _ hx
    have hv : i.val ≠ x.val := fun h => hx (Fin.ext (by simp [h]))
    simp [hcap, hv]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **The plain bent crossing at the genuine cup and cap is a coisometry** when the crossing is one with its colour
legs exchanged: the columns of the crossing at a fixed input colour, read over the output colour and the input letter,
are orthonormal. -/
theorem bentPlainG_mul_conj {a c c₁ c'₀ c'₁ : Fin R.letters} (conj : L.K →+* L.K)
    (cupN : Matrix (WordIdx R.letterDim [c₁, c'₁]) (WordIdx R.letterDim []) L.K)
    (BLN : Matrix (WordIdx R.letterDim ([c] ++ [a])) (WordIdx R.letterDim ([] ++ [a, c₁])) L.K)
    (capN : Matrix (WordIdx R.letterDim []) (WordIdx R.letterDim [c'₀, c]) L.K)
    (hcup : ∀ y o, cupN (y, (o, ())) () = if y.val = o.val then 1 else 0)
    (hcap : ∀ i x, capN () (i, (x, ())) = if i.val = x.val then 1 else 0)
    (e₀ : R.letterDim c'₀ = R.letterDim c) (e₁ : R.letterDim c'₁ = R.letterDim c₁)
    (hB : ∀ (o o₂ : Fin (R.letterDim c₁)) (a' a₂ : Fin (R.letterDim a)),
      ∑ m : Fin (R.letterDim c), ∑ a₀ : Fin (R.letterDim a),
        BLN (m, (a', ())) (a₀, (o, ())) * conj (BLN (m, (a₂, ())) (a₀, (o₂, ()))) =
          if o = o₂ ∧ a' = a₂ then 1 else 0) :
    bentPlainG cupN BLN capN * (bentPlainG cupN BLN capN).transpose.map conj = 1 := by
  ext ⟨a', o, u⟩ ⟨a₂, o₂, u₂⟩
  cases u
  cases u₂
  rw [Matrix.mul_apply]
  refine Eq.trans (Fintype.sum_equiv (Equiv.prodCongr (Equiv.refl (Fin (R.letterDim c'₀)))
      (Equiv.prodPUnit (Fin (R.letterDim a)))) _
      (fun p : Fin (R.letterDim c'₀) × Fin (R.letterDim a) =>
        BLN (Fin.cast e₀ p.1, (a', ())) (p.2, (Fin.cast e₁ o, ())) *
          conj (BLN (Fin.cast e₀ p.1, (a₂, ())) (p.2, (Fin.cast e₁ o₂, ()))))
      (fun ⟨i, a₀, u⟩ => by
        cases u
        simp only [Matrix.map_apply, Matrix.transpose_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map,
          id, Equiv.prodPUnit_apply]
        rw [bentPlainG_apply_genuine cupN BLN capN hcup hcap e₀ e₁,
          bentPlainG_apply_genuine cupN BLN capN hcup hcap e₀ e₁])) ?_
  rw [Fintype.sum_prod_type]
  rw [show (∑ i : Fin (R.letterDim c'₀), ∑ a₀ : Fin (R.letterDim a),
      BLN (Fin.cast e₀ i, (a', ())) (a₀, (Fin.cast e₁ o, ())) *
        conj (BLN (Fin.cast e₀ i, (a₂, ())) (a₀, (Fin.cast e₁ o₂, ())))) =
      ∑ m : Fin (R.letterDim c), ∑ a₀ : Fin (R.letterDim a),
        BLN (m, (a', ())) (a₀, (Fin.cast e₁ o, ())) * conj (BLN (m, (a₂, ())) (a₀, (Fin.cast e₁ o₂, ()))) from
    Fintype.sum_equiv (finCongr e₀) _ _ fun i => rfl]
  rw [hB, Matrix.one_apply]
  have h1 : (Fin.cast e₁ o = Fin.cast e₁ o₂) ↔ o = o₂ :=
    ⟨fun h => Fin.ext (by simpa using congrArg Fin.val h), fun h => h ▸ rfl⟩
  by_cases ho : o = o₂ <;> by_cases ha : a' = a₂ <;> simp [ho, ha, h1]

/-- **A bent crossing of plain pieces has a right inverse** when its plain bent crossing does. -/
theorem bentCrossMatG_rightInv_of_plain {a c c₁ c'₀ c'₁ : Fin R.letters}
    (cupN : Matrix (WordIdx R.letterDim [c₁, c'₁]) (WordIdx R.letterDim []) L.K)
    (BLN : Matrix (WordIdx R.letterDim ([c] ++ [a])) (WordIdx R.letterDim ([] ++ [a, c₁])) L.K)
    (capN : Matrix (WordIdx R.letterDim []) (WordIdx R.letterDim [c'₀, c]) L.K)
    (W : Matrix (WordIdx R.letterDim ([c'₀] ++ ([a] ++ []))) (WordIdx R.letterDim ([] ++ ([a] ++ [c'₁]))) L.K)
    (hW : bentPlainG cupN BLN capN * W = 1) :
    bentCrossMatG laws ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ cupN) ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ BLN)
        ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ capN) * ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ W) = 1 := by
  rw [bentCrossMatG_one_kron, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hW, Matrix.one_kronecker_one]

end Bent

section Identities

/-- **An expression of identities**: no coupon and no reader, only identities composed and juxtaposed. -/
def Expr.IdOnly {n : ℕ} {S : CouponSignature n} : ∀ {u v : List (Fin n)}, Expr S u v → Prop
  | _, _, .coupon _ => False
  | _, _, .id _ => True
  | _, _, .read _ => False
  | _, _, .comp f g => Expr.IdOnly f ∧ Expr.IdOnly g
  | _, _, .tensor f g => Expr.IdOnly f ∧ Expr.IdOnly g

/-- An expression of identities has equal words. -/
theorem Expr.IdOnly.eq {n : ℕ} {S : CouponSignature n} :
    ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.IdOnly e → u = v
  | _, _, .coupon _, h => h.elim
  | _, _, .id _, _ => rfl
  | _, _, .read _, h => h.elim
  | _, _, .comp f g, h => (Expr.IdOnly.eq f h.1).trans (Expr.IdOnly.eq g h.2)
  | _, _, .tensor f g, h => by rw [Expr.IdOnly.eq f h.1, Expr.IdOnly.eq g h.2]

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **An expression of identities has the value one** at every consistent label. -/
theorem unitOf_idOnly : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.IdOnly e →
    ∀ ℓ, R.ConsistentNode laws e ℓ →
      HEq (R.unitOf laws e ℓ) (1 : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim u) L.K)
  | _, _, .coupon _, h, _, _ => h.elim
  | _, _, .id w, _, ℓ, hc => heq_of_eq (R.unitOf_id laws w ℓ hc)
  | _, _, .read _, h, _, _ => h.elim
  | _, _, .comp (v := v) f g, h, ℓ, hc => by
      have hf0 := unitOf_idOnly f h.1 ℓ.2.1 hc.1
      have hg := unitOf_idOnly g h.2 ℓ.2.2 hc.2.1
      have ef := Expr.IdOnly.eq f h.1
      subst ef
      have hf := eq_of_heq hf0
      rw [R.unitOf_comp laws f g ℓ hc, hf, Matrix.mul_one]
      exact hg
  | _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g, h, ℓ, hc => by
      have hf0 := unitOf_idOnly f h.1 ℓ.2.1 hc.1
      have hg0 := unitOf_idOnly g h.2 ℓ.2.2 hc.2.1
      have ef := Expr.IdOnly.eq f h.1
      have eg := Expr.IdOnly.eq g h.2
      subst ef eg
      have hf := eq_of_heq hf0
      have hg := eq_of_heq hg0
      refine heq_of_eq ?_
      rw [R.unitOf_tensor laws f g ℓ hc, tensorConj_eq]
      have hf' : atUnit (R.regAlgebra laws) (R.termOf laws f ℓ.2.1) = 1 := hf
      have hg' : atUnit (R.regAlgebra laws) (R.termOf laws g ℓ.2.2) = 1 := hg
      rw [hf', hg', Matrix.one_mul, onFirst_cinv_eq_passFirstInv]
      change (passOnR (wordPassage (R.refPassage laws) u) 1).submatrix _ _ = 1
      rw [passOnR_one, Matrix.submatrix_one_equiv]

end Identities

section IdentityLayers

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **A map followed by an expression of identities has the value of the map.** -/
theorem unitOf_comp_idOnly_right {u v w : List (Fin R.letters)} (f : Expr R.signature u v) (g : Expr R.signature v w)
    (hg : Expr.IdOnly g) (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp f g))
    (hc : R.ConsistentNode laws (Expr.comp f g) ℓ) :
    HEq (R.unitOf laws (Expr.comp f g) ℓ) (R.unitOf laws f ℓ.2.1) := by
  have h1 := unitOf_idOnly laws g hg ℓ.2.2 hc.2.1
  have ew := Expr.IdOnly.eq g hg
  subst ew
  rw [R.unitOf_comp laws f g ℓ hc, eq_of_heq h1, Matrix.one_mul]

/-- **A map beside the empty identity on its left has the value of the map.** -/
theorem unitOf_tensor_idNil_left {u v : List (Fin R.letters)} (g : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor (Expr.id []) g))
    (hc : R.ConsistentNode laws (Expr.tensor (Expr.id []) g) ℓ) :
    R.unitOf laws (Expr.tensor (Expr.id []) g) ℓ = R.unitOf laws g ℓ.2.2 := by
  rw [R.unitOf_tensor_id_left laws [] g ℓ hc]
  ext ⟨r, p⟩ ⟨r', p'⟩
  simp [passOnR, passFirstInv, onSecond, passFirst, RefPassage.trivial, wordPassage, catEquiv, appendEquiv,
    Matrix.mul_apply, Fintype.sum_prod_type]

/-- **An expression of identities followed by a map has the value of the map.** -/
theorem unitOf_comp_idOnly_left {u v w : List (Fin R.letters)} (f : Expr R.signature u v) (g : Expr R.signature v w)
    (hf : Expr.IdOnly f) (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp f g))
    (hc : R.ConsistentNode laws (Expr.comp f g) ℓ) :
    HEq (R.unitOf laws (Expr.comp f g) ℓ) (R.unitOf laws g ℓ.2.2) := by
  have h1 := unitOf_idOnly laws f hf ℓ.2.1 hc.1
  have ef := Expr.IdOnly.eq f hf
  subst ef
  rw [R.unitOf_comp laws f g ℓ hc, eq_of_heq h1, Matrix.mul_one]

end IdentityLayers

section Assembly

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- `1 ⊗ N` is left linear. -/
theorem leftLinR_one_kron {B C : Type} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    (N : Matrix B C L.K) : R.LeftLinR laws ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ N) := fun x => by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_one]

/-- **The laws of the bent crossing at the genuine cup and cap** (Lemma 14.51: the crossings are unitary and respect
the numbered parts number by number): the bent crossing of the genuine cup and cap of the colour beside the regular
coordinates and of `1 ⊗ BLN`, for a crossing matrix `BLN` carrying the reader of the letter from its first input letter
to its last output letter and a coisometry with its colour legs exchanged, carries the reader of the letter at every
slot from its last input letter to its first output letter and has a right inverse. -/
theorem bentCrossMatG_laws_genuine (hcupG : CupsGenuine R) (hcapG : CapsGenuine R) (conj : L.K →+* L.K)
    {a c c₁ : Fin R.letters}
    (BLN : Matrix (WordIdx R.letterDim ([c] ++ [a])) (WordIdx R.letterDim ([] ++ [a, c₁])) L.K)
    (hsq : ∀ n : ℕ, ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ BLN) * R.selAtO laws ([] ++ [a, c₁]) (optPos [some n, none]) =
      R.selAtO laws ([c] ++ [a]) (optPos [none, some n]) * ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ BLN))
    (hdim₀ : R.letterDim (R.dual c) = R.letterDim c) (hdim₁ : R.letterDim (R.dual c₁) = R.letterDim c₁)
    (hB : ∀ (o o₂ : Fin (R.letterDim c₁)) (a' a₂ : Fin (R.letterDim a)),
      ∑ m : Fin (R.letterDim c), ∑ a₀ : Fin (R.letterDim a),
        BLN (m, (a', ())) (a₀, (o, ())) * conj (BLN (m, (a₂, ())) (a₀, (o₂, ()))) =
          if o = o₂ ∧ a' = a₂ then 1 else 0) :
    (∀ n : ℕ, bentCrossMatG laws ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ letterCupMat R c₁)
        ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ BLN) ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ letterCapMat R c) *
        R.selAtO laws ([R.dual c] ++ ([a] ++ [])) (optPos [none, some n]) =
      R.selAtO laws ([] ++ ([a] ++ [R.dual c₁])) (optPos [some n, none]) *
        bentCrossMatG laws ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ letterCupMat R c₁)
          ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ BLN) ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ letterCapMat R c)) ∧
      ∃ W : Matrix (R.Reg × WordIdx R.letterDim ([R.dual c] ++ ([a] ++ [])))
          (R.Reg × WordIdx R.letterDim ([] ++ ([a] ++ [R.dual c₁]))) L.K,
        bentCrossMatG laws ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ letterCupMat R c₁)
        ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ BLN) ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ letterCapMat R c) * W = 1 := by
  have hcapR : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) [R.dual c, c])
      (wordPassage (R.refPassage laws) []) ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ letterCapMat R c) := by
    rw [← conjugate_eq_of_passes laws
      (show PassesReference [R.dual c, c] [] (letterCapMat R c) from fun p q => laws.cap_natural c p q)]
    exact rightLin_conjugate _ _ _ _
  exact ⟨fun n => bentCrossMatG_letter laws _ _ _ (leftLinR_one_kron laws _) hcapR hsq n,
    ⟨_, bentCrossMatG_rightInv_of_plain laws _ _ _ _
      (bentPlainG_mul_conj conj _ BLN _ (fun y o => hcupG c₁ y o) (fun i x => hcapG c i x) hdim₀ hdim₁ hB)⟩⟩

/-- **The laws of the dual colour passing a letter, at plain pieces with the genuine cup and cap** (Lemma 14.51: the
crossings are unitary and respect the numbered parts number by number): when the cup and the cap of the colour have the
values of the genuine cup and cap beside the regular coordinates, and the crossing the value `1 ⊗ BLN` of a matrix that
carries the reader of the letter from its first input letter to its last output letter and is a coisometry with its
colour legs exchanged, the dual colour passing the letter carries the reader of the letter at every slot from its last
input letter to its first output letter and has a right inverse at every consistent label. -/
theorem crossDualGX_laws_of_plain (hcupG : CupsGenuine R) (hcapG : CapsGenuine R) (conj : L.K →+* L.K)
    {a c c₁ c'₀ c'₁ : Fin R.letters} (cA : OExpr R.signature [] [c₁, c'₁])
    (Lx : OExpr R.signature ([] ++ [a, c₁]) ([c] ++ [a])) (kA : OExpr R.signature [c'₀, c] [])
    (hc₁ : c'₁ = R.dual c₁)
    (hcA : ∀ ℓ, R.ConsistentNode laws cA ℓ →
      HEq (R.unitOf laws cA ℓ) ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ letterCupMat R c₁))
    (hc₀ : c'₀ = R.dual c)
    (hkA : ∀ ℓ, R.ConsistentNode laws kA ℓ →
      HEq (R.unitOf laws kA ℓ) ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ letterCapMat R c))
    (BLN : Matrix (WordIdx R.letterDim ([c] ++ [a])) (WordIdx R.letterDim ([] ++ [a, c₁])) L.K)
    (hL : ∀ ℓ, R.ConsistentNode laws Lx ℓ → R.unitOf laws Lx ℓ = (1 : Matrix R.Reg R.Reg L.K) ⊗ₖ BLN)
    (hsq : ∀ n : ℕ, ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ BLN) * R.selAtO laws ([] ++ [a, c₁]) (optPos [some n, none]) =
      R.selAtO laws ([c] ++ [a]) (optPos [none, some n]) * ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ BLN))
    (hdim₀ : R.letterDim c'₀ = R.letterDim c) (hdim₁ : R.letterDim c'₁ = R.letterDim c₁)
    (hB : ∀ (o o₂ : Fin (R.letterDim c₁)) (a' a₂ : Fin (R.letterDim a)),
      ∑ m : Fin (R.letterDim c), ∑ a₀ : Fin (R.letterDim a),
        BLN (m, (a', ())) (a₀, (o, ())) * conj (BLN (m, (a₂, ())) (a₀, (o₂, ()))) =
          if o = o₂ ∧ a' = a₂ then 1 else 0) :
    (∀ n : ℕ, SquareProp R laws (optPos [none, some n]) (optPos [some n, none]) _ _
      (Section14Record.crossDualGX cA Lx kA)) ∧
      RightInvProp R laws _ _ (Section14Record.crossDualGX cA Lx kA) := by
  subst hc₁ hc₀
  have hcupE : ∀ ℓ, R.ConsistentNode laws cA ℓ →
      R.unitOf laws cA ℓ = (1 : Matrix R.Reg R.Reg L.K) ⊗ₖ letterCupMat R c₁ := fun ℓ h => eq_of_heq (hcA ℓ h)
  have hcapE : ∀ ℓ, R.ConsistentNode laws kA ℓ →
      R.unitOf laws kA ℓ = (1 : Matrix R.Reg R.Reg L.K) ⊗ₖ letterCapMat R c := fun ℓ h => eq_of_heq (hkA ℓ h)
  have hcapR : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) [R.dual c, c])
      (wordPassage (R.refPassage laws) []) ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ letterCapMat R c) := by
    rw [← conjugate_eq_of_passes laws
      (show PassesReference [R.dual c, c] [] (letterCapMat R c) from fun p q => laws.cap_natural c p q)]
    exact rightLin_conjugate _ _ _ _
  have hcupD : ∀ (y : Fin (R.letterDim c₁)) (o : Fin (R.letterDim (R.dual c₁))),
      letterCupMat R c₁ (y, (o, ())) () = if y.val = o.val then 1 else 0 := fun y o => hcupG c₁ y o
  have hcapD : ∀ (i : Fin (R.letterDim (R.dual c))) (x : Fin (R.letterDim c)),
      letterCapMat R c () (i, (x, ())) = if i.val = x.val then 1 else 0 := fun i x => hcapG c i x
  refine ⟨fun n ℓ hc => ?_, fun ℓ hc => ?_⟩
  · rw [unitOf_crossDualGX laws _ _ _ ℓ hc, hcupE _ hc.1.2.1.2.1, hL _ hc.2.1.1.2.1.1, hcapE _ hc.2.1.2.1.1]
    exact bentCrossMatG_letter laws _ _ _ (leftLinR_one_kron laws _) hcapR hsq n
  · rw [unitOf_crossDualGX laws _ _ _ ℓ hc, hcupE _ hc.1.2.1.2.1, hL _ hc.2.1.1.2.1.1, hcapE _ hc.2.1.2.1.1]
    exact ⟨_, bentCrossMatG_rightInv_of_plain laws _ _ _ _
      (bentPlainG_mul_conj conj _ BLN _ hcupD hcapD hdim₀ hdim₁ hB)⟩

/-- **The laws of the dual colour passing a letter at plain pieces, with the pieces on equal letters**: as
`crossDualGX_laws_of_plain`, the genuine cup, the genuine cap and the matrix of the crossing being given on letters
equal
to those of the pieces. -/
theorem crossDualGX_laws_of_plain' (hcupG : CupsGenuine R) (hcapG : CapsGenuine R) (conj : L.K →+* L.K)
    {a c c₁ c'₀ c'₁ : Fin R.letters} (cA : OExpr R.signature [] [c₁, c'₁])
    (Lx : OExpr R.signature ([] ++ [a, c₁]) ([c] ++ [a])) (kA : OExpr R.signature [c'₀, c] [])
    (b₁ : Fin R.letters) (eb₁ : c₁ = b₁) (hc₁ : c'₁ = R.dual b₁)
    (hcA : ∀ ℓ, R.ConsistentNode laws cA ℓ →
      HEq (R.unitOf laws cA ℓ) ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ letterCupMat R b₁))
    (b₀ : Fin R.letters) (eb₀ : c = b₀) (hc₀ : c'₀ = R.dual b₀)
    (hkA : ∀ ℓ, R.ConsistentNode laws kA ℓ →
      HEq (R.unitOf laws kA ℓ) ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ letterCapMat R b₀))
    (a₀ c₀ c₁₀ : Fin R.letters) (ea : a = a₀) (ec : c = c₀) (ec₁ : c₁ = c₁₀)
    (B : Matrix (WordIdx R.letterDim [c₀, a₀]) (WordIdx R.letterDim [a₀, c₁₀]) L.K)
    (hL : ∀ ℓ, R.ConsistentNode laws Lx ℓ → HEq (R.unitOf laws Lx ℓ) ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ B))
    (hsq : ∀ n : ℕ, ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ B) * R.selAtO laws [a₀, c₁₀] (optPos [some n, none]) =
      R.selAtO laws [c₀, a₀] (optPos [none, some n]) * ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ B))
    (hdim₀ : R.letterDim c'₀ = R.letterDim c) (hdim₁ : R.letterDim c'₁ = R.letterDim c₁)
    (hB : ∀ (o o₂ : Fin (R.letterDim c₁₀)) (a' a₂ : Fin (R.letterDim a₀)),
      ∑ m : Fin (R.letterDim c₀), ∑ a₁ : Fin (R.letterDim a₀),
        B (m, (a', ())) (a₁, (o, ())) * conj (B (m, (a₂, ())) (a₁, (o₂, ()))) =
          if o = o₂ ∧ a' = a₂ then 1 else 0) :
    (∀ n : ℕ, SquareProp R laws (optPos [none, some n]) (optPos [some n, none]) _ _
      (Section14Record.crossDualGX cA Lx kA)) ∧
      RightInvProp R laws _ _ (Section14Record.crossDualGX cA Lx kA) := by
  subst eb₁ eb₀ ea ec₁
  subst ec
  exact crossDualGX_laws_of_plain laws hcupG hcapG conj cA Lx kA hc₁ hcA hc₀ hkA B
    (fun ℓ h => eq_of_heq (hL ℓ h)) hsq hdim₀ hdim₁ hB

end Assembly

end SymPlGH.Paper.StepsDiscs
