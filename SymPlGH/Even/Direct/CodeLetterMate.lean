module

public import SymPlGH.Even.Direct.CodeLetterPassage
public import SymPlGH.Problem.NativePacket.NativePacketMate

/-!
# The code passage through the dual letter

Theorem 14.1 and Lemma 14.24 (Section 13): the genuine
cups of a letter are natural for every passage and its mate, so a code passes the genuine dual
of a letter by the mate of its passage: the half-turn of the placed crossing, read on the
reversed letter word with the negated currents and the conjugate coordinates. A code whose
word and chart are self-dual (the maximal codes and the class code) keeps its own coordinates.

* `CodeLetterRead.mate`: a code passage through a letter gives a code passage through its
  genuine dual, with the operator `checkerboardMatePassage`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped BigOperators Matrix Kronecker

variable {l r n b : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]

local notation "Colour" => Fin l ⊕ Fin r

def CodeLetterMate.recastCuts {a b' c d : ℕ} {input : Fin a → Bool} {output : Fin b' → Bool}
    {input' : Fin c → Bool} {output' : Fin d → Bool} {g : Fin a → R.PortCurrent} {h : Fin b' → R.PortCurrent}
    {g' : Fin c → R.PortCurrent} {h' : Fin d → R.PortCurrent}
    (G : MarkedRectangularOperator R input output g h) (m : c = a) (k : d = b')
    (w : input ∘ Fin.cast m = input') (z : output ∘ Fin.cast k = output')
    (p : g ∘ Fin.cast m = g') (q : h ∘ Fin.cast k = h') : MarkedRectangularOperator R input' output' g' h' := by
  subst c d
  exact G.castWordsAndCurrents w z p q
open CodeLetterMate

theorem recastCuts_table {a b' c d : ℕ} {input : Fin a → Bool} {output : Fin b' → Bool}
    {input' : Fin c → Bool} {output' : Fin d → Bool} {g : Fin a → R.PortCurrent} {h : Fin b' → R.PortCurrent}
    {g' : Fin c → R.PortCurrent} {h' : Fin d → R.PortCurrent}
    (G : MarkedRectangularOperator R input output g h) (m : c = a) (k : d = b')
    (w : input ∘ Fin.cast m = input') (z : output ∘ Fin.cast k = output')
    (p : g ∘ Fin.cast m = g') (q : h ∘ Fin.cast k = h') (y : Fin d → Colour) (x : Fin c → Colour) :
    (recastCuts G m k w z p q).table y x = G.table (y ∘ Fin.cast k.symm) (x ∘ Fin.cast m.symm) := by
  subst c d input' output' g' h'
  rfl

def reversedAt (a c : ℕ) {T : Type} (x : Fin (a+c) → T) : Fin (c+a) → T :=
  (x ∘ Fin.cast (Nat.add_comm c a)) ∘ Fin.rev

theorem reversedAt_append {a c : ℕ} {T : Type} (x : Fin a → T) (y : Fin c → T) :
    reversedAt a c (Fin.append x y) = Fin.append (y ∘ Fin.rev) (x ∘ Fin.rev) := by
  have fields := Fin.append_comp_rev x y
  funext i
  have atPort := congrFun fields (Fin.cast (Nat.add_comm c a) i)
  simpa only [Function.comp_apply, Fin.cast_rev, Fin.cast_cast, Fin.cast_eq_self, reversedAt] using atPort

theorem reversedAt_cast {a c : ℕ} {T : Type} (x : Fin (a+c) → T) :
    (x ∘ Fin.rev) ∘ Fin.cast (Nat.add_comm c a) = reversedAt a c x := by
  funext i
  simp only [Function.comp_apply, reversedAt, Fin.cast_rev]

theorem signedReversedAt_cast {a c : ℕ} (x : Fin (a+c) → R.PortCurrent) :
    (fun i => -x i.rev) ∘ Fin.cast (Nat.add_comm c a) = fun i => -reversedAt a c x i := by
  funext i
  exact congrArg Neg.neg (congrFun (reversedAt_cast x) i)

theorem signedReversedAt_append {a c : ℕ} (x : Fin a → R.PortCurrent) (y : Fin c → R.PortCurrent) :
    (fun i : Fin (c+a) => -reversedAt a c (Fin.append x y) i) =
      Fin.append (fun i => -y i.rev) (fun i => -x i.rev) := by
  simp only [reversedAt_append]
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp only [Fin.append_left, Fin.append_right, Function.comp_apply]

private theorem productChart_at {a c : ℕ} {Y Z : Type}
    (A : Matrix (Fin a → Colour) Y ℂ) (B : Matrix (Fin c → Colour) Z ℂ)
    (x : Fin a → Colour) (y : Fin c → Colour) (i : Y) (j : Z) :
    orderedProductChart A B (Fin.append x y) (i,j) = A x i * B y j := by
  change (A ⊗ₖ B) ((Fin.appendEquiv a c).symm ((Fin.appendEquiv a c) (x,y))) (i,j) = _
  rw [Equiv.symm_apply_apply,Matrix.kronecker_apply]

theorem reversed_chart {a c : ℕ} {Y Z : Type}
    (A : Matrix (Fin a → Colour) Y ℂ) (B : Matrix (Fin c → Colour) Z ℂ) :
    ((orderedProductChart A B).map (starRingEnd ℂ)).submatrix (reversedAt c a) (Equiv.prodComm Z Y) =
      orderedProductChart (reverseDualProbeChart B) (reverseDualProbeChart A) := by
  ext xy ⟨j,i⟩
  obtain ⟨⟨y,x⟩,rfl⟩ := (Fin.appendEquiv c a).surjective xy
  change star (orderedProductChart A B (reversedAt c a (Fin.append y x)) (i,j)) =
    orderedProductChart (reverseDualProbeChart B) (reverseDualProbeChart A) (Fin.append y x) (j,i)
  rw [reversedAt_append,productChart_at,productChart_at,star_mul]
  rfl

variable {u : Fin n → Bool} {p : Fin n → R.PortCurrent} {chart : Matrix (Fin n → Fin l ⊕ Fin r) X ℂ}
  {codeWord : Fin b → Bool} {codeCurrent : Fin b → R.PortCurrent} {J : Matrix (Fin b → Fin l ⊕ Fin r) D ℂ}

/-- **The code passage through the genuine dual letter** (Theorem 14.1 and Lemma 14.24): the half-turn of
the placed crossing, on the reversed letter word with negated currents, reads the mate of the
operator in the conjugate reversed letter coordinates; a self-dual code keeps its word, currents
and chart. -/
def CodeLetterRead.mate (W : CodeLetterRead R embed u p chart codeWord codeCurrent J)
    (word : codeWord ∘ Fin.rev = codeWord) (current : (fun i => -codeCurrent i.rev) = codeCurrent)
    (selfDual : reverseDualProbeChart J = J) :
    CodeLetterRead R embed (u ∘ Fin.rev) (fun i => -p i.rev) (reverseDualProbeChart chart)
      codeWord codeCurrent J where
  operator := checkerboardMatePassage W.operator
  blocks := W.blocks.mate
  placed := recastCuts W.placed.dualTranspose (Nat.add_comm b n) (Nat.add_comm n b)
    ((reversedAt_cast _).trans (by rw [reversedAt_append, word]))
    ((reversedAt_cast _).trans (by rw [reversedAt_append, word]))
    ((signedReversedAt_cast _).trans (by rw [signedReversedAt_append, current]))
    ((signedReversedAt_cast _).trans (by rw [signedReversedAt_append, current]))
  scale := W.scale
  read := by
    let Q := orderedProductChart J chart
    let T := orderedProductChart chart J
    let e := Equiv.prodComm X D
    let rows := reversedAt n b (T := Colour)
    let cols := reversedAt b n (T := Colour)
    have transposed : (recastCuts W.placed.dualTranspose (Nat.add_comm b n) (Nat.add_comm n b)
        ((reversedAt_cast _).trans (by rw [reversedAt_append, word]))
        ((reversedAt_cast _).trans (by rw [reversedAt_append, word]))
        ((signedReversedAt_cast _).trans (by rw [signedReversedAt_append, current]))
        ((signedReversedAt_cast _).trans (by rw [signedReversedAt_append, current]))).table.map embed =
        (W.placed.table.map embed)ᵀ.submatrix rows cols := by
      ext y x
      change embed ((recastCuts _ _ _ _ _ _ _).table y x) = embed (W.placed.table (cols x) (rows y))
      rw [recastCuts_table]
      have turned := W.placed.table_dualTranspose (rows y) (cols x)
      have undo {a c : ℕ} (z : Fin (a+c) → Colour) :
          reversedAt a c z ∘ Fin.rev = z ∘ Fin.cast (Nat.add_comm c a) := by
        funext i
        simp only [Function.comp_apply, reversedAt, Fin.rev_rev]
      rw [undo, undo] at turned
      exact congrArg embed turned
    have left : (Qᴴ)ᵀ.submatrix rows e = orderedProductChart (reverseDualProbeChart chart) J := by
      change (Q.map (starRingEnd ℂ)).submatrix rows e = _
      rw [show Q = orderedProductChart J chart from rfl, reversed_chart, selfDual]
    have right : Tᵀ.submatrix e.symm cols = (orderedProductChart J (reverseDualProbeChart chart))ᴴ := by
      have pair := reversed_chart chart J
      rw [selfDual] at pair
      have h := congrArg Matrix.conjTranspose pair
      rw [Matrix.conjTranspose_submatrix] at h
      have unmap : (T.map (starRingEnd ℂ))ᴴ = Tᵀ := by
        ext i j
        simp only [Matrix.conjTranspose_apply, Matrix.map_apply, starRingEnd_apply, star_star, Matrix.transpose_apply]
      change ((T.map (starRingEnd ℂ))ᴴ).submatrix e.symm cols = _ at h
      rwa [unmap] at h
    have operator : W.operatorᵀ.submatrix e e.symm = checkerboardMatePassage W.operator := by
      ext ⟨i,a⟩ ⟨c,j⟩
      rfl
    rw [transposed, W.read, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul]
    change embed (W.scale : P.field.K) • (((Qᴴ)ᵀ * (W.operatorᵀ * Tᵀ)).submatrix rows cols) = _
    rw [← Matrix.submatrix_mul_equiv _ _ rows e cols, ← Matrix.submatrix_mul_equiv _ _ e e.symm cols,
      left, right, operator, Matrix.mul_assoc]

end SymPlGH.Record.Direct
