module

public import SymPlGH.Even.Direct.JunctionNatural
public import SymPlGH.Even.Direct.WordCaps

/-!
# Two steps of a recipe: inserting a state and closing a cap

Lemma 14.23 (the genuine cup and cap of a word) and Lemma 14.22 (the recipe `J_M` is the chart of the current joined to
the passage of the strand through the
island). A recipe that builds a plane diagram from states and caps is a chain of steps on the
output word of the recipe so far:

* `Expr.eval_comp_insert`: inserting a closed state `P` between two parts `A`, `B` of the word multiplies
  by `P` read on its own slice of the new output;
* `Expr.eval_comp_cap`: closing a cap of the word `W` between `A` and `B` sums over the assignments `d` of
  `W^v`, the cap reading `d` and `d.reverse`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

section Calculus

variable {K : Type} [CommRing K] (A : Alphabet K) (ws : WordProgram)

/-- A Kronecker delta on the left of a product, summed over a word. -/
theorem sumOver_delta_mul (W : Word) (y' : List ℕ) (valid : Valid A.dim W y') (f : List ℕ → K) :
    sumOver A.dim W (fun m => (if m = y' then 1 else 0) * f m) = f y' := by
  rw [← MagicBlocks.sumOver_delta A.dim W y' valid f]
  refine sumOver_congr A.dim W fun m _ => ?_
  by_cases e : m = y'
  · simp [e]
  · simp [e,Ne.symm e]

/-- The value of a composite is the sum over the middle word of the product of the values. -/
theorem Expr.eval_comp_def (f g : Expr) (o i : List ℕ) :
    (Expr.comp f g).eval A ws o i =
      if f.tgt ws = g.src ws then sumOver A.dim (f.tgt ws) (fun m => g.eval A ws o m * f.eval A ws m i) else 0 := rfl

/-- The value of a tensor is the product of the values of the factors on the split assignments. -/
theorem Expr.eval_tensor_def (f g : Expr) (o i : List ℕ) :
    (Expr.tensor f g).eval A ws o i =
      f.eval A ws (o.take (f.tgt ws).length) (i.take (f.src ws).length) *
        g.eval A ws (o.drop (f.tgt ws).length) (i.drop (f.src ws).length) := rfl

/-- The value of an identity is the Kronecker delta. -/
theorem Expr.eval_identity_def (w : ℕ) (o i : List ℕ) :
    (Expr.identity w).eval A ws o i = if o = i then 1 else 0 := rfl

/-- The value of a cap is one exactly on mirrored inputs with no output. -/
theorem Expr.eval_cap_def (w : ℕ) (o i : List ℕ) :
    (Expr.cap w).eval A ws o i =
      if o = [] ∧ i.drop (ws.word w).length = (i.take (ws.word w).length).reverse then 1 else 0 := rfl

/-- The value of inserting a state between two identities, in closed form. -/
theorem eval_insertStep (P : Expr) (a b : ℕ) (hP : P.src ws = []) (o ma mb : List ℕ)
    (lma : ma.length = (ws.word a).length) :
    (Expr.tensor (.identity a) (.tensor P (.identity b))).eval A ws o (ma ++ mb) =
      (if o.take (ws.word a).length = ma then 1 else 0) *
        (P.eval A ws ((o.drop (ws.word a).length).take (P.tgt ws).length) [] *
          (if (o.drop (ws.word a).length).drop (P.tgt ws).length = mb then 1 else 0)) := by
  simp only [Expr.eval_tensor_def,Expr.eval_identity_def,Expr.tgt,Expr.src,hP,List.length_nil,List.take_zero,
    List.drop_zero]
  rw [← lma,List.take_left,List.drop_left]

/-- **Inserting a closed state** between the parts `A` and `B` of the output of `f`. -/
theorem Expr.eval_comp_insert (f P : Expr) (a b : ℕ) (hP : P.src ws = [])
    (typed : f.tgt ws = ws.word a ++ ws.word b) (o i : List ℕ)
    (vo : Valid A.dim (ws.word a ++ (P.tgt ws ++ ws.word b)) o) :
    (Expr.comp f (.tensor (.identity a) (.tensor P (.identity b)))).eval A ws o i =
      P.eval A ws ((o.drop (ws.word a).length).take (P.tgt ws).length) [] *
        f.eval A ws (o.take (ws.word a).length ++ (o.drop (ws.word a).length).drop (P.tgt ws).length) i := by
  have srcG : (Expr.tensor (.identity a) (.tensor P (.identity b))).src ws = ws.word a ++ ws.word b := by
    simp [Expr.src,hP]
  have voA := vo.take_append
  have voB := vo.drop_append.drop_append
  rw [Expr.eval_comp_def,ite_eq_left_iff.mpr (fun h => absurd (typed.trans srcG.symm) h),typed,sumOver_append_words]
  have inner : ∀ ma, Valid A.dim (ws.word a) ma → sumOver A.dim (ws.word b) (fun mb =>
      (Expr.tensor (.identity a) (.tensor P (.identity b))).eval A ws o (ma ++ mb) * f.eval A ws (ma ++ mb) i) =
      (if o.take (ws.word a).length = ma then 1 else 0) *
        (P.eval A ws ((o.drop (ws.word a).length).take (P.tgt ws).length) [] *
          f.eval A ws (ma ++ (o.drop (ws.word a).length).drop (P.tgt ws).length) i) := by
    intro ma vma
    have step : ∀ mb, Valid A.dim (ws.word b) mb →
        (Expr.tensor (.identity a) (.tensor P (.identity b))).eval A ws o (ma ++ mb) * f.eval A ws (ma ++ mb) i =
          (if (o.drop (ws.word a).length).drop (P.tgt ws).length = mb then 1 else 0) *
            ((if o.take (ws.word a).length = ma then 1 else 0) *
              (P.eval A ws ((o.drop (ws.word a).length).take (P.tgt ws).length) [] * f.eval A ws (ma ++ mb) i)) := by
      intro mb _
      rw [eval_insertStep A ws P a b hP o ma mb (valid_length vma)]
      ring
    rw [sumOver_congr A.dim _ step,MagicBlocks.sumOver_delta A.dim _ _ voB]
  rw [sumOver_congr A.dim _ inner,MagicBlocks.sumOver_delta A.dim _ _ voA]

/-- The value of closing a cap between two identities, in closed form. -/
theorem eval_capStep (a w b : ℕ) (o ma d dw mb : List ℕ) (lma : ma.length = (ws.word a).length)
    (ld : d.length = (ws.word w).length) (ldw : dw.length = (ws.word w).length) :
    (Expr.tensor (.identity a) (.tensor (.cap w) (.identity b))).eval A ws o (ma ++ ((d ++ dw) ++ mb)) =
      (if o.take (ws.word a).length = ma then 1 else 0) *
        ((if dw = d.reverse then 1 else 0) * (if o.drop (ws.word a).length = mb then 1 else 0)) := by
  have lenD : (WordNode.dualWord (ws.word w)).length = (ws.word w).length := by simp [WordNode.dualWord]
  have l2 : (d ++ dw).length = (WordNode.dualWord (ws.word w) ++ ws.word w).length := by
    simp [ld,ldw,lenD]
  simp only [Expr.eval_tensor_def,Expr.eval_identity_def,Expr.eval_cap_def,Expr.tgt,Expr.src,List.length_nil,
    List.take_zero,List.drop_zero]
  rw [← lma,List.take_left,List.drop_left,← l2,List.take_left,List.drop_left,← ld,List.drop_left,List.take_left]
  simp

/-- **Closing a cap** of the word at `w` between the parts `A` and `B` of the output of `f`. -/
theorem Expr.eval_comp_cap (f : Expr) (a w b : ℕ)
    (typed : f.tgt ws = ws.word a ++ ((WordNode.dualWord (ws.word w) ++ ws.word w) ++ ws.word b)) (o i : List ℕ)
    (vo : Valid A.dim (ws.word a ++ ws.word b) o) :
    (Expr.comp f (.tensor (.identity a) (.tensor (.cap w) (.identity b)))).eval A ws o i =
      sumOver A.dim (WordNode.dualWord (ws.word w)) (fun d =>
        f.eval A ws (o.take (ws.word a).length ++ ((d ++ d.reverse) ++ o.drop (ws.word a).length)) i) := by
  have srcG : (Expr.tensor (.identity a) (.tensor (.cap w) (.identity b))).src ws =
      ws.word a ++ ((WordNode.dualWord (ws.word w) ++ ws.word w) ++ ws.word b) := by
    simp [Expr.src]
  have voA := vo.take_append
  have voB := vo.drop_append
  have lenD : (WordNode.dualWord (ws.word w)).length = (ws.word w).length := by simp [WordNode.dualWord]
  rw [Expr.eval_comp_def,ite_eq_left_iff.mpr (fun h => absurd (typed.trans srcG.symm) h),typed,sumOver_append_words]
  have outer : ∀ ma, Valid A.dim (ws.word a) ma →
      sumOver A.dim ((WordNode.dualWord (ws.word w) ++ ws.word w) ++ ws.word b) (fun x' =>
        (Expr.tensor (.identity a) (.tensor (.cap w) (.identity b))).eval A ws o (ma ++ x') * f.eval A ws (ma ++ x') i) =
      (if o.take (ws.word a).length = ma then 1 else 0) *
        sumOver A.dim (WordNode.dualWord (ws.word w)) (fun d =>
          f.eval A ws (ma ++ ((d ++ d.reverse) ++ o.drop (ws.word a).length)) i) := by
    intro ma vma
    have lma := valid_length vma
    rw [sumOver_append_words,sumOver_append_words,← sumOver_mul_left]
    refine sumOver_congr A.dim _ fun d vd => ?_
    have ld : d.length = (ws.word w).length := by rw [valid_length vd,lenD]
    have vdr : Valid A.dim (ws.word w) d.reverse := by
      have := valid_dualWord_reverse vd
      rwa [dualWord_dualWord] at this
    have inner : ∀ dw, Valid A.dim (ws.word w) dw → sumOver A.dim (ws.word b) (fun mb =>
        (Expr.tensor (.identity a) (.tensor (.cap w) (.identity b))).eval A ws o (ma ++ ((d ++ dw) ++ mb)) *
          f.eval A ws (ma ++ ((d ++ dw) ++ mb)) i) =
        (if dw = d.reverse then 1 else 0) * ((if o.take (ws.word a).length = ma then 1 else 0) *
          f.eval A ws (ma ++ ((d ++ dw) ++ o.drop (ws.word a).length)) i) := by
      intro dw vdw
      have step : ∀ mb, Valid A.dim (ws.word b) mb →
          (Expr.tensor (.identity a) (.tensor (.cap w) (.identity b))).eval A ws o (ma ++ ((d ++ dw) ++ mb)) *
            f.eval A ws (ma ++ ((d ++ dw) ++ mb)) i =
          (if o.drop (ws.word a).length = mb then 1 else 0) * ((if dw = d.reverse then 1 else 0) *
            ((if o.take (ws.word a).length = ma then 1 else 0) * f.eval A ws (ma ++ ((d ++ dw) ++ mb)) i)) := by
        intro mb _
        rw [eval_capStep A ws a w b o ma d dw mb lma ld (valid_length vdw)]
        ring
      rw [sumOver_congr A.dim _ step,MagicBlocks.sumOver_delta A.dim _ _ voB]
    rw [sumOver_congr A.dim _ inner,sumOver_delta_mul A (ws.word w) d.reverse vdr]
  rw [sumOver_congr A.dim _ outer,MagicBlocks.sumOver_delta A.dim _ _ voA]

end Calculus

end SymPlGH.Record.Direct
