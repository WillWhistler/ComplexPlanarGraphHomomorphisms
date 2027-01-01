module

public import SymPlGH.Even.Direct.White.WhitePetalFuseSpec

/-!
# Ungluing a vacuum factor of an owner

Section 14: the folded body `J(ω_B ⊗ cup_N)` with the dual leg of `N` on a
new port, contracted with the vacuum `ω_N` on that port, is the owner `J(ω_B ⊗ ω_N)`; Section 14: the current cup of
Section 14 is a bounded coupon, at which strands end.

The dual leg passes the current cup `κ`, a bounded coupon on the word at `w` (the dual word at `z` followed by its
dual), closed against the leg by the cap of the word at `z` (`cupSnake`): when `κ` reads the genuine cup
(`CupCoupon`), this is the identity of the leg on its valid colourings (`eval_cupSnake`), and the strand of the leg ends
at `κ`. For an owner
`J ∘ (f_B ⊗ f_A)` whose last factor `f_A` is a coupon state on the word at `y`, the owner `unglueLast`
`(J ⊗ S) ∘ (f_B ⊗ cup_y)`, `S` the leg through the current cup, has one more port, last, reading the dual word, and the
sum over that port of its entries times the coupon state is the entry of the owner (`eval_unglueLast`). For a first
factor the leg comes out first: `unglueFirst` is `(S ⊗ J) ∘ (cup_z ⊗ f_A)`, `z` the dual word (`eval_unglueFirst`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

/-- **The leg through the current cup** (Section 14): the current cup `κ`, a bounded coupon from
the word at `e₀` to the word at `w`, beside the leg on the word at `z`, the leg closed against the second output of the
cup by the cap of the word at `z`; a map from the word at `z` to itself. -/
def cupSnake (κ e₀ w z : ℕ) : Expr := .comp (.tensor (.coupon κ e₀ w) (.identity z)) (.tensor (.identity z) (.cap z))

/-- **The owner with its last factor unglued**: the factor replaced by the genuine cup of its word at `y`, the dual leg
(the word at `z`) out as a new last port through the current cup `κ`. -/
def unglueLast (κ e₀ w : ℕ) (vb J : Expr) (y z : ℕ) : Expr :=
  .comp (.tensor vb (.cup y)) (.tensor J (cupSnake κ e₀ w z))

/-- **The owner with its first factor unglued**: the factor replaced by the genuine cup of its dual word at `z`, the leg
out as a new first port through the current cup `κ`. -/
def unglueFirst (κ e₀ w : ℕ) (va J : Expr) (z : ℕ) : Expr :=
  .comp (.tensor (.cup z) va) (.tensor (cupSnake κ e₀ w z) J)

section Eval

variable {K : Type} [CommRing K] (A : Alphabet K) (ws : WordProgram)

/-- **A coupon reading the genuine cup of a word** (Section 14): from the empty word at `e₀` to the
word at `w`, the word
at `z` followed by its dual, `1` exactly where the dual half is the reverse of the first half. -/
def CupCoupon (κ e₀ w z : ℕ) : Prop :=
  ws.word e₀ = [] ∧ ws.word w = ws.word z ++ WordNode.dualWord (ws.word z) ∧
    ∀ u v, Valid A.dim (ws.word z) u → Valid A.dim (WordNode.dualWord (ws.word z)) v →
      A.coupon κ [] (ws.word w) (u ++ v) [] = if v = u.reverse then 1 else 0

/-- The source word of a cup snake is the word of `z`. -/
theorem cupSnake_src {κ e₀ w z : ℕ} (h₀ : ws.word e₀ = []) : (cupSnake κ e₀ w z).src ws = ws.word z := by
  simp [cupSnake, Expr.src, h₀]

/-- The target word of a cup snake is the word of `z`. -/
theorem cupSnake_tgt (κ e₀ w z : ℕ) : (cupSnake κ e₀ w z).tgt ws = ws.word z := by
  simp [cupSnake, Expr.tgt]

/-- The leg through the current cup composes equal words. -/
theorem cupSnake_typed {κ e₀ w z : ℕ} (hw : ws.word w = ws.word z ++ WordNode.dualWord (ws.word z)) :
    (cupSnake κ e₀ w z).Typed ws :=
  ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, by simp only [Expr.tgt, Expr.src, hw, List.append_assoc]⟩

/-- **The leg through the genuine current cup is the identity** of the leg on its valid colourings (the zigzag). -/
theorem eval_cupSnake {κ e₀ w z : ℕ} (h : CupCoupon A ws κ e₀ w z) {o i : List ℕ} (vo : Valid A.dim (ws.word z) o)
    (vi : Valid A.dim (ws.word z) i) : (cupSnake κ e₀ w z).eval A ws o i = if o = i then 1 else 0 := by
  obtain ⟨h₀, hw, hκ⟩ := h
  have lo := fuseValid_length vo
  have li := fuseValid_length vi
  have cond : (Expr.tensor (.coupon κ e₀ w) (.identity z)).tgt ws =
      (Expr.tensor (.identity z) (.cap z)).src ws := by
    simp only [Expr.tgt, Expr.src, hw, List.append_assoc]
  rw [cupSnake, Expr.eval_comp_def, ite_eq_left cond]
  simp only [Expr.tgt, hw]
  rw [sumOver_append_words, sumOver_append_words]
  have point : ∀ m₁, Valid A.dim (ws.word z) m₁ → ∀ m₂, Valid A.dim (WordNode.dualWord (ws.word z)) m₂ →
      sumOver A.dim (ws.word z) (fun m₃ =>
        (Expr.tensor (.identity z) (.cap z)).eval A ws o ((m₁ ++ m₂) ++ m₃) *
          (Expr.tensor (.coupon κ e₀ w) (.identity z)).eval A ws ((m₁ ++ m₂) ++ m₃) i) =
        (if i.reverse = m₂ then 1 else 0) * ((if o = m₁ then 1 else 0) * (if m₂ = m₁.reverse then 1 else 0)) := by
    intro m₁ v₁ m₂ v₂
    have l₁ := fuseValid_length v₁
    have l₂ := fuseValid_length v₂
    simp only [WordNode.dualWord, List.length_map, List.length_reverse] at l₂
    have e : ∀ m₃, Valid A.dim (ws.word z) m₃ →
        (Expr.tensor (.identity z) (.cap z)).eval A ws o ((m₁ ++ m₂) ++ m₃) *
          (Expr.tensor (.coupon κ e₀ w) (.identity z)).eval A ws ((m₁ ++ m₂) ++ m₃) i =
        (if i = m₃ then 1 else 0) * ((if o = m₁ then 1 else 0) * ((if m₃ = m₂.reverse then 1 else 0) *
          (if m₂ = m₁.reverse then 1 else 0))) := by
      intro m₃ v₃
      have l₃ := fuseValid_length v₃
      rw [Expr.eval_tensor_def, Expr.eval_tensor_def]
      simp only [Expr.tgt, Expr.src, h₀, hw, List.length_nil, List.take_zero, List.drop_zero, List.length_append]
      have t1 : o.take (ws.word z).length = o := List.take_of_length_le (by omega)
      have t2 : o.drop (ws.word z).length = [] := List.drop_of_length_le (by omega)
      have t3 : ((m₁ ++ m₂) ++ m₃).take (ws.word z).length = m₁ := by
        rw [List.append_assoc]; exact List.take_left' l₁
      have t4 : ((m₁ ++ m₂) ++ m₃).drop (ws.word z).length = m₂ ++ m₃ := by
        rw [List.append_assoc]; exact List.drop_left' l₁
      have hl12 : (ws.word z).length + (WordNode.dualWord (ws.word z)).length = (m₁ ++ m₂).length := by
        simp [WordNode.dualWord, l₁, l₂]
      have t5 : ((m₁ ++ m₂) ++ m₃).take ((ws.word z).length + (WordNode.dualWord (ws.word z)).length) = m₁ ++ m₂ :=
        List.take_left' hl12.symm
      have t6 : ((m₁ ++ m₂) ++ m₃).drop ((ws.word z).length + (WordNode.dualWord (ws.word z)).length) = m₃ :=
        List.drop_left' hl12.symm
      have t7 : (m₂ ++ m₃).drop (ws.word z).length = m₃ := List.drop_left' (by omega)
      have t8 : (m₂ ++ m₃).take (ws.word z).length = m₂ := List.take_left' (by omega)
      rw [t1, t2, t3, t4, t5, t6]
      simp only [Expr.eval, t7, t8, true_and, hw, h₀]
      have hκ' := hκ m₁ m₂ v₁ v₂
      rw [hw] at hκ'
      rw [hκ']
      by_cases a : i = m₃ <;> by_cases b : o = m₁ <;> by_cases c : m₃ = m₂.reverse <;>
        by_cases d : m₂ = m₁.reverse <;> simp [a, b, c, d, eq_comm]
    rw [sumOver_congr A.dim _ e, MagicBlocks.sumOver_delta A.dim _ _ vi]
    by_cases a : i.reverse = m₂
    · subst a
      simp [List.reverse_reverse]
    · have a' : ¬i = m₂.reverse := fun e => a (by rw [e, List.reverse_reverse])
      simp [a, a']
  have mid : ∀ m₁, Valid A.dim (ws.word z) m₁ → sumOver A.dim (WordNode.dualWord (ws.word z)) (fun m₂ =>
      sumOver A.dim (ws.word z) (fun m₃ =>
        (Expr.tensor (.identity z) (.cap z)).eval A ws o ((m₁ ++ m₂) ++ m₃) *
          (Expr.tensor (.coupon κ e₀ w) (.identity z)).eval A ws ((m₁ ++ m₂) ++ m₃) i)) =
        (if o = m₁ then 1 else 0) * (if i.reverse = m₁.reverse then 1 else 0) := by
    intro m₁ v₁
    rw [sumOver_congr A.dim _ fun m₂ v₂ => point m₁ v₁ m₂ v₂,
      MagicBlocks.sumOver_delta A.dim _ _ (valid_dualWord_reverse vi)]
  rw [sumOver_congr A.dim _ mid, MagicBlocks.sumOver_delta A.dim _ _ vo]
  by_cases a : o = i
  · subst a
    simp
  · have a' : ¬i.reverse = o.reverse := fun e => a (List.reverse_injective e).symm
    simp [a, a']

/-- The entry of the owner with its last factor unglued, at a value of the new port. -/
theorem eval_unglueLast_point {κ e₀ w : ℕ} {vb J : Expr} {y z : ℕ} (hκ : CupCoupon A ws κ e₀ w z)
    (hz : ws.word z = WordNode.dualWord (ws.word y))
    (hb : vb.src ws = []) (hsrc : J.src ws = vb.tgt ws ++ ws.word y) {o l : List ℕ}
    (vo : Valid A.dim (J.tgt ws) o) (vl : Valid A.dim (ws.word y) l) :
    (unglueLast κ e₀ w vb J y z).eval A ws (o ++ l.reverse) [] =
      sumOver A.dim (vb.tgt ws) (fun mB => J.eval A ws o (mB ++ l) * vb.eval A ws mB []) := by
  have lo := fuseValid_length vo
  have ll := fuseValid_length vl
  have vlr : Valid A.dim (ws.word z) l.reverse := by rw [hz]; exact valid_dualWord_reverse vl
  have cond : (Expr.tensor vb (.cup y)).tgt ws = (Expr.tensor J (cupSnake κ e₀ w z)).src ws := by
    simp only [Expr.tgt,Expr.src,cupSnake_src ws hκ.1,hsrc,hz,List.append_assoc]
  rw [unglueLast,Expr.eval_comp_def,ite_eq_left cond]
  simp only [Expr.tgt]
  rw [sumOver_append_words]
  refine sumOver_congr A.dim _ fun mB vB => ?_
  have lB := fuseValid_length vB
  rw [sumOver_append_words]
  -- the summand at m = mB ++ mW ++ mW'
  have point : ∀ mW, Valid A.dim (ws.word y) mW → sumOver A.dim (WordNode.dualWord (ws.word y)) (fun mW' =>
      (Expr.tensor J (cupSnake κ e₀ w z)).eval A ws (o ++ l.reverse) (mB ++ (mW ++ mW')) *
        (Expr.tensor vb (.cup y)).eval A ws (mB ++ (mW ++ mW')) []) =
      (if l = mW then 1 else 0) * (J.eval A ws o (mB ++ mW) * vb.eval A ws mB []) := by
    intro mW vW
    have lW := fuseValid_length vW
    have hlen : (J.src ws).length = mB.length + mW.length := by rw [hsrc,List.length_append,lB,lW]
    have e : ∀ mW', Valid A.dim (WordNode.dualWord (ws.word y)) mW' →
        (Expr.tensor J (cupSnake κ e₀ w z)).eval A ws (o ++ l.reverse) (mB ++ (mW ++ mW')) *
          (Expr.tensor vb (.cup y)).eval A ws (mB ++ (mW ++ mW')) [] =
        (if mW.reverse = mW' then 1 else 0) * ((if l.reverse = mW' then 1 else 0) *
          (J.eval A ws o (mB ++ mW) * vb.eval A ws mB [])) := by
      intro mW' vW'
      have vW'z : Valid A.dim (ws.word z) mW' := by rw [hz]; exact vW'
      have lW' := fuseValid_length vW'
      simp only [WordNode.dualWord,List.length_map,List.length_reverse] at lW'
      rw [Expr.eval_tensor_def,Expr.eval_tensor_def]
      simp only [hb,List.length_nil,List.take_zero,List.drop_zero]
      have t1 : (o ++ l.reverse).take (J.tgt ws).length = o := List.take_left' lo
      have t2 : (o ++ l.reverse).drop (J.tgt ws).length = l.reverse := List.drop_left' lo
      have t3 : (mB ++ (mW ++ mW')).take (J.src ws).length = mB ++ mW := by
        rw [hlen,← List.append_assoc]; exact List.take_left' (by simp)
      have t4 : (mB ++ (mW ++ mW')).drop (J.src ws).length = mW' := by
        rw [hlen,← List.append_assoc]; exact List.drop_left' (by simp)
      have t5 : (mB ++ (mW ++ mW')).take (vb.tgt ws).length = mB := List.take_left' lB
      have t6 : (mB ++ (mW ++ mW')).drop (vb.tgt ws).length = mW ++ mW' := List.drop_left' lB
      rw [t1,t2,t3,t4,t5,t6,eval_cupSnake A ws hκ vlr vW'z]
      have t7 : (mW ++ mW').drop (ws.word y).length = mW' := List.drop_left' lW
      have t8 : (mW ++ mW').take (ws.word y).length = mW := List.take_left' lW
      simp only [Expr.eval,t7,t8,true_and]
      by_cases h1 : mW' = mW.reverse
      · subst h1; simp
      · simp [h1,Ne.symm h1]
    rw [sumOver_congr A.dim _ e]
    have vWr : Valid A.dim (WordNode.dualWord (ws.word y)) mW.reverse := valid_dualWord_reverse vW
    rw [MagicBlocks.sumOver_delta A.dim _ _ vWr]
    by_cases h : l = mW
    · subst h; simp
    · have h' : l.reverse ≠ mW.reverse := fun e => h (List.reverse_injective e)
      simp [h,h']
  rw [sumOver_congr A.dim _ point,MagicBlocks.sumOver_delta A.dim _ _ vl]

/-- **Ungluing the last factor** (Section 14): the owner `J ∘ (f_B ⊗ ω)`, `ω` a coupon state on the word at `y`, is the
sum over the new port of the owner with the last factor unglued times the coupon state. -/
theorem eval_unglueLast {κ e₀ w : ℕ} {vb J : Expr} {ω x y z : ℕ} (hκ : CupCoupon A ws κ e₀ w z)
    (hx : ws.word x = [])
    (hz : ws.word z = WordNode.dualWord (ws.word y)) (hb : vb.src ws = []) (hsrc : J.src ws = vb.tgt ws ++ ws.word y)
    {o : List ℕ} (vo : Valid A.dim (J.tgt ws) o) :
    (Expr.comp (.tensor vb (.coupon ω x y)) J).eval A ws o [] =
      sumOver A.dim (ws.word y) (fun l => (unglueLast κ e₀ w vb J y z).eval A ws (o ++ l.reverse) [] *
        A.coupon ω [] (ws.word y) l []) := by
  have cond : (Expr.tensor vb (.coupon ω x y)).tgt ws = J.src ws := by simp only [Expr.tgt,hsrc]
  rw [Expr.eval_comp_def,ite_eq_left cond]
  simp only [Expr.tgt]
  rw [sumOver_append_words]
  have lhs : ∀ mB, Valid A.dim (vb.tgt ws) mB → sumOver A.dim (ws.word y) (fun l =>
      J.eval A ws o (mB ++ l) * (Expr.tensor vb (.coupon ω x y)).eval A ws (mB ++ l) []) =
      sumOver A.dim (ws.word y) (fun l => J.eval A ws o (mB ++ l) * vb.eval A ws mB [] *
        A.coupon ω [] (ws.word y) l []) := by
    intro mB vB
    have lB := fuseValid_length vB
    refine sumOver_congr A.dim _ fun l _ => ?_
    rw [Expr.eval_tensor_def]
    simp only [hb,List.length_nil,List.take_zero,List.drop_zero,List.take_left' lB,
      List.drop_left' lB,Expr.eval,hx]
    ring
  rw [sumOver_congr A.dim _ lhs]
  have rhs : ∀ l, Valid A.dim (ws.word y) l → (unglueLast κ e₀ w vb J y z).eval A ws (o ++ l.reverse) [] *
      A.coupon ω [] (ws.word y) l [] =
      sumOver A.dim (vb.tgt ws) (fun mB => J.eval A ws o (mB ++ l) * vb.eval A ws mB [] *
        A.coupon ω [] (ws.word y) l []) := by
    intro l vl
    rw [eval_unglueLast_point A ws hκ hz hb hsrc vo vl,fuseSum_mul_right]
  rw [sumOver_congr A.dim _ rhs,sumOver_comm]

/-- The entry of the owner with its first factor unglued, at a value of the new port. -/
theorem eval_unglueFirst_point {κ e₀ w : ℕ} {va J : Expr} {y z : ℕ} (hκ : CupCoupon A ws κ e₀ w z)
    (hz : ws.word z = WordNode.dualWord (ws.word y))
    (hsrc : J.src ws = ws.word y ++ va.tgt ws) {o l : List ℕ} (vl : Valid A.dim (ws.word y) l) :
    (unglueFirst κ e₀ w va J z).eval A ws (l.reverse ++ o) [] =
      sumOver A.dim (va.tgt ws) (fun mA => J.eval A ws o (l ++ mA) * va.eval A ws mA []) := by
  have ll := fuseValid_length vl
  have hzz : WordNode.dualWord (ws.word z) = ws.word y := by rw [hz,dualWord_dualWord]
  have lz : (ws.word z).length = (ws.word y).length := by rw [hz]; simp [WordNode.dualWord]
  have cond : (Expr.tensor (.cup z) va).tgt ws = (Expr.tensor (cupSnake κ e₀ w z) J).src ws := by
    simp only [Expr.tgt,Expr.src,cupSnake_src ws hκ.1,hsrc,hzz,List.append_assoc]
  rw [unglueFirst,Expr.eval_comp_def,ite_eq_left cond]
  simp only [Expr.tgt]
  rw [sumOver_append_words,sumOver_append_words]
  have vlr : Valid A.dim (ws.word z) l.reverse := by rw [hz]; exact valid_dualWord_reverse vl
  have point : ∀ mz, Valid A.dim (ws.word z) mz → sumOver A.dim (WordNode.dualWord (ws.word z)) (fun mw =>
      sumOver A.dim (va.tgt ws) (fun mA =>
        (Expr.tensor (cupSnake κ e₀ w z) J).eval A ws (l.reverse ++ o) ((mz ++ mw) ++ mA) *
          (Expr.tensor (.cup z) va).eval A ws ((mz ++ mw) ++ mA) [])) =
      (if l.reverse = mz then 1 else 0) *
        sumOver A.dim (va.tgt ws) (fun mA => J.eval A ws o (l ++ mA) * va.eval A ws mA []) := by
    intro mz vz
    have lz' := fuseValid_length vz
    have e : ∀ mw, Valid A.dim (WordNode.dualWord (ws.word z)) mw → sumOver A.dim (va.tgt ws) (fun mA =>
        (Expr.tensor (cupSnake κ e₀ w z) J).eval A ws (l.reverse ++ o) ((mz ++ mw) ++ mA) *
          (Expr.tensor (.cup z) va).eval A ws ((mz ++ mw) ++ mA) []) =
        (if mz.reverse = mw then 1 else 0) * ((if l.reverse = mz then 1 else 0) *
          sumOver A.dim (va.tgt ws) (fun mA => J.eval A ws o (mw ++ mA) * va.eval A ws mA [])) := by
      intro mw vw
      have lw := fuseValid_length vw
      simp only [WordNode.dualWord,List.length_map,List.length_reverse] at lw
      rw [← sumOver_mul_left,← sumOver_mul_left]
      refine sumOver_congr A.dim _ fun mA vA => ?_
      rw [Expr.eval_tensor_def,Expr.eval_tensor_def,cupSnake_tgt,cupSnake_src ws hκ.1]
      simp only [Expr.src,Expr.tgt,List.length_nil,List.take_nil,List.drop_nil]
      have hl : (ws.word z).length = l.reverse.length := by simp [lz,ll]
      have t1 : (l.reverse ++ o).take (ws.word z).length = l.reverse := List.take_left' hl.symm
      have t2 : (l.reverse ++ o).drop (ws.word z).length = o := List.drop_left' hl.symm
      have t3 : ((mz ++ mw) ++ mA).take (ws.word z).length = mz := by
        rw [List.append_assoc]; exact List.take_left' lz'
      have t4 : ((mz ++ mw) ++ mA).drop (ws.word z).length = mw ++ mA := by
        rw [List.append_assoc]; exact List.drop_left' lz'
      have hlen2 : (ws.word z ++ WordNode.dualWord (ws.word z)).length = (mz ++ mw).length := by
        simp [lz',lw,WordNode.dualWord]
      have t5 : ((mz ++ mw) ++ mA).take (ws.word z ++ WordNode.dualWord (ws.word z)).length = mz ++ mw :=
        List.take_left' hlen2.symm
      have t6 : ((mz ++ mw) ++ mA).drop (ws.word z ++ WordNode.dualWord (ws.word z)).length = mA :=
        List.drop_left' hlen2.symm
      rw [t1,t2,t3,t4,t5,t6,eval_cupSnake A ws hκ vlr vz]
      have t7 : (mz ++ mw).drop (ws.word z).length = mw := List.drop_left' lz'
      have t8 : (mz ++ mw).take (ws.word z).length = mz := List.take_left' lz'
      simp only [Expr.eval,t7,t8,true_and]
      by_cases h1 : mw = mz.reverse
      · subst h1; simp
      · simp [h1,Ne.symm h1]
    rw [sumOver_congr A.dim _ e]
    have vzr : Valid A.dim (WordNode.dualWord (ws.word z)) mz.reverse := valid_dualWord_reverse vz
    rw [MagicBlocks.sumOver_delta A.dim _ _ vzr]
    by_cases h : l.reverse = mz
    · subst h; simp
    · simp [h]
  rw [sumOver_congr A.dim _ point,MagicBlocks.sumOver_delta A.dim _ _ vlr]

/-- **Ungluing the first factor** (Section 14): the owner `J ∘ (ω ⊗ f_A)`, `ω` a coupon state on the word at `y`, is
the sum over the new port of the owner with the first factor unglued times the coupon state. -/
theorem eval_unglueFirst {κ e₀ w : ℕ} {va J : Expr} {ω x y z : ℕ} (hκ : CupCoupon A ws κ e₀ w z)
    (hx : ws.word x = [])
    (hz : ws.word z = WordNode.dualWord (ws.word y)) (hsrc : J.src ws = ws.word y ++ va.tgt ws) (o : List ℕ) :
    (Expr.comp (.tensor (.coupon ω x y) va) J).eval A ws o [] =
      sumOver A.dim (ws.word y) (fun l => (unglueFirst κ e₀ w va J z).eval A ws (l.reverse ++ o) [] *
        A.coupon ω [] (ws.word y) l []) := by
  have cond : (Expr.tensor (.coupon ω x y) va).tgt ws = J.src ws := by simp only [Expr.tgt,hsrc]
  rw [Expr.eval_comp_def,ite_eq_left cond]
  simp only [Expr.tgt]
  rw [sumOver_append_words]
  refine sumOver_congr A.dim _ fun l vl => ?_
  have ll := fuseValid_length vl
  rw [eval_unglueFirst_point A ws hκ hz hsrc (o := o) vl,← fuseSum_mul_right]
  refine sumOver_congr A.dim _ fun mA _ => ?_
  rw [Expr.eval_tensor_def]
  simp only [Expr.tgt,Expr.src,hx,List.length_nil,List.take_zero,List.drop_zero,List.take_left' ll,
    List.drop_left' ll,Expr.eval]
  ring

end Eval

end SymPlGH.Record.Direct
