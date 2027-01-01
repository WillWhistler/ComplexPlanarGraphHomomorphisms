module

public import SymPlGH.Paper.Section14RecordMoveShadedFormsCups
public import SymPlGH.Paper.Section14RecordPlusValueOps

/-!
# The cup of a string placed as nested cups of its blocks has the value of the cup (Section 14.10, Lemma 14.43)

Placing the cup of `A` at the position `|U|` of the output of a value with the output `U T`, then the cup of `B` at
its midpoint, gives the value with the cup of `A B` placed at `|U|` (`insertOut_cup_nest_eqOn`), at every valid
index.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

theorem take_append_len {α : Type} {p r : List α} {n k : ℕ} (hp : p.length = n) :
    (p ++ r).take (n + k) = p ++ r.take k := by
  subst hp
  rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]

theorem drop_append_len {α : Type} {p r : List α} {n k : ℕ} (hp : p.length = n) :
    (p ++ r).drop (n + k) = r.drop k := by
  subst hp
  rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, Nat.add_sub_cancel_left]

/-- The target of an insertion after a prefix. -/
theorem insertOut_tgt_shift {Y Z c : NVal} {U : Word} (k : ℕ) (h : Y.tgt = U ++ Z.tgt) :
    (NVal.insertOut (U.length + k) c Y).tgt = U ++ (NVal.insertOut k c Z).tgt := by
  simp only [NVal.insertOut, h, take_append_len (rfl : U.length = U.length),
    drop_append_len (rfl : U.length = U.length), List.append_assoc]

/-- The entries of an insertion after a prefix. -/
theorem insertOut_f_shift {Y Z c : NVal} {p : List ℕ} {n : ℕ} {i : List ℕ} (k : ℕ) (hp : p.length = n)
    (h : ∀ r, Y.f (p ++ r) i = Z.f r []) :
    ∀ r, (NVal.insertOut (n + k) c Y).f (p ++ r) i = (NVal.insertOut k c Z).f r [] := by
  intro r
  simp only [NVal.insertOut]
  rw [drop_append_len hp, take_append_len hp, show n + k + c.tgt.length = n + (k + c.tgt.length) by omega,
    drop_append_len hp, List.append_assoc, h]

/-- **The cup of `B` placed at the midpoint of the cup of `A` is the cup of `A B`**, after any prefix `U` of the
output, at every valid index. -/
theorem insertOut_cup_nest_eqOn (d : ℕ → ℕ) (U A B T : Word) (X : NVal) (hX : X.tgt = U ++ T) :
    NVal.EqOn d (NVal.insertOut (U.length + A.length) (NVal.cupOf B) (NVal.insertOut U.length (NVal.cupOf A) X))
      (NVal.insertOut U.length (NVal.cupOf (A ++ B)) X) := by
  let Z : List ℕ → List ℕ → NVal := fun p i => ⟨[], T, fun r _ => X.f (p ++ r) i⟩
  have hZt : ∀ p i, (Z p i).tgt = T := fun _ _ => rfl
  have t1 : (NVal.insertOut U.length (NVal.cupOf A) X).tgt =
      U ++ (NVal.insertOut 0 (NVal.cupOf A) (Z [] [])).tgt := by
    have := insertOut_tgt_shift (Y := X) (c := NVal.cupOf A) (Z := Z [] []) 0 (by rw [hZt]; exact hX)
    simpa using this
  have tL : (NVal.insertOut (U.length + A.length) (NVal.cupOf B) (NVal.insertOut U.length (NVal.cupOf A) X)).tgt =
      U ++ (NVal.insertOut A.length (NVal.cupOf B) (NVal.insertOut 0 (NVal.cupOf A) (Z [] []))).tgt :=
    insertOut_tgt_shift _ t1
  have tR : (NVal.insertOut U.length (NVal.cupOf (A ++ B)) X).tgt =
      U ++ (NVal.insertOut 0 (NVal.cupOf (A ++ B)) (Z [] [])).tgt := by
    have := insertOut_tgt_shift (Y := X) (c := NVal.cupOf (A ++ B)) (Z := Z [] []) 0 (by rw [hZt]; exact hX)
    simpa using this
  have hN := insertOut_cup_nested A B (Z [] [])
  refine ⟨rfl, by rw [tL, tR, hN.1], fun o i ho _ => ?_⟩
  rw [tL] at ho
  obtain ⟨p, r, rfl, hp, hr⟩ := valid_split d ho
  have lp : p.length = U.length := by unfold Valid at hp; exact (List.Forall₂.length_eq hp).symm
  have lr : r.length = (NVal.insertOut A.length (NVal.cupOf B) (NVal.insertOut 0 (NVal.cupOf A) (Z p i))).tgt.length := by
    unfold Valid at hr; exact (List.Forall₂.length_eq hr).symm
  have base : ∀ r, X.f (p ++ r) i = (Z p i).f r [] := fun _ => rfl
  have s1 := insertOut_f_shift (c := NVal.cupOf A) 0 lp base
  simp only [Nat.add_zero] at s1
  have s2 := insertOut_f_shift (c := NVal.cupOf B) A.length lp s1
  have s3 := insertOut_f_shift (c := NVal.cupOf (A ++ B)) 0 lp base
  simp only [Nat.add_zero] at s3
  rw [s2, s3]
  exact (insertOut_cup_nested A B (Z p i)).2 r lr

end SymPlGH.Paper.Section14Composite
