module

public import SymPlGH.Paper.Section14RecordPlusValueOps

/-!
# Identities, and the cup and the pairing of a concatenation

The agreement of two values on the indices of their strings is an equivalence, compatible with tensor products and
compositions (`NVal.EqOn.symm`, `NVal.EqOn.trans`, `NVal.EqOn.tensor`, `NVal.EqOn.comp`). Identities are neutral
(`comp_idOn_left`, `comp_idOn_right`), the identity of a concatenation is the tensor product of the identities
(`tensor_idOn_eqOn`), the cup of a concatenation `A B` is the cup of `B` placed inside the cup of `A`
(`cupOf_append_eqOn`), and the pairing of `A B` is the pairing of `A` inside, followed by the pairing of `B`
(`capOf_append_eqOn`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

variable {d : ℕ → ℕ}

theorem NVal.EqOn.refl (V : NVal) : NVal.EqOn d V V := ⟨rfl, rfl, fun _ _ _ _ => rfl⟩

theorem NVal.EqOn.symm {V V' : NVal} (h : NVal.EqOn d V V') : NVal.EqOn d V' V := by
  obtain ⟨es, et, ef⟩ := h
  exact ⟨es.symm, et.symm, fun o i ho hi => (ef o i (et ▸ ho) (es ▸ hi)).symm⟩

theorem NVal.EqOn.trans {V V' V'' : NVal} (h : NVal.EqOn d V V') (h' : NVal.EqOn d V' V'') : NVal.EqOn d V V'' := by
  obtain ⟨es, et, ef⟩ := h
  obtain ⟨es', et', ef'⟩ := h'
  exact ⟨es.trans es', et.trans et', fun o i ho hi => (ef o i ho hi).trans (ef' o i (et ▸ ho) (es ▸ hi))⟩

theorem NVal.EqOn.tensor {x x' y y' : NVal} (hx : NVal.EqOn d x x') (hy : NVal.EqOn d y y') :
    NVal.EqOn d (x.tensor y) (x'.tensor y') := by
  obtain ⟨xs, xt, xf⟩ := hx
  obtain ⟨ys, yt, yf⟩ := hy
  refine ⟨by simp [NVal.tensor, xs, ys], by simp [NVal.tensor, xt, yt], fun o i ho hi => ?_⟩
  change Valid d (x.tgt ++ y.tgt) o at ho
  change Valid d (x.src ++ y.src) i at hi
  rw [NVal.tensor_f, NVal.tensor_f, ← xt, ← xs, xf _ _ ho.take_append hi.take_append,
    yf _ _ ho.drop_append hi.drop_append]

theorem NVal.EqOn.comp {x x' y y' : NVal} (hx : NVal.EqOn d x x') (hy : NVal.EqOn d y y') (h : x.tgt = y.src) :
    NVal.EqOn d (NVal.comp d x y) (NVal.comp d x' y') := by
  obtain ⟨xs, xt, xf⟩ := hx
  obtain ⟨ys, yt, yf⟩ := hy
  refine ⟨xs, yt, fun o i ho hi => ?_⟩
  change Valid d y.tgt o at ho
  change Valid d x.src i at hi
  rw [NVal.comp_f_plus d h, NVal.comp_f_plus d (by rw [← xt, ← ys, h]), ← xt]
  exact sumOver_congr d _ fun m hm => by rw [yf o m ho (h ▸ hm), xf m i hm hi]

theorem comp_idOn_left (x : NVal) : NVal.EqOn d (NVal.comp d (NVal.idOn x.src) x) x := by
  refine ⟨rfl, rfl, fun o i ho hi => ?_⟩
  rw [NVal.comp_f_plus d rfl]
  exact sumOver_delta_r d x.src i hi (fun m => x.f o m)

theorem comp_idOn_right (x : NVal) : NVal.EqOn d (NVal.comp d x (NVal.idOn x.tgt)) x := by
  refine ⟨rfl, rfl, fun o i ho hi => ?_⟩
  rw [NVal.comp_f_plus d rfl]
  exact sumOver_delta_l d x.tgt o ho (fun m => x.f m i)

theorem tensor_idOn_eqOn (A B : Word) :
    NVal.EqOn d (NVal.tensor (NVal.idOn A) (NVal.idOn B)) (NVal.idOn (A ++ B)) := by
  refine ⟨rfl, rfl, fun o i ho hi => ?_⟩
  change Valid d (A ++ B) o at ho
  change Valid d (A ++ B) i at hi
  obtain ⟨a, b, rfl, ha, hb⟩ := valid_split d ho
  obtain ⟨a', b', rfl, ha', hb'⟩ := valid_split d hi
  have la := valid_length ha
  have la' := valid_length ha'
  show (if (a ++ b).take A.length = (a' ++ b').take A.length then (1 : ℂ) else 0) *
      (if (a ++ b).drop A.length = (a' ++ b').drop A.length then 1 else 0) = if a ++ b = a' ++ b' then 1 else 0
  rw [List.take_left' la, List.take_left' la', List.drop_left' la, List.drop_left' la']
  have key : a ++ b = a' ++ b' ↔ a = a' ∧ b = b' :=
    ⟨fun e => List.append_inj e (la.trans la'.symm), fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩
  by_cases h1 : a = a' <;> by_cases h2 : b = b' <;> simp [key, h1, h2]

/-- **The cup of a concatenation** `A B` is the cup of `B` placed inside the cup of `A`. -/
theorem cupOf_append_eqOn (A B : Word) :
    NVal.EqOn d (NVal.cupOf (A ++ B)) (NVal.insertOut A.length (NVal.cupOf B) (NVal.cupOf A)) := by
  have hA : (WordNode.dualWord A).length = A.length := length_dualWord A
  have hB : (WordNode.dualWord B).length = B.length := length_dualWord B
  refine ⟨rfl, ?_, fun o i ho hi => ?_⟩
  · show (A ++ B) ++ WordNode.dualWord (A ++ B) =
      (A ++ WordNode.dualWord A).take A.length ++ (B ++ WordNode.dualWord B) ++
        (A ++ WordNode.dualWord A).drop A.length
    simp [WordNode.dualWord_append]
  change Valid d ((A ++ B) ++ WordNode.dualWord (A ++ B)) o at ho
  change Valid d [] i at hi
  obtain rfl := valid_nil_iff.mp hi
  rw [WordNode.dualWord_append] at ho
  obtain ⟨ab, ce, rfl, hab, hce⟩ := valid_split d ho
  obtain ⟨a, b, rfl, ha, hb⟩ := valid_split d hab
  obtain ⟨c, e, rfl, hc, he⟩ := valid_split d hce
  have la := valid_length ha
  have lb := valid_length hb
  have lc := valid_length hc
  have le := valid_length he
  rw [hB] at lc
  rw [hA] at le
  have lab : (a ++ b).length = (A ++ B).length := by simp [la, lb]
  show (if [] = [] ∧ (a ++ b ++ (c ++ e)).drop (A ++ B).length = ((a ++ b ++ (c ++ e)).take (A ++ B).length).reverse
      then (1 : ℂ) else 0) =
    (if [] = [] ∧ (((a ++ b ++ (c ++ e)).drop A.length).take (B ++ WordNode.dualWord B).length).drop B.length =
        ((((a ++ b ++ (c ++ e)).drop A.length).take (B ++ WordNode.dualWord B).length).take B.length).reverse
      then 1 else 0) *
    (if [].take 0 = [] ∧ ((a ++ b ++ (c ++ e)).take A.length ++
        (a ++ b ++ (c ++ e)).drop (A.length + (B ++ WordNode.dualWord B).length)).drop A.length =
        (((a ++ b ++ (c ++ e)).take A.length ++
          (a ++ b ++ (c ++ e)).drop (A.length + (B ++ WordNode.dualWord B).length)).take A.length).reverse
      then 1 else 0)
  have e1 : (a ++ b ++ (c ++ e)).drop A.length = b ++ (c ++ e) := by
    rw [List.append_assoc, List.drop_left' la]
  have e2 : (a ++ b ++ (c ++ e)).take A.length = a := by rw [List.append_assoc, List.take_left' la]
  have lbc : (b ++ c).length = (B ++ WordNode.dualWord B).length := by simp [lb, lc, hB]
  have e3 : (a ++ b ++ (c ++ e)).drop (A.length + (B ++ WordNode.dualWord B).length) = e := by
    rw [show A.length + (B ++ WordNode.dualWord B).length = (a ++ b ++ c).length by simp [la, lb, lc, hB],
      show a ++ b ++ (c ++ e) = (a ++ b ++ c) ++ e by simp]
    exact List.drop_left
  rw [List.take_left' lab, List.drop_left' lab, e1, e2, e3, ← List.append_assoc b c e, List.take_left' lbc,
    List.drop_left' lb, List.take_left' lb, List.take_left' la, List.drop_left' la, List.reverse_append]
  have key : c ++ e = b.reverse ++ a.reverse ↔ c = b.reverse ∧ e = a.reverse :=
    ⟨fun h => List.append_inj h (by simp [lb, lc]), fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩
  by_cases h1 : c = b.reverse <;> by_cases h2 : e = a.reverse <;> simp [key, h1, h2]

/-- **The pairing of a concatenation** `A W` is the pairing of `A` inside, followed by the pairing of `W`. -/
theorem capOf_append_eqOn (A W : Word) :
    NVal.EqOn d (NVal.capOf (A ++ W))
      (NVal.comp d (NVal.tensor (NVal.idOn (WordNode.dualWord W)) (NVal.tensor (NVal.capOf A) (NVal.idOn W)))
        (NVal.capOf W)) := by
  have hA : (WordNode.dualWord A).length = A.length := length_dualWord A
  have hW : (WordNode.dualWord W).length = W.length := length_dualWord W
  refine ⟨?_, rfl, fun o i ho hi => ?_⟩
  · show WordNode.dualWord (A ++ W) ++ (A ++ W) =
      WordNode.dualWord W ++ ((WordNode.dualWord A ++ A) ++ W)
    simp [WordNode.dualWord_append]
  change Valid d [] o at ho
  change Valid d (WordNode.dualWord (A ++ W) ++ (A ++ W)) i at hi
  obtain rfl := valid_nil_iff.mp ho
  rw [WordNode.dualWord_append] at hi
  obtain ⟨w1a1, a2w2, rfl, h1, h2⟩ := valid_split d hi
  obtain ⟨w1, a1, rfl, hw1, ha1⟩ := valid_split d h1
  obtain ⟨a2, w2, rfl, ha2, hw2⟩ := valid_split d h2
  have lw1 := valid_length hw1
  have la1 := valid_length ha1
  have la2 := valid_length ha2
  have lw2 := valid_length hw2
  rw [hW] at lw1
  rw [hA] at la1
  rw [NVal.comp_f_plus d (by simp [NVal.tensor, NVal.idOn, NVal.capOf])]
  show (if [] = [] ∧ (w1 ++ a1 ++ (a2 ++ w2)).drop (A ++ W).length =
      ((w1 ++ a1 ++ (a2 ++ w2)).take (A ++ W).length).reverse then (1 : ℂ) else 0) =
    sumOver d (WordNode.dualWord W ++ ([] ++ W)) _
  have lwa : (w1 ++ a1).length = (A ++ W).length := by simp [lw1, la1]; omega
  rw [List.take_left' lwa, List.drop_left' lwa, sumOver_app, List.reverse_append]
  simp only [List.nil_append, true_and]
  rw [← sumOver_delta_l d _ w1 hw1 (fun x => (if a2 ++ w2 = a1.reverse ++ w1.reverse then (1 : ℂ) else 0))]
  refine sumOver_congr d _ fun x hx => ?_
  have lx := valid_length hx
  rw [hW] at lx
  rw [← sumOver_delta_l d W w2 hw2 (fun y => (if w1 = x then (1 : ℂ) else 0) *
    (if a2 ++ w2 = a1.reverse ++ w1.reverse then (1 : ℂ) else 0))]
  refine sumOver_congr d W fun y hy => ?_
  have ly := valid_length hy
  simp only [NVal.tensor_f, NVal.idOn, NVal.capOf, List.length_nil, List.take_zero, List.drop_zero,
    List.length_append, hW, hA, true_and, List.append_assoc]
  have la12 : (a1 ++ a2).length = A.length + A.length := by simp [la1, la2]
  rw [List.take_left' lw1, List.drop_left' lw1, List.take_left' lx, List.drop_left' lx, ← List.append_assoc a1 a2 w2,
    List.take_left' la12, List.drop_left' la12, List.take_left' la1, List.drop_left' la1]
  have key : a2 ++ w2 = a1.reverse ++ w1.reverse ↔ a2 = a1.reverse ∧ w2 = w1.reverse :=
    ⟨fun h => List.append_inj h (by simp [la1, la2]), fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩
  by_cases e1 : w1 = x
  · subst e1
    by_cases e2 : w2 = y
    · subst e2
      by_cases e3 : a2 = a1.reverse <;> by_cases e4 : w2 = w1.reverse <;> simp [key, e3, e4]
    · have e2' : ¬ y = w2 := fun h => e2 h.symm
      simp [e2, e2']
  · have e1' : ¬ x = w1 := fun h => e1 h.symm
    simp [e1, e1']

end SymPlGH.Paper.Section14Record
