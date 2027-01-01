module

public import SymPlGH.Decision.Compile.Bal.OddCol.SortIota
public import SymPlGH.Decision.Compile.Bal.OddCol.Inputs

/-!
# The literal states of the leaf rows as functions of colour lists (Section 44)

Theorem 43.4 and Section 44 (the encodings `ι_{L,u} e_x = e_x^{⊗k}`, `ι_{R,u} e_y = (U e_y)^{⊗k}` of the sorts
into the carrier `V`).

At the encodings of the sorts `sortIota`, each leaf row of the column form (`leafLit`) is the flat matrix of a function
of the colour lists of its carrier word (`leafLit_eq_flat`):

* `sortIotaFn`, `sortRows`: the encoding of a sort and the tensor encoding `ι_X` of a word of sorts, as functions of
  the colour lists, the sorts read on consecutive blocks of the carrier coordinates (`carIso_wT`);
* `leafRowFn`: the encoded palette state `ι_Y p`, the bent encoded adjoint `z ↦ conj ((ι_X p)(z reversed))`, the bent
  encoded identity `z ↦ (ι ι^*)(z₂, z₁ reversed)` of a sort, and the empty state.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open SymPlGH.Decision.Compile SymPlGH.Decision.Spaces SymPlGH.Decision.Diagram SymPlGH.Decision.Compile.Bal.OddPal
  SymPlGH.Decision.Branch

variable (cc : CycCode) [NeZero cc.2.2.1]

/-- **The literal function of the encoding of a sort**: the flat function of `sortIota`, `e_x ↦ (U e_x)^{⊗k}`. -/
def sortIotaFn (x : OddSort (2 ^ (cc.1 + 1))) (ys xs : List (litC cc)) : ℂ :=
  (ys.map fun y => (if x.1 then rightU cc else fun y z => if y = z then 1 else 0) y (xs.headD 0)).prod

/-- The literal state of a sort is the flat state of its colour function. -/
theorem sortIota_eq_flat (x : OddSort (2 ^ (cc.1 + 1))) :
    sortIota cc x = flat (C := litC cc) (sortK cc x) 1 (sortIotaFn cc x) := rfl

/-- **The literal function of the tensor encoding of a word of sorts**: the encodings of the sorts on the consecutive
blocks of the carrier coordinates. -/
def sortRows : List (OddSort (2 ^ (cc.1 + 1))) → List (litC cc) → List (litC cc) → ℂ
  | [], z, y => if z = y then 1 else 0
  | x :: ss, z, y => sortIotaFn cc x (z.take (sortK cc x)) (y.take 1) * sortRows ss (z.drop (sortK cc x)) (y.drop 1)

/-- The number of carrier letters of a list of sorts. -/
def sortsK (ss : List (OddSort (2 ^ (cc.1 + 1)))) : ℕ := (ss.map (sortK cc)).sum

/-- The number of reference letters of a list of sorts is additive. -/
theorem sortsK_cons (x : OddSort (2 ^ (cc.1 + 1))) (ss : List (OddSort (2 ^ (cc.1 + 1)))) :
    sortsK cc (x :: ss) = sortK cc x + sortsK cc ss := by
  simp [sortsK]

/-- The carrier word of a word of sorts has the sum of the powers of the sorts as letters. -/
theorem nK_wT_sortsK : ∀ ss : List (OddSort (2 ^ (cc.1 + 1))), nK cc (wT (sortO cc) ss) = sortsK cc ss
  | [] => rfl
  | x :: ss => by
    show (wlistL (carWord (sortEW cc) (.letter (sortO cc x))) ++
      wlistL (carWord (sortEW cc) (wT (sortO cc) ss))).length = _
    rw [List.length_append, sortsK_cons]
    exact congrArg₂ (· + ·) (nK_letter cc x) (nK_wT_sortsK ss)

/-- The identity of one coordinate as a flat matrix of colour lists. -/
theorem fid_one_eq_flat :
    fid 1 = flat (C := litC cc) 0 0 fun y x => if y = x then 1 else 0 := by
  have h := fid_flat (C := litC cc) 0
  rwa [pow_zero] at h

/-- **The tensor encoding of a word of sorts** is the flat matrix of `sortRows`. -/
theorem carIso_wT : ∀ ss : List (OddSort (2 ^ (cc.1 + 1))),
    carIso (oddNL cc) (carNL cc) (sortEW cc) (sortEnc cc (sortIota cc)) (wT (sortO cc) ss) =
      flat (C := litC cc) (sortsK cc ss) ss.length (sortRows cc ss)
  | [] => fid_one_eq_flat cc
  | x :: ss => by
    have e1 : SymPlGH.Decision.Diagram.wsize (carNL cc) (carWord (sortEW cc) (.letter (sortO cc x))) =
        Fintype.card (litC cc) ^ sortK cc x := by
      rw [wsize_carWord, nK_letter]
    have e2 : SymPlGH.Decision.Diagram.wsize (oddNL cc) (.letter (sortO cc x)) = Fintype.card (litC cc) ^ 1 :=
      (pow_one _).symm
    have e3 : SymPlGH.Decision.Diagram.wsize (carNL cc) (carWord (sortEW cc) (wT (sortO cc) ss)) =
        Fintype.card (litC cc) ^ sortsK cc ss := by
      rw [wsize_carWord, nK_wT_sortsK]
    have e4 : SymPlGH.Decision.Diagram.wsize (oddNL cc) (wT (sortO cc) ss) = Fintype.card (litC cc) ^ ss.length :=
      wsize_wT (fun _ => rfl) ss
    show fkron (SymPlGH.Decision.Diagram.wsize (carNL cc) (carWord (sortEW cc) (.letter (sortO cc x))))
      (SymPlGH.Decision.Diagram.wsize (oddNL cc) (.letter (sortO cc x)))
      (SymPlGH.Decision.Diagram.wsize (carNL cc) (carWord (sortEW cc) (wT (sortO cc) ss)))
      (SymPlGH.Decision.Diagram.wsize (oddNL cc) (wT (sortO cc) ss)) (sortIota cc x)
      (carIso (oddNL cc) (carNL cc) (sortEW cc) (sortEnc cc (sortIota cc)) (wT (sortO cc) ss)) = _
    rw [e1, e2, e3, e4, carIso_wT ss, sortIota_eq_flat, fkron_flat, sortsK_cons, List.length_cons,
      Nat.add_comm 1 ss.length]
    rfl

/-- **The literal function of a leaf row** (Section 44): the encoded palette state `ι_Y p`, the bent encoded
adjoint `z ↦ conj ((ι_X p)(z reversed))`, the bent encoded identity `z ↦ (ι ι^*)(z₂, z₁ reversed)` of a sort, and the
empty state. -/
def leafRowFn : Option (OddLeafRow cc) → List (litC cc) → ℂ
  | none, z => if z = [] then 1 else 0
  | some (.inl k), z => lsum (C := litC cc) (oddGens cc)[k].len fun y =>
      sortRows cc ((oddGens cc)[k].zsorts (2 ^ (cc.1 + 1))) z y * ogState cc (repDeg cc) (oddGens cc)[k] y
  | some (.inr (.inl k)), z => lsum (C := litC cc) (oddGens cc)[k].len fun y =>
      star (ogState cc (repDeg cc) (oddGens cc)[k] y) *
        star (sortRows cc ((oddGens cc)[k].zsorts (2 ^ (cc.1 + 1))) z.reverse y)
  | some (.inr (.inr x)), z => lsum (C := litC cc) 1 fun y =>
      sortIotaFn cc x (z.drop (sortK cc x)) y * star (sortIotaFn cc x (z.take (sortK cc x)).reverse y)

/-- The palette word of a generator is the word of its sorts. -/
theorem palWord_eq (k : Fin (oddGens cc).length) :
    palWord cc k = wT (sortO cc) ((oddGens cc)[k].zsorts (2 ^ (cc.1 + 1))) := rfl

/-- The carrier word of a palette slot has the sum of the powers of the sorts of its generator as letters. -/
theorem nK_palWord_sortsK (k : Fin (oddGens cc).length) :
    nK cc (palWord cc k) = sortsK cc ((oddGens cc)[k].zsorts (2 ^ (cc.1 + 1))) :=
  nK_wT_sortsK cc _

/-- The tensor encoding of the carrier word of a palette slot, with the number of strands of its generator. -/
theorem carIso_palWord (k : Fin (oddGens cc).length) :
    carIso (oddNL cc) (carNL cc) (sortEW cc) (sortEnc cc (sortIota cc)) (palWord cc k) =
      flat (C := litC cc) (nK cc (palWord cc k)) (oddGens cc)[k].len
        (sortRows cc ((oddGens cc)[k].zsorts (2 ^ (cc.1 + 1)))) := by
  rw [palWord_eq, carIso_wT, nK_wT_sortsK, OGen.length_zsorts]

/-- The size of the palette word of a generator is the number of colours raised to its length. -/
theorem wsize_palWord (k : Fin (oddGens cc).length) :
    SymPlGH.Decision.Diagram.wsize (oddNL cc) (palWord cc k) = Fintype.card (litC cc) ^ (oddGens cc)[k].len := by
  rw [palWord_eq, wsize_wT (fun _ => rfl), OGen.length_zsorts]

/-- The size of the carrier word of a palette word is the number of colours raised to its number of
    reference letters. -/
theorem wsize_carWord_palWord (k : Fin (oddGens cc).length) :
    SymPlGH.Decision.Diagram.wsize (carNL cc) (carWord (sortEW cc) (palWord cc k)) =
      Fintype.card (litC cc) ^ nK cc (palWord cc k) :=
  wsize_carWord cc _

/-- The palette state of a generator is the flat state of its colour function. -/
theorem palState_eq_flat (k : Fin (oddGens cc).length) :
    palState cc k = flat (C := litC cc) (oddGens cc)[k].len 0 fun ys _ => ogState cc (repDeg cc) (oddGens cc)[k] ys :=
  rfl

/-- **Every leaf row is the flat matrix of its literal function** on the colour lists of its carrier word. -/
theorem leafLit_eq_flat : ∀ ρ : Option (OddLeafRow cc),
    leafLit cc (sortIota cc) ρ = flat (C := litC cc) (leafWordD cc ρ).length 0 fun z _ => leafRowFn cc ρ z
  | none => by
    refine (fid_one_eq_flat cc).trans (flat_congr fun y x hy hx => ?_)
    rw [List.eq_nil_of_length_eq_zero hy, List.eq_nil_of_length_eq_zero hx]
    rfl
  | some (.inl k) => by
    have hlen : (leafWordD cc (some (.inl k))).length = nK cc (palWord cc k) := List.length_replicate
    rw [hlen]
    show bendF (litC cc) 0 (nK cc (palWord cc k))
      (carConj (oddNL cc) (carNL cc) (sortEW cc) (sortEnc cc (sortIota cc)) .empty (palWord cc k) (palState cc k)) =
        _
    have hb : Boxed (Fintype.card (litC cc) ^ (oddGens cc)[k].len) 1 (palState cc k) := by
      have h := boxed_flat (C := litC cc) (oddGens cc)[k].len 0
        fun ys _ => ogState cc (repDeg cc) (oddGens cc)[k] ys
      rwa [pow_zero] at h
    have hmul := fmul_flat (C := litC cc) (nK cc (palWord cc k)) (oddGens cc)[k].len 0
      (sortRows cc ((oddGens cc)[k].zsorts (2 ^ (cc.1 + 1))))
      (fun ys _ => ogState cc (repDeg cc) (oddGens cc)[k] ys)
    rw [pow_zero] at hmul
    have hF : carConj (oddNL cc) (carNL cc) (sortEW cc) (sortEnc cc (sortIota cc)) .empty (palWord cc k)
        (palState cc k) = flat (C := litC cc) (nK cc (palWord cc k)) 0 fun z _ =>
          lsum (C := litC cc) (oddGens cc)[k].len fun y =>
            sortRows cc ((oddGens cc)[k].zsorts (2 ^ (cc.1 + 1))) z y * ogState cc (repDeg cc) (oddGens cc)[k] y := by
      show fmul (SymPlGH.Decision.Diagram.wsize (carNL cc) (carWord (sortEW cc) (palWord cc k)))
        (SymPlGH.Decision.Diagram.wsize (oddNL cc) (palWord cc k)) 1
        (carIso (oddNL cc) (carNL cc) (sortEW cc) (sortEnc cc (sortIota cc)) (palWord cc k))
        (fmul (SymPlGH.Decision.Diagram.wsize (oddNL cc) (palWord cc k)) 1 1 (palState cc k) (fadj 1 1 (fid 1))) = _
      rw [fadj_fid, wsize_palWord, fmul_fid_right hb, wsize_carWord_palWord, carIso_palWord, palState_eq_flat, hmul]
    rw [hF]
    refine bendF_zero (Col := litC cc) ?_
    have h := boxed_flat (C := litC cc) (nK cc (palWord cc k)) 0
      fun z _ => leafRowFn cc (some (.inl k)) z
    rwa [pow_zero] at h
  | some (.inr (.inl k)) => by
    have hlen : (leafWordD cc (some (.inr (.inl k)))).length = nK cc (palWord cc k) := List.length_replicate
    rw [hlen]
    show bendF (litC cc) (nK cc (palWord cc k)) 0
      (carConj (oddNL cc) (carNL cc) (sortEW cc) (sortEnc cc (sortIota cc)) (palWord cc k) .empty
        (fadj (SymPlGH.Decision.Compile.wsize (oddNL cc) (palWord cc k)) 1 (palState cc k))) = _
    have ha := fadj_flat (C := litC cc) (oddGens cc)[k].len 0
      (fun ys _ => ogState cc (repDeg cc) (oddGens cc)[k] ys)
    rw [pow_zero] at ha
    have ha' := fadj_flat (C := litC cc) (nK cc (palWord cc k)) (oddGens cc)[k].len
      (sortRows cc ((oddGens cc)[k].zsorts (2 ^ (cc.1 + 1))))
    have hmul := fmul_flat (C := litC cc) 0 (oddGens cc)[k].len (nK cc (palWord cc k))
      (fun y x => star (ogState cc (repDeg cc) (oddGens cc)[k] x))
      (fun y x => star (sortRows cc ((oddGens cc)[k].zsorts (2 ^ (cc.1 + 1))) x y))
    rw [pow_zero] at hmul
    have hF : carConj (oddNL cc) (carNL cc) (sortEW cc) (sortEnc cc (sortIota cc)) (palWord cc k) .empty
        (fadj (SymPlGH.Decision.Compile.wsize (oddNL cc) (palWord cc k)) 1 (palState cc k)) =
          flat (C := litC cc) 0 (nK cc (palWord cc k)) fun _ x => lsum (C := litC cc) (oddGens cc)[k].len fun y =>
            star (ogState cc (repDeg cc) (oddGens cc)[k] y) *
              star (sortRows cc ((oddGens cc)[k].zsorts (2 ^ (cc.1 + 1))) x y) := by
      show fmul 1 1 (SymPlGH.Decision.Diagram.wsize (carNL cc) (carWord (sortEW cc) (palWord cc k))) (fid 1)
        (fmul 1 (SymPlGH.Decision.Diagram.wsize (oddNL cc) (palWord cc k))
          (SymPlGH.Decision.Diagram.wsize (carNL cc) (carWord (sortEW cc) (palWord cc k)))
          (fadj (SymPlGH.Decision.Compile.wsize (oddNL cc) (palWord cc k)) 1 (palState cc k))
          (fadj (SymPlGH.Decision.Diagram.wsize (carNL cc) (carWord (sortEW cc) (palWord cc k)))
            (SymPlGH.Decision.Diagram.wsize (oddNL cc) (palWord cc k))
            (carIso (oddNL cc) (carNL cc) (sortEW cc) (sortEnc cc (sortIota cc)) (palWord cc k)))) = _
      rw [fmul_fid_left (boxed_fmul _ _ _ _ _), wsize_eq_diag, wsize_palWord, wsize_carWord_palWord, carIso_palWord,
        palState_eq_flat, ha, ha', hmul]
    rw [hF]
    unfold bendF
    rw [Nat.add_zero]
    refine flat_congr fun z x hz' _ => ?_
    have h1 : z.drop (nK cc (palWord cc k)) = [] := List.drop_eq_nil_of_le hz'.le
    have h2 : (z.take (nK cc (palWord cc k))).reverse = z.reverse := by
      rw [List.take_of_length_le hz'.le]
    rw [h1, h2, flat_apply_idx (m := 0) (n := nK cc (palWord cc k)) _ [] z.reverse rfl
      (by rw [List.length_reverse, hz'])]
    rfl
  | some (.inr (.inr x)) => by
    have hlen : (leafWordD cc (some (.inr (.inr x)))).length = sortK cc x + sortK cc x := by
      show (List.replicate (sortK cc x) true ++ List.replicate (sortK cc x) false).length = _
      rw [List.length_append, List.length_replicate, List.length_replicate]
    rw [hlen]
    show bendF (litC cc) (sortK cc x) (sortK cc x)
      (carConj (oddNL cc) (carNL cc) (sortEW cc) (sortEnc cc (sortIota cc)) (.letter (sortO cc x))
        (.letter (sortO cc x)) (fid (litQ cc))) = _
    have e1 : SymPlGH.Decision.Diagram.wsize (carNL cc) (carWord (sortEW cc) (.letter (sortO cc x))) =
        Fintype.card (litC cc) ^ sortK cc x := by
      rw [wsize_carWord, nK_letter]
    have e2 : SymPlGH.Decision.Diagram.wsize (oddNL cc) (.letter (sortO cc x)) = Fintype.card (litC cc) ^ 1 :=
      (pow_one _).symm
    have e3 : litQ cc = Fintype.card (litC cc) ^ 1 := by rw [pow_one, card_litC]
    have ha := fadj_flat (C := litC cc) (sortK cc x) 1 (sortIotaFn cc x)
    have hmul := fmul_flat (C := litC cc) (sortK cc x) 1 (sortK cc x) (sortIotaFn cc x)
      (fun y w => star (sortIotaFn cc x w y))
    have hF : carConj (oddNL cc) (carNL cc) (sortEW cc) (sortEnc cc (sortIota cc)) (.letter (sortO cc x))
        (.letter (sortO cc x)) (fid (litQ cc)) =
          flat (C := litC cc) (sortK cc x) (sortK cc x) fun z w => lsum (C := litC cc) 1 fun y =>
            sortIotaFn cc x z y * star (sortIotaFn cc x w y) := by
      show fmul (SymPlGH.Decision.Diagram.wsize (carNL cc) (carWord (sortEW cc) (.letter (sortO cc x))))
        (SymPlGH.Decision.Diagram.wsize (oddNL cc) (.letter (sortO cc x)))
        (SymPlGH.Decision.Diagram.wsize (carNL cc) (carWord (sortEW cc) (.letter (sortO cc x)))) (sortIota cc x)
        (fmul (SymPlGH.Decision.Diagram.wsize (oddNL cc) (.letter (sortO cc x)))
          (SymPlGH.Decision.Diagram.wsize (oddNL cc) (.letter (sortO cc x)))
          (SymPlGH.Decision.Diagram.wsize (carNL cc) (carWord (sortEW cc) (.letter (sortO cc x))))
          (fid (litQ cc))
          (fadj (SymPlGH.Decision.Diagram.wsize (carNL cc) (carWord (sortEW cc) (.letter (sortO cc x))))
            (SymPlGH.Decision.Diagram.wsize (oddNL cc) (.letter (sortO cc x))) (sortIota cc x))) = _
      rw [e1, e2, e3, fmul_fid_left (boxed_fadj _ _ _), sortIota_eq_flat, ha, hmul]
    rw [hF]
    unfold bendF
    refine flat_congr fun z w hz _ => ?_
    have hd : (z.drop (sortK cc x)).length = sortK cc x := by rw [List.length_drop, hz]; omega
    have ht : (z.take (sortK cc x)).reverse.length = sortK cc x := by
      rw [List.length_reverse, List.length_take, hz]; omega
    rw [flat_apply_idx _ _ _ hd ht]
    rfl

end SymPlGH.Decision.Compile.Bal.OddCol
