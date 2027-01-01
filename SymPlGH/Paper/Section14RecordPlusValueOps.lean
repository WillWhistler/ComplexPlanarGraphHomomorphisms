module

public import SymPlGH.Paper.Section14RecordPlusValueKit

/-!
# The operations on boxes by cups, pairings and identities (Section 14.10, 'The expansion of the closed diagram')

"A juxtaposition, a rotation and a closing are replaced by their definitions in terms of cups and pairings." On the
indices of their strings, the operations on the values of the nodes are composites of cups, pairings, identities,
tensor products and compositions:

* placing a cup inside a string is the composite with the identity, the cup and the identity (`insertOut_eqOn`);
* bending the first input letters to the output is the cup of their dual followed by the map (`bendIn_eqOn`);
* closing a string `W W^∨` is the composite with the pairing of `W^∨` (`closeOut_eqOn`);
* rotating a vector on `Y Y'` to `Y' Y` is the cup of `Y^∨`, the vector, and the pairing of `Y` (`rotateOut_eqOn`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

variable (d : ℕ → ℕ)

theorem valid_split {A B : Word} {o : List ℕ} (h : Valid d (A ++ B) o) :
    ∃ p q, o = p ++ q ∧ Valid d A p ∧ Valid d B q :=
  ⟨_, _, (List.take_append_drop _ _).symm, h.take_append, h.drop_append⟩

theorem NVal.tensor_f (x y : NVal) (o i : List ℕ) :
    (x.tensor y).f o i = x.f (o.take x.tgt.length) (i.take x.src.length) * y.f (o.drop x.tgt.length) (i.drop x.src.length) :=
  rfl

theorem NVal.comp_f_plus {x y : NVal} (h : x.tgt = y.src) (o i : List ℕ) :
    (NVal.comp d x y).f o i = sumOver d x.tgt fun m => y.f o m * x.f m i := by
  show (if x.tgt = y.src then _ else _) = _
  rw [ite_cond_eq_true _ _ (eq_true h)]

theorem sumOver_app (U V : Word) (g : List ℕ → ℂ) :
    sumOver d (U ++ V) g = sumOver d U fun a => sumOver d V fun b => g (a ++ b) :=
  sumOver_append_word d U V g

/-- **Placing a value on the empty input inside the output of a value** is the composite with the identity, the value
and the identity. -/
theorem insertOut_eqOn (c x : NVal) (U R : Word) (hc : c.src = []) (hx : x.tgt = U ++ R) :
    NVal.EqOn d (NVal.insertOut U.length c x)
      (NVal.comp d x (NVal.tensor (NVal.idOn U) (NVal.tensor c (NVal.idOn R)))) := by
  obtain ⟨xs, xt, xf⟩ := x
  obtain ⟨cs, ct, cf⟩ := c
  dsimp only at hx hc
  subst hx hc
  refine ⟨rfl, ?_, ?_⟩
  · show (U ++ R).take U.length ++ ct ++ (U ++ R).drop U.length = U ++ ([] ++ ct ++ R)
    simp
  intro o i ho hi
  change Valid d ((U ++ R).take U.length ++ ct ++ (U ++ R).drop U.length) o at ho
  rw [List.take_left, List.drop_left] at ho
  obtain ⟨pq, r, rfl, hpq, hr⟩ := valid_split d ho
  obtain ⟨p, q, rfl, hp, hq⟩ := valid_split d hpq
  have lp := valid_length hp
  have lq := valid_length hq
  rw [NVal.comp_f_plus d (by simp [NVal.tensor, NVal.idOn]) _ i]
  dsimp only [NVal.insertOut]
  have e1 : (p ++ q ++ r).drop U.length = q ++ r := by rw [List.append_assoc, List.drop_left' lp]
  have e2 : (p ++ q ++ r).take U.length = p := by rw [List.append_assoc, List.take_left' lp]
  have e3 : (p ++ q ++ r).drop (U.length + ct.length) = r := by
    rw [← lp, ← lq, List.append_assoc]; simp [List.drop_append]
  rw [e1, e2, e3, List.take_left' lq, sumOver_app]
  rw [← sumOver_delta_l d U p hp (fun a => cf q [] * xf (a ++ r) i)]
  refine sumOver_congr d U fun a ha => ?_
  have la := valid_length ha
  rw [← sumOver_delta_l d R r hr (fun b => (if p = a then (1 : ℂ) else 0) * (cf q [] * xf (a ++ b) i))]
  refine sumOver_congr d R fun b _ => ?_
  simp only [NVal.tensor_f, NVal.idOn, List.length_nil, List.take_zero, List.drop_zero]
  rw [e2, e1, List.take_left' la, List.drop_left' la, List.take_left' lq, List.drop_left' lq]
  ring

/-- **Bending the first input letters of a value to the output** is the cup of their dual followed by the value. -/
theorem bendIn_eqOn (x : NVal) (Y Z : Word) (hx : x.src = Y ++ Z) :
    NVal.EqOn d (NVal.bendIn Y.length x)
      (NVal.comp d (NVal.tensor (NVal.cupOf (WordNode.dualWord Y)) (NVal.idOn Z))
        (NVal.tensor (NVal.idOn (WordNode.dualWord Y)) x)) := by
  obtain ⟨xs, xt, xf⟩ := x
  dsimp only at hx
  subst hx
  have hY : (WordNode.dualWord Y).length = Y.length := length_dualWord Y
  refine ⟨?_, ?_, ?_⟩
  · show (Y ++ Z).drop Y.length = [] ++ Z
    simp
  · show WordNode.dualWord ((Y ++ Z).take Y.length) ++ xt = WordNode.dualWord Y ++ xt
    simp
  intro o i ho hi
  change Valid d (WordNode.dualWord ((Y ++ Z).take Y.length) ++ xt) o at ho
  change Valid d ((Y ++ Z).drop Y.length) i at hi
  rw [List.take_left] at ho
  rw [List.drop_left] at hi
  obtain ⟨a, t, rfl, ha, ht⟩ := valid_split d ho
  have la := valid_length ha
  rw [hY] at la
  rw [NVal.comp_f_plus d (by simp [NVal.tensor, NVal.idOn, NVal.cupOf, dualWord_dualWord]) _ i]
  dsimp only [NVal.bendIn]
  rw [List.drop_left' la, List.take_left' la]
  show _ = sumOver d ((WordNode.dualWord Y ++ WordNode.dualWord (WordNode.dualWord Y)) ++ Z) _
  rw [sumOver_app, sumOver_app]
  have hrev : Valid d (WordNode.dualWord (WordNode.dualWord Y)) a.reverse := valid_dualWord_reverse ha
  rw [← sumOver_delta_l d _ a ha (fun b => xf t (b.reverse ++ i))]
  refine sumOver_congr d _ fun b hb => ?_
  have lb := valid_length hb
  rw [hY] at lb
  rw [← sumOver_delta_l d _ b.reverse (valid_dualWord_reverse hb)
    (fun c => (if a = b then (1 : ℂ) else 0) * xf t (c ++ i))]
  refine sumOver_congr d _ fun c hc => ?_
  have lc := valid_length hc
  rw [length_dualWord, hY] at lc
  rw [← sumOver_delta_l d Z i hi
    (fun z => (if b.reverse = c then (1 : ℂ) else 0) * ((if a = b then (1 : ℂ) else 0) * xf t (c ++ z)))]
  refine sumOver_congr d Z fun z _ => ?_
  simp only [NVal.tensor_f, NVal.idOn, NVal.cupOf, List.length_nil, List.take_zero, List.drop_zero,
    List.length_append, hY, length_dualWord]
  have lbc : (b ++ c).length = Y.length + Y.length := by simp [lb, lc]
  rw [List.append_assoc b c z, List.take_left' la, List.drop_left' la, List.take_left' lb, List.drop_left' lb,
    ← List.append_assoc, List.take_left' lbc, List.drop_left' lbc, List.take_left' lb, List.drop_left' lb]
  by_cases h1 : a = b
  · subst h1
    by_cases h2 : a.reverse = c
    · subst h2; by_cases h3 : i = z
      · subst h3; simp
      · have h3' : ¬ z = i := fun h => h3 h.symm
        simp [h3, h3']
    · have h2' : ¬ c = a.reverse := fun h => h2 h.symm
      simp [h2, h2']
  · simp [h1]

/-- **Closing a string `W W^∨` of the output** is the composite with the pairing of `W^∨`. -/
theorem closeOut_eqOn (x : NVal) (U W R : Word) (hx : x.tgt = U ++ (W ++ (WordNode.dualWord W ++ R))) :
    NVal.EqOn d (NVal.closeOut d U.length W.length x)
      (NVal.comp d x (NVal.tensor (NVal.idOn U)
        (NVal.tensor (NVal.capOf (WordNode.dualWord W)) (NVal.idOn R)))) := by
  obtain ⟨xs, xt, xf⟩ := x
  dsimp only at hx
  subst hx
  have hW : (WordNode.dualWord W).length = W.length := length_dualWord W
  have e2 : U.length + 2 * W.length = U.length + (W.length + (WordNode.dualWord W).length) := by omega
  have hd : (U ++ (W ++ (WordNode.dualWord W ++ R))).drop (U.length + (W.length + (WordNode.dualWord W).length)) = R := by
    rw [← List.append_assoc, ← List.append_assoc,
      show U.length + (W.length + (WordNode.dualWord W).length) = (U ++ W ++ WordNode.dualWord W).length by
        simp, List.drop_left]
  refine ⟨rfl, ?_, ?_⟩
  · show (U ++ (W ++ (WordNode.dualWord W ++ R))).take U.length ++
      (U ++ (W ++ (WordNode.dualWord W ++ R))).drop (U.length + 2 * W.length) = U ++ ([] ++ R)
    rw [e2, hd, List.take_left]; rfl
  intro o i ho hi
  change Valid d ((U ++ (W ++ (WordNode.dualWord W ++ R))).take U.length ++
      (U ++ (W ++ (WordNode.dualWord W ++ R))).drop (U.length + 2 * W.length)) o at ho
  rw [e2, List.take_left] at ho
  rw [hd] at ho
  obtain ⟨a, r, rfl, ha, hr⟩ := valid_split d ho
  have la := valid_length ha
  rw [NVal.comp_f_plus d (by simp [NVal.tensor, NVal.idOn, NVal.capOf, dualWord_dualWord]) _ i]
  dsimp only [NVal.closeOut]
  have hw : ((U ++ (W ++ (WordNode.dualWord W ++ R))).drop U.length).take W.length = W := by simp
  rw [hw, List.take_left' la, List.drop_left' la, sumOver_app]
  rw [← sumOver_delta_l d U a ha
    (fun a' => sumOver d W fun u => xf (a' ++ u ++ u.reverse ++ r) i)]
  refine sumOver_congr d U fun a' ha' => ?_
  have la' := valid_length ha'
  rw [← sumOver_mul_left, sumOver_app]
  refine sumOver_congr d W fun u hu => ?_
  have lu := valid_length hu
  rw [← sumOver_delta_l d _ u.reverse (valid_dualWord_reverse hu)
    (fun w' => (if a = a' then (1 : ℂ) else 0) * xf (a' ++ u ++ w' ++ r) i), sumOver_app]
  refine sumOver_congr d _ fun w' hw' => ?_
  have lw := valid_length hw'
  rw [hW] at lw
  rw [← sumOver_delta_l d R r hr
    (fun r' => (if u.reverse = w' then (1 : ℂ) else 0) * ((if a = a' then (1 : ℂ) else 0) * xf (a' ++ u ++ w' ++ r') i))]
  refine sumOver_congr d R fun r' _ => ?_
  simp only [NVal.tensor_f, NVal.idOn, NVal.capOf, List.length_nil, List.take_zero, List.drop_zero,
    List.length_append, length_dualWord, dualWord_dualWord]
  have luw : (u ++ w').length = W.length + W.length := by simp [lu, lw]
  rw [List.take_left' la, List.drop_left' la, List.take_left' la', List.drop_left' la',
    ← List.append_assoc u w' r', List.take_left' luw, List.drop_left' luw, List.take_left' lu, List.drop_left' lu]
  simp only [List.append_assoc]
  by_cases h1 : a = a'
  · subst h1
    by_cases h2 : u.reverse = w'
    · subst h2; by_cases h3 : r = r'
      · subst h3; simp
      · simp [h3]
    · have h2' : ¬ w' = u.reverse := fun h => h2 h.symm
      simp [h2, h2']
  · simp [h1]

theorem sumOver_mul_right' (W : Word) (g : List ℕ → ℂ) (c : ℂ) :
    (sumOver d W g) * c = sumOver d W fun m => g m * c := by
  rw [mul_comm, ← sumOver_mul_left]
  exact sumOver_congr d W fun m _ => mul_comm _ _

/-- **Rotating a vector on `Y Y'` to `Y' Y`** is the cup of `Y^∨`, the vector between identities, and the pairing of
`Y`. -/
theorem rotateOut_eqOn (x : NVal) (Y Y' : Word) (hs : x.src = []) (hx : x.tgt = Y ++ Y') :
    NVal.EqOn d (NVal.rotateOut Y.length x)
      (NVal.comp d (NVal.cupOf (WordNode.dualWord Y))
        (NVal.comp d (NVal.tensor (NVal.idOn (WordNode.dualWord Y)) (NVal.tensor x (NVal.idOn Y)))
          (NVal.tensor (NVal.capOf Y) (NVal.idOn (Y' ++ Y))))) := by
  obtain ⟨xs, xt, xf⟩ := x
  dsimp only at hx hs
  subst hx hs
  have hY : (WordNode.dualWord Y).length = Y.length := length_dualWord Y
  refine ⟨rfl, ?_, ?_⟩
  · show (Y ++ Y').drop Y.length ++ (Y ++ Y').take Y.length = [] ++ (Y' ++ Y)
    simp
  intro o i ho hi
  change Valid d ((Y ++ Y').drop Y.length ++ (Y ++ Y').take Y.length) o at ho
  change Valid d [] i at hi
  obtain rfl := valid_nil_iff.mp hi
  rw [List.drop_left, List.take_left] at ho
  obtain ⟨a, b, rfl, ha, hb⟩ := valid_split d ho
  have la := valid_length ha
  have lb := valid_length hb
  rw [NVal.comp_f_plus d (by
    show WordNode.dualWord Y ++ WordNode.dualWord (WordNode.dualWord Y) = WordNode.dualWord Y ++ ([] ++ Y)
    simp [dualWord_dualWord]) _ []]
  dsimp only [NVal.rotateOut]
  have hl : (Y ++ Y').length - Y.length = a.length := by simp [la]
  rw [hl, List.drop_left, List.take_left]
  show _ = sumOver d (WordNode.dualWord Y ++ WordNode.dualWord (WordNode.dualWord Y)) _
  rw [sumOver_app, show xf (b ++ a) [] = xf (b.reverse.reverse ++ a) [] by rw [List.reverse_reverse]]
  rw [← sumOver_delta_l d _ b.reverse (by have := valid_dualWord_reverse hb; exact this)
    (fun p => xf (p.reverse ++ a) [])]
  refine sumOver_congr d _ fun p hp => ?_
  have lp := valid_length hp
  rw [hY] at lp
  rw [← sumOver_delta_l d _ p.reverse (valid_dualWord_reverse hp)
    (fun q => (if b.reverse = p then (1 : ℂ) else 0) * xf (q ++ a) [])]
  refine sumOver_congr d _ fun q hq => ?_
  have lq := valid_length hq
  rw [length_dualWord, hY] at lq
  rw [NVal.comp_f_plus d (by simp [NVal.tensor, NVal.idOn, NVal.capOf]), sumOver_mul_right']
  show _ = sumOver d (WordNode.dualWord Y ++ ((Y ++ Y') ++ Y)) _
  rw [sumOver_app]
  rw [← sumOver_delta_l d _ p hp (fun e => (if p.reverse = q then (1 : ℂ) else 0) *
    ((if b.reverse = p then (1 : ℂ) else 0) * xf (q ++ a) []))]
  refine sumOver_congr d _ fun e he => ?_
  have le := valid_length he
  rw [hY] at le
  rw [sumOver_app, sumOver_app, ← sumOver_delta_l d Y e.reverse (by have := valid_dualWord_reverse he; rwa [dualWord_dualWord] at this)
    (fun g => (if p = e then (1 : ℂ) else 0) * ((if p.reverse = q then (1 : ℂ) else 0) *
      ((if b.reverse = p then (1 : ℂ) else 0) * xf (q ++ a) [])))]
  refine sumOver_congr d Y fun g hg => ?_
  have lg := valid_length hg
  rw [← sumOver_delta_l d Y' a ha (fun h => (if e.reverse = g then (1 : ℂ) else 0) * ((if p = e then (1 : ℂ) else 0) *
      ((if p.reverse = q then (1 : ℂ) else 0) * ((if b.reverse = p then (1 : ℂ) else 0) * xf (q ++ a) []))))]
  refine sumOver_congr d Y' fun h hh => ?_
  have lh := valid_length hh
  have hq' : Valid d Y q := by have := hq; rwa [dualWord_dualWord] at this
  rw [← sumOver_delta_l d Y q hq'
    (fun f => (if a = h then (1 : ℂ) else 0) * ((if e.reverse = g then (1 : ℂ) else 0) * ((if p = e then (1 : ℂ) else 0) *
      ((if p.reverse = q then (1 : ℂ) else 0) * ((if b.reverse = p then (1 : ℂ) else 0) * xf (q ++ a) [])))))]
  refine sumOver_congr d Y fun f hf => ?_
  have lf := valid_length hf
  simp only [NVal.tensor_f, NVal.idOn, NVal.capOf, NVal.cupOf, List.length_nil, List.take_zero, List.drop_zero,
    List.length_append, hY]
  have E1 : (e ++ (g ++ h ++ f)).take Y.length = e := List.take_left' le
  have E2 : (e ++ (g ++ h ++ f)).drop Y.length = g ++ h ++ f := List.drop_left' le
  have E0 : e ++ (g ++ h ++ f) = (e ++ g) ++ (h ++ f) := by simp
  have leg : (e ++ g).length = Y.length + Y.length := by simp [le, lg]
  have E3 : (e ++ (g ++ h ++ f)).take (Y.length + Y.length) = e ++ g := by rw [E0, List.take_left' leg]
  have E4 : (e ++ (g ++ h ++ f)).drop (Y.length + Y.length) = h ++ f := by rw [E0, List.drop_left' leg]
  have lgh : (g ++ h).length = Y.length + Y'.length := by simp [lg, lh]
  have E5 : (g ++ h ++ f).take (Y.length + Y'.length) = g ++ h := List.take_left' lgh
  have E6 : (g ++ h ++ f).drop (Y.length + Y'.length) = f := List.drop_left' lgh
  rw [E1, E2, E3, E4, E5, E6, List.take_left' le, List.drop_left' le, List.take_left' lp, List.drop_left' lp]
  have key : a ++ b = h ++ f ↔ a = h ∧ b = f :=
    ⟨fun e => List.append_inj e (la.trans lh.symm), fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩
  simp only [true_and, key]
  by_cases h1 : p = e
  · subst h1
    by_cases h2 : q = f
    · subst h2
      by_cases h3 : a = h
      · subst h3
        by_cases h4 : p.reverse = g
        · subst h4
          by_cases h5 : p.reverse = q
          · subst h5
            by_cases h6 : b.reverse = p
            · subst h6; simp
            · have h6' : ¬ b = p.reverse := fun h => h6 (by rw [h, List.reverse_reverse])
              simp [h6, h6']
          · have h5' : ¬ q = p.reverse := fun h => h5 h.symm
            simp [h5, h5']
        · have h4' : ¬ g = p.reverse := fun h => h4 h.symm
          simp [h4, h4']
      · simp [h3]
    · have h2' : ¬ f = q := fun h => h2 h.symm
      simp [h2, h2']
  · have h1' : ¬ e = p := fun h => h1 h.symm
    simp [h1, h1']

end SymPlGH.Paper.Section14Record
