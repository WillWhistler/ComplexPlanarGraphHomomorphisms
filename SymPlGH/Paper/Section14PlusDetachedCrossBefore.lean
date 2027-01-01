module

public import SymPlGH.Paper.Section14PlusDetachedCrossValues

/-!
# The free parts before the map of a crossing (proof of Lemma 14.36, with Lemma 14.43, 'Trees')

The parts with no code before the map of the subtree of a crossing by a string `W` (`beforeV`: the cup of `W W^∨`
beside the branch, the branch passing `W` from its left, then the dual colour passing `W` from its left and the loop
passing `W^∨` from its right) and the parts with no code of a wrap by `W` (`wrapV`: the cup of `W` beside the port,
then the loop, the branch and the dual colour passing `W` from its left, `chiFreeV`) have the same entries `beforeF`,
written in the crossings of the colour from its right (`hasBeforeF_beforeV`, `hasBeforeF_wrapV`): the cup slides
under the loop. The entries `beforeF` compose along a concatenation `W₁ W₂` (`hasBeforeF_comp`), by the crossings of
the colour with a concatenation (`crossLeftV_concat_f`).

* `cupMidW_f`, `cupEnd_f`, `mapMid_f`, `mapEnd_f`: the entries of a map after a cup or a map placed between
  identities.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
open scoped BigOperators

section Entries

variable {dm : ℕ → ℕ}

/-- **The entries of a map after the cup of a string between two identities.** -/
theorem cupMidW_f (U W V : Word) (g : NVal) (hg : g.src = U ++ ((W ++ WordNode.dualWord W) ++ V)) (o : List ℕ)
    {iu iv : List ℕ} (viu : Valid dm U iu) (viv : Valid dm V iv) :
    (NVal.comp dm ((NVal.idOn U).tensor ((NVal.cupOf W).tensor (NVal.idOn V))) g).f o (iu ++ iv) =
      sumOver dm W (fun m => g.f o (iu ++ ((m ++ m.reverse) ++ iv))) := by
  have lu := valid_length viu
  have lv := valid_length viv
  have lW : (WordNode.dualWord W).length = W.length := length_dualWord W
  rw [NVal.comp_f_plus dm (by simp [NVal.tensor, NVal.idOn, NVal.cupOf, hg])]
  show sumOver dm (U ++ ((W ++ WordNode.dualWord W) ++ V)) _ = _
  simp only [sumOver_app]
  have step : ∀ (m1 : List ℕ), Valid dm U m1 → ∀ (m2 : List ℕ), Valid dm W m2 →
      ∀ (m3 : List ℕ), Valid dm (WordNode.dualWord W) m3 → ∀ (m4 : List ℕ), Valid dm V m4 →
      g.f o (m1 ++ (m2 ++ m3 ++ m4)) *
        ((NVal.idOn U).tensor ((NVal.cupOf W).tensor (NVal.idOn V))).f (m1 ++ (m2 ++ m3 ++ m4)) (iu ++ iv) =
      (if iu = m1 then 1 else 0) * ((if m2.reverse = m3 then 1 else 0) * ((if iv = m4 then 1 else 0) *
        g.f o (m1 ++ ((m2 ++ m2.reverse) ++ m4)))) := by
    intro m1 vm1 m2 vm2 m3 vm3 m4 vm4
    have l1 := valid_length vm1
    have l2 := valid_length vm2
    have l3 := valid_length vm3
    rw [lW] at l3
    simp only [NVal.tensor_f, NVal.idOn, NVal.cupOf, List.length_append, List.length_nil, lW]
    simp [List.take_append, List.drop_append, l1, l2, l3, lu, lv, List.take_of_length_le, List.drop_of_length_le]
    by_cases h1 : iu = m1 <;> by_cases h2 : m2.reverse = m3 <;> by_cases h3 : iv = m4 <;>
      simp [h1, h2, h3, eq_comm]
    all_goals (subst_vars; simp_all [eq_comm])
  rw [sumOver_congr dm U fun m1 vm1 => sumOver_congr dm W fun m2 vm2 =>
    sumOver_congr dm _ fun m3 vm3 => sumOver_congr dm V fun m4 vm4 => step m1 vm1 m2 vm2 m3 vm3 m4 vm4]
  simp only [sumOver_mul_left, sumOver_delta_l dm V iv viv, sumOver_delta_l dm U iu viu]
  refine sumOver_congr dm W fun m2 vm2 => ?_
  rw [sumOver_delta_l dm _ m2.reverse (valid_dualWord_reverse vm2)]

/-- **The entries of a map after a map between two identities.** -/
theorem mapMid_f (U V : Word) (M g : NVal) (hg : g.src = U ++ (M.tgt ++ V)) (o : List ℕ)
    {iu im iv : List ℕ} (viu : Valid dm U iu) (lim : im.length = M.src.length) (viv : Valid dm V iv) :
    (NVal.comp dm ((NVal.idOn U).tensor (M.tensor (NVal.idOn V))) g).f o (iu ++ (im ++ iv)) =
      sumOver dm M.tgt (fun n => g.f o (iu ++ (n ++ iv)) * M.f n im) := by
  have lu := valid_length viu
  have lv := valid_length viv
  rw [NVal.comp_f_plus dm (by simp [NVal.tensor, NVal.idOn, hg])]
  show sumOver dm (U ++ (M.tgt ++ V)) _ = _
  simp only [sumOver_app]
  have step : ∀ (m1 : List ℕ), Valid dm U m1 → ∀ (n : List ℕ), Valid dm M.tgt n → ∀ (m4 : List ℕ), Valid dm V m4 →
      g.f o (m1 ++ (n ++ m4)) * ((NVal.idOn U).tensor (M.tensor (NVal.idOn V))).f (m1 ++ (n ++ m4)) (iu ++ (im ++ iv)) =
      (if iu = m1 then 1 else 0) * ((if iv = m4 then 1 else 0) * (g.f o (m1 ++ (n ++ m4)) * M.f n im)) := by
    intro m1 vm1 n vn m4 vm4
    have l1 := valid_length vm1
    have ln := valid_length vn
    simp only [NVal.tensor_f, NVal.idOn, List.length_append]
    simp [List.take_append, List.drop_append, l1, ln, lu, lv, lim, List.take_of_length_le, List.drop_of_length_le]
    by_cases h1 : iu = m1 <;> by_cases h3 : iv = m4 <;> simp [h1, h3, eq_comm]
    all_goals (subst_vars; simp_all [eq_comm]; try ring)
  rw [sumOver_congr dm U fun m1 vm1 => sumOver_congr dm _ fun n vn => sumOver_congr dm V fun m4 vm4 =>
    step m1 vm1 n vn m4 vm4]
  simp only [sumOver_mul_left, sumOver_delta_l dm V iv viv, sumOver_delta_l dm U iu viu]

/-- **The entries of a map after the cup of a string beside an identity.** -/
theorem cupEnd_f (U W : Word) (g : NVal) (hg : g.src = U ++ (W ++ WordNode.dualWord W)) (o : List ℕ)
    {iu : List ℕ} (viu : Valid dm U iu) :
    (NVal.comp dm ((NVal.idOn U).tensor (NVal.cupOf W)) g).f o iu =
      sumOver dm W (fun m => g.f o (iu ++ (m ++ m.reverse))) := by
  have lu := valid_length viu
  have lW : (WordNode.dualWord W).length = W.length := length_dualWord W
  rw [NVal.comp_f_plus dm (by simp [NVal.tensor, NVal.idOn, NVal.cupOf, hg])]
  show sumOver dm (U ++ (W ++ WordNode.dualWord W)) _ = _
  simp only [sumOver_app]
  have step : ∀ (m1 : List ℕ), Valid dm U m1 → ∀ (m2 : List ℕ), Valid dm W m2 →
      ∀ (m3 : List ℕ), Valid dm (WordNode.dualWord W) m3 →
      g.f o (m1 ++ (m2 ++ m3)) * ((NVal.idOn U).tensor (NVal.cupOf W)).f (m1 ++ (m2 ++ m3)) iu =
      (if iu = m1 then 1 else 0) * ((if m2.reverse = m3 then 1 else 0) * g.f o (m1 ++ (m2 ++ m2.reverse))) := by
    intro m1 vm1 m2 vm2 m3 vm3
    have l1 := valid_length vm1
    have l2 := valid_length vm2
    have l3 := valid_length vm3
    rw [lW] at l3
    simp only [NVal.tensor_f, NVal.idOn, NVal.cupOf, List.length_append, List.length_nil, lW]
    simp [List.take_append, List.drop_append, l1, l2, l3, lu, List.take_of_length_le, List.drop_of_length_le]
    by_cases h1 : iu = m1 <;> by_cases h2 : m2.reverse = m3 <;> simp [h1, h2, eq_comm]
    all_goals (subst_vars; simp_all [eq_comm])
  rw [sumOver_congr dm U fun m1 vm1 => sumOver_congr dm W fun m2 vm2 =>
    sumOver_congr dm _ fun m3 vm3 => step m1 vm1 m2 vm2 m3 vm3]
  simp only [sumOver_mul_left, sumOver_delta_l dm U iu viu]
  refine sumOver_congr dm W fun m2 vm2 => ?_
  rw [sumOver_delta_l dm _ m2.reverse (valid_dualWord_reverse vm2)]

/-- **The entries of a map after a map beside an identity.** -/
theorem mapEnd_f (U : Word) (M g : NVal) (hg : g.src = U ++ M.tgt) (o : List ℕ)
    {iu im : List ℕ} (viu : Valid dm U iu) (lim : im.length = M.src.length) :
    (NVal.comp dm ((NVal.idOn U).tensor M) g).f o (iu ++ im) =
      sumOver dm M.tgt (fun n => g.f o (iu ++ n) * M.f n im) := by
  have lu := valid_length viu
  rw [NVal.comp_f_plus dm (by simp [NVal.tensor, NVal.idOn, hg])]
  show sumOver dm (U ++ M.tgt) _ = _
  simp only [sumOver_app]
  have step : ∀ (m1 : List ℕ), Valid dm U m1 → ∀ (n : List ℕ), Valid dm M.tgt n →
      g.f o (m1 ++ n) * ((NVal.idOn U).tensor M).f (m1 ++ n) (iu ++ im) =
      (if iu = m1 then 1 else 0) * (g.f o (m1 ++ n) * M.f n im) := by
    intro m1 vm1 n vn
    have l1 := valid_length vm1
    simp only [NVal.tensor_f, NVal.idOn]
    simp [List.take_append, List.drop_append, l1, lu, lim, List.take_of_length_le, List.drop_of_length_le]
    by_cases h1 : iu = m1 <;> simp [h1, eq_comm]
    all_goals (subst_vars; simp_all [eq_comm]; try ring)
  rw [sumOver_congr dm U fun m1 vm1 => sumOver_congr dm _ fun n vn => step m1 vm1 n vn]
  simp only [sumOver_mul_left, sumOver_delta_l dm U iu viu]

/-- A sum over the indices of a string against the delta of a reversed index of its dual. -/
theorem sumOver_delta_rev (W : Word) {od : List ℕ} (vod : Valid dm (WordNode.dualWord W) od) (F : List ℕ → ℂ) :
    sumOver dm W (fun m => F m * (if od = m.reverse then 1 else 0)) = F od.reverse := by
  have v : Valid dm W od.reverse := by
    have := valid_dualWord_reverse vod
    rwa [dualWord_dualWord] at this
  rw [← sumOver_delta_r dm W od.reverse v F]
  refine sumOver_congr dm W fun m _ => ?_
  by_cases h : m = od.reverse
  · subst h; simp
  · have h' : ¬ od = m.reverse := fun e => h (by rw [e, List.reverse_reverse])
    simp [h, h']

theorem take_one_add_cons (n x : ℕ) (l : List ℕ) : List.take (1 + n) (x :: l) = x :: List.take n l := by
  rw [Nat.add_comm]; rfl

theorem drop_one_add_cons (n x : ℕ) (l : List ℕ) : List.drop (1 + n) (x :: l) = List.drop n l := by
  rw [Nat.add_comm]; rfl

/-- A product of three sums of products, as one sum of products of the factors regrouped. -/
theorem triple_sum_mul {n : ℕ} (f1 f2 g1 g2 h1 h2 : Fin n → ℂ) :
    (∑ k, f1 k * f2 k) * (∑ j, g2 j * g1 j) * (∑ l, h2 l * h1 l) =
      ∑ k, ∑ j, ∑ l, (f2 k * (g2 j * h2 l)) * (f1 k * (g1 j * h1 l)) := by
  rw [Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

/-- A fourfold sum of products of factors on two disjoint pairs of indices is the product of the two double sums. -/
theorem sumOver_four_mul (U1 U2 : Word) (F G : List ℕ → List ℕ → ℂ) :
    (sumOver dm U1 fun m1 => sumOver dm U2 fun m2 => sumOver dm U1 fun m1' => sumOver dm U2 fun m2' =>
      F m2 m2' * G m1 m1') =
      (sumOver dm U2 fun m2 => sumOver dm U2 fun m2' => F m2 m2') *
        (sumOver dm U1 fun m1 => sumOver dm U1 fun m1' => G m1 m1') := by
  have hr : ∀ (W : Word) (f : List ℕ → ℂ) (c : ℂ), (sumOver dm W f) * c = sumOver dm W fun l => f l * c := by
    intro W f c
    rw [mul_comm, ← sumOver_mul_left]
    exact sumOver_congr dm W fun l _ => mul_comm _ _
  rw [← sumOver_mul_left]
  refine sumOver_congr dm U1 fun m1 _ => ?_
  rw [SymPlGH.Record.Direct.sumOver_comm dm U2 U1, ← sumOver_mul_left]
  refine sumOver_congr dm U1 fun m1' _ => ?_
  rw [hr]
  refine sumOver_congr dm U2 fun m2 _ => ?_
  rw [hr]

end Entries

section Before

variable {P : PlusData} (Cat : PlusCatalogue P) (dimE : ℕ → ℕ)

/-- **The entries of the parts before the map of a crossing by a string `W`**, in the crossings of the colour from
its right: at the output `ow x y z od` (the string, the dual colour, the branch, the loop, the dual string) and the
input `a b c` (the dual colour, the branch, the loop). -/
def beforeF (s : Bool) (W : Word) (ow : List ℕ) (x y z : ℕ) (od : List ℕ) (a b c : ℕ) : ℂ :=
  sumOver dimE W fun m => sumOver dimE W fun m' =>
    (Cat.crossLeftV dimE s false [W]).f (a :: ow) (m' ++ [x]) *
      ((Cat.crossLeftV dimE s false [WordNode.dualWord W]).f (y :: m.reverse) (m'.reverse ++ [b]) *
        (Cat.crossLeftV dimE s false [WordNode.dualWord W]).f (z :: od) (m.reverse ++ [c]))

/-- **A value with the entries of the parts before the map of a crossing by `W`.** -/
def HasBeforeF (s : Bool) (W : Word) (V : NVal) : Prop :=
  V.src = [((Cat.colourLetter s false).1, !(Cat.colourLetter s false).2), Cat.colourLetter s false,
      Cat.colourLetter s false] ∧
    V.tgt = W ++ ([((Cat.colourLetter s false).1, !(Cat.colourLetter s false).2), Cat.colourLetter s false,
      Cat.colourLetter s false] ++ WordNode.dualWord W) ∧
    ∀ (ow od : List ℕ) (x y z a b c : ℕ), Valid dimE W ow → Valid dimE (WordNode.dualWord W) od →
      x < dimE (Cat.colourLetter s false).1 → y < dimE (Cat.colourLetter s false).1 →
      z < dimE (Cat.colourLetter s false).1 → a < dimE (Cat.colourLetter s false).1 →
      b < dimE (Cat.colourLetter s false).1 → c < dimE (Cat.colourLetter s false).1 →
      V.f (ow ++ ([x, y, z] ++ od)) [a, b, c] = beforeF Cat dimE s W ow x y z od a b c

variable {Cat dimE}

theorem HasBeforeF.eqOn {s : Bool} {W : Word} {V V' : NVal} (h : HasBeforeF Cat dimE s W V)
    (h' : HasBeforeF Cat dimE s W V') : NVal.EqOn dimE V V' := by
  refine ⟨h.1.trans h'.1.symm, h.2.1.trans h'.2.1.symm, fun o i ho hi => ?_⟩
  rw [h.2.1] at ho
  rw [h.1] at hi
  obtain ⟨ow, o2, rfl, vow, vo2⟩ := valid_split dimE ho
  obtain ⟨o3, od, rfl, vo3, vod⟩ := valid_split dimE vo2
  obtain ⟨x, r1, hx, h1, rfl⟩ := List.forall₂_cons_left_iff.mp vo3
  obtain ⟨y, r2, hy, h2, rfl⟩ := List.forall₂_cons_left_iff.mp h1
  obtain ⟨z, r3, hz, h3, rfl⟩ := List.forall₂_cons_left_iff.mp h2
  obtain rfl := List.forall₂_nil_left_iff.mp h3
  obtain ⟨a, r4, ha, h4, rfl⟩ := List.forall₂_cons_left_iff.mp hi
  obtain ⟨b, r5, hb, h5, rfl⟩ := List.forall₂_cons_left_iff.mp h4
  obtain ⟨c, r6, hc, h6, rfl⟩ := List.forall₂_cons_left_iff.mp h5
  obtain rfl := List.forall₂_nil_left_iff.mp h6
  rw [h.2.2 ow od x y z a b c vow vod hx hy hz ha hb hc, h'.2.2 ow od x y z a b c vow vod hx hy hz ha hb hc]

variable (Cat dimE) in
/-- **The value of the parts before the map of a crossing by `W`**: the cup of `W W^∨` beside the branch, the branch
passing `W` from its left, then the dual colour passing `W` from its left and the loop passing `W^∨` from its right. -/
def beforeV (s : Bool) (W : Word) : NVal :=
  NVal.comp dimE (NVal.comp dimE
      ((NVal.idOn [((Cat.colourLetter s false).1, !(Cat.colourLetter s false).2)]).tensor
        (((NVal.idOn [Cat.colourLetter s false]).tensor (NVal.cupOf W)).tensor (NVal.idOn [Cat.colourLetter s false])))
      ((NVal.idOn [((Cat.colourLetter s false).1, !(Cat.colourLetter s false).2)]).tensor
        (((Cat.crossRightV dimE s false [W]).tensor (NVal.idOn (WordNode.dualWord W))).tensor
          (NVal.idOn [Cat.colourLetter s false]))))
    ((bendColV dimE (Cat.crossLeftV dimE s false [W]) W (Cat.colourLetter s false)).tensor
      ((NVal.idOn [Cat.colourLetter s false]).tensor (Cat.crossLeftV dimE s false [WordNode.dualWord W])))

theorem crossRightV_one_src (s : Bool) (W : Word) :
    (Cat.crossRightV dimE s false [W]).src = Cat.colourLetter s false :: W := by
  rw [crossRightV_src]; simp

theorem crossRightV_one_tgt (s : Bool) (W : Word) :
    (Cat.crossRightV dimE s false [W]).tgt = W ++ [Cat.colourLetter s false] := by
  rw [crossRightV_tgt]; simp

/-- **The parts before the map of a crossing have the entries `beforeF`.** -/
theorem hasBeforeF_beforeV (s : Bool) (W : Word) : HasBeforeF Cat dimE s W (beforeV Cat dimE s W) := by
  refine ⟨by simp [beforeV, NVal.comp, NVal.tensor, NVal.idOn, NVal.cupOf],
    by simp [beforeV, NVal.comp, NVal.tensor, NVal.idOn, bendColV_tgt, crossLeftV_tgt'], ?_⟩
  intro ow od x y z a b c vow vod hx hy hz ha hb hc
  -- regroup the first two layers
  have e1 : NVal.EqOn dimE ((NVal.idOn [((Cat.colourLetter s false).1, !(Cat.colourLetter s false).2)]).tensor (((NVal.idOn [Cat.colourLetter s false]).tensor (NVal.cupOf W)).tensor (NVal.idOn [Cat.colourLetter s false])))
      ((NVal.idOn [((Cat.colourLetter s false).1, !(Cat.colourLetter s false).2), Cat.colourLetter s false]).tensor ((NVal.cupOf W).tensor (NVal.idOn [Cat.colourLetter s false]))) := by
    rw [NVal.tensor_assoc_eq (NVal.idOn [Cat.colourLetter s false]), ← NVal.tensor_assoc_eq (NVal.idOn [((Cat.colourLetter s false).1, !(Cat.colourLetter s false).2)])]
    exact NVal.EqOn.tensor (tensor_idOn_eqOn _ _) (NVal.EqOn.refl _)
  have e2 : NVal.EqOn dimE ((NVal.idOn [((Cat.colourLetter s false).1, !(Cat.colourLetter s false).2)]).tensor (((Cat.crossRightV dimE s false [W]).tensor
        (NVal.idOn (WordNode.dualWord W))).tensor (NVal.idOn [Cat.colourLetter s false])))
      ((NVal.idOn [((Cat.colourLetter s false).1, !(Cat.colourLetter s false).2)]).tensor ((Cat.crossRightV dimE s false [W]).tensor (NVal.idOn (WordNode.dualWord W ++ [Cat.colourLetter s false])))) := by
    rw [NVal.tensor_assoc_eq (Cat.crossRightV dimE s false [W])]
    exact NVal.EqOn.tensor (NVal.EqOn.refl _) (NVal.EqOn.tensor (NVal.EqOn.refl _) (tensor_idOn_eqOn _ _))
  set L3 := (bendColV dimE (Cat.crossLeftV dimE s false [W]) W (Cat.colourLetter s false)).tensor
      ((NVal.idOn [Cat.colourLetter s false]).tensor (Cat.crossLeftV dimE s false [WordNode.dualWord W])) with hL3
  have hL3s : L3.src = [((Cat.colourLetter s false).1, !(Cat.colourLetter s false).2)] ++ ((W ++ [Cat.colourLetter s false]) ++ (WordNode.dualWord W ++ [Cat.colourLetter s false])) := by
    simp [hL3, NVal.tensor, NVal.idOn, bendColV_src, crossLeftV_src']
  have eA := (NVal.comp_assoc_eqOn _ _ L3 (by simp [NVal.tensor, NVal.idOn, NVal.cupOf, crossRightV_one_src])
      (by simp [NVal.tensor, NVal.idOn, hL3s, crossRightV_one_tgt])).trans
    (NVal.EqOn.comp e1 (NVal.EqOn.comp e2 (NVal.EqOn.refl L3)
      (by simp [NVal.tensor, NVal.idOn, hL3s, crossRightV_one_tgt]))
      (by simp [NVal.comp, NVal.tensor, NVal.idOn, NVal.cupOf, crossRightV_one_src]))
  have vo : Valid dimE (beforeV Cat dimE s W).tgt (ow ++ ([x, y, z] ++ od)) := by
    simp only [beforeV, NVal.comp, NVal.tensor, NVal.idOn, bendColV_tgt, crossLeftV_tgt']
    simp only [List.append_assoc, List.singleton_append, List.cons_append, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.nil_append]
    exact List.rel_append vow (List.Forall₂.cons hx (List.Forall₂.cons hy (List.Forall₂.cons hz vod)))
  have vi : Valid dimE (beforeV Cat dimE s W).src [a, b, c] :=
    List.Forall₂.cons ha (List.Forall₂.cons hb (List.Forall₂.cons hc List.Forall₂.nil))
  unfold beforeV at vo vi
  unfold beforeV
  rw [eA.2.2 _ _ vo vi, show [a, b, c] = [a, b] ++ [c] from rfl,
    cupMidW_f [((Cat.colourLetter s false).1, !(Cat.colourLetter s false).2), Cat.colourLetter s false] W [Cat.colourLetter s false] _ (by simp [NVal.comp, NVal.tensor, NVal.idOn, crossRightV_one_src])
      _ (List.Forall₂.cons ha (List.Forall₂.cons hb List.Forall₂.nil)) (List.Forall₂.cons hc List.Forall₂.nil)]
  refine sumOver_congr dimE W fun m vm => ?_
  have lm := valid_length vm
  rw [show [a, b] ++ ((m ++ m.reverse) ++ [c]) = [a] ++ ((b :: m) ++ (m.reverse ++ [c])) by simp,
    mapMid_f [((Cat.colourLetter s false).1, !(Cat.colourLetter s false).2)] (WordNode.dualWord W ++ [Cat.colourLetter s false]) _ L3 (by rw [hL3s, crossRightV_one_tgt]) _
      (List.Forall₂.cons ha List.Forall₂.nil) (by rw [crossRightV_one_src]; simp [lm])
      (List.rel_append (valid_dualWord_reverse vm) (List.Forall₂.cons hc List.Forall₂.nil)),
    crossRightV_one_tgt, sumOver_app]
  refine sumOver_congr dimE W fun m' vm' => ?_
  have lm' := valid_length vm'
  have lw := valid_length vow
  rw [sumOver_single, Finset.sum_eq_single ⟨y, hy⟩ (fun j _ hj => by
      have hj' : (j : ℕ) ≠ y := fun e => hj (Fin.ext e)
      simp only [hL3, NVal.tensor_f, NVal.idOn, bendColV_tgt, bendColV_src, List.length_append, List.length_cons,
        List.length_nil, List.length_singleton]
      simp [take_one_add_cons, drop_one_add_cons, List.take_append, List.drop_append, lm, lm', lw, List.take_of_length_le, List.drop_of_length_le, hj',
        Ne.symm hj'])
    (by simp)]
  simp only [hL3, NVal.tensor_f, NVal.idOn, bendColV_tgt, bendColV_src, List.length_append, List.length_cons,
    List.length_nil, List.length_singleton]
  simp [take_one_add_cons, drop_one_add_cons, List.take_append, List.drop_append, lm, lm', lw, List.take_of_length_le, List.drop_of_length_le]
  rw [bendColV_f dimE (Cat.crossLeftV dimE s false [W]) W (Cat.colourLetter s false) (by simp [crossLeftV_src'])
      (by simp [crossLeftV_tgt']) ha hx vm' vow,
    show b :: m = [b] ++ m from rfl, crossRightV_one_f Cat dimE s W vm' vm hy hb]
  simp only [List.singleton_append]
  ring

variable (Cat dimE) in
/-- **The value of the crossings of a string with the port `A^∨ A A`**: the loop, then the branch, then the dual colour
pass the string from its left. -/
def chiFreeV (s : Bool) (W : Word) : NVal :=
  NVal.comp dimE ((NVal.idOn [((Cat.colourLetter s false).1, !(Cat.colourLetter s false).2), Cat.colourLetter s false]).tensor (Cat.crossRightV dimE s false [W]))
    (NVal.comp dimE ((NVal.idOn [((Cat.colourLetter s false).1, !(Cat.colourLetter s false).2)]).tensor ((Cat.crossRightV dimE s false [W]).tensor (NVal.idOn [Cat.colourLetter s false])))
      ((bendColV dimE (Cat.crossLeftV dimE s false [W]) W (Cat.colourLetter s false)).tensor (NVal.idOn [Cat.colourLetter s false, Cat.colourLetter s false])))

variable (Cat dimE) in
/-- **The value of the parts with no code of a wrap by a string `W`**: the cup of `W` beside the port, then the
crossings beside `W^∨`. -/
def wrapV (s : Bool) (W : Word) : NVal :=
  NVal.comp dimE ((NVal.idOn [((Cat.colourLetter s false).1, !(Cat.colourLetter s false).2), Cat.colourLetter s false, Cat.colourLetter s false]).tensor (NVal.cupOf W)) ((chiFreeV Cat dimE s W).tensor (NVal.idOn (WordNode.dualWord W)))

theorem chiFreeV_src (s : Bool) (W : Word) : (chiFreeV Cat dimE s W).src = [((Cat.colourLetter s false).1, !(Cat.colourLetter s false).2), Cat.colourLetter s false, Cat.colourLetter s false] ++ W := by
  simp [chiFreeV, NVal.comp, NVal.tensor, NVal.idOn, crossRightV_one_src]

theorem chiFreeV_tgt (s : Bool) (W : Word) : (chiFreeV Cat dimE s W).tgt = W ++ [((Cat.colourLetter s false).1, !(Cat.colourLetter s false).2), Cat.colourLetter s false, Cat.colourLetter s false] := by
  simp [chiFreeV, NVal.comp, NVal.tensor, NVal.idOn, bendColV_tgt]

/-- **The parts with no code of a wrap have the entries `beforeF`.** -/
theorem hasBeforeF_wrapV (s : Bool) (W : Word) : HasBeforeF Cat dimE s W (wrapV Cat dimE s W) := by
  refine ⟨by simp [wrapV, NVal.comp, NVal.tensor, NVal.idOn, NVal.cupOf],
    by simp [wrapV, NVal.comp, NVal.tensor, NVal.idOn, chiFreeV_tgt], ?_⟩
  intro ow od x y z a b c vow vod hx hy hz ha hb hc
  have lw := valid_length vow
  have lod := valid_length vod
  rw [length_dualWord] at lod
  unfold wrapV
  rw [cupEnd_f [((Cat.colourLetter s false).1, !(Cat.colourLetter s false).2), Cat.colourLetter s false, Cat.colourLetter s false] W _ (by simp [NVal.tensor, NVal.idOn, chiFreeV_src]) _
    (List.Forall₂.cons ha (List.Forall₂.cons hb (List.Forall₂.cons hc List.Forall₂.nil)))]
  have hg : ∀ m : List ℕ, Valid dimE W m →
      ((chiFreeV Cat dimE s W).tensor (NVal.idOn (WordNode.dualWord W))).f (ow ++ ([x, y, z] ++ od)) ([a, b, c] ++ (m ++ m.reverse)) =
        (chiFreeV Cat dimE s W).f (ow ++ [x, y, z]) ([a, b, c] ++ m) * (if od = m.reverse then 1 else 0) := by
    intro m vm
    have lm := valid_length vm
    simp only [NVal.tensor_f, NVal.idOn, chiFreeV_tgt, chiFreeV_src, List.length_append, List.length_cons, List.length_nil]
    simp [List.take_append, List.drop_append, lm, lw, lod, List.take_of_length_le, List.drop_of_length_le]
    rw [show 3 + List.length W = List.length W + 1 + 1 + 1 by omega]
    simp [List.take_append, List.drop_append, lm, List.take_of_length_le, List.drop_of_length_le]
  rw [sumOver_congr dimE W hg, sumOver_delta_rev W vod]
  have vodr : Valid dimE W od.reverse := by
    have := valid_dualWord_reverse vod
    rwa [dualWord_dualWord] at this
  have hL3f : ∀ (m2 : List ℕ), Valid dimE W m2 → ∀ (y' z' : ℕ),
      ((bendColV dimE (Cat.crossLeftV dimE s false [W]) W (Cat.colourLetter s false)).tensor (NVal.idOn [Cat.colourLetter s false, Cat.colourLetter s false])).f (ow ++ [x, y, z])
        ([a] ++ ((m2 ++ [y']) ++ [z'])) =
      (bendColV dimE (Cat.crossLeftV dimE s false [W]) W (Cat.colourLetter s false)).f (ow ++ [x]) (a :: m2) *
        (if y = y' ∧ z = z' then 1 else 0) := by
    intro m2 vm2 y' z'
    have lm2 := valid_length vm2
    simp only [NVal.tensor_f, NVal.idOn, bendColV_tgt, bendColV_src, List.length_append, List.length_cons,
      List.length_nil, List.length_singleton]
    simp [take_one_add_cons, drop_one_add_cons, List.take_append, List.drop_append, lm2, lw,
      List.take_of_length_le, List.drop_of_length_le]
  have inner : ∀ (m1 : List ℕ), Valid dimE W m1 → ∀ z' : ℕ, z' < dimE (Cat.colourLetter s false).1 →
      (NVal.comp dimE ((NVal.idOn [((Cat.colourLetter s false).1, !(Cat.colourLetter s false).2)]).tensor ((Cat.crossRightV dimE s false [W]).tensor (NVal.idOn [Cat.colourLetter s false])))
        ((bendColV dimE (Cat.crossLeftV dimE s false [W]) W (Cat.colourLetter s false)).tensor (NVal.idOn [Cat.colourLetter s false, Cat.colourLetter s false]))).f (ow ++ [x, y, z])
          ([a, b] ++ (m1 ++ [z'])) =
      (if z = z' then 1 else 0) * sumOver dimE W (fun m2 =>
        (bendColV dimE (Cat.crossLeftV dimE s false [W]) W (Cat.colourLetter s false)).f (ow ++ [x]) (a :: m2) *
          (Cat.crossRightV dimE s false [W]).f (m2 ++ [y]) (b :: m1)) := by
    intro m1 vm1 z' hz'
    have lm1 := valid_length vm1
    rw [show [a, b] ++ (m1 ++ [z']) = [a] ++ ((b :: m1) ++ [z']) by simp,
      mapMid_f [((Cat.colourLetter s false).1, !(Cat.colourLetter s false).2)] [Cat.colourLetter s false] (Cat.crossRightV dimE s false [W])
        ((bendColV dimE (Cat.crossLeftV dimE s false [W]) W (Cat.colourLetter s false)).tensor (NVal.idOn [Cat.colourLetter s false, Cat.colourLetter s false])) (by simp [NVal.tensor, NVal.idOn, bendColV_src, crossRightV_one_tgt]) _
        (List.Forall₂.cons ha List.Forall₂.nil) (by rw [crossRightV_one_src]; simp [lm1]) (List.Forall₂.cons hz' List.Forall₂.nil),
      crossRightV_one_tgt, sumOver_app, ← sumOver_mul_left]
    refine sumOver_congr dimE W fun m2 vm2 => ?_
    rw [sumOver_single, Finset.sum_eq_single ⟨y, hy⟩ (fun j _ hj => by
        have hj' : y ≠ (j : ℕ) := fun e => hj (Fin.ext e.symm)
        rw [hL3f m2 vm2 j z']
        simp [hj'])
      (by simp), hL3f m2 vm2 y z']
    by_cases h2 : z = z' <;> simp [h2]
  unfold chiFreeV beforeF
  rw [show [a, b, c] ++ od.reverse = [a, b] ++ (c :: od.reverse) from rfl,
    mapEnd_f [((Cat.colourLetter s false).1, !(Cat.colourLetter s false).2), Cat.colourLetter s false] (Cat.crossRightV dimE s false [W]) _ (by simp [NVal.comp, NVal.tensor, NVal.idOn, crossRightV_one_src, crossRightV_one_tgt]) _
      (List.Forall₂.cons ha (List.Forall₂.cons hb List.Forall₂.nil)) (by rw [crossRightV_one_src]; simp [lod]),
    crossRightV_one_tgt, sumOver_app]
  refine sumOver_congr dimE W fun m1 vm1 => ?_
  rw [sumOver_single, Finset.sum_eq_single ⟨z, hz⟩ (fun j _ hj => by
      have hj' : z ≠ (j : ℕ) := fun e => hj (Fin.ext e.symm)
      rw [inner m1 vm1 j j.isLt]
      simp [hj'])
    (by simp), inner m1 vm1 z hz]
  simp only [ite_true, one_mul, mul_comm _ ((Cat.crossRightV dimE s false [W]).f _ _), ← sumOver_mul_left]
  refine sumOver_congr dimE W fun m2 vm2 => ?_
  rw [bendColV_f dimE (Cat.crossLeftV dimE s false [W]) W (Cat.colourLetter s false) (by simp [crossLeftV_src'])
      (by simp [crossLeftV_tgt']) ha hx vm2 vow,
    show b :: m1 = [b] ++ m1 from rfl, crossRightV_one_f Cat dimE s W vm2 vm1 hy hb,
    show c :: od.reverse = [c] ++ od.reverse from rfl, crossRightV_one_f Cat dimE s W vm1 vodr hz hc,
    List.reverse_reverse]
  simp only [List.singleton_append]
  ring

/-- **The crossing of the colour with a concatenation**, at its entries, under the law that the crossings depend
only on the string. -/
theorem crossLeftV_concat_f (hPA : PassAppendLaw Cat dimE (fun a => a.1 ∈ Cat.oldNames)) (s : Bool) (Y1 Y2 : Word)
    (hold : ∀ a ∈ Y1 ++ Y2, a.1 ∈ Cat.oldNames) {o1 o2 i1 i2 : List ℕ} {a b : ℕ} (vo1 : Valid dimE Y1 o1)
    (vo2 : Valid dimE Y2 o2) (vi1 : Valid dimE Y1 i1) (vi2 : Valid dimE Y2 i2)
    (ha : a < dimE (Cat.colourLetter s false).1) (hb : b < dimE (Cat.colourLetter s false).1) :
    (Cat.crossLeftV dimE s false [Y1 ++ Y2]).f (a :: (o1 ++ o2)) ((i1 ++ i2) ++ [b]) =
      ∑ k : Fin (dimE (Cat.colourLetter s false).1), (Cat.crossLeftV dimE s false [Y1]).f (a :: o1) (i1 ++ [(k : ℕ)]) *
        (Cat.crossLeftV dimE s false [Y2]).f ((k : ℕ) :: o2) (i2 ++ [b]) := by
  have e := hPA s [Y1 ++ Y2] ([Y1] ++ [Y2]) (by simp) (by simpa using hold)
  rw [e.2.2 _ _ (by rw [crossLeftV_tgt']; exact List.Forall₂.cons ha (by simpa using List.rel_append vo1 vo2))
    (by rw [crossLeftV_src']; simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
        exact List.rel_append vi1 (List.rel_append vi2 (List.Forall₂.cons hb List.Forall₂.nil)))]
  exact crossLeftV_append_f Cat dimE s false [Y1] [Y2] (by simpa using vo1) (by simpa using vi1) (by simpa using vo2)
    (by simpa using vi2) hb

/-- **The parts before the map of a crossing along a concatenation** `W₁ W₂`: those of `W₁`, then those of `W₂`
between `W₁` and `W₁^∨`, under the law that the crossings of the colour depend only on the string. -/
theorem hasBeforeF_comp (hPA : PassAppendLaw Cat dimE (fun a => a.1 ∈ Cat.oldNames)) (s : Bool) {W1 W2 : Word}
    (hold : ∀ a ∈ W1 ++ W2, a.1 ∈ Cat.oldNames) {V1 V2 : NVal} (h1 : HasBeforeF Cat dimE s W1 V1)
    (h2 : HasBeforeF Cat dimE s W2 V2) :
    HasBeforeF Cat dimE s (W1 ++ W2)
      (NVal.comp dimE V1 ((NVal.idOn W1).tensor (V2.tensor (NVal.idOn (WordNode.dualWord W1))))) := by
  obtain ⟨s1, t1, f1⟩ := h1
  obtain ⟨s2, t2, f2⟩ := h2
  refine ⟨by simp [NVal.comp, s1], by simp [NVal.comp, NVal.tensor, NVal.idOn, t2, WordNode.dualWord_append], ?_⟩
  intro ow od x y z a b c vow vod hx hy hz ha hb hc
  rw [WordNode.dualWord_append] at vod
  obtain ⟨ow1, ow2, rfl, vow1, vow2⟩ := valid_split dimE vow
  obtain ⟨od2, od1, rfl, vod2, vod1⟩ := valid_split dimE vod
  have l1 := valid_length vow1
  have l2 := valid_length vow2
  have l3 := valid_length vod2
  have l4 := valid_length vod1
  rw [length_dualWord] at l3 l4
  have holdd : ∀ a ∈ WordNode.dualWord W2 ++ WordNode.dualWord W1, a.1 ∈ Cat.oldNames := by
    intro q hq
    simp only [List.mem_append, WordNode.dualWord, List.mem_map, List.mem_reverse] at hq
    rcases hq with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
    · exact hold r (List.mem_append_right _ hr)
    · exact hold r (List.mem_append_left _ hr)
  -- the left side: the sum over the middle string collapses to the indices of the port
  rw [NVal.comp_f_plus dimE (by simp [NVal.tensor, NVal.idOn, t1, s2]), t1]
  simp only [sumOver_app, sumOver_cons_letter]
  have step : ∀ (n1 : List ℕ), Valid dimE W1 n1 → ∀ (k j l : ℕ) (n3 : List ℕ),
      Valid dimE (WordNode.dualWord W1) n3 →
      ((NVal.idOn W1).tensor (V2.tensor (NVal.idOn (WordNode.dualWord W1)))).f
          (ow1 ++ ow2 ++ ([x, y, z] ++ (od2 ++ od1))) (n1 ++ ([k, j, l] ++ n3)) *
        V1.f (n1 ++ ([k, j, l] ++ n3)) [a, b, c] =
      (if ow1 = n1 then 1 else 0) * ((if od1 = n3 then 1 else 0) *
        (V2.f (ow2 ++ ([x, y, z] ++ od2)) [k, j, l] * V1.f (n1 ++ ([k, j, l] ++ n3)) [a, b, c])) := by
    intro n1 vn1 k j l n3 vn3
    have ln1 := valid_length vn1
    have ln3 := valid_length vn3
    rw [length_dualWord] at ln3
    simp only [NVal.tensor_f, NVal.idOn, s2, t2, List.length_append, List.length_cons, List.length_nil,
      length_dualWord]
    simp [List.take_append, List.drop_append, l1, l2, l3, l4, ln1, ln3, List.take_of_length_le,
      List.drop_of_length_le]
    rw [show 3 + List.length W2 = List.length W2 + 1 + 1 + 1 by omega]
    simp [List.take_append, List.drop_append, l3, List.take_of_length_le, List.drop_of_length_le]
  simp only [show ∀ f : List ℕ → ℂ, sumOver dimE [] f = f [] from fun _ => rfl, List.nil_append]
  rw [sumOver_congr dimE W1 fun n1 vn1 => Finset.sum_congr rfl fun (k : Fin (dimE (((Cat.colourLetter s false).1,
      !(Cat.colourLetter s false).2) : Letter).1)) _ =>
    Finset.sum_congr rfl fun (j : Fin (dimE (Cat.colourLetter s false).1)) _ =>
    Finset.sum_congr rfl fun (l : Fin (dimE (Cat.colourLetter s false).1)) _ =>
    sumOver_congr dimE _ fun n3 vn3 => step n1 vn1 k j l n3 vn3]
  simp only [sumOver_mul_left, ← Finset.mul_sum, sumOver_delta_l dimE _ od1 vod1, sumOver_delta_l dimE W1 ow1 vow1]
  rw [Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by
    rw [f2 ow2 od2 x y z k j l vow2 vod2 hx hy hz k.isLt j.isLt l.isLt,
      f1 ow1 od1 k j l a b c vow1 vod1 k.isLt j.isLt l.isLt ha hb hc]]
  symm
  unfold beforeF
  rw [WordNode.dualWord_append]
  simp only [sumOver_app]
  have hterm : ∀ (m1 : List ℕ), Valid dimE W1 m1 → ∀ (m2 : List ℕ), Valid dimE W2 m2 →
      ∀ (m1' : List ℕ), Valid dimE W1 m1' → ∀ (m2' : List ℕ), Valid dimE W2 m2' →
      (Cat.crossLeftV dimE s false [W1 ++ W2]).f (a :: (ow1 ++ ow2)) ((m1' ++ m2') ++ [x]) *
        ((Cat.crossLeftV dimE s false [WordNode.dualWord W2 ++ WordNode.dualWord W1]).f (y :: (m1 ++ m2).reverse)
            ((m1' ++ m2').reverse ++ [b]) *
          (Cat.crossLeftV dimE s false [WordNode.dualWord W2 ++ WordNode.dualWord W1]).f (z :: (od2 ++ od1))
            ((m1 ++ m2).reverse ++ [c])) =
      ∑ k : Fin (dimE (Cat.colourLetter s false).1), ∑ j : Fin (dimE (Cat.colourLetter s false).1),
        ∑ l : Fin (dimE (Cat.colourLetter s false).1),
        ((Cat.crossLeftV dimE s false [W2]).f ((k : ℕ) :: ow2) (m2' ++ [x]) *
          ((Cat.crossLeftV dimE s false [WordNode.dualWord W2]).f (y :: m2.reverse) (m2'.reverse ++ [(j : ℕ)]) *
            (Cat.crossLeftV dimE s false [WordNode.dualWord W2]).f (z :: od2) (m2.reverse ++ [(l : ℕ)]))) *
        ((Cat.crossLeftV dimE s false [W1]).f (a :: ow1) (m1' ++ [(k : ℕ)]) *
          ((Cat.crossLeftV dimE s false [WordNode.dualWord W1]).f ((j : ℕ) :: m1.reverse) (m1'.reverse ++ [b]) *
            (Cat.crossLeftV dimE s false [WordNode.dualWord W1]).f ((l : ℕ) :: od1) (m1.reverse ++ [c]))) := by
    intro m1 vm1 m2 vm2 m1' vm1' m2' vm2'
    simp only [List.reverse_append]
    rw [crossLeftV_concat_f hPA s W1 W2 hold vow1 vow2 vm1' vm2' ha hx,
      crossLeftV_concat_f hPA s _ _ holdd (valid_dualWord_reverse vm2) (valid_dualWord_reverse vm1)
        (valid_dualWord_reverse vm2') (valid_dualWord_reverse vm1') hy hb,
      crossLeftV_concat_f hPA s _ _ holdd vod2 vod1 (valid_dualWord_reverse vm2) (valid_dualWord_reverse vm1) hz hc,
      ← mul_assoc, triple_sum_mul]
  rw [sumOver_congr dimE W1 fun m1 vm1 => sumOver_congr dimE W2 fun m2 vm2 => sumOver_congr dimE W1 fun m1' vm1' =>
    sumOver_congr dimE W2 fun m2' vm2' => hterm m1 vm1 m2 vm2 m1' vm1' m2' vm2']
  simp only [sumOver_fin_comm dimE]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  exact sumOver_four_mul W1 W2 _ _

end Before

end SymPlGH.Paper.Section14Record
