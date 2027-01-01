module

public import SymPlGH.Evaluation.Odd.Record.KeyLists

/-!
# The test keys of a node of a tree of intervals

Lemma 15.24 (the invariance under each required three-cycle is tested by compressing it to this space).

The test keys of a node are the codes of the three-cycle tests `(p₁, p₂, p₃, o, a)` of three positions of one class,
`a` the piece of the first (`testCodesOf`, read from the pieces and the class codes of the positions). Every three-cycle
of the positions is `cycAt` of its increasing support with one of the two orientations (`exists_cycAt`), so:

* every class three-cycle state is the key of one test (`tests_complete`), and
* every test is the key of a class three-cycle state (`tests_sound`),

the clauses `hW1`, `hW2` of the joins. The Gram key is the first key (`keysOf_get_zero`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix Equiv
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum JoinProg
open scoped BigOperators

/-- A value lies in a box list exactly when it is the value at a point of the box. -/
theorem mem_boxList {α : Type} : ∀ (Rs : List ℕ) (F : List ℕ → α) (e : α),
    e ∈ boxList Rs F ↔ ∃ xs, InBox Rs xs ∧ F xs = e
  | [], F, e => by
    simp only [boxList, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨[], trivial, rfl⟩
    · rintro ⟨xs, hxs, rfl⟩
      match xs, hxs with
      | [], _ => rfl
  | r :: Rs, F, e => by
    simp only [boxList, List.mem_flatMap, List.mem_range, mem_boxList Rs]
    constructor
    · rintro ⟨x, hx, xs, hxs, rfl⟩
      exact ⟨x :: xs, ⟨hx, hxs⟩, rfl⟩
    · rintro ⟨xs, hxs, rfl⟩
      match xs, hxs with
      | x :: xs, ⟨hx, hxs⟩ => exact ⟨x, hx, xs, hxs, rfl⟩

namespace VerificationData
open VerShared (opCoords permOp)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-! ## The normal form of a three-cycle -/

/-- **Every three-cycle of the positions is `cycAt` of its increasing support with one orientation.** -/
theorem exists_cycAt {n : ℕ} (g : Perm (Fin n)) (hg : g.IsThreeCycle) :
    ∃ (p₁ p₂ p₃ o : ℕ) (h : p₁ < p₂ ∧ p₂ < p₃ ∧ p₃ < n), o < 2 ∧ g = cycAt n p₁ p₂ p₃ o h := by
  obtain ⟨x₀, h01, h12, h02, h3, hsupp⟩ := threeCycle_points g hg
  -- the orbit of any moved point
  have rot : ∀ x : Fin n, (x ≠ g x ∧ g x ≠ g (g x) ∧ x ≠ g (g x) ∧ g (g (g x)) = x ∧
      ∀ y, g y ≠ y → y = x ∨ y = g x ∨ y = g (g x)) →
      (g x ≠ g (g x) ∧ g (g x) ≠ g (g (g x)) ∧ g x ≠ g (g (g x)) ∧ g (g (g (g x))) = g x ∧
        ∀ y, g y ≠ y → y = g x ∨ y = g (g x) ∨ y = g (g (g x))) := by
    rintro x ⟨a1, a2, a3, a4, a5⟩
    rw [a4]
    refine ⟨a2, fun e => a3 e.symm, fun e => a1 e.symm, rfl, fun y hy => ?_⟩
    rcases a5 y hy with h | h | h
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have base : x₀ ≠ g x₀ ∧ g x₀ ≠ g (g x₀) ∧ x₀ ≠ g (g x₀) ∧ g (g (g x₀)) = x₀ ∧
      ∀ y, g y ≠ y → y = x₀ ∨ y = g x₀ ∨ y = g (g x₀) := ⟨h01, h12, h02, h3, hsupp⟩
  have horbit : ∀ x, g x ≠ x → x ≠ g x ∧ g x ≠ g (g x) ∧ x ≠ g (g x) ∧ g (g (g x)) = x ∧
      ∀ y, g y ≠ y → y = x ∨ y = g x ∨ y = g (g x) := by
    intro x hx
    rcases hsupp x hx with rfl | rfl | rfl
    · exact base
    · exact rot _ base
    · exact rot _ (rot _ base)
  -- the least moved point
  classical
  have hne : (Finset.univ.filter fun y : Fin n => g y ≠ y).Nonempty := ⟨x₀, by simp [h01.symm]⟩
  set x := (Finset.univ.filter fun y : Fin n => g y ≠ y).min' hne with hxdef
  have hxmem := Finset.min'_mem _ hne
  rw [← hxdef] at hxmem
  have hx : g x ≠ x := (Finset.mem_filter.mp hxmem).2
  have hmin : ∀ y, g y ≠ y → x ≤ y := fun y hy => Finset.min'_le _ _ (by simp [hy])
  obtain ⟨e01, e12, e02, e3, esupp⟩ := horbit x hx
  have hgx : g (g x) ≠ g x := fun e => e12 e.symm
  have hggx : g (g (g x)) ≠ g (g x) := fun e => e02 (by rw [e3] at e; exact e)
  have hlt1 : x < g x := lt_of_le_of_ne (hmin _ hgx) e01
  have hlt2 : x < g (g x) := lt_of_le_of_ne (hmin _ hggx) e02
  -- the values of a three-cycle at and off its orbit
  have hval : ∀ (p₁ p₂ p₃ o : ℕ) (h : p₁ < p₂ ∧ p₂ < p₃ ∧ p₃ < n), p₁ = x.val →
      (o = 0 → p₂ = (g x).val ∧ p₃ = (g (g x)).val) → (o ≠ 0 → p₃ = (g x).val ∧ p₂ = (g (g x)).val) →
      g = cycAt n p₁ p₂ p₃ o h := by
    intro p₁ p₂ p₃ o h hp₁ ho0 ho1
    have hvx : x.val ≠ (g x).val := fun e => e01 (Fin.ext e)
    have hvy : (g x).val ≠ (g (g x)).val := fun e => e12 (Fin.ext e)
    have hvz : x.val ≠ (g (g x)).val := fun e => e02 (Fin.ext e)
    have hfix : ∀ w, g w = w → w.val ≠ x.val ∧ w.val ≠ (g x).val ∧ w.val ≠ (g (g x)).val := by
      intro w hw
      refine ⟨fun e => hx ?_, fun e => hgx ?_, fun e => hggx ?_⟩
      · rw [show x = w from Fin.ext e.symm]; exact hw
      · rw [show g x = w from Fin.ext e.symm]; exact hw
      · rw [show g (g x) = w from Fin.ext e.symm]; exact hw
    refine Equiv.ext fun w => Fin.ext ?_
    rw [cycAt_val]
    by_cases o0 : o = 0
    · obtain ⟨hp2, hp3⟩ := ho0 o0
      simp only [o0, ite_true]
      by_cases hw : g w = w
      · have hf := hfix w hw
        rw [hw]
        split_ifs <;> omega
      · rcases esupp w hw with rfl | rfl | rfl
        · split_ifs <;> omega
        · split_ifs <;> omega
        · rw [e3]
          split_ifs <;> omega
    · obtain ⟨hp3, hp2⟩ := ho1 o0
      simp only [o0, ite_false]
      by_cases hw : g w = w
      · have hf := hfix w hw
        rw [hw]
        split_ifs <;> omega
      · rcases esupp w hw with rfl | rfl | rfl
        · split_ifs <;> omega
        · split_ifs <;> omega
        · rw [e3]
          split_ifs <;> omega
  rcases lt_or_gt_of_ne (fun e : g x = g (g x) => e12 e) with hlt | hlt
  · exact ⟨x, g x, g (g x), 0, ⟨hlt1, hlt, (g (g x)).isLt⟩, by omega,
      hval _ _ _ 0 _ rfl (fun _ => ⟨rfl, rfl⟩) (fun h => absurd rfl h)⟩
  · exact ⟨x, g (g x), g x, 1, ⟨hlt2, hlt, (g x).isLt⟩, by omega,
      hval _ _ _ 1 _ rfl (fun h => absurd h (by omega)) (fun _ => ⟨rfl, rfl⟩)⟩

/-! ## The test codes of a node -/

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}

variable (V) in
/-- **The test codes of a node** whose positions have the pieces `ws` and the class codes `cs`: the three-cycle
tests of three positions of one class, with the piece of the first. -/
def testCodesOf (ws cs : List ℕ) : List ℕ :=
  (boxList (V.testR ws.length) fun xs =>
    if xs.getD 0 0 < xs.getD 1 0 ∧ xs.getD 1 0 < xs.getD 2 0 ∧ xs.getD 2 0 < ws.length ∧
        cs.getD (xs.getD 0 0) 0 = cs.getD (xs.getD 1 0) 0 ∧ cs.getD (xs.getD 1 0) 0 = cs.getD (xs.getD 2 0) 0 ∧
        ws.getD (xs.getD 0 0) 0 = xs.getD 4 0 then
      [V.idxTest ws.length (xs.getD 0 0) (xs.getD 1 0) (xs.getD 2 0) (xs.getD 3 0) (xs.getD 4 0)]
    else []).flatten

/-- A code is a test code exactly when it is the index of a test at three increasing positions of the same colour,
reading the given piece, with an orientation bit. -/
theorem mem_testCodesOf (ws cs : List ℕ) (i : ℕ) :
    i ∈ V.testCodesOf ws cs ↔ ∃ p₁ p₂ p₃ o a : ℕ, o < 2 ∧ a < V.pieces ∧ p₁ < p₂ ∧ p₂ < p₃ ∧ p₃ < ws.length ∧
      cs.getD p₁ 0 = cs.getD p₂ 0 ∧ cs.getD p₂ 0 = cs.getD p₃ 0 ∧ ws.getD p₁ 0 = a ∧
      i = V.idxTest ws.length p₁ p₂ p₃ o a := by
  unfold testCodesOf
  rw [List.mem_flatten]
  constructor
  · rintro ⟨l, hl, hi⟩
    obtain ⟨xs, hxs, rfl⟩ := (mem_boxList _ _ _).mp hl
    match xs, hxs with
    | [p₁, p₂, p₃, o, a], ⟨_, _, _, ho, ha, _⟩ =>
      simp only [List.getD_cons_zero, List.getD_cons_succ] at hi
      split_ifs at hi with hv
      · exact ⟨p₁, p₂, p₃, o, a, ho, ha, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2,
          List.mem_singleton.mp hi⟩
      · exact absurd hi (List.not_mem_nil)
  · rintro ⟨p₁, p₂, p₃, o, a, ho, ha, h1, h2, h3, c1, c2, w1, rfl⟩
    refine ⟨_, (mem_boxList _ _ _).mpr ⟨[p₁, p₂, p₃, o, a], ⟨by omega, by omega, by omega, ho, ha, trivial⟩, rfl⟩, ?_⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [ite_eq_left ⟨h1, h2, h3, c1, c2, w1⟩]
    exact List.mem_singleton_self _

end VerShared

namespace VerificationData
open VerShared (idxTest)

open VerShared (opCoords permOp)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-- The first key of a tree is the identity. -/
theorem keysOf_get_zero (t : ITree V.pieces) (h : 0 < (V.keysOf t).length) : (V.keysOf t).get ⟨0, h⟩ = 1 := rfl

/-! ## The tests are the class three-cycles -/

variable {C : Type}

/-- The class codes of the positions of a word. -/
def classCodes {n : ℕ} (cls : Fin n → C) (code : C → ℕ) : List ℕ := List.ofFn fun i => code (cls i)

/-- The class codes read at a position `p < n` give the code of the class of `p`. -/
theorem getD_classCodes {n : ℕ} (cls : Fin n → C) (code : C → ℕ) {p : ℕ} (hp : p < n) :
    (classCodes cls code).getD p 0 = code (cls ⟨p, hp⟩) := by
  simp [classCodes, List.getD_eq_getElem?_getD, hp]

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
variable {C : Type}

/-- The values of a word of pieces read at a valid position give the value of the piece there. -/
theorem getD_pieceNats (w : List (Fin V.pieces)) {p : ℕ} (hp : p < w.length) :
    (w.map Fin.val).getD p 0 = (w.get ⟨p, hp⟩).val := by
  simp [List.getD_eq_getElem?_getD, hp]

end VerShared

namespace VerificationData
open VerShared (LettersAt getD_pieceNats hlet_cycAt letters_inv_of_moved mem_testCodesOf)

open VerShared (opCoords permOp)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}
variable {C : Type}

/-- **Every class three-cycle state is the key of a test** (`hW1`). -/
theorem tests_complete (t : ITree V.pieces) (cls : Fin t.word.length → C) (code : C → ℕ)
    (hcls : ∀ i j, cls i = cls j → t.word.get i = t.word.get j) (g : Perm (Fin t.word.length))
    (hg : g ∈ classThreeCycles cls) (S : V.NMor [] t.word)
    (hS : S.ω = opCoords t.word (V.permOp t.word g)) :
    ∃ i ∈ V.testCodesOf (t.word.map Fin.val) (classCodes cls code), V.stateMat t.word S = (V.keysOf t).getD i 0 := by
  obtain ⟨p₁, p₂, p₃, o, hp, ho, rfl⟩ := exists_cycAt g hg.1
  have hv := fun j => cycAt_val (o := o) hp j
  have hcl : ∀ j, cycAt t.word.length p₁ p₂ p₃ o hp j ≠ j → cls (cycAt t.word.length p₁ p₂ p₃ o hp j) = cls j :=
    hg.2
  have e1 : cls ⟨p₁, by omega⟩ = cls ⟨p₂, by omega⟩ ∧ cls ⟨p₂, by omega⟩ = cls ⟨p₃, hp.2.2⟩ := by
    by_cases o0 : o = 0
    · have a1 := hcl ⟨p₁, by omega⟩ (fun e => by have := congrArg Fin.val e; rw [hv] at this; simp [o0] at this; omega)
      have a2 := hcl ⟨p₂, by omega⟩ (fun e => by
        have := congrArg Fin.val e; rw [hv] at this; simp [o0, show p₂ ≠ p₁ by omega] at this; omega)
      have v1 : cycAt t.word.length p₁ p₂ p₃ o hp ⟨p₁, by omega⟩ = ⟨p₂, by omega⟩ := Fin.ext (by rw [hv]; simp [o0])
      have v2 : cycAt t.word.length p₁ p₂ p₃ o hp ⟨p₂, by omega⟩ = ⟨p₃, hp.2.2⟩ := Fin.ext (by
        rw [hv]; simp [o0, show p₂ ≠ p₁ by omega])
      rw [v1] at a1
      rw [v2] at a2
      exact ⟨a1.symm, a2.symm⟩
    · have a1 := hcl ⟨p₁, by omega⟩ (fun e => by have := congrArg Fin.val e; rw [hv] at this; simp [o0] at this; omega)
      have a3 := hcl ⟨p₃, hp.2.2⟩ (fun e => by
        have := congrArg Fin.val e; rw [hv] at this
        simp [o0, show p₃ ≠ p₁ by omega, show p₃ ≠ p₂ by omega] at this; omega)
      have v1 : cycAt t.word.length p₁ p₂ p₃ o hp ⟨p₁, by omega⟩ = ⟨p₃, hp.2.2⟩ := Fin.ext (by rw [hv]; simp [o0])
      have v3 : cycAt t.word.length p₁ p₂ p₃ o hp ⟨p₃, hp.2.2⟩ = ⟨p₂, by omega⟩ := Fin.ext (by
        rw [hv]; simp [o0, show p₃ ≠ p₁ by omega, show p₃ ≠ p₂ by omega])
      rw [v1] at a1
      rw [v3] at a3
      exact ⟨a1.symm.trans a3.symm, a3⟩
  set a := t.word.get ⟨p₁, by omega⟩ with ha
  have l2 : t.word.get ⟨p₂, by omega⟩ = a := hcls _ _ e1.1.symm
  have l3 : t.word.get ⟨p₃, hp.2.2⟩ = a := hcls _ _ (e1.1.trans e1.2).symm
  have hlet : LettersAt t.word [p₁, p₂, p₃] a := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · simp [ha]
    · rw [List.getElem?_eq_getElem (by omega)]
      exact congrArg some l2
    · rw [List.getElem?_eq_getElem hp.2.2]
      exact congrArg some l3
  have hin : InBox (V.testR t.word.length) [p₁, p₂, p₃, o, a.val] :=
    ⟨by omega, by omega, by omega, ho, a.isLt, trivial⟩
  refine ⟨V.idxTest t.word.length p₁ p₂ p₃ o a.val, (mem_testCodesOf _ _ _).mpr ⟨p₁, p₂, p₃, o, a.val, ho, a.isLt,
    hp.1, hp.2.1, by simpa using hp.2.2, ?_, ?_, ?_, by simp⟩, ?_⟩
  · rw [getD_classCodes _ _ (by omega), getD_classCodes _ _ (by omega), e1.1]
  · rw [getD_classCodes _ _ (by omega), getD_classCodes _ _ hp.2.2, e1.2]
  · rw [getD_pieceNats _ (by omega)]
  · rw [keysOf_getD_test t p₁ p₂ p₃ o a hin]
    unfold testCode
    rw [dite_eq_left ⟨hp, hlet⟩]
    have hex := exists_testState (V := V) t.word (o := o) hp hlet
      (liveWord_of_permState (letters_inv_of_moved t.word _ (hlet_cycAt hp hlet)) hS)
    rw [dite_eq_left hex]
    congr 1
    exact NMor.ω_injective ((Classical.choose_spec hex).trans hS.symm) |>.symm

/-- **Every test is the key of a class three-cycle state** on a word of live pieces (`hW2`). -/
theorem tests_sound (t : ITree V.pieces) (cls : Fin t.word.length → C) (code : C → ℕ)
    (hcode : Function.Injective code) (hcls : ∀ i j, cls i = cls j → t.word.get i = t.word.get j)
    (ht : V.LiveWord t.word) (i : ℕ)
    (hi : i ∈ V.testCodesOf (t.word.map Fin.val) (classCodes cls code)) :
    ∃ g ∈ classThreeCycles cls, ∃ S : V.NMor [] t.word,
      S.ω = opCoords t.word (V.permOp t.word g) ∧ V.stateMat t.word S = (V.keysOf t).getD i 0 := by
  obtain ⟨p₁, p₂, p₃, o, a, ho, ha, h1, h2, h3, c1, c2, w1, rfl⟩ := (mem_testCodesOf _ _ _).mp hi
  simp only [List.length_map] at h3 ⊢
  have hp : p₁ < p₂ ∧ p₂ < p₃ ∧ p₃ < t.word.length := ⟨h1, h2, h3⟩
  rw [getD_classCodes _ _ (by omega), getD_classCodes _ _ (by omega)] at c1
  rw [getD_classCodes _ _ (by omega), getD_classCodes _ _ h3] at c2
  have e1 := hcode c1
  have e2 := hcode c2
  rw [getD_pieceNats _ (by omega)] at w1
  have hlet : LettersAt t.word [p₁, p₂, p₃] ⟨a, ha⟩ := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    have ha' : t.word.get ⟨p₁, by omega⟩ = ⟨a, ha⟩ := Fin.ext w1
    rcases hq with rfl | rfl | rfl
    · rw [List.getElem?_eq_getElem (by omega), ← ha']
      rfl
    · rw [List.getElem?_eq_getElem (by omega), ← ha', hcls _ _ e1]
      rfl
    · rw [List.getElem?_eq_getElem h3, ← ha', hcls _ _ (e1.trans e2)]
      rfl
  have hex := exists_testState (V := V) t.word (o := o) hp hlet ht
  refine ⟨cycAt t.word.length p₁ p₂ p₃ o hp, ⟨isThreeCycle_cycAt hp, fun j hj => ?_⟩, Classical.choose hex,
    Classical.choose_spec hex, ?_⟩
  · have hv := cycAt_val (o := o) hp j
    have hj' : j.val = p₁ ∨ j.val = p₂ ∨ j.val = p₃ := by
      by_contra hn
      simp only [not_or] at hn
      exact hj (Fin.ext (by rw [hv]; simp [hn.1, hn.2.1, hn.2.2]))
    have himg : (cycAt t.word.length p₁ p₂ p₃ o hp j).val = p₁ ∨ (cycAt t.word.length p₁ p₂ p₃ o hp j).val = p₂ ∨
        (cycAt t.word.length p₁ p₂ p₃ o hp j).val = p₃ := by
      rw [hv]
      split_ifs <;> omega
    have hc : ∀ q (hq : q < t.word.length), q = p₁ ∨ q = p₂ ∨ q = p₃ → cls ⟨q, hq⟩ = cls ⟨p₁, by omega⟩ := by
      intro q hq hq'
      rcases hq' with rfl | rfl | rfl
      · rfl
      · exact e1.symm
      · exact (e1.trans e2).symm
    rw [show cycAt t.word.length p₁ p₂ p₃ o hp j = ⟨_, (cycAt t.word.length p₁ p₂ p₃ o hp j).isLt⟩ from rfl,
      hc _ _ himg, show j = ⟨j.val, j.isLt⟩ from rfl, hc _ _ hj']
  · rw [keysOf_getD_test t p₁ p₂ p₃ o ⟨a, ha⟩ ⟨by omega, by omega, by omega, ho, ha, trivial⟩]
    unfold testCode
    rw [dite_eq_left ⟨hp, hlet⟩, dite_eq_left hex]

end VerificationData

end SymPlGH.Evaluation.Odd.Record
