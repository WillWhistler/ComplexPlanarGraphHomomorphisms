module

public import SymPlGH.Evaluation.Odd.Record.NeutralKeyListsAt
public import SymPlGH.Evaluation.Odd.Record.KeyTestsAt

/-!
# The test keys of a node on the neutral words at a member

Lemma 15.24 (the invariants of the alternating group of each class; the invariance under each required
three-cycle is tested by compressing it to this space; neutral left multiplication by a tensor moves the unconsumed
factors past the intervening letters by the symmetry and multiplies at the designated positions).

On a word read at the member the lift of a routing content along a tree of intervals is the canonical routing of the
word (`NeutralWire.nLift_route`), so the three-cycle state of three wires carried by the lift of the routing of three
positions reads as the graded place permutation of the three-cycle of the positions (`NeutralWire.testState_nLift`).
Hence every class three-cycle state is represented by the key of one test (`NeutralWire.keysAt_tests_complete`), and
every test is the representation of a class three-cycle state (`NeutralWire.keysAt_tests_sound`); the first key is the
Gram key (`NeutralWire.keysAt_get_zero`) and the test codes index keys of the node
(`NeutralWire.testCodesOf_lt_keysAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix Equiv
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

namespace NeutralWire

open VerificationData (Sel3 selOf cycAt cycAt_val isThreeCycle_cycAt cyc3_val canon_sel3_three exists_cycAt classCodes
  getD_classCodes lineR classThreeCycles cutSelL cutSelR)
open VerShared (LettersAt srcWord_replicate srcWord_eq selWord_selFin_congr selFin selWord restWord selRoute hlet_cycAt
  letters_inv_of_moved cycPerm cycPerm_val selRoute_three lettersAt_three testCodesOf mem_testCodesOf getD_pieceNats
  idxTest selRoute_conj_kronUnit_permOp selWord_append_congr)
open VerShared (opCoords permOp)

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A} {N : C.NeutralWire}

/-- **The lift is the canonical routing at the member** (Lemma 15.24, through the factorization of the canonical
routing at each join): on a word whose pieces and leaving wires are read at the member. -/
theorem nLift_route (hA : A.Laws) :
    ∀ (t : ITree V.pieces) (Wout : List (Fin V.pieces)) (s : ℕ → Bool),
      C.LiveWord (t.word ++ Wout) → HEq (C.nLift t Wout s) (C.routeOf (t.word ++ Wout) s).1
  | .leaf _, _, _, _ => HEq.rfl
  | .node l r, Wout, s, hlw => by
    have hlwi : C.LiveWord (l.word ++ (r.word ++ Wout)) := by
      rw [← List.append_assoc]
      exact hlw
    have hlwr : C.LiveWord (r.word ++ Wout) := fun p hp => hlwi p (List.mem_append_right _ hp)
    have hW := srcWord_eq r Wout (cutSelR l.word.length s)
    have hsrc : C.LiveWord (l.word ++ V.srcWord r Wout (cutSelR l.word.length s)) := by
      intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact hlwi p (List.mem_append_left _ hp)
      · rw [hW] at hp
        exact hlwi p (List.mem_append_right _ (PhaseFamily.mem_of_mem_selWord hp))
    have ihr := nLift_route hA r Wout (cutSelR l.word.length s) hlwr
    have ihl := nLift_route hA l (V.srcWord r Wout (cutSelR l.word.length s)) (cutSelL l.word.length s) hsrc
    have e1 := PhaseComp.routeUnits_cut_heq (C := C) l.word (r.word ++ Wout)
      (selFin (l.word ++ (r.word ++ Wout)) s) (selFin (r.word ++ Wout) (cutSelR l.word.length s)) (fun _ => rfl)
      (selFin (l.word ++ selWord (r.word ++ Wout) (selFin (r.word ++ Wout) (cutSelR l.word.length s)))
        (cutSelL l.word.length s)) (fun _ => rfl)
      (C.routeOf (l.word ++ (r.word ++ Wout)) s)
      (C.routeOf (l.word ++ selWord (r.word ++ Wout) (selFin (r.word ++ Wout) (cutSelR l.word.length s)))
        (cutSelL l.word.length s))
      (C.routeOf (r.word ++ Wout) (cutSelR l.word.length s)) (PhaseComp.routeOf_spec _ _)
      (PhaseComp.routeOf_spec _ _) (PhaseComp.routeOf_spec _ _) hlwi
    refine HEq.trans ?_ (e1.symm.trans (PhaseComp.routeOf_val_heq (List.append_assoc l.word r.word Wout).symm s))
    refine HEq.trans ?_ (heq_of_eq (PhaseComp.idTensor_comp_eq hA l.word
      (C.routeOf (r.word ++ Wout) (cutSelR l.word.length s))
      (C.routeOf (l.word ++ selWord (r.word ++ Wout) (selFin (r.word ++ Wout) (cutSelR l.word.length s)))
        (cutSelL l.word.length s))))
    show HEq (ocast R rfl (congrArg A.nw (List.append_assoc l.word r.word Wout).symm)
      (ocomp laws (PhaseWire.idTensor A l.word (C.nLift r Wout (cutSelR l.word.length s)))
        (C.nLift l (V.srcWord r Wout (cutSelR l.word.length s)) (cutSelL l.word.length s)))) _
    refine (heq_ocast _ _ _).trans ?_
    refine heq_ocomp ?_ ?_ rfl (PhaseComp.heq_idTensor l.word hW rfl ihr) ?_
    · rw [srcWord_eq, selWord_append_congr l.word hW]
    · rw [hW]
    · exact ihl.trans (PhaseComp.routeOf_val_heq (by rw [hW]) _)

/-- **The test state carried by the lift of the routing of three positions** (Section 15): when the transport
along the word of a node is defined at the member `i` and the word is read at `i`, the pieces read at a member being
read at the members reached from it, the three-cycle state of three wires of the piece `a` of orientation `o`, carried
by the lift at `i` of the routing of the positions `p₁ < p₂ < p₃` (letters of `a`), is an actual state at `i` reading
as the graded place permutation of the three-cycle of the positions. -/
theorem testState_nLift (hA : A.Laws) (t : ITree V.pieces)
    {p₁ p₂ p₃ : ℕ} (o : ℕ) (hp : p₁ < p₂ ∧ p₂ < p₃ ∧ p₃ < t.word.length) {a : Fin V.pieces}
    (ha : LettersAt t.word [p₁, p₂, p₃] a) (hlw : C.LiveWord t.word) :
    ∃ S : C.NMor [] t.word, S.ω = opCoords t.word (V.permOp t.word (cycAt t.word.length p₁ p₂ p₃ o hp)) ∧
      S.1 = ocast R rfl (congrArg A.nw (List.append_nil t.word))
        (ocomp laws (C.nLift t [] (selOf [p₁, p₂, p₃] t.word.length false))
          (C.cycYAt (V.srcWord t [] (selOf [p₁, p₂, p₃] t.word.length false)) o)) := by
  set s := selOf [p₁, p₂, p₃] t.word.length false with hs
  have hW : V.srcWord t [] s = List.replicate 3 a :=
    srcWord_replicate t (Sel3.mk 3 p₁ p₂ p₃) (canon_sel3_three hp) a ha 0 false (fun _ => rfl)
  have hWs : V.srcWord t [] s = selWord t.word (selFin t.word s) :=
    (srcWord_eq t [] s).trans (selWord_selFin_congr (List.append_nil t.word) s)
  have hla : C.Live a := by
    have e := lettersAt_three ha p₁ (Or.inl rfl)
    rw [List.getElem?_eq_getElem (by omega)] at e
    exact Option.some.inj e ▸ hlw _ (List.getElem_mem _)
  have hW3 : selWord t.word (selFin t.word s) = List.replicate 3 a := hWs.symm.trans hW
  have hlen : (selWord t.word (selFin t.word s)).length = 3 := by rw [hW3]; simp
  have hall : ∀ k : Fin (selWord t.word (selFin t.word s)).length, (selWord t.word (selFin t.word s)).get k = a := by
    have key : ∀ (X : List (Fin V.pieces)), X = List.replicate 3 a → ∀ k : Fin X.length, X.get k = a := by
      intro X hX k
      subst hX
      exact List.eq_of_mem_replicate (List.get_mem _ k)
    exact key _ hW3
  obtain ⟨y, hy1, hyω⟩ := PhaseComp.cycYAt_spec (C := C) (selWord t.word (selFin t.word s)) o ⟨a, hW3⟩
    (fun p hp => by
      rw [hW3] at hp
      exact (List.eq_of_mem_replicate hp).symm ▸ hla)
  -- the lift is the canonical routing at the member
  have hlift : HEq (C.nLift t [] s) (C.routeOf t.word s).1 :=
    (nLift_route hA t [] s (by rwa [List.append_nil])).trans
      (PhaseComp.routeOf_val_heq (List.append_nil t.word) s)
  refine ⟨(C.routeOf t.word s).comp y, ?_, ?_⟩
  · -- the reading of the carried state
    have hact := PhaseComp.routeUnits_acts (C := C) t.word (selFin t.word s) _ (PhaseComp.routeOf_spec t.word s)
    have hl' : C.LiveWord (selWord t.word (selFin t.word s) ++ restWord t.word (selFin t.word s)) :=
      PhaseComp.routeValid_liveWord_src (VerShared.routeValid_selRoute t.word (selFin t.word s)) hlw
    rw [PhaseComp.NMor.ω_comp, hyω, hact hl']
    congr 1
    refine selRoute_conj_kronUnit_permOp t.word (selFin t.word s) _ _
      (letters_inv_of_moved t.word _ (hlet_cycAt hp ha)) (fun j => ?_) (fun q hq => ?_) (fun q x x' hq hx hx' => ?_)
    · rw [hall, hall]
    · -- the positions that are not selected are fixed
      have hq' : q.val ≠ p₁ ∧ q.val ≠ p₂ ∧ q.val ≠ p₃ := by
        simp only [selFin, hs, selOf, ite_eq_left q.isLt, decide_eq_false_iff_not, List.mem_cons,
          List.not_mem_nil, or_false] at hq
        omega
      exact Fin.ext (by rw [cycAt_val]; simp [hq'.1, hq'.2.1, hq'.2.2])
    · -- the selected positions correspond to the three wires
      have hr := selRoute_three t.word hp
      have hq' : q.val = p₁ ∨ q.val = p₂ ∨ q.val = p₃ := by
        simp only [selFin, hs, selOf, ite_eq_left q.isLt, decide_eq_true_eq, List.mem_cons, List.not_mem_nil,
          or_false] at hq
        exact hq
      apply Fin.ext
      rw [cycPerm_val _ hlen, cyc3_val]
      have hxv : x.val < 3 := hlen ▸ x.isLt
      have hv := cycAt_val (o := o) hp q
      rcases hq' with e | e | e
      · have hgq : (cycAt t.word.length p₁ p₂ p₃ o hp q).val = if o = 0 then p₂ else p₃ := by
          rw [hv, e]
          simp
        rw [e, hr.1] at hx
        rw [hgq] at hx'
        by_cases ho : o = 0
        · rw [ite_eq_left ho, hr.2.1] at hx'
          simp [hx, hx', ho]
        · rw [ite_eq_right ho, hr.2.2] at hx'
          simp [hx, hx', ho]
      · have hgq : (cycAt t.word.length p₁ p₂ p₃ o hp q).val = if o = 0 then p₃ else p₁ := by
          rw [hv, e]
          simp [show p₂ ≠ p₁ by omega]
        rw [e, hr.2.1] at hx
        rw [hgq] at hx'
        by_cases ho : o = 0
        · rw [ite_eq_left ho, hr.2.2] at hx'
          simp [hx, hx', ho]
        · rw [ite_eq_right ho, hr.1] at hx'
          simp [hx, hx', ho]
      · have hgq : (cycAt t.word.length p₁ p₂ p₃ o hp q).val = if o = 0 then p₁ else p₂ := by
          rw [hv, e]
          simp [show p₃ ≠ p₁ by omega, show p₃ ≠ p₂ by omega]
        rw [e, hr.2.2] at hx
        rw [hgq] at hx'
        by_cases ho : o = 0
        · rw [ite_eq_left ho, hr.1] at hx'
          simp [hx, hx', ho]
        · rw [ite_eq_right ho, hr.2.1] at hx'
          simp [hx, hx', ho]
  · -- the carried state is the lifted state
    refine eq_of_heq (HEq.trans ?_ (heq_ocast _ _ _).symm)
    exact heq_ocomp rfl (by rw [hWs]) (by rw [List.append_nil]) hlift.symm
      ((heq_of_eq hy1).trans (PhaseComp.cycYAt_heq hWs.symm o))

/-- **The first key of a node is the Gram key** `1`. -/
theorem keysAt_get_zero (t : ITree V.pieces) (h : 0 < (N.keysAt t).length) :
    (N.keysAt t).get ⟨0, h⟩ = 1 := rfl

/-- **The test codes of a node index keys of the node.** -/
theorem testCodesOf_lt_keysAt (t : ITree V.pieces) (cs : List ℕ) {q : ℕ}
    (hq : q ∈ V.testCodesOf (t.word.map Fin.val) cs) : q < (N.keysAt t).length := by
  obtain ⟨p₁, p₂, p₃, o, a, ho, ha, h1, h2, h3, -, -, -, rfl⟩ := (mem_testCodesOf _ _ _).mp hq
  simp only [List.length_map] at h3 ⊢
  have hin : InBox (V.testR t.word.length) [p₁, p₂, p₃, o, a] := ⟨by omega, by omega, by omega, ho, ha, trivial⟩
  have := boxIdx_lt _ _ hin
  rw [length_keysAt]
  unfold idxTest PhaseAction.codeCount
  omega

variable {Cl : Type}

/-- **Every class three-cycle state at the member is the key of a test** (`hW1`): when the transport along the word
of the node is defined at `i`, the word is read at `i` and the pieces read at a member are read at the members reached
from it. -/
theorem keysAt_tests_complete (hA : A.Laws) (t : ITree V.pieces) (hlw : C.LiveWord t.word)
    (cls : Fin t.word.length → Cl)
    (code : Cl → ℕ) (hcls : ∀ x y, cls x = cls y → t.word.get x = t.word.get y) (g : Perm (Fin t.word.length))
    (hg : g ∈ classThreeCycles cls) (S : C.NMor [] t.word)
    (hS : S.ω = opCoords t.word (V.permOp t.word g)) :
    ∃ q ∈ V.testCodesOf (t.word.map Fin.val) (classCodes cls code),
      atUnit (R.regAlgebra laws) (N.nrep t.word S.1) = (N.keysAt t).getD q 0 := by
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
  · rw [keysAt_getD_test t p₁ p₂ p₃ o a hin]
    obtain ⟨S₀, hS₀ω, hS₀⟩ := testState_nLift hA t o hp hlet hlw
    obtain rfl : S = S₀ := PhaseComp.NMor.ω_injective (hS.trans hS₀ω.symm)
    rw [testCode_of_live (hlw a (List.mem_of_getElem? (hlet p₁ (by simp))))]
    unfold testCode₀
    rw [ite_eq_left ⟨hp, hlet⟩, hS₀]

/-- **Every test is the key of a class three-cycle state at the member** (`hW2`): when the transport along the word of
the node is defined at `i`, the word is read at `i` and the pieces read at a member are read at the members reached
from it. -/
theorem keysAt_tests_sound (hA : A.Laws) (t : ITree V.pieces) (hlw : C.LiveWord t.word) (cls : Fin t.word.length → Cl)
    (code : Cl → ℕ) (hcode : Function.Injective code) (hcls : ∀ x y, cls x = cls y → t.word.get x = t.word.get y)
    (q : ℕ) (hq : q ∈ V.testCodesOf (t.word.map Fin.val) (classCodes cls code)) :
    ∃ g ∈ classThreeCycles cls, ∃ S : C.NMor [] t.word,
      S.ω = opCoords t.word (V.permOp t.word g) ∧
        atUnit (R.regAlgebra laws) (N.nrep t.word S.1) = (N.keysAt t).getD q 0 := by
  obtain ⟨p₁, p₂, p₃, o, a, ho, ha, h1, h2, h3, c1, c2, w1, rfl⟩ := (mem_testCodesOf _ _ _).mp hq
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
  obtain ⟨S₀, hS₀ω, hS₀⟩ := testState_nLift hA t o hp hlet hlw
  refine ⟨cycAt t.word.length p₁ p₂ p₃ o hp, ⟨isThreeCycle_cycAt hp, fun j hj => ?_⟩, S₀, hS₀ω, ?_⟩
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
  · rw [keysAt_getD_test t p₁ p₂ p₃ o ⟨a, ha⟩ ⟨by omega, by omega, by omega, ho, ha, trivial⟩,
      testCode_of_live (hlw ⟨a, ha⟩ (List.mem_of_getElem? (hlet p₁ (by simp))))]
    unfold testCode₀
    rw [ite_eq_left ⟨hp, hlet⟩, hS₀]

end NeutralWire

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
