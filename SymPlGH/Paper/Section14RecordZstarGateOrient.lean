module

public import SymPlGH.Paper.Section14RecordPlusEntryValuesLifts
public import SymPlGH.Paper.Section14RecordPlusRunsEntranceStrands
public import SymPlGH.Paper.Section14RecordPlusEntryFlowLetters

/-!
# Orienting the letters of a compressed expression (Section 14.10, Lemma 14.46; Lemma 14.37)

A relation `D` with at most one predecessor at every point, orienting every step of a symmetric relation, has the
descendants of a point without predecessor closed under the steps (`reach_of_steps`), and two points without
predecessor reaching one point are equal (`eq_of_reach_roots`).

The letters of a compressed expression typed by letters are oriented by the orientation bit of their letters (`ob`):
a band goes from the target of the first arm to the source of the second when its letter is forward, backwards when it
is dual. A **parent function** (`ParentOK`) gives a letter its predecessor along a band: at the source of the
expression a forward letter has the outside neighbour `S k`, at its target a dual letter the outside neighbour `T k`;
on the two ends of every band one end is the parent of the other; and at a dual input or a forward output of a local
tensor, a crossing, a reader or a selection there is none. Every expression typed by letters has a parent function for
all outside neighbours (`exists_parentOK`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Roots of an orientation -/

section Roots

variable {V : Type} (D : V → V → Prop)

/-- **Two points without predecessor reaching one point are equal** when every point has at most one predecessor. -/
theorem eq_of_reach_roots (huniq : ∀ a b x, D a x → D b x → a = b) {e e' x : V} (he : ∀ z, ¬ D z e)
    (he' : ∀ z, ¬ D z e') (h : Relation.ReflTransGen D e x) (h' : Relation.ReflTransGen D e' x) : e = e' := by
  revert h
  induction h' with
  | refl =>
      intro h
      rcases Relation.ReflTransGen.cases_tail h with rfl | ⟨z, -, hz⟩
      · rfl
      · exact absurd hz (he' z)
  | tail _ hbc ih =>
      intro h
      rcases Relation.ReflTransGen.cases_tail h with rfl | ⟨z, hz, hzc⟩
      · exact absurd hbc (he _)
      · rw [huniq _ _ _ hzc hbc] at hz
        exact ih hz

/-- **The descendants of a point without predecessor are closed under the steps** that the relation orients, when
every point has at most one predecessor. -/
theorem reach_of_step (Stp : V → V → Prop) (hstep : ∀ p q, Stp p q → p = q ∨ D p q ∨ D q p)
    (huniq : ∀ a b x, D a x → D b x → a = b) {e p q : V} (he : ∀ z, ¬ D z e) (h : Relation.ReflTransGen D e p)
    (hs : Stp p q ∨ Stp q p) : Relation.ReflTransGen D e q := by
  have hpq : p = q ∨ D p q ∨ D q p := by
    rcases hs with hs | hs
    · exact hstep p q hs
    · rcases hstep q p hs with e' | e' | e'
      · exact Or.inl e'.symm
      · exact Or.inr (Or.inr e')
      · exact Or.inr (Or.inl e')
  rcases hpq with rfl | hd | hd
  · exact h
  · exact h.tail hd
  · rcases Relation.ReflTransGen.cases_tail h with rfl | ⟨z, hz, hzp⟩
    · exact absurd hd (he q)
    · rw [huniq _ _ _ hd hzp]
      exact hz

/-- **The descendants of a point without predecessor are closed under chains of steps.** -/
theorem reach_of_steps (Stp : V → V → Prop) (hstep : ∀ p q, Stp p q → p = q ∨ D p q ∨ D q p)
    (huniq : ∀ a b x, D a x → D b x → a = b) {e p q : V} (he : ∀ z, ¬ D z e) (h : Relation.ReflTransGen D e p)
    (hs : Relation.ReflTransGen (fun a b => Stp a b ∨ Stp b a) p q) : Relation.ReflTransGen D e q := by
  induction hs with
  | refl => exact h
  | tail _ hbc ih => exact reach_of_step D Stp hstep huniq he ih hbc

end Roots

/-! ## The parent function of a compressed expression -/

section Parent

variable {L : ExactFieldPresentation} {R : RecordDatum L} (X : CompressedExpansion R.signature) (ws : WordProgram)
  (ob : Fin R.letters → Bool)

/-- The letter at the place `k` of the source of an expression whose first leaf is `o`. -/
def srcV (c : CExpr R.signature) (o k : ℕ) : ℕ × ℕ := ((runSrc ws c o).getD k letDflt).1

/-- The letter at the place `k` of the target of an expression whose first leaf is `o`. -/
def tgtV (c : CExpr R.signature) (o k : ℕ) : ℕ × ℕ := ((runTgt ws c o).getD k letDflt).1

/-- The letter at the place `k` of the input has the orientation bit `b`. -/
def BitIn (b : Bool) (c : CExpr R.signature) (k : ℕ) : Prop := ∃ a, (inLettersC X ws c)[k]? = some a ∧ ob a = b

/-- The letter at the place `k` of the output has the orientation bit `b`. -/
def BitOut (b : Bool) (c : CExpr R.signature) (k : ℕ) : Prop := ∃ a, (outLettersC X ws c)[k]? = some a ∧ ob a = b

/-- A leaf with its own letters at its source and its target: a local tensor, a reader, a selection or a crossing. -/
def isAtomL : CExpr R.signature → Bool
  | .occ _ => true
  | .read _ => true
  | .select _ => true
  | .table _ _ _ => true
  | _ => false

/-- **A parent function** of an expression whose first leaf is `o`, with the outside neighbours `S` at its source and
`T` at its target: a forward letter of the source has the parent `S k`, a dual letter of the target the parent `T k`;
of the two ends of every band one is the parent of the other; and a dual input or a forward output of a local tensor,
a crossing, a reader or a selection has no parent. -/
def ParentOK (c : CExpr R.signature) (o : ℕ) (S T : ℕ → ℕ × ℕ) (P : ℕ × ℕ → Option (ℕ × ℕ)) : Prop :=
  (∀ k, BitIn X ws ob false c k → P (srcV ws c o k) = some (S k)) ∧
  (∀ k, BitOut X ws ob true c k → P (tgtV ws c o k) = some (T k)) ∧
  (∀ (i : ℕ) (Tl Sr : List (ℕ × ℕ)) (k : ℕ) (x y : ℕ × ℕ), (compPairs ws c o)[i]? = some (Tl, Sr) → Tl[k]? = some x → Sr[k]? = some y →
    P x = some y ∨ P y = some x) ∧
  (∀ p d, (p, d) ∈ leavesFrom c o → isAtomL d = true →
    (∀ k, BitIn X ws ob true d k → P (srcV ws d p k) = none) ∧
    (∀ k, BitOut X ws ob false d k → P (tgtV ws d p k) = none))

theorem compPairs_range_orient : ∀ (c : CExpr R.signature) (o i : ℕ) (Tl Sr : List (ℕ × ℕ)),
    (compPairs ws c o)[i]? = some (Tl, Sr) →
      (∀ x ∈ Tl, o ≤ x.1 ∧ x.1 < o + leafCount c) ∧ (∀ x ∈ Sr, o ≤ x.1 ∧ x.1 < o + leafCount c)
  | .comp f g, o, i, Tl, Sr, h => by
      simp only [compPairs] at h
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨fun x hx => ?_, fun x hx => ?_⟩
          · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
            have := runTgt_range ws f o y hy
            simp only [leafCount]; omega
          · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
            have := runSrc_range ws g _ y hy
            simp only [leafCount]; omega
      | succ i =>
          rw [List.getElem?_cons_succ] at h
          by_cases hil : i < (compPairs ws f o).length
          · rw [List.getElem?_append_left hil] at h
            obtain ⟨h1, h2⟩ := compPairs_range_orient f o _ Tl Sr h
            exact ⟨fun x hx => by have := h1 x hx; simp only [leafCount]; omega,
              fun x hx => by have := h2 x hx; simp only [leafCount]; omega⟩
          · rw [List.getElem?_append_right (by omega)] at h
            obtain ⟨h1, h2⟩ := compPairs_range_orient g _ _ Tl Sr h
            exact ⟨fun x hx => by have := h1 x hx; simp only [leafCount]; omega,
              fun x hx => by have := h2 x hx; simp only [leafCount]; omega⟩
  | .tensor f g, o, i, Tl, Sr, h => by
      simp only [compPairs] at h
      by_cases hil : i < (compPairs ws f o).length
      · rw [List.getElem?_append_left hil] at h
        obtain ⟨h1, h2⟩ := compPairs_range_orient f o _ Tl Sr h
        exact ⟨fun x hx => by have := h1 x hx; simp only [leafCount]; omega,
          fun x hx => by have := h2 x hx; simp only [leafCount]; omega⟩
      · rw [List.getElem?_append_right (by omega)] at h
        obtain ⟨h1, h2⟩ := compPairs_range_orient g _ _ Tl Sr h
        exact ⟨fun x hx => by have := h1 x hx; simp only [leafCount]; omega,
          fun x hx => by have := h2 x hx; simp only [leafCount]; omega⟩
  | .occ _, _, _, _, _, h | .read _, _, _, _, _, h | .select _, _, _, _, _, h | .identity _, _, _, _, _, h
  | .cup _, _, _, _, _, h | .cap _, _, _, _, _, h | .table _ _ _, _, _, _, _, h => by
      simp [compPairs] at h

variable {X ws ob}

theorem length_srcV_lt {c : CExpr R.signature} {o k : ℕ} {b : Bool} (h : BitIn X ws ob b c k) :
    k < (runSrc ws c o).length := by
  obtain ⟨a, ha, -⟩ := h
  rw [length_runSrc_inL (X := X)]
  exact (List.getElem?_eq_some_iff.mp ha).1

theorem length_tgtV_lt {c : CExpr R.signature} {o k : ℕ} {b : Bool} (h : BitOut X ws ob b c k) :
    k < (runTgt ws c o).length := by
  obtain ⟨a, ha, -⟩ := h
  rw [length_runTgt_outL (X := X)]
  exact (List.getElem?_eq_some_iff.mp ha).1

theorem srcV_range {c : CExpr R.signature} {o k : ℕ} (hk : k < (runSrc ws c o).length) :
    o ≤ (srcV ws c o k).1 ∧ (srcV ws c o k).1 < o + leafCount c := by
  unfold srcV
  rw [List.getD_eq_getElem _ _ hk]
  exact runSrc_range ws c o _ (List.getElem_mem hk)

theorem tgtV_range {c : CExpr R.signature} {o k : ℕ} (hk : k < (runTgt ws c o).length) :
    o ≤ (tgtV ws c o k).1 ∧ (tgtV ws c o k).1 < o + leafCount c := by
  unfold tgtV
  rw [List.getD_eq_getElem _ _ hk]
  exact runTgt_range ws c o _ (List.getElem_mem hk)

theorem srcV_atom {d : CExpr R.signature} (hd : isAtomL d = true) {o k : ℕ} (hk : k < (inLettersC X ws d).length) :
    srcV ws d o k = (o, k) := by
  cases d <;> simp [isAtomL] at hd <;> simp_all [srcV, runSrc, lettersAt, inLettersC]

theorem tgtV_atom {d : CExpr R.signature} (hd : isAtomL d = true) {o k : ℕ} (hk : k < (outLettersC X ws d).length) :
    tgtV ws d o k = (o, (inLettersC X ws d).length + k) := by
  cases d <;> simp [isAtomL] at hd <;> simp_all [tgtV, runTgt, lettersAt, inLettersC, outLettersC]

variable (X ws ob)

/-- The parent function of a local tensor, a crossing, a reader or a selection. -/
def atomParent (d : CExpr R.signature) (o : ℕ) (S T : ℕ → ℕ × ℕ) (x : ℕ × ℕ) : Option (ℕ × ℕ) :=
  if x.1 = o then
    match (inLettersC X ws d)[x.2]? with
    | some a => if ob a = false then some (S x.2) else none
    | none =>
        match (outLettersC X ws d)[x.2 - (inLettersC X ws d).length]? with
        | some a => if ob a = true then some (T (x.2 - (inLettersC X ws d).length)) else none
        | none => none
  else none

variable {X ws ob}

theorem parentOK_atom {d : CExpr R.signature} (hd : isAtomL d = true) (o : ℕ) (S T : ℕ → ℕ × ℕ) :
    ParentOK X ws ob d o S T (atomParent X ws ob d o S T) := by
  have hl : leavesFrom d o = [(o, d)] := by cases d <;> simp_all [isAtomL, leavesFrom]
  have hp : compPairs ws d o = [] := by cases d <;> simp_all [isAtomL, compPairs]
  refine ⟨fun k ⟨a, ha, hb⟩ => ?_, fun k ⟨a, ha, hb⟩ => ?_, fun i Tl Sr k x y h => by simp [hp] at h,
    fun p d' hm _ => ?_⟩
  · rw [srcV_atom hd (List.getElem?_eq_some_iff.mp ha).1]
    simp [atomParent, ha, hb]
  · rw [tgtV_atom hd (List.getElem?_eq_some_iff.mp ha).1]
    have hn : (inLettersC X ws d)[(inLettersC X ws d).length + k]? = none := by simp
    simp [atomParent, hn, ha, hb]
  · rw [hl, List.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    refine ⟨fun k ⟨a, ha, hb⟩ => ?_, fun k ⟨a, ha, hb⟩ => ?_⟩
    · rw [srcV_atom hd (List.getElem?_eq_some_iff.mp ha).1]
      simp [atomParent, ha, hb]
    · rw [tgtV_atom hd (List.getElem?_eq_some_iff.mp ha).1]
      have hn : (inLettersC X ws d')[(inLettersC X ws d').length + k]? = none := by simp
      simp [atomParent, hn, ha, hb]

variable (X ws ob)

/-- The parent function of an identity. -/
def idParent (q : ℕ × Bool) (o : ℕ) (S T : ℕ → ℕ × ℕ) (x : ℕ × ℕ) : Option (ℕ × ℕ) :=
  if x.1 = o then
    match ((portWordAt ws q).map X.letterOf)[x.2]? with
    | some a => if ob a = true then some (T x.2) else some (S x.2)
    | none => none
  else none

/-- The parent function of a cup: the dual one of the two places of a letter of its target. -/
def cupParent (q : ℕ × Bool) (o : ℕ) (T : ℕ → ℕ × ℕ) (x : ℕ × ℕ) : Option (ℕ × ℕ) :=
  if x.1 = o ∧ x.2 < (portWordAt ws q).length then
    if ((portWordAt ws q).getD x.2 (0, false)).2 = true then some (T x.2)
    else some (T ((portWordAt ws q).length + (portWordAt ws q).length - 1 - x.2))
  else none

/-- The parent function of a cap: the forward one of the two places of a letter of its source. -/
def capParent (q : ℕ × Bool) (o : ℕ) (S : ℕ → ℕ × ℕ) (x : ℕ × ℕ) : Option (ℕ × ℕ) :=
  if x.1 = o ∧ x.2 < (portWordAt ws q).length then
    if ((portWordAt ws q).getD x.2 (0, false)).2 = true then some (S ((portWordAt ws q).length - 1 - x.2))
    else some (S ((portWordAt ws q).length + x.2))
  else none

variable {X ws ob}

theorem parentOK_identity (q : ℕ × Bool) (o : ℕ) (S T : ℕ → ℕ × ℕ) :
    ParentOK X ws ob (.identity q) o S T (idParent X ws ob q o S T) := by
  refine ⟨fun k ⟨a, ha, hb⟩ => ?_, fun k ⟨a, ha, hb⟩ => ?_, fun i Tl Sr k x y h => by simp [compPairs] at h,
    fun p d' hm hat => ?_⟩
  · simp only [inLettersC] at ha
    have hk := (List.getElem?_eq_some_iff.mp ha).1
    rw [List.length_map] at hk
    have hs : srcV ws (CExpr.identity (S := R.signature) q) o k = (o, k) := by simp [srcV, runSrc, lettersAt, hk]
    rw [hs]
    simp [idParent, ha, hb]
  · simp only [outLettersC] at ha
    have hk := (List.getElem?_eq_some_iff.mp ha).1
    rw [List.length_map] at hk
    have hs : tgtV ws (CExpr.identity (S := R.signature) q) o k = (o, k) := by simp [tgtV, runTgt, lettersAt, hk]
    rw [hs]
    simp [idParent, ha, hb]
  · simp only [leavesFrom, List.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    simp [isAtomL] at hat

theorem dualWord_getElem?' (w : Word) {i : ℕ} (hi : i < w.length) :
    (WordNode.dualWord w)[i]? = some (w[w.length - 1 - i].1, !w[w.length - 1 - i].2) := by
  simp only [WordNode.dualWord, List.getElem?_map]
  rw [List.getElem?_reverse hi, List.getElem?_eq_getElem (by omega)]
  rfl

theorem tgtV_cup_lt (q : ℕ × Bool) {o k : ℕ} (hk : k < (portWordAt ws q).length) :
    tgtV ws (CExpr.cup (S := R.signature) q) o k = (o, k) := by
  unfold tgtV runTgt
  rw [List.getD_eq_getElem _ _ (by simp [lettersAt]; omega), List.getElem_append_left (by simp [lettersAt]; omega)]
  simp [lettersAt]

theorem tgtV_cup_ge (q : ℕ × Bool) {o k : ℕ} (hk : (portWordAt ws q).length ≤ k)
    (hk' : k < (portWordAt ws q).length + (portWordAt ws q).length) :
    tgtV ws (CExpr.cup (S := R.signature) q) o k =
      (o, (portWordAt ws q).length + (portWordAt ws q).length - 1 - k) := by
  unfold tgtV runTgt
  rw [List.getD_eq_getElem _ _ (by simp [lettersAt]; omega), List.getElem_append_right (by simp [lettersAt]; omega)]
  simp only [lettersAt, List.length_map, List.length_range, List.getElem_reverse, List.getElem_map, List.getElem_range]
  congr 1
  omega

theorem srcV_cap_lt (q : ℕ × Bool) {o k : ℕ} (hk : k < (portWordAt ws q).length) :
    srcV ws (CExpr.cap (S := R.signature) q) o k = (o, (portWordAt ws q).length - 1 - k) := by
  unfold srcV runSrc
  rw [List.getD_eq_getElem _ _ (by simp [lettersAt]; omega), List.getElem_append_left (by simp [lettersAt]; omega)]
  simp only [lettersAt, List.length_map, List.length_range, List.getElem_reverse, List.getElem_map, List.getElem_range]

theorem srcV_cap_ge (q : ℕ × Bool) {o k : ℕ} (hk : (portWordAt ws q).length ≤ k)
    (hk' : k < (portWordAt ws q).length + (portWordAt ws q).length) :
    srcV ws (CExpr.cap (S := R.signature) q) o k = (o, k - (portWordAt ws q).length) := by
  unfold srcV runSrc
  rw [List.getD_eq_getElem _ _ (by simp [lettersAt]; omega), List.getElem_append_right (by simp [lettersAt]; omega)]
  simp [lettersAt]

theorem parentOK_cup (hob : ∀ a, ob (X.letterOf a) = a.2) (q : ℕ × Bool) (o : ℕ) (S T : ℕ → ℕ × ℕ) :
    ParentOK X ws ob (.cup q) o S T (cupParent ws q o T) := by
  refine ⟨fun k ⟨a, ha, hb⟩ => by simp [inLettersC] at ha, fun k ⟨a, ha, hb⟩ => ?_,
    fun i Tl Sr k x y h => by simp [compPairs] at h, fun p d' hm hat => ?_⟩
  · simp only [outLettersC, List.getElem?_map, Option.map_eq_some_iff] at ha
    obtain ⟨b, hbk, rfl⟩ := ha
    rw [hob] at hb
    have hk := (List.getElem?_eq_some_iff.mp hbk).1
    simp only [List.length_append, length_dualWord] at hk
    by_cases hkn : k < (portWordAt ws q).length
    · rw [tgtV_cup_lt q hkn]
      rw [List.getElem?_append_left hkn] at hbk
      have : (portWordAt ws q).getD k (0, false) = b := by rw [List.getD_eq_getElem?_getD, hbk]; rfl
      have hg : ((portWordAt ws q).getD k (0, false)).2 = true := by rw [this]; exact hb
      unfold cupParent
      rw [if_pos ⟨rfl, hkn⟩, if_pos hg]
    · rw [tgtV_cup_ge q (by omega) hk]
      rw [List.getElem?_append_right (by omega)] at hbk
      have hi : k - (portWordAt ws q).length < (portWordAt ws q).length := by omega
      rw [dualWord_getElem?' _ hi] at hbk
      have e := Option.some.inj hbk
      have hb' : ((portWordAt ws q)[(portWordAt ws q).length - 1 - (k - (portWordAt ws q).length)]).2 = false := by
        rw [← e] at hb; simpa using hb
      have hm : (portWordAt ws q).length + (portWordAt ws q).length - 1 - k <
          (portWordAt ws q).length := by omega
      have hidx : (portWordAt ws q).length + (portWordAt ws q).length - 1 - k =
          (portWordAt ws q).length - 1 - (k - (portWordAt ws q).length) := by omega
      have hg : ((portWordAt ws q).getD ((portWordAt ws q).length + (portWordAt ws q).length - 1 - k) (0, false)).2
          = false := by
        rw [List.getD_eq_getElem _ _ hm]; simp only [hidx]; exact hb'
      have hkk : (portWordAt ws q).length + (portWordAt ws q).length - 1 -
          ((portWordAt ws q).length + (portWordAt ws q).length - 1 - k) = k := by omega
      unfold cupParent
      rw [if_pos ⟨rfl, hm⟩, if_neg (by rw [hg]; decide), hkk]
  · simp only [leavesFrom, List.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    simp [isAtomL] at hat

theorem parentOK_cap (hob : ∀ a, ob (X.letterOf a) = a.2) (q : ℕ × Bool) (o : ℕ) (S T : ℕ → ℕ × ℕ) :
    ParentOK X ws ob (.cap q) o S T (capParent ws q o S) := by
  refine ⟨fun k ⟨a, ha, hb⟩ => ?_, fun k ⟨a, ha, hb⟩ => by simp [outLettersC] at ha,
    fun i Tl Sr k x y h => by simp [compPairs] at h, fun p d' hm hat => ?_⟩
  · simp only [inLettersC, List.getElem?_map, Option.map_eq_some_iff] at ha
    obtain ⟨b, hbk, rfl⟩ := ha
    rw [hob] at hb
    have hk := (List.getElem?_eq_some_iff.mp hbk).1
    simp only [List.length_append, length_dualWord] at hk
    by_cases hkn : k < (portWordAt ws q).length
    · rw [srcV_cap_lt q hkn]
      rw [List.getElem?_append_left (by rw [length_dualWord]; exact hkn), dualWord_getElem?' _ hkn] at hbk
      have e := Option.some.inj hbk
      have hb' : ((portWordAt ws q)[(portWordAt ws q).length - 1 - k]).2 = true := by
        rw [← e] at hb; simpa using hb
      have hm : (portWordAt ws q).length - 1 - k < (portWordAt ws q).length := by omega
      have hg : ((portWordAt ws q).getD ((portWordAt ws q).length - 1 - k) (0, false)).2 = true := by
        rw [List.getD_eq_getElem _ _ hm]; exact hb'
      have hkk : (portWordAt ws q).length - 1 - ((portWordAt ws q).length - 1 - k) = k := by omega
      unfold capParent
      rw [if_pos ⟨rfl, hm⟩, if_pos hg, hkk]
    · rw [srcV_cap_ge q (by omega) hk]
      rw [List.getElem?_append_right (by rw [length_dualWord]; omega), length_dualWord] at hbk
      have hm : k - (portWordAt ws q).length < (portWordAt ws q).length := by omega
      have hg : ((portWordAt ws q).getD (k - (portWordAt ws q).length) (0, false)) = b := by
        rw [List.getD_eq_getElem?_getD, hbk]; rfl
      have hkk : (portWordAt ws q).length + (k - (portWordAt ws q).length) = k := by omega
      unfold capParent
      rw [if_pos ⟨rfl, hm⟩, if_neg (by rw [hg, hb]; decide), hkk]
  · simp only [leavesFrom, List.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    simp [isAtomL] at hat

theorem leaf_atom_fst {c : CExpr R.signature} {o p : ℕ} {d : CExpr R.signature} (hm : (p, d) ∈ leavesFrom c o)
    (hat : isAtomL d = true) {b : Bool} :
    (∀ k, BitIn X ws ob b d k → (srcV ws d p k).1 = p ∧ o ≤ p ∧ p < o + leafCount c) ∧
    (∀ k, BitOut X ws ob b d k → (tgtV ws d p k).1 = p ∧ o ≤ p ∧ p < o + leafCount c) := by
  have hr := leavesFrom_range c o (p, d) hm
  refine ⟨fun k hk => ⟨?_, hr⟩, fun k hk => ⟨?_, hr⟩⟩
  · obtain ⟨a, ha, -⟩ := hk
    rw [srcV_atom hat (List.getElem?_eq_some_iff.mp ha).1]
  · obtain ⟨a, ha, -⟩ := hk
    rw [tgtV_atom hat (List.getElem?_eq_some_iff.mp ha).1]

theorem fst_getD_append_left {l l' : List ((ℕ × ℕ) × Bool)} {k : ℕ} (hk : k < l.length) :
    ((l ++ l').getD k letDflt).1 = (l.getD k letDflt).1 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

theorem fst_getD_append_right {l l' : List ((ℕ × ℕ) × Bool)} {k : ℕ} (hk : l.length ≤ k) :
    ((l ++ l').getD k letDflt).1 = (l'.getD (k - l.length) letDflt).1 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right hk]

/-- **Every expression typed by letters has a parent function** for all outside neighbours. -/
theorem exists_parentOK (hob : ∀ a, ob (X.letterOf a) = a.2) :
    ∀ (c : CExpr R.signature) (o : ℕ) (S T : ℕ → ℕ × ℕ), LetTyped X ws c → ∃ P, ParentOK X ws ob c o S T P
  | .comp f g, o, S, T, h => by
      obtain ⟨Pf, hf1, hf2, hf3, hf4⟩ := exists_parentOK hob f o S (fun k => srcV ws g (o + leafCount f) k) h.1
      obtain ⟨Pg, hg1, hg2, hg3, hg4⟩ := exists_parentOK hob g (o + leafCount f) (fun k => tgtV ws f o k) T h.2.1
      refine ⟨fun x => if x.1 < o + leafCount f then Pf x else Pg x, fun k hk => ?_, fun k hk => ?_,
        fun i Tl Sr k x y hi hx hy => ?_, fun p d hm hat => ?_⟩
      · have hk' : BitIn X ws ob false f k := hk
        have hr := srcV_range (length_srcV_lt (o := o) hk')
        show (if (srcV ws f o k).1 < o + leafCount f then Pf (srcV ws f o k) else Pg (srcV ws f o k)) = _
        rw [if_pos hr.2]
        exact hf1 k hk'
      · have hk' : BitOut X ws ob true g k := hk
        have hr := tgtV_range (length_tgtV_lt (o := o + leafCount f) hk')
        show (if (tgtV ws g (o + leafCount f) k).1 < o + leafCount f then Pf (tgtV ws g (o + leafCount f) k)
          else Pg (tgtV ws g (o + leafCount f) k)) = _
        rw [if_neg (by omega)]
        exact hg2 k hk'
      · simp only [compPairs] at hi
        cases i with
        | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hi
            obtain ⟨rfl, rfl⟩ := hi
            rw [List.getElem?_map] at hx hy
            obtain ⟨px, hpx, rfl⟩ := Option.map_eq_some_iff.mp hx
            obtain ⟨py, hpy, rfl⟩ := Option.map_eq_some_iff.mp hy
            have hkx := (List.getElem?_eq_some_iff.mp hpx).1
            have hky := (List.getElem?_eq_some_iff.mp hpy).1
            have hxv : px.1 = tgtV ws f o k := by unfold tgtV; rw [List.getD_eq_getElem?_getD, hpx]; rfl
            have hyv : py.1 = srcV ws g (o + leafCount f) k := by
              unfold srcV; rw [List.getD_eq_getElem?_getD, hpy]; rfl
            have hrx := tgtV_range (o := o) hkx
            have hry := srcV_range (o := o + leafCount f) hky
            rw [hxv, hyv]
            have hko : k < (outLettersC X ws f).length := by rw [← length_runTgt_outL (X := X) f o]; exact hkx
            obtain ⟨a, ha⟩ : ∃ a, (outLettersC X ws f)[k]? = some a := ⟨_, List.getElem?_eq_getElem hko⟩
            cases hb : ob a
            · right
              show (if (srcV ws g (o + leafCount f) k).1 < o + leafCount f then _ else _) = _
              rw [if_neg (by omega)]
              exact hg1 k ⟨a, by rw [← h.2.2]; exact ha, hb⟩
            · left
              show (if (tgtV ws f o k).1 < o + leafCount f then _ else _) = _
              rw [if_pos hrx.2]
              exact hf2 k ⟨a, ha, hb⟩
        | succ i =>
            rw [List.getElem?_cons_succ] at hi
            by_cases hil : i < (compPairs ws f o).length
            · rw [List.getElem?_append_left hil] at hi
              obtain ⟨h1, h2⟩ := compPairs_range_orient ws f o _ Tl Sr hi
              have rx := h1 x (List.mem_of_getElem? hx)
              have ry := h2 y (List.mem_of_getElem? hy)
              show (if x.1 < o + leafCount f then Pf x else Pg x) = _ ∨ (if y.1 < o + leafCount f then Pf y else Pg y) = _
              rw [if_pos rx.2, if_pos ry.2]
              exact hf3 _ Tl Sr k x y hi hx hy
            · rw [List.getElem?_append_right (by omega)] at hi
              obtain ⟨h1, h2⟩ := compPairs_range_orient ws g _ _ Tl Sr hi
              have rx := h1 x (List.mem_of_getElem? hx)
              have ry := h2 y (List.mem_of_getElem? hy)
              show (if x.1 < o + leafCount f then Pf x else Pg x) = _ ∨ (if y.1 < o + leafCount f then Pf y else Pg y) = _
              rw [if_neg (by omega), if_neg (by omega)]
              exact hg3 _ Tl Sr k x y hi hx hy
      · simp only [leavesFrom, List.mem_append] at hm
        rcases hm with hm | hm
        · obtain ⟨h1, h2⟩ := hf4 p d hm hat
          refine ⟨fun k hk => ?_, fun k hk => ?_⟩
          · obtain ⟨e, -, hp⟩ := (leaf_atom_fst (o := o) hm hat).1 k hk
            show (if (srcV ws d p k).1 < o + leafCount f then _ else _) = _
            rw [if_pos (by omega)]; exact h1 k hk
          · obtain ⟨e, -, hp⟩ := (leaf_atom_fst (o := o) hm hat).2 k hk
            show (if (tgtV ws d p k).1 < o + leafCount f then _ else _) = _
            rw [if_pos (by omega)]; exact h2 k hk
        · obtain ⟨h1, h2⟩ := hg4 p d hm hat
          refine ⟨fun k hk => ?_, fun k hk => ?_⟩
          · obtain ⟨e, hp, -⟩ := (leaf_atom_fst hm hat).1 k hk
            show (if (srcV ws d p k).1 < o + leafCount f then _ else _) = _
            rw [if_neg (by omega)]; exact h1 k hk
          · obtain ⟨e, hp, -⟩ := (leaf_atom_fst hm hat).2 k hk
            show (if (tgtV ws d p k).1 < o + leafCount f then _ else _) = _
            rw [if_neg (by omega)]; exact h2 k hk
  | .tensor f g, o, S, T, h => by
      obtain ⟨Pf, hf1, hf2, hf3, hf4⟩ := exists_parentOK hob f o S T h.1
      obtain ⟨Pg, hg1, hg2, hg3, hg4⟩ := exists_parentOK hob g (o + leafCount f)
        (fun k => S (k + (inLettersC X ws f).length)) (fun k => T (k + (outLettersC X ws f).length)) h.2
      have hsf : (runSrc ws f o).length = (inLettersC X ws f).length := length_runSrc_inL (X := X) f o
      have htf : (runTgt ws f o).length = (outLettersC X ws f).length := length_runTgt_outL (X := X) f o
      refine ⟨fun x => if x.1 < o + leafCount f then Pf x else Pg x, fun k ⟨a, ha, hb⟩ => ?_,
        fun k ⟨a, ha, hb⟩ => ?_, fun i Tl Sr k x y hi hx hy => ?_, fun p d hm hat => ?_⟩
      · simp only [inLettersC] at ha
        by_cases hkf : k < (inLettersC X ws f).length
        · rw [List.getElem?_append_left hkf] at ha
          have hk' : BitIn X ws ob false f k := ⟨a, ha, hb⟩
          have hr := srcV_range (length_srcV_lt (o := o) hk')
          have e : srcV ws (.tensor f g) o k = srcV ws f o k := by
            show ((runSrc ws f o ++ runSrc ws g (o + leafCount f)).getD k letDflt).1 = _
            exact fst_getD_append_left (by omega)
          rw [e]
          show (if (srcV ws f o k).1 < o + leafCount f then _ else _) = _
          rw [if_pos hr.2]; exact hf1 k hk'
        · rw [List.getElem?_append_right (by omega)] at ha
          have hk' : BitIn X ws ob false g (k - (inLettersC X ws f).length) := ⟨a, ha, hb⟩
          have hr := srcV_range (length_srcV_lt (o := o + leafCount f) hk')
          have e : srcV ws (.tensor f g) o k = srcV ws g (o + leafCount f) (k - (inLettersC X ws f).length) := by
            show ((runSrc ws f o ++ runSrc ws g (o + leafCount f)).getD k letDflt).1 = _
            rw [fst_getD_append_right (by omega), hsf]; rfl
          rw [e]
          show (if (srcV ws g (o + leafCount f) _).1 < o + leafCount f then _ else _) = _
          rw [if_neg (by omega), hg1 _ hk']
          show some (S (k - (inLettersC X ws f).length + (inLettersC X ws f).length)) = some (S k)
          rw [Nat.sub_add_cancel (by omega)]
      · simp only [outLettersC] at ha
        by_cases hkf : k < (outLettersC X ws f).length
        · rw [List.getElem?_append_left hkf] at ha
          have hk' : BitOut X ws ob true f k := ⟨a, ha, hb⟩
          have hr := tgtV_range (length_tgtV_lt (o := o) hk')
          have e : tgtV ws (.tensor f g) o k = tgtV ws f o k := by
            show ((runTgt ws f o ++ runTgt ws g (o + leafCount f)).getD k letDflt).1 = _
            exact fst_getD_append_left (by omega)
          rw [e]
          show (if (tgtV ws f o k).1 < o + leafCount f then _ else _) = _
          rw [if_pos hr.2]; exact hf2 k hk'
        · rw [List.getElem?_append_right (by omega)] at ha
          have hk' : BitOut X ws ob true g (k - (outLettersC X ws f).length) := ⟨a, ha, hb⟩
          have hr := tgtV_range (length_tgtV_lt (o := o + leafCount f) hk')
          have e : tgtV ws (.tensor f g) o k = tgtV ws g (o + leafCount f) (k - (outLettersC X ws f).length) := by
            show ((runTgt ws f o ++ runTgt ws g (o + leafCount f)).getD k letDflt).1 = _
            rw [fst_getD_append_right (by omega), htf]; rfl
          rw [e]
          show (if (tgtV ws g (o + leafCount f) _).1 < o + leafCount f then _ else _) = _
          rw [if_neg (by omega), hg2 _ hk']
          show some (T (k - (outLettersC X ws f).length + (outLettersC X ws f).length)) = some (T k)
          rw [Nat.sub_add_cancel (by omega)]
      · simp only [compPairs] at hi
        by_cases hil : i < (compPairs ws f o).length
        · rw [List.getElem?_append_left hil] at hi
          obtain ⟨h1, h2⟩ := compPairs_range_orient ws f o _ Tl Sr hi
          have rx := h1 x (List.mem_of_getElem? hx)
          have ry := h2 y (List.mem_of_getElem? hy)
          show (if x.1 < o + leafCount f then Pf x else Pg x) = _ ∨ (if y.1 < o + leafCount f then Pf y else Pg y) = _
          rw [if_pos rx.2, if_pos ry.2]
          exact hf3 _ Tl Sr k x y hi hx hy
        · rw [List.getElem?_append_right (by omega)] at hi
          obtain ⟨h1, h2⟩ := compPairs_range_orient ws g _ _ Tl Sr hi
          have rx := h1 x (List.mem_of_getElem? hx)
          have ry := h2 y (List.mem_of_getElem? hy)
          show (if x.1 < o + leafCount f then Pf x else Pg x) = _ ∨ (if y.1 < o + leafCount f then Pf y else Pg y) = _
          rw [if_neg (by omega), if_neg (by omega)]
          exact hg3 _ Tl Sr k x y hi hx hy
      · simp only [leavesFrom, List.mem_append] at hm
        rcases hm with hm | hm
        · obtain ⟨h1, h2⟩ := hf4 p d hm hat
          refine ⟨fun k hk => ?_, fun k hk => ?_⟩
          · obtain ⟨e, -, hp⟩ := (leaf_atom_fst (o := o) hm hat).1 k hk
            show (if (srcV ws d p k).1 < o + leafCount f then _ else _) = _
            rw [if_pos (by omega)]; exact h1 k hk
          · obtain ⟨e, -, hp⟩ := (leaf_atom_fst (o := o) hm hat).2 k hk
            show (if (tgtV ws d p k).1 < o + leafCount f then _ else _) = _
            rw [if_pos (by omega)]; exact h2 k hk
        · obtain ⟨h1, h2⟩ := hg4 p d hm hat
          refine ⟨fun k hk => ?_, fun k hk => ?_⟩
          · obtain ⟨e, hp, -⟩ := (leaf_atom_fst hm hat).1 k hk
            show (if (srcV ws d p k).1 < o + leafCount f then _ else _) = _
            rw [if_neg (by omega)]; exact h1 k hk
          · obtain ⟨e, hp, -⟩ := (leaf_atom_fst hm hat).2 k hk
            show (if (tgtV ws d p k).1 < o + leafCount f then _ else _) = _
            rw [if_neg (by omega)]; exact h2 k hk
  | .occ k, o, S, T, _ => ⟨_, parentOK_atom (d := .occ k) rfl o S T⟩
  | .read a, o, S, T, _ => ⟨_, parentOK_atom (d := .read a) rfl o S T⟩
  | .select ls, o, S, T, _ => ⟨_, parentOK_atom (d := .select ls) rfl o S T⟩
  | .table l s t, o, S, T, _ => ⟨_, parentOK_atom (d := .table l s t) rfl o S T⟩
  | .identity q, o, S, T, _ => ⟨_, parentOK_identity q o S T⟩
  | .cup q, o, S, T, _ => ⟨_, parentOK_cup hob q o S T⟩
  | .cap q, o, S, T, _ => ⟨_, parentOK_cap hob q o S T⟩

end Parent

end SymPlGH.Paper.Section14Record
