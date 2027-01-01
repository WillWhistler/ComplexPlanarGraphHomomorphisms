module

public import SymPlGH.Paper.Section14PlusC1CupFoldCost
public import SymPlGH.Paper.Section14PlusC1CupLook
public import SymPlGH.Paper.Section14PlusDiscCOffProg
public import SymPlGH.Even.Direct.Core.CoreChordState

/-!
# The letter of a cup leaf read from the keys of the rows of the root (Lemma 14.36)

Without bendings no row carries the nested cups of ports (`Record.cupRows_noCups`), so the letter of a row is read
from its key: the lookup `cupLook` of the rows is the lookup `cupKeyLook` of their keys (`cupKeyLook_enc`), and that is
a program (`cupLookP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run leP leP_run ltP ltP_run)
open SymPlGH.Record.Direct.CoreProg (dropP dropP_run natProgram natProgram_run entProgram entProgram_run inProgram
  inProgram_run lengthProgram lengthProgram_run eqP eqP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run andBP andBP_run isNatProgram
  isNatProgram_run appP appP_run addP addP_run subP subP_run)

/-- A kind of a row other than the nested cups of ports. -/
def NotCupsPart : LetterPart → Prop
  | .cups _ => False
  | _ => True

/-- **No row carries the nested cups of ports.** -/
def NoCupsR (cs : List CupRow) : Prop := ∀ c ∈ cs, NotCupsPart c.2.2.2.2

/-- No row of the three lists carries the nested cups of ports. -/
def NoCups3 (R : List CupRow × List CupRow × List CupRow) : Prop := NoCupsR R.1 ∧ NoCupsR R.2.1 ∧ NoCupsR R.2.2

theorem NoCupsR.nil : NoCupsR [] := fun _ h => by cases h

theorem NoCupsR.append {a b : List CupRow} (ha : NoCupsR a) (hb : NoCupsR b) : NoCupsR (a ++ b) := fun c hc =>
  (List.mem_append.mp hc).elim (ha c) (hb c)

theorem NoCupsR.map {f : CupRow → CupRow} (hf : ∀ c, (f c).2.2.2.2 = c.2.2.2.2) {a : List CupRow} (ha : NoCupsR a) :
    NoCupsR (a.map f) := fun c hc => by
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
  rw [hf]; exact ha d hd

theorem NoCupsR.pref (pre : List Step) {a : List CupRow} (ha : NoCupsR a) : NoCupsR (cupPrefR pre a) :=
  NoCupsR.map (f := fun c => (pre ++ c.1, c.2)) (fun _ => rfl) ha

theorem NoCupsR.loff (u : ℕ) {a : List CupRow} (ha : NoCupsR a) : NoCupsR (cupLoffR u a) :=
  NoCupsR.map (f := fun c => (c.1, c.2.1, c.2.2.1, u + c.2.2.2.1, c.2.2.2.2)) (fun _ => rfl) ha

theorem NoCupsR.lam {a : List CupRow} (ha : NoCupsR a) : NoCupsR (cupLamR a) :=
  NoCupsR.map (f := fun c => (Step.compL :: c.1, c.1.length, c.2.2)) (fun _ => rfl) ha

theorem NoCupsR.ins {W A : Type} (K : Kinds W A) (d : Disc W A) (n : ℕ) (Xs : List (List W)) {a : List CupRow}
    (ha : NoCupsR a) : NoCupsR (cupInsR K d n Xs a) :=
  NoCupsR.map (f := fun c => (insTChain K d n Xs c.1, c.2)) (fun _ => rfl) ha

theorem NoCupsR.cup (c : CupRow) (len st : ℕ) (h : c.2.2.2.2 = .cup len st) : NoCupsR [c] := fun d hd => by
  rw [List.mem_singleton.mp hd, h]; trivial

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)

set_option maxHeartbeats 1600000 in
/-- **Without bendings no row carries the nested cups of ports.** -/
theorem Record.cupRows_noCups (hnb : ∀ a k, ENode.bend a k ∉ r.exprs) :
    ∀ i o, NoCups3 (Record.cupRows Cat K r leg cands i o) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro o
  by_cases hi : i < r.exprs.length
  swap
  · rw [Record.cupRows, dite_eq_right_of_eq_false (eq_false hi)]; exact ⟨NoCupsR.nil, NoCupsR.nil, NoCupsR.nil⟩
  have hsub : ∀ (a : ℕ) (p : List Step),
      NoCups3 (if h : a < i then Record.cupRows Cat K r leg cands a (Record.childOff Cat K r i p o)
        else ([], [], [])) := by
    intro a p
    by_cases ha : a < i
    · rw [dite_eq_left_of_eq_true (eq_true ha)]; exact ih a ha _
    · rw [dite_eq_right_of_eq_false (eq_false ha)]; exact ⟨NoCupsR.nil, NoCupsR.nil, NoCupsR.nil⟩
  have hmem : r.exprs[i] ∈ r.exprs := List.getElem_mem hi
  rw [Record.cupRows, dite_eq_left_of_eq_true (eq_true hi)]
  generalize r.exprs[i] = E at hmem
  cases E with
  | bend a k => exact absurd hmem (hnb a k)
  | cup p => exact ⟨NoCupsR.nil, NoCupsR.nil, NoCupsR.cup _ _ _ rfl⟩
  | juxt a b =>
      exact ⟨((hsub a [Step.tens_l]).1.pref _).append ((hsub b [Step.tens_r]).1.pref _),
        (hsub a [Step.tens_l]).2.1.append ((hsub b [Step.tens_r]).2.1.pref _), NoCupsR.nil⟩
  | mtensor a b =>
      exact ⟨((hsub a [Step.tens_l]).1.pref _).append ((hsub b [Step.tens_r]).1.pref _),
        (hsub a [Step.tens_l]).2.1.append ((hsub b [Step.tens_r]).2.1.pref _),
        ((hsub a [Step.tens_l]).2.2.pref _).append (((hsub b [Step.tens_r]).2.2.pref _).loff _)⟩
  | placeCup p a n =>
      refine ⟨?_, ?_, ?_⟩
      · dsimp only; split
        · exact (hsub a [Step.compL]).1.ins _ _ _ _
        · exact NoCupsR.nil
      · dsimp only; apply NoCupsR.pref; split
        · exact (hsub a [Step.compL]).1.ins _ _ _ _
        · exact NoCupsR.nil
      · dsimp only; split
        · exact NoCupsR.cup _ _ _ rfl
        · exact NoCupsR.nil
  | apply m a =>
      have h := ((hsub a [Step.compL]).2.2.lam).append ((hsub m [Step.compR]).2.1.pref [Step.compR])
      exact ⟨h, h.pref _, NoCupsR.nil⟩
  | mcomp a b =>
      have h2 := ((hsub a [Step.compL]).2.2.lam).append ((hsub b [Step.compR]).2.1.pref [Step.compR])
      refine ⟨?_, ?_, NoCupsR.nil⟩
      · dsimp only
        split
        · split
          · exact (hsub a [Step.compL]).1
          · exact h2
        · exact h2
      · dsimp only
        apply NoCupsR.pref
        split
        · split
          · exact (hsub a [Step.compL]).1
          · exact h2
        · exact h2
  | scalar c a => exact hsub a []
  | rotate a k =>
      dsimp only; split
      · refine ⟨?_, ?_, NoCupsR.nil⟩ <;> (repeat' apply NoCupsR.pref) <;>
          exact (hsub a [Step.compR, Step.compL, Step.tens_r, Step.tens_l]).1
      · exact ⟨NoCupsR.nil, NoCupsR.nil, NoCupsR.nil⟩
  | close a n p =>
      dsimp only; split
      · have h := (hsub a [Step.compL]).1.pref [Step.compL]
        exact ⟨h, h.pref _, NoCupsR.nil⟩
      · exact ⟨NoCupsR.nil, NoCupsR.nil, NoCupsR.nil⟩
  | rotMap tR tL j k =>
      dsimp only
      repeat' split
      all_goals first
        | exact ⟨NoCupsR.nil, NoCupsR.nil, NoCupsR.nil⟩
        | (refine ⟨?_, ?_, NoCupsR.nil⟩ <;> (repeat' apply NoCupsR.pref) <;>
            exact (ih j (by assumption) _).1)
  | _ => exact ⟨NoCupsR.nil, NoCupsR.nil, NoCupsR.nil⟩


/-! ## The lookup on the keys -/

/-- A row is the largest: no row has a larger first leaf. -/
def cupMaxRow (cs : List CupRow) (c : CupRow) : Bool :=
  decide ((cs.filter fun d => decide (c.2.2.2.1 < d.2.2.2.1)).length = 0)

theorem cupMaxRow_iff (cs : List CupRow) (c : CupRow) :
    cupMaxRow cs c = true ↔ ∀ d ∈ cs, d.2.2.2.1 ≤ c.2.2.2.1 := by
  simp only [cupMaxRow, decide_eq_true_eq, List.length_eq_zero_iff, List.filter_eq_nil_iff, not_lt]

/-- **The row with the largest first leaf is the first of the largest rows.** -/
theorem cupBest_eq_first : ∀ (c : CupRow) (l : List CupRow),
    cupBest (c :: l) = some (((c :: l).filter (cupMaxRow (c :: l))).getD 0 c)
  | c, [] => by
      have : cupMaxRow [c] c = true := (cupMaxRow_iff _ _).mpr (by simp)
      simp [cupBest, this]
  | c, d :: l => by
      have ih := cupBest_eq_first d l
      obtain ⟨he, hmax⟩ := cupBest_spec ih
      show (match cupBest (d :: l) with
        | none => some c
        | some e => if e.2.2.2.1 ≤ c.2.2.2.1 then some c else some e) = _
      rw [ih]
      dsimp only
      generalize hE : ((d :: l).filter (cupMaxRow (d :: l))).getD 0 d = e at he hmax
      split_ifs with h
      · have hc : cupMaxRow (c :: d :: l) c = true := (cupMaxRow_iff _ _).mpr (by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact le_rfl
          · exact (hmax x hx).trans h)
        rw [List.filter_cons_of_pos hc]
        rfl
      · have hc : ¬ cupMaxRow (c :: d :: l) c = true := fun hc => h ((cupMaxRow_iff _ _).mp hc e (List.mem_cons_of_mem _ he))
        rw [List.filter_cons_of_neg hc]
        have hfe : (d :: l).filter (cupMaxRow (c :: d :: l)) = (d :: l).filter (cupMaxRow (d :: l)) := by
          apply List.filter_congr
          intro x hx
          apply Bool.eq_iff_iff.mpr
          rw [cupMaxRow_iff, cupMaxRow_iff]
          constructor
          · intro hx' y hy; exact hx' y (List.mem_cons_of_mem _ hy)
          · intro hx' y hy
            rcases List.mem_cons.mp hy with rfl | hy
            · have := hx' e he; omega
            · exact hx' y hy
        rw [hfe]
        have hne : (d :: l).filter (cupMaxRow (d :: l)) ≠ [] := by
          intro h0
          have : e ∈ (d :: l).filter (cupMaxRow (d :: l)) :=
            List.mem_filter.mpr ⟨he, (cupMaxRow_iff _ _).mpr hmax⟩
          rw [h0] at this; cases this
        rw [← hE]
        obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hne
        rw [hx]
        rfl

theorem cup_zero_ne_one : ((0 : ℕ) = 1) = False := propext ⟨by omega, False.elim⟩

/-- The first leaf of a key. -/
def cupKLoff (k : List Step × OccKey) : ℕ := (Nat.unpair k.2.2.2).2

/-- **A candidate key** for the leaf `jloc` of the local tensor at the position `p`. -/
def cupKeyCand (p : List Step) (jloc : ℕ) (k : List Step × OccKey) : Bool :=
  decide (k.1 = p ++ Step.compL :: k.1.drop (p.length + 1)) && decide (p.length + 1 + k.2.1 / 2 = k.1.length) &&
    decide (cupKLoff k ≤ jloc)

/-- A key is the largest: no key has a larger first leaf. -/
def cupKMaxKey (ks : KeyList) (k : List Step × OccKey) : Bool :=
  decide ((ks.filter fun d => decide (cupKLoff k < cupKLoff d)).length = 0)

/-- The key put where no key is found. -/
def cupKDflt : List Step × OccKey := ([], (0, [], 0))

/-- **The letter of `D⁺` at the leaf `jloc` of the local tensor at the position `p`, from keys.** -/
def cupKeyLook (ks : KeyList) (p : List Step) (jloc : ℕ) : ℕ × ℕ :=
  if (ks.filter (cupKeyCand p jloc)).length = 0 then (0, 0) else
    ((Nat.unpair (((ks.filter (cupKeyCand p jloc)).filter (cupKMaxKey (ks.filter (cupKeyCand p jloc)))).getD 0
        cupKDflt).2.2.2).1,
      ((((ks.filter (cupKeyCand p jloc)).filter (cupKMaxKey (ks.filter (cupKeyCand p jloc)))).getD 0
        cupKDflt).2.2.1.getD 0 (0, 0)).2 +
      (jloc - cupKLoff (((ks.filter (cupKeyCand p jloc)).filter (cupKMaxKey (ks.filter (cupKeyCand p jloc)))).getD 0
        cupKDflt)) / 2)

theorem cupKeyCand_enc (p : List Step) (jloc : ℕ) (c : CupRow) :
    cupKeyCand p jloc (cupEncR 0 c) = cupCand p jloc c := by
  simp only [cupKeyCand, cupCand, cupEncR, cupKLoff, Nat.unpair_pair, cup_zero_ne_one, ite_false]
  congr 2
  simp only [Nat.mul_div_cancel_left _ (show 0 < 2 by omega)]

theorem cupKMaxKey_enc (cs : List CupRow) (c : CupRow) :
    cupKMaxKey (cs.map (cupEncR 0)) (cupEncR 0 c) = cupMaxRow cs c := by
  simp only [cupKMaxKey, cupMaxRow, List.filter_map, List.length_map, Function.comp_def, cupKLoff, cupEncR,
    Nat.unpair_pair, cup_zero_ne_one, ite_false]

/-- **The lookup on the keys of rows without nested cups of ports is the lookup on the rows.** -/
theorem cupKeyLook_enc (cs : List CupRow) (hc : NoCupsR cs) (p : List Step) (jloc : ℕ) :
    cupKeyLook (cs.map (cupEncR 0)) p jloc = cupLook cs p jloc := by
  have hf : (cs.map (cupEncR 0)).filter (cupKeyCand p jloc) = (cs.filter (cupCand p jloc)).map (cupEncR 0) := by
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro c _
    simp only [Function.comp_apply, cupKeyCand_enc]
  have hF : ∀ c ∈ cs.filter (cupCand p jloc), NotCupsPart c.2.2.2.2 := fun c h => hc c (List.mem_filter.mp h).1
  unfold cupKeyLook cupLook
  rw [hf]
  generalize cs.filter (cupCand p jloc) = F at hF
  rcases F with _ | ⟨c0, l⟩
  · simp [cupBest]
  rw [cupBest_eq_first]
  dsimp only
  have hm : ((c0 :: l).map (cupEncR 0)).filter (cupKMaxKey ((c0 :: l).map (cupEncR 0))) =
      ((c0 :: l).filter (cupMaxRow (c0 :: l))).map (cupEncR 0) := by
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro c _
    simp only [Function.comp_apply, cupKMaxKey_enc]
  rw [hm]
  obtain ⟨hB, hBmax⟩ := cupBest_spec (cupBest_eq_first c0 l)
  have hne : (c0 :: l).filter (cupMaxRow (c0 :: l)) ≠ [] := by
    intro h0
    rw [h0] at hB hBmax
    have : c0 ∈ (c0 :: l).filter (cupMaxRow (c0 :: l)) :=
      List.mem_filter.mpr ⟨List.mem_cons_self, (cupMaxRow_iff _ _).mpr hBmax⟩
    rw [h0] at this; cases this
  have hBF : ((c0 :: l).filter (cupMaxRow (c0 :: l))).getD 0 c0 ∈ c0 :: l := hB
  obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hne
  rw [hx] at hBF ⊢
  simp only [List.map_cons, List.getD_cons_zero, List.length_cons, Nat.add_one_ne_zero, ite_false] at hBF ⊢
  have hnc := hF x hBF
  unfold cupLetter
  simp only [cupEncR, cup_zero_ne_one, ite_false, Nat.unpair_pair, cupKLoff, List.getD_cons_zero]
  generalize x.2.2.2.2 = part at hnc
  cases part with
  | cup len st => simp [cupPartPair]
  | cups ls => exact hnc.elim
  | _ => simp [cupPartPair]


/-! ## The lookup as a program -/

/-- The input of the lookup: the keys, the position and the leaf. -/
abbrev CupLkB : BitEncoding (KeyList × (List Step × ℕ)) := prodBitEncoding geomKeysBits (prodBitEncoding stepsBits NB)

section Prog

variable {J : Type} {eJ : BitEncoding J}

/-- The first leaf of a key, as a program. -/
def cupKLoffP (k : Program J (List Step × OccKey) eJ keyB) : Program J ℕ eJ NB :=
  (projectSecond NB NB).comp (unpairProgram.comp ((projectSecond _ NB).comp ((projectSecond NB _).comp
    ((projectSecond stepsBits wrapKeyBits).comp k))))

theorem cupKLoffP_run (k : Program J (List Step × OccKey) eJ keyB) (x : J) :
    (cupKLoffP k).run x = cupKLoff (k.run x) := by
  simp [cupKLoffP, cupKLoff]

end Prog

/-- The candidate keys, as a program. -/
def cupCandsP : Program (KeyList × (List Step × ℕ)) KeyList CupLkB geomKeysBits :=
  let pP : Program (KeyList × (List Step × ℕ)) (List Step) CupLkB stepsBits :=
    (projectFirst stepsBits NB).comp (projectSecond _ _)
  let jP : Program (KeyList × (List Step × ℕ)) ℕ CupLkB NB := (projectSecond stepsBits NB).comp (projectSecond _ _)
  let k := entProgram (eI := CupLkB) keyB
  let path := (projectFirst stepsBits wrapKeyBits).comp k
  let tag := (projectFirst NB _).comp ((projectSecond stepsBits wrapKeyBits).comp k)
  CoreProg.filterWithProgram (projectFirst _ _)
    (andBP (andBP (coPathEqP path (appP (inProgram pP) (SymPlGH.Evaluation.Odd.Record.EvenProg.consP (constant _ stepBits Step.compL)
        (dropP (addP (lengthProgram (inProgram pP)) (natProgram 1)) path))))
      (eqP (addP (addP (lengthProgram (inProgram pP)) (natProgram 1))
          ((projectFirst NB NB).comp (naturalDivMod.comp (tag.fanout (constant _ NB 2)))))
        (lengthProgram path)))
      (leP (cupKLoffP k) (inProgram jP)))

theorem cupCandsP_run (z : KeyList × (List Step × ℕ)) :
    cupCandsP.run z = z.1.filter (cupKeyCand z.2.1 z.2.2) := by
  simp only [cupCandsP, CoreProg.filterWithProgram_run, projectFirst_run]
  apply List.filter_congr
  intro k _
  simp [cupKeyCand, coPathEqP_run, cupKLoffP_run, naturalDivMod_run]

/-- The largest candidate keys, as a program. -/
def cupBestsP : Program (KeyList × (List Step × ℕ)) KeyList CupLkB geomKeysBits :=
  CoreProg.filterWithProgram cupCandsP
    (eqP (lengthProgram (CoreProg.filterWithProgram (inProgram cupCandsP)
      (ltP (cupKLoffP ((projectFirst keyB CupLkB).comp (projectSecond keyB (prodBitEncoding keyB CupLkB))))
        (cupKLoffP (entProgram keyB))))) (natProgram 0))

theorem cupBestsP_run (z : KeyList × (List Step × ℕ)) :
    cupBestsP.run z = (z.1.filter (cupKeyCand z.2.1 z.2.2)).filter
      (cupKMaxKey (z.1.filter (cupKeyCand z.2.1 z.2.2))) := by
  simp only [cupBestsP, CoreProg.filterWithProgram_run, cupCandsP_run]
  apply List.filter_congr
  intro k _
  simp [cupKMaxKey, cupKLoffP_run, cupCandsP_run]

/-- **The letter of `D⁺` at a leaf of a local tensor, from keys, as a program.** -/
def cupLookP : Program (KeyList × (List Step × ℕ)) (ℕ × ℕ) CupLkB (prodBitEncoding NB NB) :=
  let jP : Program (KeyList × (List Step × ℕ)) ℕ CupLkB NB := (projectSecond stepsBits NB).comp (projectSecond _ _)
  let b := getDP (natProgram 0) cupBestsP cupKDflt
  ifProgram (isNatProgram (lengthProgram cupCandsP) 0) (constant _ (prodBitEncoding NB NB) (0, 0))
    (((projectFirst NB NB).comp (unpairProgram.comp ((projectSecond _ NB).comp ((projectSecond NB _).comp
        ((projectSecond stepsBits wrapKeyBits).comp b))))).fanout
      (addP ((projectSecond NB NB).comp (getDP (natProgram 0) ((projectFirst _ NB).comp ((projectSecond NB _).comp
          ((projectSecond stepsBits wrapKeyBits).comp b))) (0, 0)))
        ((projectFirst NB NB).comp (naturalDivMod.comp ((subP jP (cupKLoffP b)).fanout (constant _ NB 2))))))

theorem cupLookP_run (ks : KeyList) (p : List Step) (jloc : ℕ) :
    cupLookP.run (ks, (p, jloc)) = cupKeyLook ks p jloc := by
  simp only [cupLookP, ifProgram_run, isNatProgram_run, lengthProgram_run, cupCandsP_run, cupKeyLook]
  by_cases h : (ks.filter (cupKeyCand p jloc)).length = 0
  · simp [h, constant_run]
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]
    simp only [Program.fanout_run, Program.comp_run, getDP_run, cupBestsP_run, projectFirst_run, projectSecond_run,
      unpairProgram_run, addP_run, naturalDivMod_run, subP_run, cupKLoffP_run, natProgram_run, constant_run]


/-- **The program reads the letter of a cup leaf from the keys of the rows of a node** as `cupLook` reads it from the
rows, without bendings. -/
theorem cupLookP_rows (hnb : ∀ a k, ENode.bend a k ∉ r.exprs) (i : ℕ) (p : List Step) (jloc : ℕ) :
    cupLookP.run ((cupKK (Record.cupRows Cat K r leg cands i 0)).1, (p, jloc)) =
      cupLook (Record.cupRows Cat K r leg cands i 0).1 p jloc := by
  rw [cupLookP_run]
  exact cupKeyLook_enc _ (Record.cupRows_noCups Cat K r leg cands hnb i 0).1 p jloc

end SymPlGH.Paper.Section14Composite
