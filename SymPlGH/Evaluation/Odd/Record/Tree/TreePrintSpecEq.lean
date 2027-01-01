module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreePrintSpec
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeStatesFlat

/-!
# The coded trees are the codes of the trees

See Section 15.

For tables that list the output and input letters of the coupons, multiply and invert label codes
and give the code of the unit (`PSpec`), the coded tree of a tree state without grows is the code of
its distributed tree (`treeFlat_eq`), and the coded cup tree of a cap system is the code of its cup
tree (`cupTreeFlat_eq`). The positions of a step lie inside the tree: a word of position types with `m`
letters has its `n`-th letter before its end for `n < m` (`letterPos_lt`), and, with a multiplier
after every letter, the gap after `n ≤ m` letters before its end (`afterLetter_lt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open DTree

/-- The number of letters of a word of position types. -/
def countSome {α : Type} (ts : List (Option α)) : ℕ := ts.countP fun o => o.isSome

/-- The letter position is a filled slot within the list. -/
theorem letterPos_lt {α : Type} : ∀ (n : ℕ) (ts : List (Option α)), n < countSome ts →
    letterPos n ts < ts.length ∧ ∃ a, ts[letterPos n ts]? = some (some a)
  | _, [], h => by simp [countSome] at h
  | n, none :: ts, h => by
    have h' : n < countSome ts := by simpa [countSome] using h
    obtain ⟨h1, a, h2⟩ := letterPos_lt n ts h'
    exact ⟨by simp [letterPos]; omega, a, by simpa [letterPos] using h2⟩
  | 0, some a :: ts, _ => ⟨by simp [letterPos], a, by simp [letterPos]⟩
  | n + 1, some b :: ts, h => by
    have h' : n < countSome ts := by simp [countSome] at h ⊢; omega
    obtain ⟨h1, a, h2⟩ := letterPos_lt n ts h'
    exact ⟨by simp [letterPos]; omega, a, by simpa [letterPos] using h2⟩

/-- The position after a letter is within the list. -/
theorem afterLetter_lt {α : Type} (n : ℕ) (ts : List (Option α)) (h : n ≤ countSome ts)
    (hm : MultAfter ts) : RecordDatum.afterLetter n ts < ts.length := by
  cases n with
  | zero =>
    have := multAfter_ne_nil hm
    simp only [RecordDatum.afterLetter]
    exact List.length_pos_iff.mpr this
  | succ n =>
    simp only [RecordDatum.afterLetter]
    obtain ⟨h1, a, h2⟩ := letterPos_lt n ts (by omega)
    by_contra hc
    have hlast : ts.getLast? = some (some a) := by
      rw [List.getLast?_eq_getElem?, show ts.length - 1 = letterPos n ts by omega, h2]
    have := hm.2.2 (some a) (by simpa using hlast)
    simp at this

namespace RecordDatum

variable {L : PlanarCounting.Statement.ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)
  {d : ℕ} (pc : R.Perms → Fin d) (T : PTables)

/-- The slot types of a slot word have one filled slot per letter. -/
theorem countSome_slotTypes : ∀ {w : List (Fin R.letters)} (s : SlotWord w),
    countSome (R.slotTypes s) = w.length
  | _, .nil => rfl
  | _, .mult s => by simp [slotTypes, countSome, ← countSome_slotTypes s]
  | _, .letter a s => by
    simp [slotTypes, countSome, ← countSome_slotTypes s]

/-- **The tables of the tree printer for the datum and the label code `pc`.** -/
structure PSpec : Prop where
  out : ∀ k : Fin R.signature.coupons, T.outLetters k.val = (R.signature.output k).map Fin.val
  inn : ∀ k : Fin R.signature.coupons, T.inLetters k.val = (R.signature.input k).map Fin.val
  mul : ∀ g g' : R.Perms, T.mulNat (pc g).val (pc g').val = (pc (g * g')).val
  inv : ∀ g : R.Perms, T.invNat (pc g).val = (pc g⁻¹).val
  one : T.one = (pc 1).val
  nL : T.nL = R.letters
  nC : T.nC = R.signature.coupons
  rc : ∀ a : Fin R.letters, T.rcNat a.val = R.readerCount a

variable {R pc T}

/-- Under the specification, the multiplication table agrees with the product. -/
theorem PSpec.mul_iff (hT : R.PSpec pc T) (hpc : Function.Injective pc) (a b c : R.Perms) :
    T.mulNat (pc a).val (pc b).val = (pc c).val ↔ a * b = c := by
  rw [hT.mul]
  exact ⟨fun h => hpc (Fin.ext h), fun h => by rw [h]⟩

/-- Under the specification, the unit code agrees with the identity. -/
theorem PSpec.one_iff (hT : R.PSpec pc T) (hpc : Function.Injective pc) (a : R.Perms) :
    (pc a).val = T.one ↔ a = 1 := by
  rw [hT.one]
  exact ⟨fun h => hpc (Fin.ext h), fun h => by rw [h]⟩

/-- Under the specification, the numeric twist is the twist code. -/
theorem PSpec.twistN (hT : R.PSpec pc T) (h : R.Perms) :
    T.twistN (pc h).val = R.twistCode pc h := by
  funext o
  simp [PTables.twistN, twistCode, hT.nL]

/-! ## The steps -/

/-- The facts of a represented tree used by a step. -/
def StepFacts (A : DTree (DNode R) × List (Option (Fin R.letters))) (m : ℕ) : Prop :=
  A.1.leaves = A.2.length ∧ countSome A.2 = m

/-- A tree representation gives the step facts. -/
theorem stepFacts_of_rep {w : List (Fin R.letters)}
    {M : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K}
    {A : DTree (DNode R) × List (Option (Fin R.letters))} (h : R.TreeRep laws M (some A)) :
    StepFacts A w.length := by
  obtain ⟨T₀, ts⟩ := A
  obtain ⟨s, rfl, -, hlv, -⟩ := h
  exact ⟨hlv, R.countSome_slotTypes s⟩

include laws in
/-- **One step at a position, in codes.** -/
theorem codeA_step (h : R.Perms) (ν : DNode R) (A : DTree (DNode R) × List (Option (Fin R.letters)))
    (p : ℕ) (hp : p < A.1.leaves) (hlv : A.1.leaves = A.2.length) (V : List (Fin R.letters))
    (hν : (R.slotTypes (canon V)).length = (R.dOutputs ν).length) :
    R.codeA pc (R.twistFrom laws h 0 (A.2.take p) (DTree.subst p (DTree.star (R.distAlphabet laws) ν) A.1),
        A.2.take p ++ R.slotTypes (canon V) ++ A.2.drop (p + 1)) =
      substFTN (R.twistCode pc h) p (R.dcode pc ν) (canonN (V.map Fin.val)) (R.codeA pc A) := by
  unfold codeA
  rw [R.canonN_eq]
  refine Prod.ext ?_ ?_
  · exact R.flatOf_substTwist laws pc h ν A.1 A.2 _ p hp hlv.symm hν
  · simp [substFTN, List.map_take, List.map_drop]

/-- The plain slot types of `V` have length `2 |V|`. -/
theorem length_slotTypes_plain : ∀ V : List (Fin R.letters),
    (R.slotTypes (plain V)).length = 2 * V.length
  | [] => rfl
  | a :: V => by simp [plain, slotTypes, length_slotTypes_plain V]; omega

/-- The canonical slot types of `V` have length `2 |V| + 1`. -/
theorem length_slotTypes_canon (V : List (Fin R.letters)) :
    (R.slotTypes (canon V)).length = 2 * V.length + 1 := by
  simp [canon, slotTypes, length_slotTypes_plain]

/-- Inserting keeps the number of outputs of the state node. -/
theorem dOutputs_length_insert (k : Fin R.signature.coupons) (g : R.Perms) :
    (R.slotTypes (canon (R.signature.output k))).length = (R.dOutputs (.insert k g)).length := by
  simp [dOutputs, canonEdges]

/-- The state node keeps its number of outputs. -/
theorem dOutputs_length_state (k : Fin R.signature.coupons) (g : R.Perms) :
    (R.slotTypes (canon (R.signature.output k))).length = (R.dOutputs (.state k g)).length := by
  simp [dOutputs, canonEdges]

/-- Reading keeps the number of outputs of a one-node read. -/
theorem dOutputs_length_read (a : Fin R.letters) (i : Fin (R.readerCount a)) :
    (R.slotTypes (canon [a])).length = (R.dOutputs (.read a i)).length := by
  simp [dOutputs, canonEdges]

/-- A cup keeps the number of outputs of its state. -/
theorem dOutputs_length_cup (k : Fin R.signature.coupons) (g : R.Perms) :
    (R.slotTypes (canon (R.signature.input k))).length = (R.dOutputs (.cup k g)).length := by
  simp [dOutputs, canonEdges]

/-- Casting a state keeps its flat tree. -/
theorem state_cast_flat {u v : List (Fin R.letters)} (h : u = []) (e : Expr R.signature u v)
    (ℓ' : Expr.Labels R.Perms R.readerCount (h ▸ e)) :
    ∃ ℓ : Expr.Labels R.Perms R.readerCount e, R.treeOf laws (h ▸ e) ℓ' = R.treeOf laws e ℓ ∧
      R.treeFlat T pc (h ▸ e) ℓ' = R.treeFlat T pc e ℓ := by
  subst h
  exact ⟨ℓ', rfl, rfl⟩

/-- Casting a step keeps its flat tree. -/
theorem step_cast_flat (A : DTree (DNode R) × List (Option (Fin R.letters)))
    {l r u u' V : List (Fin R.letters)} (h : u = u') (X : Expr R.signature u V)
    (ℓ' : Expr.Labels R.Perms R.readerCount
      (Expr.tensor (Expr.tensor (Expr.id l) (h ▸ X : Expr R.signature u' V)) (Expr.id r))) :
    ∃ ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor (Expr.tensor (Expr.id l) X) (Expr.id r)),
      R.stepTree laws A
          (Expr.tensor (Expr.tensor (Expr.id l) (h ▸ X : Expr R.signature u' V)) (Expr.id r)) ℓ' =
        R.stepTree laws A (Expr.tensor (Expr.tensor (Expr.id l) X) (Expr.id r)) ℓ ∧
      R.descP pc (Expr.tensor (Expr.tensor (Expr.id l) (h ▸ X : Expr R.signature u' V)) (Expr.id r)) ℓ' =
        R.descP pc (Expr.tensor (Expr.tensor (Expr.id l) X) (Expr.id r)) ℓ := by
  subst h
  exact ⟨ℓ', rfl, rfl⟩

/-- Casting a cup step keeps its flat tree. -/
theorem cup_cast_flat (A : DTree (DNode R) × List (Option (Fin R.letters)))
    {l r u V V' : List (Fin R.letters)} (h : V = V') (X : Expr R.signature u V)
    (ℓ' : Expr.Labels R.Perms R.readerCount
      (Expr.tensor (Expr.tensor (Expr.id l) (h ▸ X : Expr R.signature u V')) (Expr.id r))) :
    ∃ ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor (Expr.tensor (Expr.id l) X) (Expr.id r)),
      R.cupStep laws A
          (Expr.tensor (Expr.tensor (Expr.id l) (h ▸ X : Expr R.signature u V')) (Expr.id r)) ℓ' =
        R.cupStep laws A (Expr.tensor (Expr.tensor (Expr.id l) X) (Expr.id r)) ℓ ∧
      R.descP pc (Expr.tensor (Expr.tensor (Expr.id l) (h ▸ X : Expr R.signature u V')) (Expr.id r)) ℓ' =
        R.descP pc (Expr.tensor (Expr.tensor (Expr.id l) X) (Expr.id r)) ℓ := by
  subst h
  exact ⟨ℓ', rfl, rfl⟩

/-- The description of a coupon step codes its coupon and labels. -/
theorem descP_couponStep (l r : List (Fin R.letters)) (k : Fin R.signature.coupons)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor (Expr.tensor (Expr.id l) (Expr.coupon k)) (Expr.id r))) :
    R.descP pc (Expr.tensor (Expr.tensor (Expr.id l) (Expr.coupon k)) (Expr.id r)) ℓ =
      (7, [l.length, k.val, (pc ℓ.2.1.1).val, (pc ℓ.2.1.2.1).val, (pc ℓ.2.1.2.2).val, (pc ℓ.1).val,
        (pc ℓ.2.2).val]) := by
  simp [descP, tensD]

/-- The description of a read step codes its reader and labels. -/
theorem descP_readStep (l r : List (Fin R.letters)) (a : Fin R.letters)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor (Expr.tensor (Expr.id l) (Expr.read a)) (Expr.id r))) :
    R.descP pc (Expr.tensor (Expr.tensor (Expr.id l) (Expr.read a)) (Expr.id r)) ℓ =
      (8, [l.length, a.val, (pc ℓ.2.1.1).val, (pc ℓ.2.1.2.1).val, (pc ℓ.2.1.2.2.1).val, ℓ.2.1.2.2.2.val,
        (pc ℓ.1).val, (pc ℓ.2.2).val]) := by
  simp [descP, tensD]

/-- Under the specification, the numeric state code is the node code. -/
theorem kgN_dcode (hT : R.PSpec pc T) (k : Fin R.signature.coupons) (g : R.Perms) :
    T.kgN 7 k.val (pc g).val = R.dcode pc (.insert k g) ∧
      T.kgN 3 k.val (pc g).val = R.dcode pc (.grow k g) ∧
      T.kgN 4 k.val (pc g).val = R.dcode pc (.cup k g) ∧
      T.kgN 2 k.val (pc g).val = R.dcode pc (.state k g) := by
  simp [PTables.kgN, dcode, dtag, dpay, hT.nC]

/-- The code of a pair is the pairing of the codes. -/
theorem codeA_pair (A A' : DTree (DNode R) × List (Option (Fin R.letters)))
    (h : A.1.leaves = A.2.length) (h' : A'.1.leaves = A'.2.length) :
    R.codeA pc (.node .pair [A.1, A'.1], A.2 ++ A'.2) =
      (1 :: ((R.codeA pc A).1 ++ (R.codeA pc A').1), (R.codeA pc A).2 ++ (R.codeA pc A').2) := by
  unfold codeA
  simp only [flatOf, flatOfL, List.map_cons, List.map_append, List.append_nil]
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
    List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append,
    List.take_of_length_le (by omega)]
  simp [tokCode, dcode, dtag, dpay]

/-- **The coded tree of a tree state without grows is the code of its tree.** -/
theorem treeFlat_eq (hT : R.PSpec pc T) (hpc : Function.Injective pc) {w : List (Fin R.letters)}
    {t : Expr R.signature [] w} (ht : Bend.IsFlatTreeState t) :
    ∀ ℓ, R.treeFlat T pc t ℓ = (R.treeOf laws t ℓ).map (R.codeA pc) := by
  induction ht with
  | state k h =>
    intro ℓ
    obtain ⟨g, h1, h2⟩ := state_cast_flat laws h (Expr.coupon k) ℓ
    rw [h1, h2]
    simp only [treeFlat, treeOf, Option.map_some, codeA]
    rw [R.flatOf_star laws _ _ (R.dOutputs_length_state k g),
      ← R.canonN_eq, ← hT.out]
    simp [tokCode, dcode, dtag, dpay, PTables.kgN, hT.nC, Function.comp_def]
    rw [hT.out, R.canonN_eq, List.map_map]
    rfl
  | @insert l r s k h hs ih =>
    intro ℓ
    simp only [treeFlat, treeOf]
    have hc := hT.mul_iff hpc (R.topLabel (Expr.tensor (Expr.tensor (Expr.id l) (h ▸ Expr.coupon k :
        Expr R.signature [] (R.signature.output k))) (Expr.id r)) ℓ.2.2) (R.topLabel s ℓ.2.1) ℓ.1
    unfold topP
    by_cases hc' : R.topLabel (Expr.tensor (Expr.tensor (Expr.id l) (h ▸ Expr.coupon k :
        Expr R.signature [] (R.signature.output k))) (Expr.id r)) ℓ.2.2 * R.topLabel s ℓ.2.1 = ℓ.1
    · rw [ite_eq_left (hc.mpr hc'), ite_eq_left hc', ih ℓ.2.1]
      have hrep := R.treeOf_rep_flat laws hs ℓ.2.1
      cases hA : R.treeOf laws s ℓ.2.1 with
      | none => rfl
      | some A =>
        rw [hA] at hrep
        obtain ⟨hlv, hcnt⟩ := R.stepFacts_of_rep laws hrep.1
        have hm := hrep.2 A rfl
        simp only [Option.map_some, Option.bind_some]
        obtain ⟨ℓB, e1, e2⟩ := step_cast_flat laws (pc := pc) A h (Expr.coupon k) ℓ.2.2
        rw [e1, e2, R.descP_couponStep]
        simp only [stepTree, stepFlat, hT.inn, h, ↓reduceIte, List.getD_cons_succ,
          List.getD_cons_zero, List.map_nil]
        have hok : ((pc ℓB.2.1.2.1).val = T.one ∧ (pc ℓB.2.2).val = T.one ∧
            T.mulNat (pc ℓB.2.1.2.1).val (pc ℓB.2.1.2.2).val = (pc ℓB.2.1.1).val ∧
            T.mulNat (pc ℓB.2.1.1).val (pc ℓB.2.2).val = (pc ℓB.1).val) ↔
            R.StepOk (Expr.coupon k) ℓB := by
          rw [hT.one_iff hpc, hT.one_iff hpc, hT.mul_iff hpc, hT.mul_iff hpc]
          exact ⟨fun ⟨a, b, c, e⟩ => ⟨a.symm, b.symm, c, e⟩, fun ⟨a, b, c, e⟩ => ⟨a.symm, b.symm, c, e⟩⟩
        by_cases hk : R.StepOk (Expr.coupon k) ℓB
        · rw [ite_eq_left (hok.mpr hk), ite_eq_left hk, Option.map_some]
          congr 1
          have hp : afterLetter l.length A.2 < A.1.leaves := by
            rw [hlv]
            exact afterLetter_lt _ _ (by rw [hcnt]; simp) hm
          unfold insertAt
          rw [R.codeA_step laws _ _ A _ hp hlv _ (R.dOutputs_length_insert k _), hT.twistN, hT.out,
            afterLetter_eq_afterLetterN R.ocode R.ocode_eq_zero, (R.kgN_dcode hT k _).1]
          rfl
        · rw [ite_eq_right (fun h' => hk (hok.mp h')), ite_eq_right hk]
          rfl
    · rw [ite_eq_right (fun h' => hc' (hc.mp h')), ite_eq_right hc']
      rfl
  | @read l r a s hs ih =>
    intro ℓ
    simp only [treeFlat, treeOf]
    have hc := hT.mul_iff hpc (R.topLabel (Expr.tensor (Expr.tensor (Expr.id l) (Expr.read a))
      (Expr.id r)) ℓ.2.2) (R.topLabel s ℓ.2.1) ℓ.1
    unfold topP
    by_cases hc' : R.topLabel (Expr.tensor (Expr.tensor (Expr.id l) (Expr.read a)) (Expr.id r)) ℓ.2.2 *
        R.topLabel s ℓ.2.1 = ℓ.1
    · rw [ite_eq_left (hc.mpr hc'), ite_eq_left hc', ih ℓ.2.1]
      have hrep := R.treeOf_rep_flat laws hs ℓ.2.1
      cases hA : R.treeOf laws s ℓ.2.1 with
      | none => rfl
      | some A =>
        rw [hA] at hrep
        obtain ⟨hlv, hcnt⟩ := R.stepFacts_of_rep laws hrep.1
        simp only [Option.map_some, Option.bind_some]
        rw [R.descP_readStep]
        simp only [stepTree, stepFlat, ↓reduceIte, List.getD_cons_succ, List.getD_cons_zero]
        have hok : ((pc ℓ.2.2.2.1.2.1).val = T.one ∧ (pc ℓ.2.2.2.2).val = T.one ∧
            T.mulNat (pc ℓ.2.2.2.1.2.1).val (pc ℓ.2.2.2.1.2.2.1).val = (pc ℓ.2.2.2.1.1).val ∧
            T.mulNat (pc ℓ.2.2.2.1.1).val (pc ℓ.2.2.2.2).val = (pc ℓ.2.2.1).val ∧
            (pc ℓ.2.2.2.1.2.2.1).val = T.one) ↔
            (R.StepOk (Expr.read a) ℓ.2.2 ∧ (1 : R.Perms) = ℓ.2.2.2.1.2.2.1) := by
          rw [hT.one_iff hpc, hT.one_iff hpc, hT.mul_iff hpc, hT.mul_iff hpc, hT.one_iff hpc]
          exact ⟨fun ⟨a, b, c, e, f⟩ => ⟨⟨a.symm, b.symm, c, e⟩, f.symm⟩,
            fun ⟨⟨a, b, c, e⟩, f⟩ => ⟨a.symm, b.symm, c, e, f.symm⟩⟩
        by_cases hk : R.StepOk (Expr.read a) ℓ.2.2 ∧ (1 : R.Perms) = ℓ.2.2.2.1.2.2.1
        · rw [ite_eq_left (hok.mpr hk), ite_eq_left hk, Option.map_some]
          have hp : letterPos l.length A.2 < A.1.leaves := by
            rw [hlv]
            exact (letterPos_lt _ _ (by rw [hcnt]; simp)).1
          unfold growAt
          rw [R.codeA_step laws _ _ A _ hp hlv _ (R.dOutputs_length_read a _), hT.one, hT.twistN,
            letterPos_eq_letterPosN R.ocode R.ocode_eq_zero]
          simp only [PTables.readN, dcode, dtag, dpay, hT.nL, hT.twistN]
          rfl
        · rw [ite_eq_right (fun h' => hk (hok.mp h')), ite_eq_right hk]
          rfl
    · rw [ite_eq_right (fun h' => hc' (hc.mp h')), ite_eq_right hc']
      rfl
  | @juxtapose w w' s s' hs hs' ih ih' =>
    intro ℓ
    simp only [treeFlat, treeOf]
    have hc := hT.mul_iff hpc (R.topLabel s ℓ.2.1) (R.topLabel s' ℓ.2.2) ℓ.1
    unfold topP
    by_cases hc' : R.topLabel s ℓ.2.1 * R.topLabel s' ℓ.2.2 = ℓ.1
    · rw [ite_eq_left (hc.mpr hc'), ite_eq_left hc', ih ℓ.2.1, ih' ℓ.2.2]
      have hrep := R.treeOf_rep_flat laws hs ℓ.2.1
      have hrep' := R.treeOf_rep_flat laws hs' ℓ.2.2
      cases hA : R.treeOf laws s ℓ.2.1 with
      | none => rfl
      | some A =>
        cases hA' : R.treeOf laws s' ℓ.2.2 with
        | none => rfl
        | some A' =>
          rw [hA] at hrep
          rw [hA'] at hrep'
          obtain ⟨hlv, -⟩ := R.stepFacts_of_rep laws hrep.1
          obtain ⟨hlv', -⟩ := R.stepFacts_of_rep laws hrep'.1
          simp only [Option.map_some]
          rw [codeA_pair A A' hlv hlv']
    · rw [ite_eq_right (fun h' => hc' (hc.mp h')), ite_eq_right hc']
      rfl

/-- **The coded cup tree of a cap system is the code of its cup tree.** -/
theorem cupTreeFlat_eq (hT : R.PSpec pc T) (hpc : Function.Injective pc) {w : List (Fin R.letters)}
    {c : Expr R.signature w []} (hc : IsCapSystem c) :
    ∀ ℓ, R.cupTreeFlat T pc c ℓ = (R.cupTreeOf laws c ℓ).map (R.codeA pc) := by
  induction hc with
  | done =>
    intro g
    simp only [cupTreeFlat, cupTreeOf]
    by_cases hg : (1 : R.Perms) = g
    · rw [ite_eq_left ((hT.one_iff hpc g).mpr hg.symm), ite_eq_left hg, Option.map_some]
      unfold codeA
      rw [R.flatOf_star laws _ _ (by simp [dOutputs])]
      simp [tokCode, dcode, dtag, dpay, ocode]
    · rw [ite_eq_right (fun h' => hg ((hT.one_iff hpc g).mp h').symm), ite_eq_right hg]
      rfl
  | @cap l r k hk rest hrest ih =>
    intro ℓ
    simp only [cupTreeFlat, cupTreeOf]
    have hc := hT.mul_iff hpc (R.topLabel rest ℓ.2.2) (R.topLabel (Expr.tensor (Expr.tensor (Expr.id l)
      (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) [])) (Expr.id r)) ℓ.2.1) ℓ.1
    unfold topP
    by_cases hc' : R.topLabel rest ℓ.2.2 * R.topLabel (Expr.tensor (Expr.tensor (Expr.id l)
        (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) [])) (Expr.id r)) ℓ.2.1 = ℓ.1
    · rw [ite_eq_left (hc.mpr hc'), ite_eq_left hc', ih ℓ.2.2]
      have hrep := R.cupTreeOf_rep laws hrest ℓ.2.2
      cases hA : R.cupTreeOf laws rest ℓ.2.2 with
      | none => rfl
      | some A =>
        rw [hA] at hrep
        obtain ⟨T₀, ts⟩ := A
        obtain ⟨hts, -, hlv, -⟩ := hrep
        simp only [Option.map_some, Option.bind_some]
        obtain ⟨ℓB, e1, e2⟩ := cup_cast_flat laws (pc := pc) (T₀, ts) hk (Expr.coupon k) ℓ.2.1
        rw [e1, e2, R.descP_couponStep]
        simp only [cupStep, cupStepFlat, true_and, List.getD_cons_succ, List.getD_cons_zero]
        have hok : ((pc ℓB.2.1.2.1).val = T.one ∧ (pc ℓB.2.2).val = T.one ∧
            T.mulNat (pc ℓB.2.1.2.1).val (pc ℓB.2.1.2.2).val = (pc ℓB.2.1.1).val ∧
            T.mulNat (pc ℓB.2.1.1).val (pc ℓB.2.2).val = (pc ℓB.1).val) ↔
            R.StepOk (Expr.coupon k) ℓB := by
          rw [hT.one_iff hpc, hT.one_iff hpc, hT.mul_iff hpc, hT.mul_iff hpc]
          exact ⟨fun ⟨a, b, c, e⟩ => ⟨a.symm, b.symm, c, e⟩, fun ⟨a, b, c, e⟩ => ⟨a.symm, b.symm, c, e⟩⟩
        by_cases hk' : R.StepOk (Expr.coupon k) ℓB
        · rw [ite_eq_left (hok.mpr hk'), ite_eq_left hk', Option.map_some]
          have hp : 2 * l.length < T₀.leaves := by
            rw [hlv, hts, R.length_slotTypes_canon]
            simp
          unfold growAtGap
          rw [R.codeA_step laws _ _ (T₀, ts) _ hp hlv _ (R.dOutputs_length_cup k _), hT.inv,
            hT.twistN, hT.inn, (R.kgN_dcode hT k _).2.2.1]
        · rw [ite_eq_right (fun h' => hk' (hok.mp h')), ite_eq_right hk']
          rfl
    · rw [ite_eq_right (fun h' => hc' (hc.mp h')), ite_eq_right hc']
      rfl

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
