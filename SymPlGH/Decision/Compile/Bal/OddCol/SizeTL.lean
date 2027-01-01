module

public import SymPlGH.Decision.Compile.Bal.OddCol.SizeExt

/-!
# The size of the entries of the appended slots of a completion

See Section 44. Every slot of a completed skeleton is within a bound `X` on its rows and columns and
a bound on its literal
entries (`SlotLe`), so the entries of `m` slots have size at most `m (2X + Lt + 2)` (`tyNorm_entries_le`). The rows and
columns of a slot are sizes of words of codes: at most `(Dm + 1)^ℓ` for words of at most `ℓ` codes when every code is
realized within `Dm` (`szL_le_pow`, `dimU_le`). The slots of a graded table read maps between words of at most
`W + S + fB + 4` codes: the presented objects and their summands within `W`, the strands of the strings within `S`,
the rules of factors of order at most `fB` (`slotLe_gtlOf`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory Idempotents Matrix
open SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Graded SymPlGH.Decision.Loops SymPlGH.Decision.Loops.Cut
open SymPlGH.Decision.Compile.Bal.Graded SymPlGH.Decision.Compile.Bal.OddPal SymPlGH.Decision.Compile.Bal.Cols
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat PObj
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Branch SymPlGH.Decision.Run
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Bounded SymPlGH.Algorithm.Language

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

/-! ### Slots within bounds -/

/-- **A slot within `X` with literal entries within `Lt`**: rows and columns at most `X`, literal entries of size at
most `Lt`. -/
def SlotLe (X Lt : ℕ) (h : DSlot) : Prop :=
  h.1 ≤ X ∧ h.2.1 ≤ X ∧ ∀ v, h.2.2.1 = some v → tyNorm (.list (.list Run.Prog.numT)) v ≤ Lt

/-- The slot bound `SlotLe` is monotone in both bounds. -/
theorem SlotLe.mono {X X' Lt Lt' : ℕ} {h : DSlot} (hh : SlotLe X Lt h) (hX : X ≤ X') (hL : Lt ≤ Lt') :
    SlotLe X' Lt' h :=
  ⟨hh.1.trans hX, hh.2.1.trans hX, fun v hv => (hh.2.2 v hv).trans hL⟩

/-- A slot without a stored value is within the bounds when its sizes are. -/
theorem slotLe_none {X Lt : ℕ} {h : DSlot} (h1 : h.1 ≤ X) (h2 : h.2.1 ≤ X) (h3 : h.2.2.1 = none) :
    SlotLe X Lt h :=
  ⟨h1, h2, fun v hv => by rw [h3] at hv; cases hv⟩

/-- **The entries of slots within bounds have bounded size.** -/
theorem tyNorm_entries_le {X Lt : ℕ} (l : List DSlot) (hl : ∀ h ∈ l, SlotLe X Lt h) :
    tyNorm (.list Bal.Prog.slotT) (l.map DSlot.entry) ≤ l.length * (2 * X + Lt + 2) := by
  have hb := Loops.tyNorm_list_le (a := Bal.Prog.slotT) (l.map DSlot.entry) (2 * X + Lt + 1) fun e he => by
    obtain ⟨h, hh, rfl⟩ := List.mem_map.1 he
    obtain ⟨h1, h2, h3⟩ := hl h hh
    have key : tyNorm (.option (.list (.list Run.Prog.numT))) h.2.2.1 ≤ Lt + 1 := by
      rcases ho : h.2.2.1 with _ | v
      · exact Nat.zero_le _
      · exact Nat.succ_le_succ (h3 v ho)
    show h.1 + (h.2.1 + tyNorm (.option (.list (.list Run.Prog.numT))) h.2.2.1) ≤ 2 * X + Lt + 1
    omega
  rw [List.length_map] at hb
  exact hb

/-! ### Sizes of words of codes -/

/-- The size of a list of at most `n` codes of dimension at most `Dm` is at most `(Dm + 1)^n`. -/
theorem szL_le_pow_of_le {f : ℕ → ℕ} {Dm n : ℕ} (hf : ∀ c, f c ≤ Dm) {l : List ℕ} (hl : l.length ≤ n) :
    szL f l ≤ (Dm + 1) ^ n :=
  (szL_le_pow f (Dm := Dm + 1) (fun c => (hf c).trans (Nat.le_succ _)) l).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) hl)

/-- The slot of a map between words of at most `Wl` letters is within the size bound `(Dm + 1)^Wl`. -/
theorem slotLe_mapSlot {Db : BalData} {Dm Wl Lt : ℕ} (hd : ∀ c, Db.dimU c ≤ Dm) {X Y : BalObj Db.A} (φ : X ⟶ Y)
    (hX : (wflatU X.word).length ≤ Wl) (hY : (wflatU Y.word).length ≤ Wl) :
    SlotLe ((Dm + 1) ^ Wl) Lt (mapSlot Db φ) :=
  slotLe_none (szL_le_pow_of_le hd hY) (szL_le_pow_of_le hd hX) rfl

/-- The bound `(Dm + 1)^Wl` is at least one. -/
theorem one_le_pow_succ (Dm Wl : ℕ) : 1 ≤ (Dm + 1) ^ Wl := Nat.one_le_pow _ _ (Nat.succ_pos _)

/-- Every scalar slot is within the size bounds. -/
theorem slotLe_scalarSlot {Dm Wl Lt : ℕ} (c : ℂ) : SlotLe ((Dm + 1) ^ Wl) Lt (scalarSlot c) :=
  slotLe_none (one_le_pow_succ Dm Wl) (one_le_pow_succ Dm Wl) rfl

/-- The empty slot is within all bounds. -/
theorem slotLe_empty {X Lt : ℕ} : SlotLe X Lt DSlot.empty :=
  slotLe_none (Nat.zero_le _) (Nat.zero_le _) rfl

/-- The largest size of the literal entries `0` and `1`. -/
def numC01 : ℕ := max (tyNorm Run.Prog.numT (NumC.ofCP (CP.int 0))) (tyNorm Run.Prog.numT (NumC.ofCP (CP.int 1)))

/-- The size of a unit column of length `k` is at most `k (numC01 + 3)`. -/
theorem tyNorm_unitCol_le (k i : ℕ) : tyNorm (.list (.list Run.Prog.numT)) (unitCol k i) ≤ k * (numC01 + 3) := by
  refine (Loops.tyNorm_list_le (a := .list Run.Prog.numT) _ (numC01 + 2) fun l hl => ?_).trans ?_
  · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hl
    show tyNorm Run.Prog.numT _ + 1 + 0 ≤ numC01 + 2
    split_ifs
    · have := le_max_right (tyNorm Run.Prog.numT (NumC.ofCP (CP.int 0))) (tyNorm Run.Prog.numT (NumC.ofCP (CP.int 1)))
      unfold numC01
      omega
    · have := le_max_left (tyNorm Run.Prog.numT (NumC.ofCP (CP.int 0))) (tyNorm Run.Prog.numT (NumC.ofCP (CP.int 1)))
      unfold numC01
      omega
  · rw [unitCol, List.length_map, List.length_range]

/-- Every basis slot is within the bounds `k + 1` and `k (numC01 + 3)`. -/
theorem slotLe_basis (k i : ℕ) : SlotLe (k + 1) (k * (numC01 + 3)) (DSlot.basis k i) :=
  ⟨Nat.le_succ k, Nat.succ_le_succ (Nat.zero_le k), fun v hv => by
    cases hv
    exact tyNorm_unitCol_le k i⟩

/-! ### The slots of a graded table -/

section Tab

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {O : List (BimCat F)}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}

namespace GradTab

variable (T : GradTab G R D z O Gs) (hz : 𝟙 z = 0) {P : TabSz}

/-- **Every code is realized within `Dm`** when the table is within the size parameters. -/
theorem dimU_le (hH : T.Sizes P) : ∀ c, (extData G R D hz O).dimU c ≤ P.Dm
  | 0 => hH.k
  | g + 1 => by
    show (bimDims G R D z ++ O.map fun M => Fintype.card M.bim.ι).getD g 0 ≤ P.Dm
    rcases Nat.lt_or_ge g (bimDims G R D z ++ O.map fun M => Fintype.card M.bim.ι).length with hg | hg
    · rw [List.getD_eq_getElem _ _ hg]
      have hm := List.getElem_mem hg
      rcases List.mem_append.1 hm with h1 | h2
      · exact hH.dims _ h1
      · obtain ⟨M, hM, he⟩ := List.mem_map.1 h2
        rw [← he]
        exact hH.outer M hM
    · rw [List.getD_eq_default _ _ hg]
      exact Nat.zero_le _

/-- **The strand of a string** is a word of one code per letter and the empty leaf. -/
theorem length_wflatU_strS : ∀ w : List (GLetter T.gc.Φ.n),
    (wflatU (Spaces.Graded.strS T.gc.ltr w).V.word).length = w.length + 1
  | [] => rfl
  | x :: w => by
    have e : ((T.gc.ltr x).g.s).word = .letter (T.cS x) := by rw [T.hS x]
    show (wflatU (((T.gc.ltr x).g.s).word.tensor (Spaces.Graded.strS T.gc.ltr w).V.word)).length = _
    rw [e]
    simp only [wflatU, List.length_append, List.length_cons, List.length_nil, length_wflatU_strS w]
    omega

/-- Under the size facts, the left-hand side of every legal rule has length at most `fB + 2`. -/
theorem length_lhs_le (hH : T.Sizes P) {r : Rule T.gc.Φ.n} (hr : r.Legal T.gc.Φ) :
    (r.lhs T.gc.Φ).length ≤ P.fB + 2 := by
  cases r with
  | exch a b => simp [Rule.lhs]
  | cancel i s => simp [Rule.lhs]
  | del i =>
    simp only [Rule.lhs, List.length_replicate]
    have hm : T.gc.Φ.ord i ∈ T.fac := List.mem_ofFn.2 ⟨i, rfl⟩
    have := hH.fB _ hm
    omega

/-- Every presentation slot of a bounded presented object is within the size bound. -/
theorem slotLe_presSlot {Dm Wl N W Lt : ℕ} (hd : ∀ c, (extData G R D hz O).dimU c ≤ Dm)
    (Q : PObj (genWordCat (BalObj.monoidalDagger (extA G R D z O)) (listedGens (extGens G R D z O Gs))))
    (hQ : PresB N W Q) (hW : W ≤ Wl) (q : ℕ) :
    SlotLe ((Dm + 1) ^ Wl) Lt (presSlot (Db := extData G R D hz O) Q q) := by
  unfold presSlot
  split_ifs with h
  · refine slotLe_mapSlot hd _ (hQ.2.2.trans hW) ?_
    have e : ((extData G R D hz O).flatCat.ol (real (gl (extR G R D z O) (extD G R D z O))
        (Q.P (presNum (Db := extData G R D hz O) Q ⟨q, h⟩)))).length =
        wleaves (Q.P (presNum (Db := extData G R D hz O) Q ⟨q, h⟩)) := ol_extData_len hz _
    exact (le_of_eq e).trans ((hQ.2.1 _).trans hW)
  · exact slotLe_empty

/-- **The slots of the listed maps of a graded table** are within `(Dm + 1)^(W + S + fB + 4)`. -/
theorem slotLe_slotOf (hH : T.Sizes P) (Lt : ℕ) :
    ∀ it, SlotLe ((P.Dm + 1) ^ (P.W + P.S + P.fB + 4)) Lt (T.slotOf hz it) := by
  have hd := T.dimU_le hz hH
  intro it
  cases it with
  | cup a =>
    refine slotLe_mapSlot hd _ (by show (wflatU Word.empty).length ≤ _; simp [wflatU]) ?_
    have e₁ : ((T.gc.ltr a).g.s).word = .letter (T.cS a) := by rw [T.hS a]
    have e₂ : ((T.gc.ltr a).g.sb).word = .letter (T.cSb a) := by rw [T.hSb a]
    show (wflatU (((T.gc.ltr a).g.sb).word.tensor ((T.gc.ltr a).g.s).word)).length ≤ _
    rw [e₁, e₂]
    simp only [wflatU, List.length_append, List.length_cons, List.length_nil]
    omega
  | lam a => exact slotLe_scalarSlot _
  | lamI a => exact slotLe_scalarSlot _
  | cupR a =>
    refine slotLe_mapSlot hd _ (by show (wflatU Word.empty).length ≤ _; simp [wflatU]) ?_
    have e₁ : ((T.gc.ltr a).g.s).word = .letter (T.cS a) := by rw [T.hS a]
    have e₂ : ((T.gc.ltr a).g.sb).word = .letter (T.cSb a) := by rw [T.hSb a]
    show (wflatU (((T.gc.ltr a).g.s).word.tensor ((T.gc.ltr a).g.sb).word)).length ≤ _
    rw [e₁, e₂]
    simp only [wflatU, List.length_append, List.length_cons, List.length_nil]
    omega
  | wrapJ a c q => exact slotLe_presSlot hz hd _ (hH.wrapObj a c) (by omega) q
  | ruleJ x q => exact slotLe_presSlot hz hd _ (hH.ruleB x) (by omega) q
  | ruleR x =>
    show SlotLe _ _ (if h : x ∈ allRules T.fac then mapSlot (extData G R D hz O)
      (T.gc.Rs.R (T.rule h) (T.rule_legal h)) else DSlot.empty)
    split_ifs with h
    · refine slotLe_mapSlot hd _ ?_ ?_
      · rw [T.length_wflatU_strS]
        have := T.length_lhs_le hH (T.rule_legal h)
        omega
      · show (wflatU ((T.gc.Rs.B (T.rule h) (T.rule_legal h)).X.word.tensor
          (Spaces.Graded.strS T.gc.ltr (T.rule h).rhs).V.word)).length ≤ _
        simp only [wflatU, List.length_append]
        rw [T.length_wflatU_strS]
        have := (hH.rule (T.rule h) (T.rule_legal h)).2.2
        have := Loops.Cut.length_rhs_le (T.rule h)
        have := T.length_lhs_le hH (T.rule_legal h)
        omega
    · exact slotLe_empty
  | ruleK x => exact slotLe_scalarSlot _
  | ruleKI x => exact slotLe_scalarSlot _
  | ansJ zi q => exact slotLe_presSlot hz hd _ (hH.ansA zi) (by omega) q
  | ansE zi =>
    show SlotLe _ _ (if h : zi < T.nZ then mapSlot (extData G R D hz O) (T.inp.e (T.eZ ⟨zi, h⟩)) else DSlot.empty)
    split_ifs with h
    · refine slotLe_mapSlot hd _ ((hH.inZ _).trans (by omega)) ?_
      show (wflatU ((T.inp.A (T.eZ ⟨zi, h⟩)).X.word.tensor
        (Spaces.Graded.strS T.gc.ltr (T.inp.v (T.eZ ⟨zi, h⟩))).V.word)).length ≤ _
      simp only [wflatU, List.length_append]
      rw [T.length_wflatU_strS]
      have := (hH.ans (T.eZ ⟨zi, h⟩)).2.2
      have := hH.strV (T.eZ ⟨zi, h⟩)
      omega
    · exact slotLe_empty
  | ansC zi => exact slotLe_scalarSlot _
  | ansCI zi => exact slotLe_scalarSlot _
  | brgA i =>
    show SlotLe _ _ (if h : i < T.nI then mapSlot (extData G R D hz O) (T.br.a (T.eI ⟨i, h⟩)) else DSlot.empty)
    split_ifs with h
    · refine slotLe_mapSlot hd _ (by show (wflatU Word.empty).length ≤ _; simp [wflatU]) ?_
      have e₁ : (T.br.Db (T.eI ⟨i, h⟩)).word = .letter (T.cD (T.eI ⟨i, h⟩)) := by rw [T.hD]
      have e₂ : (T.br.Db' (T.eI ⟨i, h⟩)).word = .letter (T.cD' (T.eI ⟨i, h⟩)) := by rw [T.hD']
      show (wflatU ((T.br.Db (T.eI ⟨i, h⟩)).word.tensor (T.br.Db' (T.eI ⟨i, h⟩)).word)).length ≤ _
      rw [e₁, e₂]
      simp only [wflatU, List.length_append, List.length_cons, List.length_nil]
      omega
    · exact slotLe_empty

/-- **The slots of a graded table** are within `(Dm + 1)^(W + S + fB + 4)` with literal entries of size at most
`Dm (c + 3)`. -/
theorem slotLe_gtlOf (hH : T.Sizes P) (sc : List ℂ) :
    ∀ h ∈ T.gtlOf hz F.k sc, SlotLe ((P.Dm + 1) ^ (P.W + P.S + P.fB + 4)) (P.Dm * (numC01 + 3)) h := by
  have hd := T.dimU_le hz hH
  have hp : P.Dm + 1 ≤ (P.Dm + 1) ^ (P.W + P.S + P.fB + 4) :=
    Nat.le_self_pow (by omega) _
  intro h hh
  unfold gtlOf at hh
  rcases List.mem_append.1 hh with hh | hh
  · rcases List.mem_append.1 hh with hh | hh
    · rcases List.mem_append.1 hh with hh | hh
      · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hh
        exact (slotLe_basis F.k i).mono (by have := hH.k; omega)
          (Nat.mul_le_mul_right _ hH.k)
      · unfold outerActSlots at hh
        obtain ⟨m', -, hh⟩ := List.mem_flatMap.1 hh
        obtain ⟨i, -, hh⟩ := List.mem_flatMap.1 hh
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hh
        rcases hh with rfl | rfl
        · exact slotLe_none ((hd _).trans (by omega)) ((hd _).trans (by omega)) rfl
        · exact slotLe_none ((hd _).trans (by omega)) ((hd _).trans (by omega)) rfl
    · obtain ⟨it, -, rfl⟩ := List.mem_map.1 hh
      exact T.slotLe_slotOf hz hH _ it
  · obtain ⟨c, -, rfl⟩ := List.mem_map.1 hh
    exact slotLe_scalarSlot c

end GradTab

end Tab

/-! ### The slots of a column table -/

section Col

variable {Db : BalData} {eta : FM} {cc : CycCode} [NeZero cc.2.2.1] {cL : Bool → ℕ}
  {iota : OddSort (2 ^ (cc.1 + 1)) → FM} (T : FlatTab Db.flatCat eta cc cL iota)

/-- The opened list of a list of at most `U` codes has at most `U + 1` entries. -/
theorem length_olc_le {U : ℕ} {l : List ℕ} (hl : l.length ≤ U) : (olc l).length ≤ U + 1 := by
  unfold olc
  split_ifs
  · simp
  · omega

/-- **The slots of the column part** are within `k + 1 + Q² + Q + (Dm + 1)^(2U + 2h + 3)`, for a reference of
dimension `k`, codes realized within `Dm`, literal size `litQ ≤ Q`, columns of at most `U` codes and rows of at most
`2U + 2` codes, at the period `h`. -/
theorem slotLe_colTl {Dm Q U h : ℕ} (hd : ∀ c, Db.dimU c ≤ Dm) (hq : litQ cc ≤ Q) (hh : 2 ^ (cc.1 + 1) ≤ h)
    (hU : ∀ a ∈ T.cols, a.1.length ≤ U) (hrc : ∀ dd, (rowCodes cc cL T.cols dd).length ≤ 2 * U + 2) (k : ℕ)
    (t : ℕ → ℂ) :
    ∀ s ∈ T.colTl k t, SlotLe (k + 1 + Q * Q + Q + (Dm + 1) ^ (2 * U + 2 * h + 3)) (k * (numC01 + 3)) s := by
  have hp : ∀ n, n ≤ 2 * U + 2 * h + 3 → (Dm + 1) ^ n ≤ k + 1 + Q * Q + Q + (Dm + 1) ^ (2 * U + 2 * h + 3) :=
    fun n hn => by
      have : (Dm + 1) ^ n ≤ (Dm + 1) ^ (2 * U + 2 * h + 3) := Nat.pow_le_pow_right (by omega) hn
      omega
  have hdX : ∀ c, Db.dimU c ≤ k + 1 + Q * Q + Q + (Dm + 1) ^ (2 * U + 2 * h + 3) := fun c => by
    have h1 := Nat.le_self_pow (n := 2 * U + 2 * h + 3) (by omega) (Dm + 1)
    have h2 := hd c
    omega
  have hcolU : ∀ q, ((T.cols.getD q ([], 0)).1).length ≤ U := by
    intro q
    by_cases hq' : q < T.cols.length
    · rw [List.getD_eq_getElem _ _ hq']
      exact hU _ (List.getElem_mem hq')
    · rw [List.getD_eq_default _ _ (by omega)]
      exact Nat.zero_le _
  intro sl hs
  rcases List.mem_append.1 hs with hs | hs
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hs
    exact (slotLe_basis k i).mono (by omega) le_rfl
  · unfold FlatTab.tlRest at hs
    rcases List.mem_append.1 hs with hs | hs
    · rcases List.mem_append.1 hs with hs | hs
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
        · exact slotLe_none (by show k ≤ _; omega) (by show 1 ≤ _; omega) rfl
        · exact slotLe_none (hdX _) (by show litQ cc ≤ _; omega) rfl
        · exact slotLe_none (hdX _) (by show litQ cc ≤ _; omega) rfl
        · refine slotLe_none (by show litQ cc * litQ cc ≤ _; have := Nat.mul_le_mul hq hq; omega) ?_ rfl
          refine (szL_le_pow_of_le hd (n := 2 * U + 2 * h + 3) ?_).trans (hp _ le_rfl)
          rw [List.length_replicate]
          omega
        · refine slotLe_none ((szL_le_pow_of_le hd (n := 2 * U + 2 * h + 3)
            (by simp only [List.length_cons, List.length_nil]; omega)).trans (hp _ le_rfl)) (hdX 0) rfl
        · refine slotLe_none ((szL_le_pow_of_le hd (n := 2 * U + 2 * h + 3)
            (by simp only [List.length_cons, List.length_nil]; omega)).trans (hp _ le_rfl)) (hdX 0) rfl
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hs
        refine slotLe_none ((szL_le_pow_of_le hd (n := 2 * U + 2 * h + 3) ?_).trans (hp _ le_rfl))
          (by show 1 ≤ _; omega) rfl
        have := length_olc_le (hU a ha)
        omega
    · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hs
      refine slotLe_none ((szL_le_pow_of_le hd (n := 2 * U + 2 * h + 3) ?_).trans (hp _ le_rfl))
        ((szL_le_pow_of_le hd (n := 2 * U + 2 * h + 3) ?_).trans (hp _ le_rfl)) rfl
      · have := length_olc_le (hrc (T.rows.getD (p / T.M) (Sum.inl ())))
        omega
      · have := length_olc_le (hcolU (T.rowT (T.rows.getD (p / T.M) (Sum.inl ())) (p % T.M)).2)
        omega

end Col

/-! ### The appended slots of a completion -/

section Completion

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  (Od : OddDetectorData d) (G₀ : BimFunctor d F)
  (e : 𝟙_ (NaturalComponent Od.Xs Od.gens) ⟶ 𝟙_ (NaturalComponent Od.Xs Od.gens))
  [Fact (UnitProj (tcDagger Od.Xs Od.gens) e)]
  {κ : Type} [Fintype κ] (R : κ → TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (D : Bool → TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (z : TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y))
  (gc : GradedChecks (d := DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs) e.hom))
    (symMoveGens e R D (listedGens Gs)))
  (inp : GradedInputs (symMoveGens e R D (listedGens Gs)) gc) [Fintype inp.ι]
  {x : OddInts} {c : SheetCode} {w : PrimCert} (I : OddColumnInputs x c w Od G₀)
  (UB : UnitBridges (DaggerKaroubi.monoidalDagger (naturalDagger Od.Xs))
    (𝟙 (𝟙_ (TargetRanges (naturalDagger Od.Xs)))))
  (hz : 𝟙 z = 0)
  (hO2 : 2 ≤ (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b)) (gOb Od e R D Gs gc inp (brObs Od UB))).length)
  (RT : I.RealTable)
  (T : GradTab (tcSymReal Od G₀ e) R D z
    (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b)) (gOb Od e R D Gs gc inp (brObs Od UB))) Gs)
  (hci : T.CutIns)
  (hk : 0 < F.k) (N₀ : ℕ) {prm : PairInts} {bnd : SkelInts → ℕ} (s₀ : Shape) (A₀ : ℕ → FM)
  (hF : SkelFacts (tcSymReal Od G₀ e) R D hz prm bnd (oddDecl I.cc I.iota) Gs s₀ A₀)

local notation "TL" => tlOf Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF
local notation "CP" => colPre Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk s₀ A₀
local notation "DP" => decPart Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF
local notation "GT" => GradTab.gtlOf T hz F.k []

/-- **The size of the entries of the appended slots of a completion**: `N₀ - |s₀|` padded slots of the column and
decoding parts and the slots of the graded table, each within `X` with literal entries within `Lt`. -/
theorem tlNorm_le {X Lt Gl : ℕ} (hCP : ∀ h ∈ CP, SlotLe X Lt h) (hDP : ∀ h ∈ DP, SlotLe X Lt h)
    (hGT : ∀ h ∈ GT, SlotLe X Lt h) (hGl : (GT).length ≤ Gl) (hN : s₀.mats.length + ((CP) ++ (DP)).length ≤ N₀) :
    tyNorm (.list Bal.Prog.slotT) ((TL).map DSlot.entry) ≤ (N₀ + Gl) * (2 * X + Lt + 2) := by
  have hall : ∀ h ∈ TL, SlotLe X Lt h := by
    intro h hh
    unfold tlOf padSlots at hh
    rcases List.mem_append.1 hh with hh | hh
    · rcases List.mem_append.1 hh with hh | hh
      · rcases List.mem_append.1 hh with hh | hh
        · exact hCP h hh
        · exact hDP h hh
      · rw [List.eq_of_mem_replicate hh]
        exact slotLe_empty
    · exact hGT h hh
  refine (tyNorm_entries_le _ hall).trans (Nat.mul_le_mul_right _ ?_)
  unfold tlOf padSlots
  rw [List.length_append, length_pre_padSlots hN]
  omega

end Completion

/-! ### The letter lists of the encoding blocks -/

/-- The number of leaves on a stack of words. -/
def stackLeaves (st : List (Word ℕ)) : ℕ := (st.map wleaves).sum

/-- **Every token adds at most one leaf** to the stack of the reading of postfix word tokens. -/
theorem foldl_wstep_leaves : ∀ (l : List ℕ) (st st' : List (Word ℕ)), l.foldl wstep (some st) = some st' →
    stackLeaves st' ≤ stackLeaves st + l.length
  | [], st, st', h => by
    simp only [List.foldl_nil, Option.some.injEq] at h
    subst h
    simp
  | c :: l, st, st', h => by
    simp only [List.foldl_cons] at h
    rcases c with _ | _ | c
    · have := foldl_wstep_leaves l _ st' h
      simp only [stackLeaves, List.map_cons, List.sum_cons, wleaves, List.length_cons] at this ⊢
      omega
    · rcases st with _ | ⟨v, _ | ⟨u, st⟩⟩
      · rw [show wstep (some []) 1 = none from rfl, Prog.foldl_wstep_none] at h
        cases h
      · rw [show wstep (some [v]) 1 = none from rfl, Prog.foldl_wstep_none] at h
        cases h
      · have := foldl_wstep_leaves l _ st' h
        simp only [stackLeaves, List.map_cons, List.sum_cons, wleaves, List.length_cons] at this ⊢
        omega
    · have := foldl_wstep_leaves l _ st' h
      simp only [stackLeaves, List.map_cons, List.sum_cons, wleaves, List.length_cons] at this ⊢
      omega

/-- The decoded word of a list has at most `max 1 |u|` leaves. -/
theorem wleaves_decW_le (u : List ℕ) : wleaves (decW u) ≤ max 1 u.length := by
  unfold decW
  split
  · rename_i w h
    have := foldl_wstep_leaves u [] [w] h
    simp only [stackLeaves, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this
    omega
  · exact le_max_left _ _

/-- Decoding the letters of a word keeps its number of leaves. -/
theorem wleaves_wdec {α : Type} (f : ℕ → Option α) : ∀ W : Word ℕ, wleaves (wdec f W) = wleaves W
  | .empty => rfl
  | .letter c => by
    show wleaves ((f c).elim .empty .letter) = 1
    cases f c <;> rfl
  | .tensor U V => by
    show wleaves (wdec f U) + wleaves (wdec f V) = wleaves U + wleaves V
    rw [wleaves_wdec f U, wleaves_wdec f V]

/-- Numbering the letters of a word keeps its number of leaves. -/
theorem wleaves_wN {n : ℕ} : ∀ U : Word (Fin n), wleaves (wN U) = wleaves U
  | .empty => rfl
  | .letter _ => rfl
  | .tensor U V => by
    show wleaves (wN U) + wleaves (wN V) = wleaves U + wleaves V
    rw [wleaves_wN U, wleaves_wN V]

/-- The code list of a word has one entry per leaf. -/
theorem length_wcode {α : Type} (code : α → ℕ) : ∀ U : Word α, (wcode code U).length = wleaves U
  | .empty => rfl
  | .letter _ => rfl
  | .tensor U V => by
    rw [wcode, List.length_append, length_wcode code U, length_wcode code V]
    rfl

/-- Normalizing a code list does not change the number of leaves of its decoded word. -/
theorem wleaves_decW_nrm (s : Shape) (u : List ℕ) : wleaves (decW (Prog.nrm s u)) = wleaves (decW u) := by
  rw [Prog.nrm_eq, decW_encW, wleaves_wN, Shape.canonS, wleaves_wdec]

/-- The block letter list has one more entry than the number of leaves of the decoded word. -/
theorem length_blkNl (s : Shape) (k : ℕ) (u : List ℕ) : (blkNl s k u).length = 1 + wleaves (decW u) := by
  rw [blkNl, List.length_append]
  show [s.rcode (s.odec k)].length + (wcode s.scode (s.canonS u)).length = _
  rw [List.length_singleton, length_wcode, Shape.canonS, wleaves_wdec]

/-- **A step of the encoding blocks adds at most `Be + 1` leaves** to the word of a block, for blocks of the shape
with at most `Be` tokens. -/
theorem blkLeaf_leaves (s : Shape) (bas : List ℕ) {Be : ℕ} (hBe : 1 ≤ Be) (he : ∀ e ∈ s.eall, e.2.1.length ≤ Be)
    (c k : ℕ) (u : List ℕ) : ∀ p ∈ blkLeaf s bas c k u, wleaves (decW p.2.1) ≤ wleaves (decW u) + (Be + 1) := by
  intro p hp
  unfold blkLeaf at hp
  split_ifs at hp with h1 h2 h3
  · rw [List.mem_singleton.1 hp]
    show wleaves (decW (Prog.nrm s u)) ≤ _
    rw [wleaves_decW_nrm]
    omega
  · rw [List.mem_singleton.1 hp]
    show wleaves (decW ([c - 1 + 2] ++ Prog.nrm s u ++ [1])) ≤ _
    rw [Prog.nrm_eq, show [c - 1 + 2] ++ encW (wN (s.canonS u)) ++ [1] =
      encW (.tensor (.letter (c - 1)) (wN (s.canonS u))) from rfl, decW_encW]
    show 1 + wleaves (wN (s.canonS u)) ≤ _
    rw [wleaves_wN, Shape.canonS, wleaves_wdec]
    omega
  · obtain ⟨e, hem, rfl⟩ := List.mem_map.1 hp
    show wleaves (decW (Prog.nrm s e.2.1 ++ Prog.nrm s u ++ [1])) ≤ _
    rw [Prog.nrm_eq, Prog.nrm_eq, show encW (wN (s.canonS e.2.1)) ++ encW (wN (s.canonS u)) ++ [1] =
      encW (.tensor (wN (s.canonS e.2.1)) (wN (s.canonS u))) from rfl, decW_encW]
    show wleaves (wN (s.canonS e.2.1)) + wleaves (wN (s.canonS u)) ≤ _
    rw [wleaves_wN, wleaves_wN, Shape.canonS, Shape.canonS, wleaves_wdec, wleaves_wdec]
    have := wleaves_decW_le e.2.1
    have := he e (Shape.mem_eall s hem)
    omega
  · rw [List.mem_singleton.1 hp]
    show wleaves (decW (Prog.nrm s u)) ≤ _
    rw [wleaves_decW_nrm]
    omega

/-- Each pass of the encoding blocks adds at most `Be + 1` leaves per code. -/
theorem blkPass_leaves (s : Shape) (bas : List ℕ) {Be : ℕ} (hBe : 1 ≤ Be) (he : ∀ e ∈ s.eall, e.2.1.length ≤ Be) :
    ∀ (cs : List ℕ) (ts : List BlkD) (J : ℕ), (∀ t ∈ ts, wleaves (decW t.2.1) ≤ J) →
      ∀ q ∈ blkPass s bas cs ts, wleaves (decW q.2.1) ≤ J + cs.length * (Be + 1)
  | [], ts, J, hts, q, hq => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hq
    show wleaves (decW (Prog.nrm s t.2.1)) ≤ _
    rw [wleaves_decW_nrm]
    have := hts t ht
    omega
  | [c], ts, J, hts, q, hq => by
    obtain ⟨t, ht, hq⟩ := List.mem_flatMap.1 hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    have := blkLeaf_leaves s bas hBe he c t.1 t.2.1 p hp
    have := hts t ht
    simp only [List.length_singleton]
    show wleaves (decW p.2.1) ≤ _
    omega
  | c :: d :: l, ts, J, hts, q, hq => by
    have ih := blkPass_leaves s bas hBe he (d :: l) (ts.flatMap (blkStep s bas c (d :: l))) (J + (Be + 1))
      (fun t ht => by
        obtain ⟨t', ht', ht⟩ := List.mem_flatMap.1 ht
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht
        have := blkLeaf_leaves s bas hBe he c t'.1 t'.2.1 p hp
        have := hts t' ht'
        show wleaves (decW p.2.1) ≤ _
        omega) q hq
    simp only [List.length_cons] at ih ⊢
    nlinarith

/-- **The words of the encoding blocks** of a code list of `m` codes have at most `1 + m (Be + 1)` leaves. -/
theorem encBlocks_leaves (s : Shape) (bas : List ℕ) {Be : ℕ} (hBe : 1 ≤ Be) (he : ∀ e ∈ s.eall, e.2.1.length ≤ Be)
    (cs : List ℕ) : ∀ q ∈ encBlocks s bas cs, wleaves (decW q.2.1) ≤ 1 + cs.length * (Be + 1) := by
  intro q hq
  obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
  exact blkPass_leaves s bas hBe he cs _ 1 (fun t ht => by
    rw [List.mem_singleton.1 ht]
    exact le_rfl) q' hq'

/-! ### The decoding slots -/

section Dec

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {O : List (BimCat F)}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}

namespace GradTab

variable (T : GradTab G R D z O Gs)

variable (hz : 𝟙 z = 0) (hci : T.CutIns) {prm : PairInts} {bnd : SkelInts → ℕ} {hs : List DSlot} {s₀ : Shape}
  {A₀ : ℕ → FM} (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) (hk : 0 < F.k) {tl₀ : List DSlot}
  {ex₀ : List (List MTok × List MTok)} {bas : List ℕ}
  (hb₀ : RowsEnc.BasisOK (s := s₀.extend tl₀ ex₀) (A := s₀.extendA A₀ tl₀) bas)

/-- The size of a balanced object is at most `(Dm + 1)` raised to the number of its letters. -/
theorem osz_le {Dm : ℕ} (hd : ∀ c, (extData G R D hz O).dimU c ≤ Dm) (X : BalObj (extA G R D z O)) :
    (BalData.flatCat (extData G R D hz O)).osz X ≤ (Dm + 1) ^ (wflatU X.word).length :=
  szL_le_pow _ (Dm := Dm + 1) (fun c => (hd c).trans (Nat.le_succ _)) _

/-- **The decoding slots at a column word and the tested word** are within `rℓ + (Dm + 1) ((B + 1)^(2 + Wa (Be + 1))
(Dm + 1)^(E S + 2))`: the bridge letter, the blocks of the skeleton within `B` of the encodings of the answer summands
of at most `Wa` leaves, and the strand of the reduced string of at most `E` input letters of strings of at most `S`
letters. -/
theorem slotLe_decTlAt {Dm B Be Wa E S : ℕ} (hd : ∀ c, (extData G R D hz O).dimU c ≤ Dm)
    (hcd : ∀ c, s₀.cdim c ≤ B) (hBe : 1 ≤ Be) (he : ∀ e ∈ s₀.eall, e.2.1.length ≤ Be)
    (hv : ∀ z, (T.inp.v z).length ≤ S) (rℓ : ℕ) (Mℓ cv : FM) (lx ly : List (Option (Bool ⊕ Empty)))
    (i k : T.br.I) (p q : List T.br.I) (hE : (GradRd.cutLsI T.br (Cut.flatW (rnest lx)) i k p).length ≤ E)
    (hWa : ∀ h : (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp
        ((GradRd.cutLsI T.br (Cut.flatW (rnest lx)) i k p).map hci.ιc))).map (FactorsC.cl T.gc.Φ))).2 =
        (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp
          ((GradRd.cutLsI T.br (Cut.flatW (rnest ly)) i k q).map hci.ιc))).map (FactorsC.cl T.gc.Φ))).2,
      (∀ u, wleaves ((T.ansSrc (T.ansPaths h)).P u) ≤ Wa) ∧ ∀ v, wleaves ((T.ansTgt (T.ansPaths h)).P v) ≤ Wa) :
    ∀ sl ∈ T.decTlAt hz hci hF hk hb₀ rℓ Mℓ cv lx ly i k p q,
      SlotLe (rℓ + (Dm + 1) * ((B + 1) ^ (2 + Wa * (Be + 1)) * (Dm + 1) ^ (S * E + 2))) 0 sl := by
  -- the three factors of the size of a decoding slot
  have hDb : ∀ i' : T.br.I, (BalData.flatCat (extData G R D hz O)).osz (T.br.Db i') ≤ (Dm + 1) := by
    intro i'
    refine (osz_le hz hd _).trans (le_of_eq ?_)
    rw [T.hD i']
    simp [wflatU]
  have hblk : ∀ (cs : List ℕ), cs.length ≤ Wa → ∀ qb ∈ encBlocks s₀ bas cs,
      s₀.csz (blkNl s₀ qb.1 qb.2.1) ≤ (B + 1) ^ (2 + Wa * (Be + 1)) := by
    intro cs hcs qb hqb
    have h1 := encBlocks_leaves s₀ bas hBe he cs qb hqb
    have h2 : (blkNl s₀ qb.1 qb.2.1).length ≤ 2 + Wa * (Be + 1) := by
      rw [length_blkNl]
      have := Nat.mul_le_mul_right (Be + 1) hcs
      omega
    exact szL_le_pow_of_le hcd h2
  have hV : ∀ {es es' : List T.inp.ι} (P : T.AnsPaths es es'), es.length ≤ E → ∀ k' : T.br.I,
      (BalData.flatCat (extData G R D hz O)).osz ((Spaces.Graded.strS T.gc.ltr P.PM.last).V ⊗ T.br.Db' k') ≤
        (Dm + 1) ^ (S * E + 2) := by
    intro es es' P hes k'
    refine (osz_le hz hd _).trans (Nat.pow_le_pow_right (by omega) ?_)
    have e₁ : (T.br.Db' k').word = .letter (T.cD' k') := by rw [T.hD' k']
    show (wflatU ((Spaces.Graded.strS T.gc.ltr P.PM.last).V.word.tensor (T.br.Db' k').word)).length ≤ _
    rw [e₁]
    simp only [wflatU, List.length_append, List.length_cons, List.length_nil]
    rw [T.length_wflatU_strS]
    have h1 := length_last_le P.PM
    have h2 := Graded.length_nstr_inWord (gc := T.gc) (gi := T.inp) hv es
    have h3 := Nat.mul_le_mul_left S hes
    omega
  have hes : ((GradRd.cutLsI T.br (Cut.flatW (rnest lx)) i k p).map hci.ιc).length ≤ E := by
    rw [List.length_map]
    exact hE
  intro sl hsl
  unfold decTlAt at hsl
  split_ifs at hsl with h
  · obtain ⟨hWs, hWt⟩ := hWa h
    rcases List.mem_append.1 hsl with hsl | hsl
    · obtain ⟨v, -, hsl⟩ := List.mem_flatMap.1 hsl
      obtain ⟨qb, hqb, rfl⟩ := List.mem_map.1 hsl
      refine slotLe_none (by show rℓ ≤ _; omega) ?_ rfl
      show (BalData.flatCat (extData G R D hz O)).osz (T.br.Db i) * (s₀.csz (blkNl s₀ qb.1 qb.2.1) *
        (BalData.flatCat (extData G R D hz O)).osz ((Spaces.Graded.strS T.gc.ltr (T.ansPaths h).PM.last).V ⊗
          T.br.Db' k)) ≤ _
      have hc : ((BalData.flatCat (extData G R D hz O)).ol
          (real (gl (extR G R D z O) (extD G R D z O)) ((T.ansTgt (T.ansPaths h)).P v))).length ≤ Wa := by
        rw [ol_extData_len hz]
        exact hWt v
      have := Nat.mul_le_mul (hDb i) (Nat.mul_le_mul (hblk _ hc qb hqb) (hV (T.ansPaths h) hes k))
      omega
    · obtain ⟨u, -, hsl⟩ := List.mem_flatMap.1 hsl
      obtain ⟨pb, hpb, rfl⟩ := List.mem_map.1 hsl
      have o3 : 0 < (Dm + 1) * ((B + 1) ^ (2 + Wa * (Be + 1)) * (Dm + 1) ^ (S * E + 2)) := by positivity
      refine slotLe_none ?_ (by show 1 ≤ _; omega) rfl
      show (BalData.flatCat (extData G R D hz O)).osz (T.br.Db i) * (s₀.csz (blkNl s₀ pb.1 pb.2.1) *
        (BalData.flatCat (extData G R D hz O)).osz ((Spaces.Graded.strS T.gc.ltr (T.ansPaths h).PM.last).V ⊗
          T.br.Db' k)) ≤ _
      have hc : ((BalData.flatCat (extData G R D hz O)).ol
          (real (gl (extR G R D z O) (extD G R D z O)) ((T.ansSrc (T.ansPaths h)).P u))).length ≤ Wa := by
        rw [ol_extData_len hz]
        exact hWs u
      have := Nat.mul_le_mul (hDb i) (Nat.mul_le_mul (hblk _ hc pb hpb) (hV (T.ansPaths h) hes k))
      omega
  · cases hsl

end GradTab

end Dec

end SymPlGH.Decision.Compile.Bal.OddCol
