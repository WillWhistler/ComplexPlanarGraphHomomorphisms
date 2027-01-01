module

public import SymPlGH.Decision.Compile.Bal.OddCol.GradWit
public import SymPlGH.Decision.Compile.Bal.OddCol.GradRdInst
public import SymPlGH.Decision.Bounded.SkelSize
public import SymPlGH.Decision.Compile.Bal.Graded.SumLen

/-!
# The size of the grading part of a graded table

Theorem 45.2, with Section 44 and Theorem 44.4; ill-typed descriptions are discarded:
the grading part of a certificate of the sorted odd branch lists the factors, the outer letters,
the basis, the grading letters, the wraps, the rules, the input letters, the bridges and the requests of the
memberships, each by sizes, codes and slot indices; the completion adds the requests. At a graded table whose
components are within the size parameters `TabSz` (`GradTab.Sizes`: the letters of the shape, the outer letters and
their sizes, the reference, the factors, the summands and leaves of the presented objects, the letters of their
objects and of the input objects, the strings of the input letters), every natural number and list length of the
grading part is at most `gpM0` or a bound of the requests (`tyMax_gpartOf_le`), so the grading part without requests
has size at most `gpB` (`tyNorm_gpart_le`), a computable function of the parameters (`gpB_computable`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Spaces.Graded SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open SymPlGH.Algorithm.Language SymPlGH.Decision.Bounded

universe u v

/-! ### Lists, words and rules -/

/-- There are at most `4 n²` exchange rules. -/
theorem length_exchRules_le (n : ℕ) : (exchRules n).length ≤ 4 * n * n := by
  unfold exchRules
  have h := length_flatMap_le (List.range n) (fun i => (List.range i).flatMap fun j =>
      [true, false].flatMap fun s => [true, false].map fun s' => ((0, (i, s), (j, s')) : RuleC)) (M := n * 4)
    (fun i hi => by
      refine (length_flatMap_le _ _ (M := 4) fun j _ => by simp).trans ?_
      rw [List.length_range]
      exact Nat.mul_le_mul_right 4 (List.mem_range.1 hi).le)
  rw [List.length_range] at h
  calc _ ≤ n * (n * 4) := h
    _ = 4 * n * n := by ring

/-- There are at most two cancellation rules per factor. -/
theorem length_cancelRules_le (fac : List ℕ) : (cancelRules fac).length ≤ 2 * fac.length := by
  unfold cancelRules
  refine (length_flatMap_le _ _ (M := 2) fun i _ => ?_).trans (by rw [List.length_range, Nat.mul_comm])
  split_ifs <;> simp

/-- There is at most one deletion rule per factor. -/
theorem length_delRules_le (fac : List ℕ) : (delRules fac).length ≤ fac.length := by
  unfold delRules
  refine (length_flatMap_le _ _ (M := 1) fun i _ => ?_).trans (by rw [List.length_range, Nat.mul_one])
  split_ifs <;> simp

/-- The bound on the number of legal rule codes. -/
def rulesB (nF : ℕ) : ℕ := 4 * nF * nF + 3 * nF

/-- The number of enumerated rules is at most `rulesB` of the number of factors. -/
theorem length_allRules_le (fac : List ℕ) : (allRules fac).length ≤ rulesB fac.length := by
  unfold allRules rulesB
  have h1 := length_exchRules_le fac.length
  have h2 := length_cancelRules_le fac
  have h3 := length_delRules_le fac
  simp only [List.length_append]
  omega

/-- The rule bound `rulesB` is monotone. -/
theorem rulesB_mono {a b : ℕ} (h : a ≤ b) : rulesB a ≤ rulesB b := by
  unfold rulesB
  have := Nat.mul_le_mul (Nat.mul_le_mul_left 4 h) h
  omega

/-- Every listed rule has kind at most two and factor indices at most the number of factors. -/
theorem mem_allRules_le {fac : List ℕ} {x : RuleC} (hx : x ∈ allRules fac) :
    x.1 ≤ 2 ∧ x.2.1.1 ≤ fac.length ∧ x.2.2.1 ≤ fac.length := by
  simp only [allRules, List.mem_append] at hx
  rcases hx with (hx | hx) | hx
  · simp only [exchRules, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_map, List.not_mem_nil,
      or_false] at hx
    obtain ⟨i, hi, j, hj, s, -, s', -, rfl⟩ := hx
    exact ⟨by norm_num, show i ≤ fac.length from hi.le, show j ≤ fac.length by omega⟩
  · simp only [cancelRules, List.mem_flatMap, List.mem_range] at hx
    obtain ⟨i, hi, hx⟩ := hx
    split_ifs at hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> exact ⟨by norm_num, hi.le, Nat.zero_le _⟩
    · exact absurd hx List.not_mem_nil
  · simp only [delRules, List.mem_flatMap, List.mem_range] at hx
    obtain ⟨i, hi, hx⟩ := hx
    split_ifs at hx
    · rw [List.mem_singleton] at hx
      subst hx
      exact ⟨by norm_num, hi.le, Nat.zero_le _⟩
    · exact absurd hx List.not_mem_nil

/-! ### The numbers of code values -/

/-- The largest number of a letter code is its factor index. -/
theorem tyMax_letC (l : LetC) : tyMax letCT l = l.1 := by
  simp [tyMax]

/-- The largest number of a rule code is at most `M` when its entries are. -/
theorem tyMax_ruleC_le {x : RuleC} {M : ℕ} (h1 : x.1 ≤ M) (h2 : x.2.1.1 ≤ M) (h3 : x.2.2.1 ≤ M) :
    tyMax ruleCT x ≤ M :=
  tyMax_prod_le h1 (tyMax_prod_le (by rw [tyMax_letC]; exact h2) (by rw [tyMax_letC]; exact h3))

/-- The largest number of an integer list is at most `M` when its length and absolute values are. -/
theorem tyMax_ints_le {l : List ℤ} {M : ℕ} (h1 : l.length ≤ M) (h2 : ∀ x ∈ l, x.natAbs ≤ M) :
    tyMax (.list .int) l ≤ M := tyMax_list_le h1 h2

/-- The largest number of a summand code is at most `M` when its entries are. -/
theorem tyMax_sumC_le {s : SumC} {M : ℕ} (h1 : s.1.length ≤ M) (h2 : ∀ c ∈ s.1, c ≤ M) (h3 : s.2 ≤ M) :
    tyMax sumCT s ≤ M := tyMax_prod_le (tyMax_nats_le h1 h2) h3

/-- The largest number of a presentation code is at most `M` when its entries are. -/
theorem tyMax_presC_le {pc : PresC} {M : ℕ} (h1 : pc.1.length ≤ M) (h2 : ∀ c ∈ pc.1, c ≤ M)
    (h3 : tyMax (.list sumCT) pc.2 ≤ M) : tyMax presCT pc ≤ M :=
  tyMax_prod_le (tyMax_nats_le h1 h2) h3

/-- The code type of an operation of a generated expression. -/
abbrev gopT : Ty := .prod .nat (.prod .nat (.list .nat))

/-- The largest number of a bounded operation is at most `M`. -/
theorem tyMax_op_le {op : GOp} {M Ms L cb : ℕ} (h : OpLe Ms L cb op) (h8 : 8 ≤ M) (hs : Ms ≤ M) (hL : L ≤ M)
    (hc : cb ≤ M) : tyMax gopT op ≤ M :=
  tyMax_prod_le (h.1.trans h8) (tyMax_prod_le ((h.2.1.le).trans hs)
    (tyMax_nats_le (h.2.2.1.trans hL) fun x hx => (h.2.2.2 x hx).trans hc))

/-- The largest number of a list of bounded operations is at most `M`. -/
theorem tyMax_ops_le {ops : List GOp} {M Ms L cb : ℕ} (hlen : ops.length ≤ M)
    (h : ∀ op ∈ ops, OpLe Ms L cb op) (h8 : 8 ≤ M) (hs : Ms ≤ M) (hL : L ≤ M) (hc : cb ≤ M) :
    tyMax (.list gopT) ops ≤ M :=
  tyMax_list_le hlen fun op hop => tyMax_op_le (h op hop) h8 hs hL hc

/-! ### The size parameters of a graded table -/

/-- **The size parameters of a graded table**: the letters of the shape `nT`, the outer letters `nO`, the sizes of
the letters and the reference `Dm`, the factors `nF` and their orders `fB`, the summands, input letters and bridge
indices `N`, the leaves of the summands and the letters of the presented and input objects `W`, the strings of the
input letters `S`. -/
structure TabSz where
  nT : ℕ
  nO : ℕ
  Dm : ℕ
  nF : ℕ
  fB : ℕ
  N : ℕ
  W : ℕ
  S : ℕ

section Tab

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {O : List (BimCat F)}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}

/-- **A presented object within the parameters**: at most `N` summands of at most `W` leaves, and an object of at most
`W` letters. -/
def PresB (N W : ℕ)
    (P : PObj (genWordCat (BalObj.monoidalDagger (extA G R D z O)) (listedGens (extGens G R D z O Gs)))) : Prop :=
  Fintype.card P.ι ≤ N ∧ (∀ q, wleaves (P.P q) ≤ W) ∧ (wflatU P.X.word).length ≤ W

namespace GradTab

/-- **The components of a graded table within the size parameters** (Section 44 and Theorem 44.4): the letters of the
shape and their sizes, the outer letters and their sizes, the reference, the factors and their orders, the input
letters and the bridge indices, the presented wraps at the codes of the shape, the objects `B_r` of the legal rule
codes and the objects `A_Z` of the input letters, the input objects and the strings of the input letters. -/
structure Sizes (T : GradTab G R D z O Gs) (P : TabSz) : Prop where
  nT : (bimDims G R D z).length ≤ P.nT
  dims : ∀ c ∈ bimDims G R D z, c ≤ P.Dm
  nO : O.length ≤ P.nO
  outer : ∀ M ∈ O, Fintype.card M.bim.ι ≤ P.Dm
  k : F.k ≤ P.Dm
  nF : T.fac.length ≤ P.nF
  fB : ∀ f ∈ T.fac, f ≤ P.fB
  nZ : T.nZ ≤ P.N
  nI : T.nI ≤ P.N
  N1 : 1 ≤ P.N
  W1 : 1 ≤ P.W
  wrap : ∀ a, PresB P.N P.W (T.gc.ltr a).W.unit.obj ∧ ∀ l, PresB P.N P.W ((T.gc.ltr a).W.letter l).obj
  rule : ∀ r h, PresB P.N P.W (T.gc.Rs.B r h)
  ans : ∀ z, PresB P.N P.W (T.inp.A z)
  inZ : ∀ i, (wflatU (T.inp.Z i).word).length ≤ P.W
  str : ∀ i, (T.exps i).length ≤ P.S ∧ ∀ e ∈ T.exps i, e.natAbs ≤ P.S
  strV : ∀ i, (T.inp.v i).length ≤ P.S

variable {T : GradTab G R D z O Gs} {P : TabSz}

/-- The presented object of the empty word is within all positive size parameters. -/
theorem presB_ofWord_empty {N W : ℕ} (hN : 1 ≤ N) (hW : 1 ≤ W) :
    PresB (G := G) (R := R) (D := D) (z := z) (O := O) (Gs := Gs) N W
      (PObj.ofWord (genWordCat (BalObj.monoidalDagger (extA G R D z O)) (listedGens (extGens G R D z O Gs)))
        .empty) :=
  ⟨by simpa using hN, fun _ => hW, by show (wflatU (Word.empty : Word ℕ)).length ≤ W; simpa using hW⟩

/-- Under the size facts, the wrap object of a graded letter at a code satisfies the presentation
    bound. -/
theorem Sizes.wrapObj (hH : T.Sizes P) (a : GLetter T.gc.Φ.n) (c : ℕ) : PresB P.N P.W (T.wrapObj a c) := by
  unfold GradTab.wrapObj
  split
  · exact (hH.wrap a).1
  · exact (hH.wrap a).2 _

/-- Under the size facts, the object `B_r` of a rule satisfies the presentation bound. -/
theorem Sizes.ruleB (hH : T.Sizes P) (x : RuleC) : PresB P.N P.W (T.ruleB x) := by
  unfold GradTab.ruleB
  split_ifs
  · exact hH.rule _ _
  · exact presB_ofWord_empty hH.N1 hH.W1

/-- Under the size facts, the object `A` of an input letter satisfies the presentation bound. -/
theorem Sizes.ansA (hH : T.Sizes P) (zi : ℕ) : PresB P.N P.W (T.ansA zi) := by
  unfold GradTab.ansA
  split_ifs
  · exact hH.ans _
  · exact presB_ofWord_empty hH.N1 hH.W1

variable (T : GradTab G R D z O Gs)

/-- The table has two letters for each factor. -/
theorem length_lets : T.lets.length = 2 * T.fac.length := by
  have h : ∀ l : List (Fin T.gc.Φ.n), (l.flatMap fun i => [(i, true), (i, false)]).length = 2 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
      simp only [List.length_cons, List.length_nil]
      omega
  unfold lets
  rw [h, List.length_finRange, FactorsC.length_fac]

/-- The factor index of every grading letter is below the number of factors. -/
theorem mem_lets_fst (a : GLetter T.gc.Φ.n) : (FactorsC.cl T.gc.Φ a).1 < T.fac.length := by
  rw [FactorsC.length_fac]
  exact a.1.isLt

end GradTab

/-- **The bound on the listed maps of a graded table.** -/
def itemsB (P : TabSz) : ℕ :=
  2 * P.nF * (4 + (P.nT + 1) * P.N) + rulesB P.nF * (P.N + 3) + P.N * (P.N + 3) + P.N

/-- **The bound on the slot offsets of a grading part** after `N₀`. -/
def offSB (P : TabSz) : ℕ := P.Dm + P.nO * (2 * P.Dm) + itemsB P

namespace GradTab

variable (T : GradTab G R D z O Gs) {P : TabSz}

/-- The number of items of a letter is at most `4 + (nT + 1) N`. -/
theorem length_letItems_le (hH : T.Sizes P) (a : GLetter T.gc.Φ.n) :
    (T.letItems a).length ≤ 4 + (P.nT + 1) * P.N := by
  unfold letItems
  rw [List.length_append]
  have h := length_flatMap_le (List.range ((bimDims G R D z).length + 1))
    (fun c => (List.range (Fintype.card (T.wrapObj a c).ι)).map (GItem.wrapJ a c)) (M := P.N)
    (fun c hc => by
      rw [List.length_map, List.length_range]
      exact (hH.wrapObj a c).1)
  rw [List.length_range] at h
  have h2 : ((bimDims G R D z).length + 1) * P.N ≤ (P.nT + 1) * P.N :=
    Nat.mul_le_mul_right _ (Nat.succ_le_succ hH.nT)
  simp only [List.length_cons, List.length_nil] at h ⊢
  omega

/-- The number of items of a rule is at most `N + 3`. -/
theorem length_ruleItems_le (hH : T.Sizes P) (x : RuleC) :
    (T.ruleItems x).length ≤ P.N + 3 := by
  unfold ruleItems
  simp only [List.length_append, List.length_map, List.length_range, List.length_cons, List.length_nil]
  have := (hH.ruleB x).1
  omega

/-- The number of items of an answer is at most `N + 3`. -/
theorem length_ansItems_le (hH : T.Sizes P) (zi : ℕ) :
    (T.ansItems zi).length ≤ P.N + 3 := by
  unfold ansItems
  simp only [List.length_append, List.length_map, List.length_range, List.length_cons, List.length_nil]
  have := (hH.ansA zi).1
  omega

/-- The number of items of the table is at most the item bound `itemsB P`. -/
theorem length_items_le (hH : T.Sizes P) : T.items.length ≤ itemsB P := by
  unfold items itemsB
  simp only [List.length_append, List.length_map, List.length_range]
  have h1 := length_flatMap_le T.lets T.letItems (M := 4 + (P.nT + 1) * P.N) fun a _ => T.length_letItems_le hH a
  have h2 := length_flatMap_le (allRules T.fac) T.ruleItems (M := P.N + 3) fun x _ => T.length_ruleItems_le hH x
  have h3 := length_flatMap_le (List.range T.nZ) T.ansItems (M := P.N + 3) fun zi _ =>
    T.length_ansItems_le hH zi
  rw [T.length_lets, List.length_range] at *
  have e1 : 2 * T.fac.length * (4 + (P.nT + 1) * P.N) ≤ 2 * P.nF * (4 + (P.nT + 1) * P.N) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hH.nF)
  have e2 : (allRules T.fac).length * (P.N + 3) ≤ rulesB P.nF * (P.N + 3) :=
    Nat.mul_le_mul_right _ ((length_allRules_le T.fac).trans (rulesB_mono hH.nF))
  have e3 : T.nZ * (P.N + 3) ≤ P.N * (P.N + 3) := Nat.mul_le_mul_right _ hH.nZ
  have e4 := hH.nI
  omega

/-- Under the size facts, the scalar offset at every `k ≤ P.Dm` is at most `offSB P`. -/
theorem offS_le (hH : T.Sizes P) {k : ℕ} (hk : k ≤ P.Dm) : offS (O := O) T k ≤ offSB P := by
  unfold offS offI offSB
  have h1 := T.length_items_le hH
  have h2 : O.length * (2 * k) ≤ P.nO * (2 * P.Dm) := Nat.mul_le_mul hH.nO (Nat.mul_le_mul_left 2 hk)
  omega

/-- The index of every item is at most the base index plus the slot offset. -/
theorem idx_le_offS (k N₀ : ℕ) (it : GItem T.gc.Φ.n) : T.idx k N₀ it ≤ N₀ + offS (O := O) T k := by
  unfold idx offS
  have := List.idxOf_le_length (a := it) (l := T.items)
  omega

end GradTab

/-! ### The numbers of the grading part -/

/-- **The bound on the numbers and lengths of a grading part** except its requests, with slots after `N₀`. -/
def gpM0 (P : TabSz) (N₀ : ℕ) : ℕ :=
  N₀ + offSB P + P.nT + P.nO + P.Dm + P.nF + P.fB + P.N + P.W + P.S + 2 * P.nF * (P.nT + 1) + rulesB P.nF + 2

namespace GradTab

variable (T : GradTab G R D z O Gs) (hz : 𝟙 z = 0) {P : TabSz}

/-- The index of every item is within the grading part bound. -/
theorem idx_le_gpM0 (hH : T.Sizes P) {k : ℕ} (hk : k ≤ P.Dm) (N₀ : ℕ) (it : GItem T.gc.Φ.n) :
    T.idx k N₀ it ≤ gpM0 P N₀ := by
  have h1 := T.idx_le_offS k N₀ it
  have h2 := T.offS_le hH hk
  unfold gpM0
  omega

/-- The letter list of a realized word in the extended data has as many entries as the word has
    leaves. -/
theorem ol_extData_len (X : Word (Bool ⊕ κ)) :
    ((extData G R D hz O).flatCat.ol (real (gl (extR G R D z O) (extD G R D z O)) X)).length = wleaves X := by
  rw [ol_extGl O hz X, gcodes, List.length_map, ← wleaves_eq_length]

/-- The codes of every realized word over the extended letters are at most the number of letters. -/
theorem ol_extData_code (X : Word (Bool ⊕ κ)) :
    ∀ c ∈ (extData G R D hz O).flatCat.ol (real (gl (extR G R D z O) (extD G R D z O)) X),
      c ≤ (bimDims G R D z).length := fun c hc => by
  rw [ol_extGl O hz X] at hc
  exact gcodes_le_bimDims G R D X c hc

/-- **The summands of a presented object within the parameters** are within `M`. -/
theorem tyMax_presSums_le {M : ℕ}
    (Q : PObj (genWordCat (BalObj.monoidalDagger (extA G R D z O)) (listedGens (extGens G R D z O Gs))))
    (idx : ℕ → ℕ) (hc : Fintype.card Q.ι ≤ M) (hl : ∀ q, wleaves (Q.P q) ≤ M)
    (hcode : (bimDims G R D z).length ≤ M) (hidx : ∀ q, idx q ≤ M) :
    tyMax (.list sumCT) (presSums (Db := extData G R D hz O) Q idx) ≤ M := by
  unfold presSums
  refine tyMax_list_le (by rw [List.length_map, List.length_range]; exact hc) fun y hy => ?_
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
  have hq' : q < Fintype.card Q.ι := List.mem_range.1 hq
  refine tyMax_sumC_le ?_ ?_ (hidx q)
  · simp only [hq', ↓reduceDIte]
    exact (ol_extData_len hz _).le.trans (hl _)
  · intro c hcm
    simp only [hq', ↓reduceDIte] at hcm
    exact (ol_extData_code hz _ c hcm).trans hcode

end GradTab

/-- The code type of an outer letter. -/
abbrev outerCT : Ty := .prod .nat (.prod (.list .nat) (.list .nat))

/-- The largest number of the outer entries is at most `M` under the stated bounds. -/
theorem tyMax_outerEntries_le (Db : BalData) (nT m k N₀ M : ℕ) (hm : m ≤ M) (hk : k ≤ M)
    (hd : ∀ e ∈ outerEntries Db nT m k N₀, e.1 ≤ M) (hi : N₀ + k + m * (2 * k) ≤ M) :
    tyMax (.list outerCT) (outerEntries Db nT m k N₀) ≤ M := by
  refine tyMax_list_le (by unfold outerEntries; rw [List.length_map, List.length_range]; exact hm) fun e he => ?_
  have he' := he
  unfold outerEntries at he'
  obtain ⟨m', hm', rfl⟩ := List.mem_map.1 he'
  have hm'' : m' < m := List.mem_range.1 hm'
  have hmk : m' * (2 * k) + 2 * k ≤ m * (2 * k) := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hm''
  refine tyMax_prod_le (hd _ he) (tyMax_prod_le ?_ ?_)
  · refine tyMax_nats_le (by rw [List.length_map, List.length_range]; exact hk) fun x hx => ?_
    obtain ⟨i, hi', rfl⟩ := List.mem_map.1 hx
    have := List.mem_range.1 hi'
    omega
  · refine tyMax_nats_le (by rw [List.length_map, List.length_range]; exact hk) fun x hx => ?_
    obtain ⟨i, hi', rfl⟩ := List.mem_map.1 hx
    have := List.mem_range.1 hi'
    omega

namespace GradTab

variable (T : GradTab G R D z O Gs) (hz : 𝟙 z = 0) {P : TabSz}

/-- Twice the number of factors is at most twice the number of factors times `nT + 1`. -/
theorem two_nF_le (P : TabSz) : 2 * P.nF ≤ 2 * P.nF * (P.nT + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

/-- The largest number of the factor list is within the grading part bound. -/
theorem tyMax_fac_le (hH : T.Sizes P) (N₀ : ℕ) : tyMax (.list .nat) T.fac ≤ gpM0 P N₀ :=
  tyMax_nats_le (by have := hH.nF; unfold gpM0; omega) fun f hf => by have := hH.fB f hf; unfold gpM0; omega

/-- The largest number of the outer entries of the grading part is within its bound. -/
theorem tyMax_outer_le (hH : T.Sizes P) {k : ℕ} (hk : k ≤ P.Dm) (N₀ : ℕ) (ms : List MemC) :
    tyMax (.list outerCT) (T.gpartOf hz k N₀ ms).outer ≤ gpM0 P N₀ := by
  have hsz := T.outer_sizes_gpartOf hz k N₀ ms
  rw [outer_gpartOf] at hsz ⊢
  have hoff := T.offS_le hH hk
  have hO := hH.nO
  refine tyMax_outerEntries_le _ _ _ _ _ _ (by unfold gpM0; omega) (by unfold gpM0; omega) (fun e he => ?_) ?_
  · have h1 : e.1 ∈ O.map fun M => Fintype.card M.bim.ι := hsz ▸ List.mem_map.2 ⟨e, he, rfl⟩
    obtain ⟨M, hM, he1⟩ := List.mem_map.1 h1
    have := hH.outer M hM
    unfold gpM0
    omega
  · have : O.length * (2 * k) + k ≤ offS (O := O) T k := by unfold offS offI; omega
    unfold gpM0
    omega

/-- The largest number of the basis list of the grading part is within its bound. -/
theorem tyMax_basis_le (hH : T.Sizes P) {k : ℕ} (hk : k ≤ P.Dm) (N₀ : ℕ) (ms : List MemC) :
    tyMax (.list .nat) (T.gpartOf hz k N₀ ms).basis ≤ gpM0 P N₀ := by
  rw [basis_gpartOf]
  have hoff := T.offS_le hH hk
  have hk' : k ≤ offS (O := O) T k := by unfold offS offI; omega
  refine tyMax_nats_le (by rw [List.length_map, List.length_range]; unfold gpM0; omega) fun x hx => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  have := List.mem_range.1 hi
  unfold gpM0
  omega

/-- The code type of a grading letter. -/
abbrev gletCT : Ty := .prod letCT (.prod (.prod .nat .nat) (.prod (.prod .nat (.prod .nat .nat)) .nat))

/-- The largest number of a grading letter code is at most `M` when its entries are. -/
theorem tyMax_gletC_le {l : LetC} {c₁ c₂ i₁ i₂ i₃ i₄ M : ℕ} (hl : l.1 ≤ M) (h₁ : c₁ ≤ M) (h₂ : c₂ ≤ M)
    (j₁ : i₁ ≤ M) (j₂ : i₂ ≤ M) (j₃ : i₃ ≤ M) (j₄ : i₄ ≤ M) :
    tyMax gletCT (l, (c₁, c₂), (i₁, i₂, i₃), i₄) ≤ M :=
  tyMax_prod_le (by rw [tyMax_letC]; exact hl) (tyMax_prod_le (tyMax_prod_le h₁ h₂)
    (tyMax_prod_le (tyMax_prod_le j₁ (tyMax_prod_le j₂ j₃)) j₄))

/-- The largest number of the letters of the grading part is within its bound. -/
theorem tyMax_lets_le (hH : T.Sizes P) (hT : T.Fits) {k : ℕ} (hk : k ≤ P.Dm) (N₀ : ℕ) (ms : List MemC) :
    tyMax (.list gletCT) (T.gpartOf hz k N₀ ms).lets ≤ gpM0 P N₀ := by
  show tyMax (.list gletCT) (T.lets.map fun a => (FactorsC.cl T.gc.Φ a, (T.cS a + 1, T.cSb a + 1),
    (T.idx k N₀ (.cup a), T.idx k N₀ (.lam a), T.idx k N₀ (.lamI a)), T.idx k N₀ (.cupR a))) ≤ _
  have h2 := two_nF_le P
  have hl : T.lets.length ≤ gpM0 P N₀ := by rw [T.length_lets]; have := hH.nF; unfold gpM0; omega
  refine tyMax_list_le (by rw [List.length_map]; exact hl) fun y hy => ?_
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hy
  have hcs := hT.s a
  have hnT := hH.nT
  have hnO := hH.nO
  have hnF := hH.nF
  have hf := T.mem_lets_fst a
  have e₀ : (FactorsC.cl T.gc.Φ a).1 ≤ gpM0 P N₀ := by unfold gpM0; omega
  have e₁ : T.cS a + 1 ≤ gpM0 P N₀ := by unfold gpM0; omega
  have e₂ : T.cSb a + 1 ≤ gpM0 P N₀ := by unfold gpM0; omega
  exact tyMax_gletC_le e₀ e₁ e₂ (T.idx_le_gpM0 hH hk N₀ _) (T.idx_le_gpM0 hH hk N₀ _) (T.idx_le_gpM0 hH hk N₀ _)
    (T.idx_le_gpM0 hH hk N₀ _)
/-- The code type of a wrap presentation. -/
abbrev wrapCT : Ty := .prod .nat (.prod .nat (.list sumCT))

/-- The largest number of a wrap code is at most `M` when its entries are. -/
theorem tyMax_wrapC_le {a c M : ℕ} {ss : List SumC} (ha : a ≤ M) (hc : c ≤ M) (hs : tyMax (.list sumCT) ss ≤ M) :
    tyMax wrapCT (a, c, ss) ≤ M :=
  tyMax_prod_le ha (tyMax_prod_le hc hs)

/-- The largest number of the wraps of the grading part is within its bound. -/
theorem tyMax_wraps_le (hH : T.Sizes P) {k : ℕ} (hk : k ≤ P.Dm) (N₀ : ℕ) (ms : List MemC) :
    tyMax (.list wrapCT) (T.gpartOf hz k N₀ ms).wraps ≤ gpM0 P N₀ := by
  show tyMax (.list wrapCT) (T.lets.zipIdx.flatMap (fun p => (List.range ((bimDims G R D z).length + 1)).map fun c =>
      (p.2, c, presSums (Db := extData G R D hz O) (T.wrapObj p.1 c) (fun q => T.idx k N₀ (.wrapJ p.1 c q))))) ≤ _
  have h2 := two_nF_le P
  have hnT := hH.nT
  have hnF := hH.nF
  have hl : (T.lets.zipIdx.flatMap (fun p => (List.range ((bimDims G R D z).length + 1)).map fun c =>
      (p.2, c, presSums (Db := extData G R D hz O) (T.wrapObj p.1 c) (fun q => T.idx k N₀ (.wrapJ p.1 c q))))).length ≤
      gpM0 P N₀ := by
    refine (length_flatMap_le _ _ (M := (bimDims G R D z).length + 1) fun p _ => by simp).trans ?_
    rw [List.length_zipIdx, T.length_lets]
    have : 2 * T.fac.length * ((bimDims G R D z).length + 1) ≤ 2 * P.nF * (P.nT + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 hnF) (Nat.succ_le_succ hnT)
    unfold gpM0
    omega
  refine tyMax_list_le hl fun y hy => ?_
  obtain ⟨p, hp, hy⟩ := List.mem_flatMap.1 hy
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
  have hc' : c ≤ (bimDims G R D z).length := Nat.lt_succ_iff.1 (List.mem_range.1 hc)
  have hp2 : p.2 < T.lets.length := by have := (List.mem_zipIdx hp).2.1; omega
  rw [T.length_lets] at hp2
  have hW := hH.wrapObj p.1 c
  have e₁ : p.2 ≤ gpM0 P N₀ := by unfold gpM0; omega
  have hnTM : P.nT ≤ gpM0 P N₀ := by unfold gpM0; omega
  have e₂ : c ≤ gpM0 P N₀ := hc'.trans (hnT.trans hnTM)
  have e₃ : Fintype.card (T.wrapObj p.1 c).ι ≤ gpM0 P N₀ := by have := hW.1; unfold gpM0; omega
  have e₄ : ∀ q, wleaves ((T.wrapObj p.1 c).P q) ≤ gpM0 P N₀ := fun q => by have := hW.2.1 q; unfold gpM0; omega
  have e₅ : (bimDims G R D z).length ≤ gpM0 P N₀ := by unfold gpM0; omega
  exact tyMax_wrapC_le e₁ e₂ (tyMax_presSums_le hz _ _ e₃ e₄ e₅ fun q => T.idx_le_gpM0 hH hk N₀ _)
/-- The code type of a rule entry. -/
abbrev rulCT : Ty := .prod ruleCT (.prod presCT (.prod .nat (.prod .nat .nat)))

/-- The largest number of a rule entry is at most `M` when its entries are. -/
theorem tyMax_rulC_le {x : RuleC} {pc : PresC} {i₁ i₂ i₃ M : ℕ} (hx : tyMax ruleCT x ≤ M) (hp : tyMax presCT pc ≤ M)
    (j₁ : i₁ ≤ M) (j₂ : i₂ ≤ M) (j₃ : i₃ ≤ M) : tyMax rulCT (x, pc, i₁, i₂, i₃) ≤ M :=
  tyMax_prod_le hx (tyMax_prod_le hp (tyMax_prod_le j₁ (tyMax_prod_le j₂ j₃)))

/-- The codes of the object of every listed rule lie within the letters and outer letters. -/
theorem codes_ruleB (hT : T.Fits) {x : RuleC} (hx : x ∈ allRules T.fac) :
    ∀ c ∈ wflatU (T.ruleB x).X.word, c ≤ (bimDims G R D z).length + O.length := by
  unfold ruleB
  simp only [hx, ↓reduceDIte]
  exact hT.B _ _

/-- The largest number of the rules of the grading part is within its bound. -/
theorem tyMax_rules_le (hH : T.Sizes P) (hT : T.Fits) {k : ℕ} (hk : k ≤ P.Dm) (N₀ : ℕ) (ms : List MemC) :
    tyMax (.list rulCT) (T.gpartOf hz k N₀ ms).rules ≤ gpM0 P N₀ := by
  rw [rules_gpartOf]
  have hnT := hH.nT
  have hnO := hH.nO
  have hnF := hH.nF
  have hlen : ((allRules T.fac).map (T.ruleEntry hz k N₀)).length ≤ gpM0 P N₀ := by
    rw [List.length_map]
    have := (length_allRules_le T.fac).trans (rulesB_mono hnF)
    unfold gpM0
    omega
  refine tyMax_list_le hlen fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  obtain ⟨h1, h2, h3⟩ := mem_allRules_le hx
  have hR := hH.ruleB x
  have e₁ : x.1 ≤ gpM0 P N₀ := by unfold gpM0; omega
  have e₂ : x.2.1.1 ≤ gpM0 P N₀ := by unfold gpM0; omega
  have e₃ : x.2.2.1 ≤ gpM0 P N₀ := by unfold gpM0; omega
  have e₄ : (wflatU (T.ruleB x).X.word).length ≤ gpM0 P N₀ := by have := hR.2.2; unfold gpM0; omega
  have e₅ : ∀ c ∈ wflatU (T.ruleB x).X.word, c ≤ gpM0 P N₀ := fun c hc => by
    have := T.codes_ruleB hT hx c hc
    unfold gpM0
    omega
  have e₆ : Fintype.card (T.ruleB x).ι ≤ gpM0 P N₀ := by have := hR.1; unfold gpM0; omega
  have e₇ : ∀ q, wleaves ((T.ruleB x).P q) ≤ gpM0 P N₀ := fun q => by have := hR.2.1 q; unfold gpM0; omega
  have e₈ : (bimDims G R D z).length ≤ gpM0 P N₀ := by unfold gpM0; omega
  exact tyMax_rulC_le (tyMax_ruleC_le e₁ e₂ e₃)
    (tyMax_presC_le e₄ e₅ (tyMax_presSums_le hz _ _ e₆ e₇ e₈ fun q => T.idx_le_gpM0 hH hk N₀ _))
    (T.idx_le_gpM0 hH hk N₀ _) (T.idx_le_gpM0 hH hk N₀ _) (T.idx_le_gpM0 hH hk N₀ _)
/-- The code type of an input letter. -/
abbrev ansCT : Ty := .prod (.list .nat) (.prod (.list .int) (.prod presCT (.prod .nat (.prod .nat .nat))))

/-- The largest number of the answers of the grading part is within its bound. -/
theorem tyMax_ans_le (hH : T.Sizes P) (hT : T.Fits) {k : ℕ} (hk : k ≤ P.Dm) (N₀ : ℕ) (ms : List MemC) :
    tyMax (.list ansCT) (T.gpartOf hz k N₀ ms).ans ≤ gpM0 P N₀ := by
  show tyMax (.list ansCT) ((List.range T.nZ).map (fun zi => (if h : zi < T.nZ then
        (extData G R D hz O).flatCat.ol (T.inp.Z (T.eZ ⟨zi, h⟩)) else [],
      if h : zi < T.nZ then T.exps (T.eZ ⟨zi, h⟩) else [],
      presC (Db := extData G R D hz O) (T.ansA zi) (fun q => T.idx k N₀ (.ansJ zi q)),
      T.idx k N₀ (.ansE zi), T.idx k N₀ (.ansC zi), T.idx k N₀ (.ansCI zi)))) ≤ _
  have hnT := hH.nT
  have hnO := hH.nO
  have hidx := fun it => T.idx_le_gpM0 hH hk N₀ it
  refine tyMax_list_le (by rw [List.length_map, List.length_range]; have := hH.nZ; unfold gpM0; omega)
    fun y hy => ?_
  obtain ⟨zi, hzi, rfl⟩ := List.mem_map.1 hy
  have hzi' : zi < T.nZ := List.mem_range.1 hzi
  have hA := hH.ansA zi
  have hS := hH.str (T.eZ ⟨zi, hzi'⟩)
  refine tyMax_prod_le ?_ (tyMax_prod_le ?_ (tyMax_prod_le ?_ (tyMax_prod_le (hidx _)
    (tyMax_prod_le (hidx _) (hidx _)))))
  · simp only [hzi', ↓reduceDIte]
    refine tyMax_nats_le ?_ fun c hc => ?_
    · show (wflatU (T.inp.Z (T.eZ ⟨zi, hzi'⟩)).word).length ≤ _
      have := hH.inZ (T.eZ ⟨zi, hzi'⟩)
      unfold gpM0
      omega
    · have := hT.Z (T.eZ ⟨zi, hzi'⟩) c hc
      unfold gpM0
      omega
  · simp only [hzi', ↓reduceDIte]
    exact tyMax_ints_le (by have := hS.1; unfold gpM0; omega) fun e he => by
      have := hS.2 e he
      unfold gpM0
      omega
  · have hA' : T.ansA zi = T.inp.A (T.eZ ⟨zi, hzi'⟩) := by unfold ansA; simp only [hzi', ↓reduceDIte]
    refine tyMax_presC_le ?_ ?_ ?_
    · show (wflatU (T.ansA zi).X.word).length ≤ _
      have := hA.2.2
      unfold gpM0
      omega
    · intro c hc
      have hc' : c ∈ wflatU (T.inp.A (T.eZ ⟨zi, hzi'⟩)).X.word := by rw [← hA']; exact hc
      have := hT.A _ c hc'
      unfold gpM0
      omega
    · exact tyMax_presSums_le hz _ _ (by have := hA.1; unfold gpM0; omega)
        (fun q => by have := hA.2.1 q; unfold gpM0; omega) (by unfold gpM0; omega) (fun q => hidx _)

/-- The code type of a bridge. -/
abbrev brgCT : Ty := .prod .nat (.prod .nat (.prod (.prod .nat .nat) .nat))

/-- The largest number of a bridge code is at most `M` when its entries are. -/
theorem tyMax_brgC_le {a b c e f M : ℕ} (ha : a ≤ M) (hb : b ≤ M) (hc : c ≤ M) (he : e ≤ M) (hf : f ≤ M) :
    tyMax brgCT (a, b, (c, e), f) ≤ M :=
  tyMax_prod_le ha (tyMax_prod_le hb (tyMax_prod_le (tyMax_prod_le hc he) hf))

/-- The largest number of the bridges of the grading part is within its bound. -/
theorem tyMax_brg_le (hH : T.Sizes P) (hT : T.Fits) {k : ℕ} (hk : k ≤ P.Dm) (N₀ : ℕ) (ms : List MemC) :
    tyMax (.list brgCT) (T.gpartOf hz k N₀ ms).brg ≤ gpM0 P N₀ := by
  show tyMax (.list brgCT) ((List.range T.nI).map (fun i => (0,
      if h : i < T.nI then (T.eI.symm (T.br.o (T.eI ⟨i, h⟩))).val else 0,
      (if h : i < T.nI then T.cD (T.eI ⟨i, h⟩) + 1 else 0, if h : i < T.nI then T.cD' (T.eI ⟨i, h⟩) + 1 else 0),
      T.idx k N₀ (.brgA i)))) ≤ _
  have hnT := hH.nT
  have hnO := hH.nO
  have hnI := hH.nI
  have hlen : T.nI ≤ gpM0 P N₀ := by unfold gpM0; omega
  refine tyMax_list_le (by rw [List.length_map, List.length_range]; exact hlen) fun y hy => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
  have hi' : i < T.nI := List.mem_range.1 hi
  have hD := hT.D (T.eI ⟨i, hi'⟩)
  have hv := (T.eI.symm (T.br.o (T.eI ⟨i, hi'⟩))).isLt
  have e₁ : (T.eI.symm (T.br.o (T.eI ⟨i, hi'⟩))).val ≤ gpM0 P N₀ := by unfold gpM0; omega
  have e₂ : T.cD (T.eI ⟨i, hi'⟩) + 1 ≤ gpM0 P N₀ := by unfold gpM0; omega
  have e₃ : T.cD' (T.eI ⟨i, hi'⟩) + 1 ≤ gpM0 P N₀ := by unfold gpM0; omega
  simp only [hi', ↓reduceDIte]
  exact tyMax_brgC_le (Nat.zero_le _) e₁ e₂ e₃ (T.idx_le_gpM0 hH hk N₀ _)
/-- The code type of the requests. -/
abbrev memsCT : Ty := .list (.list gopT)

/-- **The numbers and lengths of a grading part** are within `gpM0` and the bound of its requests. -/
theorem tyMax_gpartOf_le (hH : T.Sizes P) (hT : T.Fits) {k : ℕ} (hk : k ≤ P.Dm) (N₀ : ℕ) (ms : List MemC)
    {Mms : ℕ} (hms : tyMax memsCT ms ≤ Mms) :
    tyMax gPartT (T.gpartOf hz k N₀ ms) ≤ gpM0 P N₀ + Mms := by
  have e : ∀ {x : ℕ}, x ≤ gpM0 P N₀ → x ≤ gpM0 P N₀ + Mms := fun h => h.trans (Nat.le_add_right _ _)
  refine tyMax_prod_le (e (T.tyMax_fac_le hH N₀)) (tyMax_prod_le (e (T.tyMax_outer_le hz hH hk N₀ ms))
    (tyMax_prod_le (e (T.tyMax_basis_le hz hH hk N₀ ms)) (tyMax_prod_le (e (T.tyMax_lets_le hz hH hT hk N₀ ms))
    (tyMax_prod_le (e (T.tyMax_wraps_le hz hH hk N₀ ms)) (tyMax_prod_le (e (T.tyMax_rules_le hz hH hT hk N₀ ms))
    (tyMax_prod_le (e (T.tyMax_ans_le hz hH hT hk N₀ ms)) (tyMax_prod_le (e (T.tyMax_brg_le hz hH hT hk N₀ ms))
    (hms.trans (Nat.le_add_left _ _)))))))))

end GradTab

/-! ### The size of the grading part -/

/-- **The size bound of a grading part** (Bgp of the odd column supply). -/
def gpB (P : TabSz) (N₀ : ℕ) : ℕ := tyBound gPartT (gpM0 P N₀)

namespace GradTab

variable (T : GradTab G R D z O Gs) (hz : 𝟙 z = 0) {P : TabSz}

/-- **The size of the grading part of a graded table** (Theorem 45.2 with Section 44): at a graded table within
the parameters, whose codes fit its letter table, the grading part without requests (the completion adds them) has
size at most `gpB`. -/
theorem tyNorm_gpart_le (hH : T.Sizes P) (hT : T.Fits) (N₀ : ℕ) :
    tyNorm gPartT (T.gpartOf hz F.k N₀ []) ≤ gpB P N₀ := by
  have h := T.tyMax_gpartOf_le hz hH hT hH.k N₀ [] (Mms := 0) (by simp [tyMax])
  exact tyNorm_le_tyBound gPartT _ h

end GradTab

end Tab

/-! ### Monotonicity and computability of the bound -/

/-- The size parameters of a graded table as a tuple. -/
def TabSz.ofTuple (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : TabSz :=
  ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2⟩

section Comp

open Primrec

abbrev GpArg : Type := (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ

/-- `gpM0` is primitive recursive as a function of the tuple of its arguments. -/
theorem gpM0_primrec : Primrec fun x : GpArg => gpM0 (TabSz.ofTuple x.1) x.2 := by
  have hT : Primrec fun x : GpArg => x.1.1 := fst.comp fst
  have hO : Primrec fun x : GpArg => x.1.2.1 := fst.comp (snd.comp fst)
  have hD : Primrec fun x : GpArg => x.1.2.2.1 := fst.comp (snd.comp (snd.comp fst))
  have hF : Primrec fun x : GpArg => x.1.2.2.2.1 := fst.comp (snd.comp (snd.comp (snd.comp fst)))
  have hB : Primrec fun x : GpArg => x.1.2.2.2.2.1 := fst.comp (snd.comp (snd.comp (snd.comp (snd.comp fst))))
  have hN : Primrec fun x : GpArg => x.1.2.2.2.2.2.1 :=
    fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp fst)))))
  have hW : Primrec fun x : GpArg => x.1.2.2.2.2.2.2.1 :=
    fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp fst))))))
  have hS : Primrec fun x : GpArg => x.1.2.2.2.2.2.2.2 :=
    snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp fst))))))
  have h0 : Primrec fun x : GpArg => x.2 := snd
  have add := Primrec.nat_add
  have mul := Primrec.nat_mul
  have hR := add.comp (mul.comp (mul.comp (const 4) hF) hF) (mul.comp (const 3) hF)
  have hI := add.comp (add.comp (add.comp (mul.comp (mul.comp (const 2) hF) (add.comp (const 4)
    (mul.comp (add.comp hT (const 1)) hN))) (mul.comp hR (add.comp hN (const 3))))
    (mul.comp hN (add.comp hN (const 3)))) hN
  have hoff := add.comp (add.comp hD (mul.comp hO (mul.comp (const 2) hD))) hI
  have hM0 := add.comp (add.comp (add.comp (add.comp (add.comp (add.comp (add.comp (add.comp (add.comp (add.comp
    (add.comp (add.comp h0 hoff) hT) hO) hD) hF) hB) hN) hW) hS) (mul.comp (mul.comp (const 2) hF)
    (add.comp hT (const 1)))) hR) (const 2)
  exact hM0.of_eq fun x => by
    simp only [gpM0, offSB, itemsB, rulesB, TabSz.ofTuple]

/-- `gpB` is computable as a function of the tuple of its arguments. -/
theorem gpB_computable : Computable fun x : GpArg => gpB (TabSz.ofTuple x.1) x.2 :=
  ((tyBound_primrec gPartT).comp gpM0_primrec).to_comp.of_eq fun _ => rfl

end Comp

end SymPlGH.Decision.Compile.Bal.OddCol
