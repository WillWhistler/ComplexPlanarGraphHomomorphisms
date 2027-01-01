module

public import SymPlGH.Decision.Compile.Bal.OddCol.ReadTab
public import SymPlGH.Decision.Spaces.Graded.Realization

/-!
# The grading part of a graded table in the balanced data with outer letters

Section 43 with Section 44, completeness direction. The
graded data of the certificate are read in the balanced word category of the letters of the shape and the outer
letters (`GradTab`): graded checks and input letters over the listed generators carried into the balanced data
(`extGens`), bridges, the grading letters and the bridges as single letters, and the strings of the input letters in
normal form. From such a table and an index `N₀` after the padding of a completion:

* the appended slots of the grading part (`gtlOf`): the unit columns of the reference, the actions of the reference
  on the outer letters, the listed maps (`GItem`, `slotOf`: the two cups and the scalar `λ` with its inverse of every
  grading letter, the weighted presenting maps `√w_q j_q` of the presented wraps, of the objects `B_r` and `A_Z`, the
  isometries `R` and `e_Z` with their scalars, the bridges `a_i`), then the scalars of the witnesses;
* the grading part (`gpartOf`): its factors, outer letters, basis, grading letters, wraps, rules, input letters and
  bridges, every slot referred to by its index after `N₀`, and the witnesses of the memberships.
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

universe u v

/-! ### Presented objects as slots -/

section Pres

variable {Db : BalData} {L : Type} {Lf : L → BalObj Db.A} {T : WordCat Lf (BalObj.monoidalDagger Db.A)}

/-- The numbering of the summands of a presented object. -/
def presNum (P : PObj T) : Fin (Fintype.card P.ι) ≃ P.ι := (Fintype.equivFin P.ι).symm

/-- The weighted presenting map of a summand, `√w_q j_q`. -/
def presWj (P : PObj T) (q : P.ι) : P.X ⟶ real Lf (P.P q) := ((Real.sqrt (P.w q) : ℝ) : ℂ) • P.j q

/-- **The slot of the weighted presenting map of the summand number `q`.** -/
def presSlot (P : PObj T) (q : ℕ) : DSlot :=
  if h : q < Fintype.card P.ι then mapSlot Db (presWj P (presNum P ⟨q, h⟩)) else DSlot.empty

/-- Every presentation slot is boxed to its stated size. -/
theorem boxed_presSlot (P : PObj T) (q : ℕ) : Boxed (presSlot P q).1 (presSlot P q).2.1 (presSlot P q).2.2.2 := by
  unfold presSlot
  split_ifs
  · exact boxed_mapSlot Db _
  · exact DSlot.boxed_empty

/-- **The summands of a presented object as listed summands**: the letter list of each word and the slot of its
weighted presenting map, the slot of the summand number `q` given by `idx q`. -/
def presSums (P : PObj T) (idx : ℕ → ℕ) : List SumC :=
  (List.range (Fintype.card P.ι)).map fun q =>
    (if h : q < Fintype.card P.ι then Db.flatCat.ol (real Lf (P.P (presNum P ⟨q, h⟩))) else [], idx q)

/-- A presented object as a listed presented object: the letter list of the object and its listed summands. -/
def presC (P : PObj T) (idx : ℕ → ℕ) : PresC := (Db.flatCat.ol P.X, presSums P idx)

end Pres

/-! ### The graded table -/

section Tab

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)
  {κ : Type} [Fintype κ] (R : κ → C) (D : Bool → C) (z : C) (O : List (BimCat F))
  (Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y))

/-- **The carriers of the original problem** as letters of the balanced data with outer letters
(Theorem 44.2 and Section 43):
`W` and `Wᵛ` at the first two outer letters, the letters of the cut letters `L(X) = D'_i X D_k` (Section 44). -/
abbrev woD (b : Bool) : BalObj (extA G R D z O) := ⟨.letter ((bimDims G R D z).length + b.toNat)⟩

/-- The original problem has no remainder letters. -/
abbrev woR : Empty → BalObj (extA G R D z O) := Empty.elim

/-- **A graded table in the balanced data with outer letters** (Section 44): graded checks and input
letters over the listed generators carried into the balanced data, bridges for the carriers of the original problem,
numberings of the input letters and of the bridge indices, the grading letters and the bridges as single letters,
and the strings of the input letters as the strings of label exponents. -/
structure GradTab where
  gc : GradedChecks (d := BalObj.monoidalDagger (extA G R D z O)) (listedGens (extGens G R D z O Gs))
  inp : GradedInputs (listedGens (extGens G R D z O Gs)) gc
  br : Bridges (BalObj.monoidalDagger (extA G R D z O)) (woR G R D z O) (woD G R D z O)
  nZ : ℕ
  eZ : Fin nZ ≃ inp.ι
  nI : ℕ
  eI : Fin nI ≃ br.I
  cS : GLetter gc.Φ.n → ℕ
  cSb : GLetter gc.Φ.n → ℕ
  hS : ∀ a, (gc.ltr a).g.s = ⟨.letter (cS a)⟩
  hSb : ∀ a, (gc.ltr a).g.sb = ⟨.letter (cSb a)⟩
  cD : br.I → ℕ
  cD' : br.I → ℕ
  hD : ∀ i, br.Db i = ⟨.letter (cD i)⟩
  hD' : ∀ i, br.Db' i = ⟨.letter (cD' i)⟩
  exps : inp.ι → List ℤ
  hv : ∀ x, (inp.v x).map (FactorsC.cl gc.Φ) = ansStr (FactorsC.fac gc.Φ) (exps x)

namespace GradTab

variable {G R D z O Gs} (T : GradTab G R D z O Gs)

/-- The factors of the table. -/
abbrev fac : List ℕ := FactorsC.fac T.gc.Φ

/-- The grading letters in the order of `allLets`. -/
def lets : List (GLetter T.gc.Φ.n) := (List.finRange T.gc.Φ.n).flatMap fun i => [(i, true), (i, false)]

/-- The letter of a code of the alphabet: `0` the unit, `g + 1` the letter `g` of the shape. -/
def objLetter {n : ℕ} (e : κ ≃ Fin n) (c : ℕ) : Option (Bool ⊕ κ) := if c = 0 then none else ldec e (c - 1)

/-- **The presented wrap of a grading letter at an object code** (Section 44): the presentation of `F_s(1)` at the
code `0`, of `F_s(A)` at the code of a letter `A` of the shape. -/
def wrapObj (a : GLetter T.gc.Φ.n) (c : ℕ) : PObj (genWordCat (BalObj.monoidalDagger (extA G R D z O))
    (listedGens (extGens G R D z O Gs))) :=
  match objLetter (bimE G R D z) c with
  | none => (T.gc.ltr a).W.unit.obj
  | some l => ((T.gc.ltr a).W.letter l).obj

/-- The legal rule of a listed rule code. -/
def rule {x : RuleC} (h : x ∈ allRules T.fac) : Rule T.gc.Φ.n :=
  Classical.choose (FactorsC.exists_of_mem_allRules T.gc.Φ h)

/-- The rule decoded from a member of `allRules` is legal. -/
theorem rule_legal {x : RuleC} (h : x ∈ allRules T.fac) : (T.rule h).Legal T.gc.Φ :=
  (Classical.choose_spec (FactorsC.exists_of_mem_allRules T.gc.Φ h)).1

/-- The code of the rule decoded from a member of `allRules` is that member. -/
theorem cr_rule {x : RuleC} (h : x ∈ allRules T.fac) : FactorsC.cr T.gc.Φ (T.rule h) = x :=
  (Classical.choose_spec (FactorsC.exists_of_mem_allRules T.gc.Φ h)).2.symm

/-- **The presented object `B_r` of a listed rule code** (Section 44; the word `1` for a code outside the list). -/
def ruleB (x : RuleC) :
    PObj (genWordCat (BalObj.monoidalDagger (extA G R D z O)) (listedGens (extGens G R D z O Gs))) :=
  if h : x ∈ allRules T.fac then T.gc.Rs.B (T.rule h) (T.rule_legal h) else PObj.ofWord _ .empty

/-- The scalar `κ_r` of a listed rule code. -/
def ruleK (x : RuleC) : ℝ := if h : x ∈ allRules T.fac then T.gc.Rs.κ (T.rule h) (T.rule_legal h) else 1

/-- **The presented object `A_Z` of the input letter number `zi`** (Section 44). -/
def ansA (zi : ℕ) : PObj (genWordCat (BalObj.monoidalDagger (extA G R D z O)) (listedGens (extGens G R D z O Gs))) :=
  if h : zi < T.nZ then T.inp.A (T.eZ ⟨zi, h⟩) else PObj.ofWord _ .empty

/-- The scalar `c_Z` of the input letter number `zi`. -/
def ansC (zi : ℕ) : ℝ := if h : zi < T.nZ then T.inp.c (T.eZ ⟨zi, h⟩) else 1

end GradTab

/-- **The listed maps of the grading part** (Section 44): the cup `d_s`, the scalar `λ_s` and its inverse
and the second cup `c_s` of a grading letter; the summand `q` of the presented wrap of a grading letter at an object
code; the summand `q` of `B_r`, the isometry `R`, the scalar `κ_r` and its inverse of a rule code; the summand `q`
of `A_Z`, the embedding `e_Z`, the scalar `c_Z` and its inverse of an input letter; the bridge `a_i`. -/
inductive GItem (n : ℕ) where
  | cup (a : GLetter n)
  | lam (a : GLetter n)
  | lamI (a : GLetter n)
  | cupR (a : GLetter n)
  | wrapJ (a : GLetter n) (c q : ℕ)
  | ruleJ (x : RuleC) (q : ℕ)
  | ruleR (x : RuleC)
  | ruleK (x : RuleC)
  | ruleKI (x : RuleC)
  | ansJ (z q : ℕ)
  | ansE (z : ℕ)
  | ansC (z : ℕ)
  | ansCI (z : ℕ)
  | brgA (i : ℕ)
  deriving DecidableEq

namespace GradTab

variable {G R D z O Gs} (T : GradTab G R D z O Gs)

/-- The listed maps of a grading letter: its cups and scalars, then the summands of its presented wraps at the object
codes `0, …, |T|`. -/
def letItems (a : GLetter T.gc.Φ.n) : List (GItem T.gc.Φ.n) :=
  [.cup a, .lam a, .lamI a, .cupR a] ++ (List.range ((bimDims G R D z).length + 1)).flatMap fun c =>
    (List.range (Fintype.card (T.wrapObj a c).ι)).map (.wrapJ a c)

/-- The listed maps of a rule code: the summands of `B_r`, then `R`, `κ_r` and its inverse. -/
def ruleItems (x : RuleC) : List (GItem T.gc.Φ.n) :=
  (List.range (Fintype.card (T.ruleB x).ι)).map (.ruleJ x) ++ [.ruleR x, .ruleK x, .ruleKI x]

/-- The listed maps of an input letter: the summands of `A_Z`, then `e_Z`, `c_Z` and its inverse. -/
def ansItems (zi : ℕ) : List (GItem T.gc.Φ.n) :=
  (List.range (Fintype.card (T.ansA zi).ι)).map (.ansJ zi) ++ [.ansE zi, .ansC zi, .ansCI zi]

/-- **The listed maps of the grading part**, in the order of their slots. -/
def items : List (GItem T.gc.Φ.n) :=
  T.lets.flatMap T.letItems ++ (allRules T.fac).flatMap T.ruleItems ++ (List.range T.nZ).flatMap T.ansItems ++
    (List.range T.nI).map .brgA

variable (hz : 𝟙 z = 0)

/-- **The slot of a listed map**: the reading of the map in the balanced data with outer letters, or its scalar. -/
def slotOf : GItem T.gc.Φ.n → DSlot
  | .cup a => mapSlot (extData G R D hz O) (T.gc.ltr a).g.cup
  | .lam a => scalarSlot ((T.gc.ltr a).g.lam : ℂ)
  | .lamI a => scalarSlot (((T.gc.ltr a).g.lam : ℂ))⁻¹
  | .cupR a => mapSlot (extData G R D hz O) (T.gc.ltr a).cupR
  | .wrapJ a c q => presSlot (Db := extData G R D hz O) (T.wrapObj a c) q
  | .ruleJ x q => presSlot (Db := extData G R D hz O) (T.ruleB x) q
  | .ruleR x => if h : x ∈ allRules T.fac then
      mapSlot (extData G R D hz O) (T.gc.Rs.R (T.rule h) (T.rule_legal h)) else DSlot.empty
  | .ruleK x => scalarSlot (T.ruleK x : ℂ)
  | .ruleKI x => scalarSlot ((T.ruleK x : ℂ))⁻¹
  | .ansJ zi q => presSlot (Db := extData G R D hz O) (T.ansA zi) q
  | .ansE zi => if h : zi < T.nZ then mapSlot (extData G R D hz O) (T.inp.e (T.eZ ⟨zi, h⟩)) else DSlot.empty
  | .ansC zi => scalarSlot (T.ansC zi : ℂ)
  | .ansCI zi => scalarSlot ((T.ansC zi : ℂ))⁻¹
  | .brgA i => if h : i < T.nI then mapSlot (extData G R D hz O) (T.br.a (T.eI ⟨i, h⟩)) else DSlot.empty

/-- A slot chosen by a condition is boxed when each choice is. -/
theorem boxed_dite {p : Prop} [Decidable p] {s : p → DSlot} (hs : ∀ h, Boxed (s h).1 (s h).2.1 (s h).2.2.2) :
    Boxed (if h : p then s h else DSlot.empty).1 (if h : p then s h else DSlot.empty).2.1
      (if h : p then s h else DSlot.empty).2.2.2 := by
  by_cases h : p
  · simp only [h, ↓reduceDIte]; exact hs h
  · simp only [h, ↓reduceDIte]; exact DSlot.boxed_empty

/-- The slot of every item of the table is boxed at its listed dimensions. -/
theorem boxed_slotOf : ∀ it : GItem T.gc.Φ.n,
    Boxed (T.slotOf hz it).1 (T.slotOf hz it).2.1 (T.slotOf hz it).2.2.2
  | .cup _ => boxed_mapSlot _ _
  | .lam _ => boxed_scalarSlot _
  | .lamI _ => boxed_scalarSlot _
  | .cupR _ => boxed_mapSlot _ _
  | .wrapJ _ _ _ => boxed_presSlot _ _
  | .ruleJ _ _ => boxed_presSlot _ _
  | .ruleR _ => boxed_dite fun _ => boxed_mapSlot _ _
  | .ruleK _ => boxed_scalarSlot _
  | .ruleKI _ => boxed_scalarSlot _
  | .ansJ _ _ => boxed_presSlot _ _
  | .ansE _ => boxed_dite fun _ => boxed_mapSlot _ _
  | .ansC _ => boxed_scalarSlot _
  | .ansCI _ => boxed_scalarSlot _
  | .brgA _ => boxed_dite fun _ => boxed_mapSlot _ _

end GradTab

/-! ### The appended slots and the grading part -/

/-- **The action slots of the outer letters**: for each outer letter and each basis element of the reference, its
left and right action in balanced data, with the size of the letter. -/
def outerActSlots (Db : BalData) (nT m k : ℕ) : List DSlot :=
  (List.range m).flatMap fun m' => (List.range k).flatMap fun i =>
    [(Db.dimU (nT + 1 + m'), Db.dimU (nT + 1 + m'), none, Db.fL [nT + 1 + m'] i),
      (Db.dimU (nT + 1 + m'), Db.dimU (nT + 1 + m'), none, Db.fR [nT + 1 + m'] i)]

/-- The outer letters of a grading part: the size of each, and its action slots after `N₀ + k`. -/
def outerEntries (Db : BalData) (nT m k N₀ : ℕ) : List OuterC :=
  (List.range m).map fun m' => (Db.dimU (nT + 1 + m'),
    (List.range k).map (fun i => N₀ + k + m' * (2 * k) + 2 * i),
    (List.range k).map (fun i => N₀ + k + m' * (2 * k) + 2 * i + 1))

namespace GradTab

variable {G R D z O Gs} (T : GradTab G R D z O Gs) (hz : 𝟙 z = 0)

/-- **The appended slots of the grading part**: the unit columns of the reference, the actions of the reference on
the outer letters, the listed maps, then the scalars `sc` of the witnesses. -/
def gtlOf (k : ℕ) (sc : List ℂ) : List DSlot :=
  basisSlots k ++ outerActSlots (extData G R D hz O) (bimDims G R D z).length O.length k ++
    T.items.map (T.slotOf hz) ++ sc.map scalarSlot

/-- The index after `N₀` of the first listed map. -/
def offI (k : ℕ) : ℕ := k + O.length * (2 * k)

/-- **The slot index of a listed map** after `N₀`. -/
def idx (k N₀ : ℕ) (it : GItem T.gc.Φ.n) : ℕ := N₀ + offI (O := O) k + T.items.idxOf it

/-- The index after `N₀` of the first scalar of the witnesses. -/
def offS (k : ℕ) : ℕ := offI (O := O) k + T.items.length

/-- **The grading part of the table** (Section 44), its slots after `N₀` with a reference of dimension `k`, with
the witnesses `ms` of its memberships. -/
def gpartOf (k N₀ : ℕ) (ms : List MemC) : GPart :=
  (T.fac,
    outerEntries (extData G R D hz O) (bimDims G R D z).length O.length k N₀,
    (List.range k).map (N₀ + ·),
    T.lets.map (fun a => (FactorsC.cl T.gc.Φ a, (T.cS a + 1, T.cSb a + 1),
      (T.idx k N₀ (.cup a), T.idx k N₀ (.lam a), T.idx k N₀ (.lamI a)), T.idx k N₀ (.cupR a))),
    T.lets.zipIdx.flatMap (fun p => (List.range ((bimDims G R D z).length + 1)).map fun c =>
      (p.2, c, presSums (Db := extData G R D hz O) (T.wrapObj p.1 c) (fun q => T.idx k N₀ (.wrapJ p.1 c q)))),
    (allRules T.fac).map (fun x => (x, presC (Db := extData G R D hz O) (T.ruleB x) (fun q => T.idx k N₀ (.ruleJ x q)),
      T.idx k N₀ (.ruleR x), T.idx k N₀ (.ruleK x), T.idx k N₀ (.ruleKI x))),
    (List.range T.nZ).map (fun zi => (if h : zi < T.nZ then
        (extData G R D hz O).flatCat.ol (T.inp.Z (T.eZ ⟨zi, h⟩)) else [],
      if h : zi < T.nZ then T.exps (T.eZ ⟨zi, h⟩) else [],
      presC (Db := extData G R D hz O) (T.ansA zi) (fun q => T.idx k N₀ (.ansJ zi q)),
      T.idx k N₀ (.ansE zi), T.idx k N₀ (.ansC zi), T.idx k N₀ (.ansCI zi))),
    (List.range T.nI).map (fun i => (0,
      if h : i < T.nI then (T.eI.symm (T.br.o (T.eI ⟨i, h⟩))).val else 0,
      (if h : i < T.nI then T.cD (T.eI ⟨i, h⟩) + 1 else 0, if h : i < T.nI then T.cD' (T.eI ⟨i, h⟩) + 1 else 0),
      T.idx k N₀ (.brgA i))),
    ms)

end GradTab

end Tab

/-! ### The slots of the grading part -/

section ListLemmas

/-- In a flat map of lists of equal length `c`, entry `i c + j` is entry `j` of the image of entry
    `i`. -/
theorem getD_flatMap_eqLen {α β : Type*} (f : α → List β) {c : ℕ} (hf : ∀ x, (f x).length = c) (d : β) :
    ∀ (l : List α) (i : ℕ) (hi : i < l.length) (j : ℕ), j < c → (l.flatMap f).getD (i * c + j) d = (f l[i]).getD j d
  | [], _, hi, _, _ => absurd hi (by simp)
  | a :: l, 0, _, j, hj => by
    rw [List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getD_append _ _ _ _ (by rw [hf]; exact hj)]
    rfl
  | a :: l, i + 1, hi, j, hj => by
    rw [List.flatMap_cons, List.getD_append_right _ _ _ _ (by rw [hf]; nlinarith), hf,
      show (i + 1) * c + j - c = i * c + j by rw [Nat.add_mul, Nat.one_mul]; omega]
    exact getD_flatMap_eqLen f hf d l i (by simpa using hi) j hj

/-- If `f x` always has length `c`, then `l.flatMap f` has length `l.length * c`. -/
theorem length_flatMap_eqLen {α β : Type*} (f : α → List β) {c : ℕ} (hf : ∀ x, (f x).length = c) :
    ∀ l : List α, (l.flatMap f).length = l.length * c
  | [] => by simp
  | a :: l => by
    rw [List.flatMap_cons, List.length_append, hf, length_flatMap_eqLen f hf l, List.length_cons, Nat.add_mul,
      Nat.one_mul, Nat.add_comm]

end ListLemmas

/-- There are `2 k` action slots for each of the `m` outer letters. -/
theorem length_outerActSlots (Db : BalData) (nT m k : ℕ) : (outerActSlots Db nT m k).length = m * (2 * k) := by
  unfold outerActSlots
  rw [length_flatMap_eqLen _ (c := 2 * k) (fun m' => by
    rw [length_flatMap_eqLen _ (c := 2) (fun _ => rfl)]; simp [Nat.mul_comm]), List.length_range]

/-- The interleaved list of slot pairs has `L i` at index `2 i` and `Rt i` at index `2 i + 1`, for
    `i < k`. -/
theorem getD_slotPairs (L Rt : ℕ → DSlot) (k : ℕ) {i : ℕ} (hi : i < k) :
    ((List.range k).flatMap fun i => [L i, Rt i]).getD (2 * i) DSlot.empty = L i ∧
      ((List.range k).flatMap fun i => [L i, Rt i]).getD (2 * i + 1) DSlot.empty = Rt i := by
  have h2 : ∀ x : ℕ, ([L x, Rt x] : List DSlot).length = 2 := fun _ => rfl
  refine ⟨?_, ?_⟩
  · have := getD_flatMap_eqLen (fun i => [L i, Rt i]) h2 DSlot.empty (List.range k) i (by simpa using hi) 0
      (by omega)
    rw [show i * 2 + 0 = 2 * i by omega, List.getElem_range] at this
    exact this
  · have := getD_flatMap_eqLen (fun i => [L i, Rt i]) h2 DSlot.empty (List.range k) i (by simpa using hi) 1
      (by omega)
    rw [show i * 2 + 1 = 2 * i + 1 by omega, List.getElem_range] at this
    exact this

/-- The slot pairs list has length `2 k`. -/
theorem length_slotPairs (L Rt : ℕ → DSlot) (k : ℕ) : ((List.range k).flatMap fun i => [L i, Rt i]).length = 2 * k := by
  rw [length_flatMap_eqLen (fun i => [L i, Rt i]) (c := 2) (fun _ => rfl), List.length_range, Nat.mul_comm]

/-- The action slots of an outer letter are its flat left and right actions, in pairs. -/
theorem getD_outerActSlots (Db : BalData) (nT m k : ℕ) {m' i : ℕ} (hm : m' < m) (hi : i < k) :
    (outerActSlots Db nT m k).getD (m' * (2 * k) + 2 * i) DSlot.empty =
        (Db.dimU (nT + 1 + m'), Db.dimU (nT + 1 + m'), none, Db.fL [nT + 1 + m'] i) ∧
      (outerActSlots Db nT m k).getD (m' * (2 * k) + (2 * i + 1)) DSlot.empty =
        (Db.dimU (nT + 1 + m'), Db.dimU (nT + 1 + m'), none, Db.fR [nT + 1 + m'] i) := by
  let f : ℕ → List DSlot := fun m'' => (List.range k).flatMap fun i =>
    [(Db.dimU (nT + 1 + m''), Db.dimU (nT + 1 + m''), none, Db.fL [nT + 1 + m''] i),
      (Db.dimU (nT + 1 + m''), Db.dimU (nT + 1 + m''), none, Db.fR [nT + 1 + m''] i)]
  have hc : ∀ m'' : ℕ, (f m'').length = 2 * k := fun m'' => length_slotPairs _ _ k
  have hP := getD_slotPairs (fun i => (Db.dimU (nT + 1 + m'), Db.dimU (nT + 1 + m'), none, Db.fL [nT + 1 + m'] i))
    (fun i => (Db.dimU (nT + 1 + m'), Db.dimU (nT + 1 + m'), none, Db.fR [nT + 1 + m'] i)) k hi
  have e : outerActSlots Db nT m k = (List.range m).flatMap f := rfl
  rw [e]
  refine ⟨?_, ?_⟩
  · rw [getD_flatMap_eqLen f hc DSlot.empty (List.range m) m' (by simpa using hm) _ (by omega), List.getElem_range]
    exact hP.1
  · rw [getD_flatMap_eqLen f hc DSlot.empty (List.range m) m' (by simpa using hm) _ (by omega), List.getElem_range]
    exact hP.2

/-- Every action slot of an outer letter is boxed. -/
theorem boxed_outerActSlots (Db : BalData) (nT m k : ℕ) : ∀ h ∈ outerActSlots Db nT m k, Boxed h.1 h.2.1 h.2.2.2 := by
  intro h hh
  simp only [outerActSlots, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hh
  obtain ⟨m', -, i, -, rfl | rfl⟩ := hh
  · exact boxed_fL_bal Db _ i
  · exact boxed_fR_bal Db _ i

section TabSlots

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {O : List (BimCat F)}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}

namespace GradTab

variable (T : GradTab G R D z O Gs) (hz : 𝟙 z = 0) (k : ℕ) (sc : List ℂ)

/-- The tail of the grading slots has `offS T k + sc.length` entries. -/
theorem length_gtlOf : (T.gtlOf hz k sc).length = offS (O := O) T k + sc.length := by
  simp [gtlOf, offS, offI, basisSlots, length_outerActSlots, Nat.add_assoc]

/-- The `i`-th slot of the grading tail, for `i < k`, is the `i`-th basis slot. -/
theorem gtlOf_basis {i : ℕ} (hi : i < k) : (T.gtlOf hz k sc).getD i DSlot.empty = DSlot.basis k i := by
  unfold gtlOf
  rw [List.append_assoc, List.append_assoc, List.getD_append _ _ _ _ (by simpa [basisSlots] using hi)]
  simp [basisSlots, List.getD_eq_getElem?_getD, hi]

/-- The slots of the grading part after the basis slots are the action slots of the outer letters. -/
theorem gtlOf_outer {m' i : ℕ} (hm : m' < O.length) (hi : i < k) :
    (T.gtlOf hz k sc).getD (k + (m' * (2 * k) + 2 * i)) DSlot.empty =
        ((extData G R D hz O).dimU ((bimDims G R D z).length + 1 + m'),
          (extData G R D hz O).dimU ((bimDims G R D z).length + 1 + m'), none,
          (extData G R D hz O).fL [(bimDims G R D z).length + 1 + m'] i) ∧
      (T.gtlOf hz k sc).getD (k + (m' * (2 * k) + (2 * i + 1))) DSlot.empty =
        ((extData G R D hz O).dimU ((bimDims G R D z).length + 1 + m'),
          (extData G R D hz O).dimU ((bimDims G R D z).length + 1 + m'), none,
          (extData G R D hz O).fR [(bimDims G R D z).length + 1 + m'] i) := by
  have hb : (basisSlots k).length = k := by simp [basisSlots]
  have hlt : m' * (2 * k) + (2 * i + 1) < O.length * (2 * k) := by
    have : m' * (2 * k) + 2 * k ≤ O.length * (2 * k) := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hm
    omega
  obtain ⟨h1, h2⟩ := getD_outerActSlots (extData G R D hz O) (bimDims G R D z).length O.length k hm hi
  unfold gtlOf
  rw [List.append_assoc, List.append_assoc]
  refine ⟨?_, ?_⟩
  · rw [List.getD_append_right _ _ _ _ (by omega), hb, Nat.add_sub_cancel_left,
      List.getD_append _ _ _ _ (by rw [length_outerActSlots]; omega)]
    exact h1
  · rw [List.getD_append_right _ _ _ _ (by omega), hb, Nat.add_sub_cancel_left,
      List.getD_append _ _ _ _ (by rw [length_outerActSlots]; omega)]
    exact h2

/-- The slot of an item of the table is stored at its offset index. -/
theorem gtlOf_item {it : GItem T.gc.Φ.n} (hit : it ∈ T.items) :
    (T.gtlOf hz k sc).getD (offI (O := O) k + T.items.idxOf it) DSlot.empty = T.slotOf hz it := by
  have hb : (basisSlots k ++ outerActSlots (extData G R D hz O) (bimDims G R D z).length O.length k).length =
      offI (O := O) k := by simp [offI, basisSlots, length_outerActSlots]
  have hlt := List.idxOf_lt_length_of_mem hit
  unfold gtlOf
  rw [List.append_assoc (basisSlots k ++ _), List.getD_append_right _ _ _ _ (by omega), hb,
    Nat.add_sub_cancel_left, List.getD_append _ _ _ _ (by simpa using hlt),
    List.getD_eq_getElem _ _ (by simpa using hlt), List.getElem_map, List.getElem_idxOf]

/-- The entry of the grading tail at position `offS T k + j`, for `j < sc.length`, is the scalar
    slot of the `j`-th scalar. -/
theorem gtlOf_scal {j : ℕ} (hj : j < sc.length) :
    (T.gtlOf hz k sc).getD (offS (O := O) T k + j) DSlot.empty = scalarSlot (sc.getD j 0) := by
  have hb : (basisSlots k ++ outerActSlots (extData G R D hz O) (bimDims G R D z).length O.length k ++
      T.items.map (T.slotOf hz)).length = offS (O := O) T k := by
    simp [offS, offI, basisSlots, length_outerActSlots, Nat.add_assoc]
  unfold gtlOf
  rw [List.getD_append_right _ _ _ _ (by omega), hb, Nat.add_sub_cancel_left,
    List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getD_eq_getElem _ _ hj]

/-- Every slot of the grading tail is boxed at its listed dimensions. -/
theorem boxed_gtlOf : ∀ h ∈ T.gtlOf hz k sc, Boxed h.1 h.2.1 h.2.2.2 := by
  intro h hh
  simp only [gtlOf, List.mem_append, List.mem_map] at hh
  rcases hh with ((hh | hh) | ⟨it, -, rfl⟩) | ⟨c, -, rfl⟩
  · exact boxed_basisSlots k h hh
  · exact boxed_outerActSlots _ _ _ _ h hh
  · exact T.boxed_slotOf hz it
  · exact boxed_scalarSlot c

variable (N₀ : ℕ) (ms : List MemC)

/-- The outer letters of the grading part of the table are the outer entries of the extended data. -/
theorem outer_gpartOf : (T.gpartOf hz k N₀ ms).outer =
    outerEntries (extData G R D hz O) (bimDims G R D z).length O.length k N₀ := rfl

/-- The basis columns of the grading part of the table are the slots `N₀, …, N₀ + k - 1`. -/
theorem basis_gpartOf : (T.gpartOf hz k N₀ ms).basis = (List.range k).map (N₀ + ·) := rfl

/-- **The outer action slots of the grading part**: the action slots of every outer letter are slots of the appended
slots with the size of the letter and the actions of the balanced data. -/
theorem outerSlots_gpartOf (hk : k = F.k) :
    OuterSlots (extData G R D hz O) (bimDims G R D z).length (T.gpartOf hz k N₀ ms) N₀ (T.gtlOf hz k sc) := by
  intro m' hm i hi
  have hm' : m' < O.length := by simpa [outer_gpartOf, outerEntries] using hm
  have hi' : i < k := by rw [hk]; exact hi
  have he : (T.gpartOf hz k N₀ ms).outer.getD m' default =
      ((extData G R D hz O).dimU ((bimDims G R D z).length + 1 + m'),
        (List.range k).map (fun i => N₀ + k + m' * (2 * k) + 2 * i),
        (List.range k).map (fun i => N₀ + k + m' * (2 * k) + 2 * i + 1)) := by
    rw [outer_gpartOf, outerEntries, List.getD_eq_getElem _ _ (by simpa using hm'), List.getElem_map,
      List.getElem_range]
  have hlen := T.length_gtlOf hz k sc
  have hoff : k + (m' * (2 * k) + (2 * i + 1)) < offI (O := O) k := by
    have : m' * (2 * k) + 2 * k ≤ O.length * (2 * k) := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hm'
    simp only [offI]; omega
  have hoffS : offI (O := O) k ≤ offS (O := O) T k := by simp [offS]
  obtain ⟨h1, h2⟩ := T.gtlOf_outer hz k sc hm' hi'
  refine ⟨⟨k + (m' * (2 * k) + 2 * i), by omega, ?_, ?_⟩, ⟨k + (m' * (2 * k) + (2 * i + 1)), by omega, ?_, ?_⟩⟩
  · rw [he]
    show ((List.range k).map (fun i => N₀ + k + m' * (2 * k) + 2 * i)).getD i 0 = _
    rw [List.getD_eq_getElem _ _ (by simpa using hi'), List.getElem_map, List.getElem_range]
    omega
  · rw [h1]; exact ⟨rfl, rfl, rfl⟩
  · rw [he]
    show ((List.range k).map (fun i => N₀ + k + m' * (2 * k) + 2 * i + 1)).getD i 0 = _
    rw [List.getD_eq_getElem _ _ (by simpa using hi'), List.getElem_map, List.getElem_range]
    omega
  · rw [h2]; exact ⟨rfl, rfl, rfl⟩

/-- **The basis slots of the grading part are the unit columns.** -/
theorem basis_slots_gpartOf : ∀ i < k, ∃ j < (T.gtlOf hz k sc).length,
    (T.gpartOf hz k N₀ ms).basis.getD i 0 = N₀ + j ∧ (T.gtlOf hz k sc).getD j DSlot.empty = DSlot.basis k i := by
  intro i hi
  have hlen := T.length_gtlOf hz k sc
  refine ⟨i, by simp only [offS, offI] at hlen; omega, ?_, T.gtlOf_basis hz k sc hi⟩
  rw [basis_gpartOf, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]

/-- The sizes of the outer letters of the grading part are those of the outer letters. -/
theorem outer_sizes_gpartOf :
    (T.gpartOf hz k N₀ ms).outer.map (·.1) = O.map fun M => Fintype.card M.bim.ι := by
  rw [outer_gpartOf, outerEntries, List.map_map]
  refine List.ext_getElem (by simp) fun m' h1 h2 => ?_
  have hm : m' < O.length := by simpa using h2
  simp only [Function.comp, List.getElem_map, List.getElem_range]
  rw [show (bimDims G R D z).length + 1 + m' = (bimDims G R D z).length + m' + 1 by omega, BalData.dimU_succ]
  show (extDims G R D z O).getD ((bimDims G R D z).length + m') 0 = _
  rw [extDims, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left,
    List.getD_eq_getElem _ _ (by simpa using hm), List.getElem_map]

end GradTab

end TabSlots

/-! ### The listed maps at a completion -/

section Items

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {O : List (BimCat F)}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}

namespace GradTab

variable (T : GradTab G R D z O Gs)

/-- Every graded letter lies in the letter list of the table. -/
theorem mem_lets (a : GLetter T.gc.Φ.n) : a ∈ T.lets := by
  simp only [lets, List.mem_flatMap, List.mem_finRange, List.mem_cons, List.not_mem_nil, or_false, true_and]
  obtain ⟨i, b⟩ := a
  exact ⟨i, by cases b <;> simp⟩

/-- The items of every letter are items of the table. -/
theorem mem_items_let {a : GLetter T.gc.Φ.n} {it : GItem T.gc.Φ.n} (h : it ∈ T.letItems a) : it ∈ T.items := by
  unfold items
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_flatMap.2 ⟨a, T.mem_lets a, h⟩)))

/-- The cup of every graded letter is an item of the table. -/
theorem mem_items_cup (a : GLetter T.gc.Φ.n) : GItem.cup a ∈ T.items := T.mem_items_let (a := a) (by simp [letItems])
/-- The left unit item of every graded letter is an item of the table. -/
theorem mem_items_lam (a : GLetter T.gc.Φ.n) : GItem.lam a ∈ T.items := T.mem_items_let (a := a) (by simp [letItems])
/-- The inverse left unit item of every graded letter is an item of the table. -/
theorem mem_items_lamI (a : GLetter T.gc.Φ.n) : GItem.lamI a ∈ T.items := T.mem_items_let (a := a) (by simp [letItems])
/-- The reversed cup of every graded letter is an item of the table. -/
theorem mem_items_cupR (a : GLetter T.gc.Φ.n) : GItem.cupR a ∈ T.items := T.mem_items_let (a := a) (by simp [letItems])

/-- Every summand of the wrap of a graded letter at a listed object code is an item of the table. -/
theorem mem_items_wrapJ (a : GLetter T.gc.Φ.n) {c q : ℕ} (hc : c ≤ (bimDims G R D z).length)
    (hq : q < Fintype.card (T.wrapObj a c).ι) : GItem.wrapJ a c q ∈ T.items :=
  T.mem_items_let (by
    simp only [letItems, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
      List.mem_range, List.mem_map]
    exact Or.inr ⟨c, by omega, q, hq, rfl⟩)

/-- The items of every listed rule are items of the table. -/
theorem mem_items_rule {x : RuleC} (hx : x ∈ allRules T.fac) {it : GItem T.gc.Φ.n} (h : it ∈ T.ruleItems x) :
    it ∈ T.items := by
  unfold items
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.2 ⟨x, hx, h⟩)))

/-- Every summand of the object `B_r` of an enumerated rule is an item of the table. -/
theorem mem_items_ruleJ {x : RuleC} (hx : x ∈ allRules T.fac) {q : ℕ} (hq : q < Fintype.card (T.ruleB x).ι) :
    GItem.ruleJ x q ∈ T.items :=
  T.mem_items_rule hx (by
    simp only [ruleItems, List.mem_append, List.mem_map, List.mem_range]; exact Or.inl ⟨q, hq, rfl⟩)
/-- The map of every enumerated rule is an item of the table. -/
theorem mem_items_ruleR {x : RuleC} (hx : x ∈ allRules T.fac) : GItem.ruleR x ∈ T.items :=
  T.mem_items_rule hx (by simp [ruleItems])
/-- The map `K` of every enumerated rule is an item of the table. -/
theorem mem_items_ruleK {x : RuleC} (hx : x ∈ allRules T.fac) : GItem.ruleK x ∈ T.items :=
  T.mem_items_rule hx (by simp [ruleItems])
/-- The inverse map `K` of every enumerated rule is an item of the table. -/
theorem mem_items_ruleKI {x : RuleC} (hx : x ∈ allRules T.fac) : GItem.ruleKI x ∈ T.items :=
  T.mem_items_rule hx (by simp [ruleItems])

/-- The items of every answer are items of the table. -/
theorem mem_items_ans {zi : ℕ} (hz' : zi < T.nZ) {it : GItem T.gc.Φ.n} (h : it ∈ T.ansItems zi) :
    it ∈ T.items := by
  unfold items
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨zi, List.mem_range.2 hz', h⟩))

/-- Every summand of the object `A` of an input letter is an item of the table. -/
theorem mem_items_ansJ {zi : ℕ} (hz' : zi < T.nZ) {q : ℕ} (hq : q < Fintype.card (T.ansA zi).ι) :
    GItem.ansJ zi q ∈ T.items :=
  T.mem_items_ans hz' (by
    simp only [ansItems, List.mem_append, List.mem_map, List.mem_range]; exact Or.inl ⟨q, hq, rfl⟩)
/-- The map `e` of every input letter is an item of the table. -/
theorem mem_items_ansE {zi : ℕ} (hz' : zi < T.nZ) : GItem.ansE zi ∈ T.items :=
  T.mem_items_ans hz' (by simp [ansItems])
/-- The map `C` of every input letter is an item of the table. -/
theorem mem_items_ansC {zi : ℕ} (hz' : zi < T.nZ) : GItem.ansC zi ∈ T.items :=
  T.mem_items_ans hz' (by simp [ansItems])
/-- The inverse map `C` of every input letter is an item of the table. -/
theorem mem_items_ansCI {zi : ℕ} (hz' : zi < T.nZ) : GItem.ansCI zi ∈ T.items :=
  T.mem_items_ans hz' (by simp [ansItems])

/-- The map of every bridge is an item of the table. -/
theorem mem_items_brgA {i : ℕ} (hi : i < T.nI) : GItem.brgA i ∈ T.items := by
  unfold items
  exact List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)

variable (hz : 𝟙 z = 0) (k : ℕ) (sc : List ℂ) (s₀ : Shape) (A₀ : ℕ → FM) {pre : List DSlot} {N₀ : ℕ}
  (hN : s₀.mats.length + pre.length ≤ N₀) (ex : List (List MTok × List MTok))

/-- The index of an item is the base index plus the offset of the items plus its position. -/
theorem idx_eq (it : GItem T.gc.Φ.n) : T.idx k N₀ it = N₀ + (offI (O := O) k + T.items.idxOf it) := by
  simp [idx, Nat.add_assoc]

include hN

/-- **A listed map is read by its slot** at a completion with the appended slots of the grading part after `N₀`. -/
theorem reads_item {it : GItem T.gc.Φ.n} (hit : it ∈ T.items) {X Y : BalObj (extA G R D z O)} (φ : X ⟶ Y)
    (hs : T.slotOf hz it = mapSlot (extData G R D hz O) φ) :
    Reads (extData G R D hz O).flatCat
      ((s₀.extend (padSlots s₀.mats.length N₀ pre (T.gtlOf hz k sc)) ex).fillUniv.mat
        (s₀.extendA A₀ (padSlots s₀.mats.length N₀ pre (T.gtlOf hz k sc))))
      (s₀.extend (padSlots s₀.mats.length N₀ pre (T.gtlOf hz k sc)) ex).fillUniv.rows
      (s₀.extend (padSlots s₀.mats.length N₀ pre (T.gtlOf hz k sc)) ex).fillUniv.cols
      (LTab.tslot (wflatU X.word) (wflatU Y.word) (T.idx k N₀ it)) φ := by
  have hlen := T.length_gtlOf hz k sc
  have hlt := List.idxOf_lt_length_of_mem hit
  have hj : offI (O := O) k + T.items.idxOf it < (T.gtlOf hz k sc).length := by
    rw [hlen]; simp only [offS]; omega
  rw [T.idx_eq k it]
  exact reads_padSlot s₀ A₀ (T.gtlOf hz k sc) hN ex φ hj (by rw [T.gtlOf_item hz k sc hit, hs])

/-- **A listed scalar is held by its slot** at a completion. -/
theorem scalar_item {it : GItem T.gc.Φ.n} (hit : it ∈ T.items) {c : ℂ} (hs : T.slotOf hz it = scalarSlot c) :
    (s₀.extend (padSlots s₀.mats.length N₀ pre (T.gtlOf hz k sc)) ex).fillUniv.rows (T.idx k N₀ it) = 1 ∧
      (s₀.extend (padSlots s₀.mats.length N₀ pre (T.gtlOf hz k sc)) ex).fillUniv.cols (T.idx k N₀ it) = 1 ∧
      (s₀.extend (padSlots s₀.mats.length N₀ pre (T.gtlOf hz k sc)) ex).fillUniv.mat
        (s₀.extendA A₀ (padSlots s₀.mats.length N₀ pre (T.gtlOf hz k sc))) (T.idx k N₀ it) = single c := by
  have hlen := T.length_gtlOf hz k sc
  have hlt := List.idxOf_lt_length_of_mem hit
  have hj : offI (O := O) k + T.items.idxOf it < (T.gtlOf hz k sc).length := by
    rw [hlen]; simp only [offS]; omega
  have he : (T.gtlOf hz k sc).getD (offI (O := O) k + T.items.idxOf it) DSlot.empty = scalarSlot c := by
    rw [T.gtlOf_item hz k sc hit, hs]
  have hb := boxed_scalarSlot c
  rw [← he] at hb
  rw [T.idx_eq k it, padSlot_rows s₀ (T.gtlOf hz k sc) hN ex hj, padSlot_cols s₀ (T.gtlOf hz k sc) hN ex hj,
    padSlot_mat s₀ A₀ (T.gtlOf hz k sc) hN ex hj hb, he]
  exact ⟨rfl, rfl, rfl⟩

end GradTab

end Items

/-! ### The letter table at a completion with the grading part -/

section Table

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {O : List (BimCat F)}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}
  {prm : PairInts} {bnd : SkelInts → ℕ} {hs : List DSlot} {s₀ : Shape} {A₀ : ℕ → FM}

namespace GradTab

variable (T : GradTab G R D z O Gs) (hz : 𝟙 z = 0) (sc : List ℂ) {pre : List DSlot} {N₀ : ℕ}
  (hN : s₀.mats.length + pre.length ≤ N₀) (ex : List (List MTok × List MTok)) (ms : List MemC)
include hN

/-- **The completion with the grading part is read in the balanced data with outer letters**: its shape with the
outer letters of the grading part has the sizes, the reference and the flat actions of the data. -/
theorem balFacts_gpart (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) (hk : 0 < F.k) :
    BalFacts (extData G R D hz O)
      ((s₀.extend (padSlots s₀.mats.length N₀ pre (T.gtlOf hz F.k sc)) ex).fillUniv.withOuter
        (T.gpartOf hz F.k N₀ ms).outer)
      (s₀.extendA A₀ (padSlots s₀.mats.length N₀ pre (T.gtlOf hz F.k sc))) :=
  balFacts_completion hF hk (extFacts_extData (T.outer_sizes_gpartOf hz F.k N₀ ms)) hN
    (T.outerSlots_gpartOf hz F.k sc N₀ ms rfl) ex

/-- **The basis slots of the grading part are the unit columns** at the completion. -/
theorem basisCols_gpart (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) :
    BasisCols (s₀.extend (padSlots s₀.mats.length N₀ pre (T.gtlOf hz F.k sc)) ex).fillUniv
      (s₀.extendA A₀ (padSlots s₀.mats.length N₀ pre (T.gtlOf hz F.k sc))) (T.gpartOf hz F.k N₀ ms) := by
  refine basisCols_pad s₀ A₀ (T.gtlOf hz F.k sc) hN ex fun i hi => ?_
  rw [hF.kdim] at hi ⊢
  exact T.basis_slots_gpartOf hz F.k sc N₀ ms i hi

/-- **The token forms of the letter table of the grading part push the readings of the balanced data** at the
completion. -/
theorem modelTab_gpart (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) (hk : 0 < F.k) :
    ModelTab (extData G R D hz O).flatCat
      ((s₀.extend (padSlots s₀.mats.length N₀ pre (T.gtlOf hz F.k sc)) ex).fillUniv.mat
        (s₀.extendA A₀ (padSlots s₀.mats.length N₀ pre (T.gtlOf hz F.k sc))))
      (s₀.extend (padSlots s₀.mats.length N₀ pre (T.gtlOf hz F.k sc)) ex).fillUniv.rows
      (s₀.extend (padSlots s₀.mats.length N₀ pre (T.gtlOf hz F.k sc)) ex).fillUniv.cols
      (ltabOf (s₀.extend (padSlots s₀.mats.length N₀ pre (T.gtlOf hz F.k sc)) ex).fillUniv (T.gpartOf hz F.k N₀ ms))
      (nO (s₀.extend (padSlots s₀.mats.length N₀ pre (T.gtlOf hz F.k sc)) ex).fillUniv (T.gpartOf hz F.k N₀ ms)) := by
  have hns : (s₀.extend (padSlots s₀.mats.length N₀ pre (T.gtlOf hz F.k sc)) ex).fillUniv.nsym ≤
      (s₀.extend (padSlots s₀.mats.length N₀ pre (T.gtlOf hz F.k sc)) ex).fillUniv.dims.length := by
    show s₀.nsym ≤ s₀.dims.length
    rw [hF.nsym, hF.dims]
    exact length_bimDims_ge G R D z
  exact (T.balFacts_gpart hz sc hN ex ms hF hk).model_tab hns (T.basisCols_gpart hz sc hN ex ms hF)

end GradTab

end Table

end SymPlGH.Decision.Compile.Bal.OddCol
