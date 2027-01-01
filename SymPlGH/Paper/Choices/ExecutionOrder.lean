module

public import SymPlGH.Paper.Choices.Executions

/-!
# The order in which the labellings are tried

The search of the procedure on a block goes through a list of
labellings, takes the first that passes, and rejects if none passes. Each
labelling comes with its own choices: the colours fixed in the classes, the
aligned magnitudes, the square roots of the cross ratios, and two orders `h`,
`h'` at which the two laws are tested, which are common orders of the phases
whenever Step 8 passes (`Trial`; nonbipartite: `SymmetricTrial`).

* `Trial.passes_iff`: a tried labelling passes exactly when the block has a
  bipartite normal form, a condition that mentions no choice.
* `Trial.firstPassing`: the first labelling of a list that passes.
  `Trial.firstPassing_eq_none_iff`: for a nonempty list it is missing exactly
  when the block has no bipartite normal form.
* **The order does not matter** (`Trial.firstPassing_eq_none_iff_of_perm`):
  two lists with the same labellings in different orders reject together; and
  more generally (`Trial.firstPassing_eq_none_iff_of_ne_nil`) any two nonempty
  lists of labellings, each with any choices, reject together.
* The same for nonbipartite blocks (`SymmetricTrial`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Procedure

open SymPlGH.Structure SymPlGH.Structure.Grid SymPlGH.Paper.Choices

variable {l r q : ℕ}

/-! ### Bipartite blocks -/

/-- **A labelling tried by the search**, with its choices: a labelling found by
Steps 1 to 7, square roots of its cross ratios, and orders `h`, `h'` for the two
laws, which are common orders of the phases once Step 8 passes. -/
structure Trial (A : Fin l → Fin r → ℂ) where
  L : Labelling A
  classPass : L.ClassPass
  quotient : L.QuotientSpec
  sq : ∀ ν, L.coupling ν ^ 2 = L.crossRatioAt ν
  h : ℕ
  h' : ℕ
  orders : L.Step8Pass → L.CommonOrder h ∧ L.CommonOrder h'

namespace Trial

variable {A : Fin l → Fin r → ℂ}

/-- The tried labelling passes: Step 8, and Step 9 at its orders. -/
def Passes (T : Trial A) : Prop := T.L.Step8Pass ∧ T.L.Step9AtOrders T.h T.h'

/-- **A tried labelling passes exactly when the block has a bipartite normal
form.** -/
theorem passes_iff [NeZero l] (T : Trial A) : T.Passes ↔ HasBipartiteNormalForm A := by
  constructor
  · rintro ⟨h8, h9⟩
    obtain ⟨o, o'⟩ := T.orders h8
    exact hasBipartiteNormalForm_of_steps T.L T.classPass h8 ((T.L.step9AtOrders_iff o o').mp h9)
  · rintro ⟨F⟩
    obtain ⟨h8, h9⟩ := steps_pass_of_form F T.L T.classPass T.quotient T.sq
    obtain ⟨o, o'⟩ := T.orders h8
    exact ⟨h8, (T.L.step9AtOrders_iff o o').mpr h9⟩

open Classical in
/-- **The first labelling of the list that passes**; the search rejects when
there is none. -/
def firstPassing (ts : List (Trial A)) : Option (Trial A) :=
  ts.find? fun T => decide T.Passes

/-- The search rejects exactly when no labelling of the list passes. -/
theorem firstPassing_eq_none_iff' (ts : List (Trial A)) :
    firstPassing ts = none ↔ ∀ T ∈ ts, ¬ T.Passes := by
  classical
  unfold firstPassing
  rw [List.find?_eq_none]
  exact forall₂_congr fun T _ => by simp

/-- The labelling returned is a labelling of the list that passes. -/
theorem firstPassing_spec {ts : List (Trial A)} {T : Trial A} (h : firstPassing ts = some T) :
    T ∈ ts ∧ T.Passes := by
  classical
  unfold firstPassing at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- **The search through a nonempty list rejects exactly when the block has no
bipartite normal form**, whatever the labellings, their order and their
choices. -/
theorem firstPassing_eq_none_iff [NeZero l] {ts : List (Trial A)} (hts : ts ≠ []) :
    firstPassing ts = none ↔ ¬ HasBipartiteNormalForm A := by
  rw [firstPassing_eq_none_iff']
  constructor
  · intro h hF
    obtain ⟨T, hT⟩ := List.exists_mem_of_ne_nil ts hts
    exact h T hT ((passes_iff T).mpr hF)
  · intro h T _ hT
    exact h ((passes_iff T).mp hT)

/-- **The order in which the labellings are tried does not matter.** -/
theorem firstPassing_eq_none_iff_of_perm {ts ts' : List (Trial A)} (hp : ts.Perm ts') :
    firstPassing ts = none ↔ firstPassing ts' = none := by
  rw [firstPassing_eq_none_iff', firstPassing_eq_none_iff']
  exact forall_congr' fun T => imp_congr_left hp.mem_iff

/-- **Two searches reject together**: any two nonempty lists of tried
labellings, in any order and with any choices. -/
theorem firstPassing_eq_none_iff_of_ne_nil [NeZero l] {ts ts' : List (Trial A)} (hts : ts ≠ [])
    (hts' : ts' ≠ []) : firstPassing ts = none ↔ firstPassing ts' = none :=
  (firstPassing_eq_none_iff hts).trans (firstPassing_eq_none_iff hts').symm

end Trial

/-! ### Nonbipartite blocks -/

/-- **A symmetric labelling tried by the search** of a nonbipartite block, with
its choices. -/
structure SymmetricTrial (A : Fin q → Fin q → ℂ) where
  L : Labelling A
  symmetric : L.Symmetric
  classPass : L.ClassPass
  rowSpec : L.RowSpec
  sq : ∀ ν, L.coupling ν ^ 2 = L.crossRatioAt ν
  h : ℕ
  h' : ℕ
  orders : L.Step8Pass → L.CommonOrder h ∧ L.CommonOrder h'

namespace SymmetricTrial

variable {A : Fin q → Fin q → ℂ}

/-- The tried labelling passes: Step 8, and Step 9 at its orders. -/
def Passes (T : SymmetricTrial A) : Prop := T.L.Step8Pass ∧ T.L.Step9AtOrders T.h T.h'

/-- **A tried labelling of a nonbipartite block passes exactly when the block
has a normal form.** -/
theorem passes_iff [NeZero q] (hA : ∀ x y, A x y = A y x) (T : SymmetricTrial A) :
    T.Passes ↔ HasNormalForm A := by
  constructor
  · rintro ⟨h8, h9⟩
    obtain ⟨o, o'⟩ := T.orders h8
    exact hasNormalForm_of_steps hA T.L T.symmetric T.classPass h8
      ((T.L.step9AtOrders_iff o o').mp h9)
  · rintro ⟨F⟩
    obtain ⟨h8, h9⟩ := steps_pass_of_normalForm F T.L T.symmetric T.classPass T.rowSpec T.sq
    obtain ⟨o, o'⟩ := T.orders h8
    exact ⟨h8, (T.L.step9AtOrders_iff o o').mpr h9⟩

open Classical in
/-- **The first labelling of the list that passes.** -/
def firstPassing (ts : List (SymmetricTrial A)) : Option (SymmetricTrial A) :=
  ts.find? fun T => decide T.Passes

theorem firstPassing_eq_none_iff' (ts : List (SymmetricTrial A)) :
    firstPassing ts = none ↔ ∀ T ∈ ts, ¬ T.Passes := by
  classical
  unfold firstPassing
  rw [List.find?_eq_none]
  exact forall₂_congr fun T _ => by simp

theorem firstPassing_spec {ts : List (SymmetricTrial A)} {T : SymmetricTrial A}
    (h : firstPassing ts = some T) : T ∈ ts ∧ T.Passes := by
  classical
  unfold firstPassing at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- **Nonbipartite blocks: the search through a nonempty list rejects exactly
when the block has no normal form.** -/
theorem firstPassing_eq_none_iff [NeZero q] (hA : ∀ x y, A x y = A y x)
    {ts : List (SymmetricTrial A)} (hts : ts ≠ []) :
    firstPassing ts = none ↔ ¬ HasNormalForm A := by
  rw [firstPassing_eq_none_iff']
  constructor
  · intro h hF
    obtain ⟨T, hT⟩ := List.exists_mem_of_ne_nil ts hts
    exact h T hT ((passes_iff hA T).mpr hF)
  · intro h T _ hT
    exact h ((passes_iff hA T).mp hT)

/-- **Nonbipartite blocks: the order in which the labellings are tried does not
matter.** -/
theorem firstPassing_eq_none_iff_of_perm {ts ts' : List (SymmetricTrial A)} (hp : ts.Perm ts') :
    firstPassing ts = none ↔ firstPassing ts' = none := by
  rw [firstPassing_eq_none_iff', firstPassing_eq_none_iff']
  exact forall_congr' fun T => imp_congr_left hp.mem_iff

/-- **Nonbipartite blocks: two searches reject together**, in any order and
with any choices. -/
theorem firstPassing_eq_none_iff_of_ne_nil [NeZero q] (hA : ∀ x y, A x y = A y x)
    {ts ts' : List (SymmetricTrial A)} (hts : ts ≠ []) (hts' : ts' ≠ []) :
    firstPassing ts = none ↔ firstPassing ts' = none :=
  (firstPassing_eq_none_iff hA hts).trans (firstPassing_eq_none_iff hA hts').symm

end SymmetricTrial

end SymPlGH.Paper.Procedure
