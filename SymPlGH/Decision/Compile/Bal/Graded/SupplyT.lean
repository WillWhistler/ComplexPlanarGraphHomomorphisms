module

public import SymPlGH.Decision.Compile.Bal.Graded.SentenceT
public import SymPlGH.Decision.Compile.Bal.Graded.MemKeys
public import SymPlGH.Decision.Compile.Bal.SupplyShape

/-!
# A passing shape with the memberships of its requests

Section 44.2 ("The certificate") with Table 41.format: the sentence of a certificate of the sorted odd branch asserts,
besides the identities and the linear tests of its shape, one membership with quantified coefficients for each
request of its completed grading part (`Shape.compileVT`). The completeness of the branch writes the sentence at the
matrices of a realized category; the memberships then hold at these matrices.

* `TabSem s A g`: the formulas of the requests of `g` hold at every environment reading the matrices `A`;
* `Shape.compileVT_of_listed`: passing data in a model, passing linear tests and the formulas of the requests give
  a success of the sentence with requests;
* `SkelSupplyT`: the data a branch lists (`SkelSupply`) with a grading part of each completed shape whose requests
  hold at the realized matrices;
* `shape_of_supplyT`: these give a shape of bounded norm whose completion is valid and whose sentence with the
  requests of its grading part holds at every environment.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Run SymPlGH.Decision.RealTest
open SymPlGH.Decision.Compile SymPlGH.Decision.Bounded SymPlGH.Algorithm.Language
open SymPlGH.Decision.Compile.Bal.Graded

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

/-- **The requests of a grading part hold at the matrices `A`**: at every environment at which the unknowns of the
shape read `A`, the formulas of the listed checks and further identities hold and the action and symmetric checks
pass, every formula of the requests of `g` holds. -/
def TabSem (s : Shape) (A : ℕ → FM) (g : GPart) : Prop :=
  ∀ y : ℕ → ℝ, (∀ k, SM.eval y (s.mvar k) = s.mat A k) → (∀ φ ∈ s.checksF s.mvar, φ.Holds y) →
    s.ActionChecks A → s.SymChecks A → ∀ φ ∈ s.tableF s.mvar g, φ.Holds y

/-- A grading part without requests has no formulas. -/
theorem tabSem_of_mems_nil (s : Shape) (A : ℕ → FM) {g : GPart} (h : g.mems = []) : TabSem s A g := by
  intro y _ _ _ _ φ hφ
  simp only [Shape.tableF, h, List.flatMap_nil, List.not_mem_nil] at hφ

/-! ### The queries of the memberships at a skeleton -/

/-- **The queries of the block tests of every layout whose words have at most `dM` codes** are listed. -/
def QueriesUpTo (s : Shape) (dM : ℕ) : Prop :=
  ∀ lay : RowsLayout, (∀ y ∈ lay.2.1, y.2.2.length ≤ dM) → lay.2.2.1.length ≤ dM →
    ∀ t ∈ testsAtFn s lay [], queriesPresent s t.1 = true

/-! ### The generators of the plain calculus at a skeleton -/

/-- **The generators of the plain calculus of a skeleton are read by generators of the whole category**: every
generator of the plain calculus has a generator of the whole category with its flat codes, both slots in the skeleton,
of equal sizes and with equal matrices. -/
def SkelCover (s : Shape) (A : ℕ → FM) : Prop :=
  ∀ x ∈ s.sharpItems, ∃ e ∈ s.catGens, e.1 = x.1 ∧ e.2.1 = x.2.1 ∧ e.2.2 < s.mats.length ∧
    x.2.2 < s.mats.length ∧ s.rows e.2.2 = s.rows x.2.2 ∧ s.cols e.2.2 = s.cols x.2.2 ∧ s.mat A e.2.2 = s.mat A x.2.2

open Classical in
/-- **The slot identities of a covered skeleton**: for every generator of the plain calculus, the identity between the
slot of a chosen generator of the whole category reading it and its own slot, when the two slots differ. -/
noncomputable def coverIds (s : Shape) (A : ℕ → FM) : List (List MTok × List MTok) :=
  s.sharpItems.filterMap fun x =>
    if h : ∃ e ∈ s.catGens, e.1 = x.1 ∧ e.2.1 = x.2.1 ∧ e.2.2 < s.mats.length ∧
        x.2.2 < s.mats.length ∧ s.rows e.2.2 = s.rows x.2.2 ∧ s.cols e.2.2 = s.cols x.2.2 ∧
        s.mat A e.2.2 = s.mat A x.2.2 then
      if (Classical.choose h).2.2 = x.2.2 then none else some ([(0, (Classical.choose h).2.2, 0)], [(0, x.2.2, 0)])
    else none

/-- The remainder codes of a completion are those of the skeleton. -/
theorem rcode_odec_extend_fillUniv (s : Shape) (tl : List DSlot) (ex : List (List MTok × List MTok)) (c : ℕ) :
    (s.extend tl ex).fillUniv.rcode ((s.extend tl ex).fillUniv.odec c) = s.rcode (s.odec c) := by
  have h : (s.extend tl ex).fillUniv.nrem = s.nrem := rfl
  unfold Shape.odec Shape.rcode
  split_ifs <;> first | rfl | omega

/-- The symmetric codes of a completion are those of the skeleton. -/
theorem sl_canonS_extend_fillUniv (s : Shape) (tl : List DSlot) (ex : List (List MTok × List MTok)) (c : List ℕ) :
    (s.extend tl ex).fillUniv.sl ((s.extend tl ex).fillUniv.canonS c) = s.sl (s.canonS c) := rfl

/-- The generators of the plain calculus of a completion are those of the skeleton. -/
theorem sharpItems_extend_fillUniv (s : Shape) (tl : List DSlot) (ex : List (List MTok × List MTok)) :
    (s.extend tl ex).fillUniv.sharpItems = s.sharpItems := by
  unfold Shape.sharpItems
  simp only [rcode_odec_extend_fillUniv, sl_canonS_extend_fillUniv]
  rfl

/-- The generators of the whole category of a completion are those of the skeleton. -/
theorem catGens_extend_fillUniv (s : Shape) (tl : List DSlot) (ex : List (List MTok × List MTok)) :
    (s.extend tl ex).fillUniv.catGens = s.catGens := rfl

/-- **A covered skeleton lists the generators of its plain calculus** at every completion whose further identities
contain its slot identities. -/
theorem plainGensListed_of_cover {s : Shape} {A : ℕ → FM} (hc : SkelCover s A) (tl : List DSlot)
    {ex : List (List MTok × List MTok)} (hex : ∀ e ∈ coverIds s A, e ∈ ex) :
    (s.extend tl ex).fillUniv.plainGensListed = true := by
  classical
  unfold Shape.plainGensListed
  rw [List.all_eq_true, sharpItems_extend_fillUniv]
  intro x hx
  have h := hc x hx
  rw [Shape.covered_iff, catGens_extend_fillUniv]
  refine ⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2.1,
    (Classical.choose_spec h).2.2.1, ?_⟩
  by_cases he : (Classical.choose h).2.2 = x.2.2
  · exact Or.inl he
  · refine Or.inr (hex _ ?_)
    unfold coverIds
    refine List.mem_filterMap.2 ⟨x, hx, ?_⟩
    rw [dif_pos h, if_neg he]

/-- **The slot identities of a covered skeleton hold** at every completion. -/
theorem idOK_coverIds {s : Shape} {A : ℕ → FM} (hc : SkelCover s A) (tl : List DSlot)
    (ex : List (List MTok × List MTok)) :
    ∀ e ∈ coverIds s A, Shape.IdOK (s.extend tl ex).fillUniv (s.extendA A tl) e := by
  classical
  intro e he
  unfold coverIds at he
  obtain ⟨x, hx, hxe⟩ := List.mem_filterMap.1 he
  by_cases h : ∃ e ∈ s.catGens, e.1 = x.1 ∧ e.2.1 = x.2.1 ∧ e.2.2 < s.mats.length ∧
      x.2.2 < s.mats.length ∧ s.rows e.2.2 = s.rows x.2.2 ∧ s.cols e.2.2 = s.cols x.2.2 ∧
      s.mat A e.2.2 = s.mat A x.2.2
  · rw [dif_pos h] at hxe
    split_ifs at hxe with h'
    simp only [Option.some.injEq] at hxe
    subst hxe
    obtain ⟨-, -, -, h1, h2, h3, h4, h5⟩ := Classical.choose_spec h
    have r1 := (s.rows_extend_lt tl ex h1)
    have r2 := (s.rows_extend_lt tl ex h2)
    have c1 := (s.cols_extend_lt tl ex h1)
    have c2 := (s.cols_extend_lt tl ex h2)
    have m1 := (s.mat_extend_lt tl ex A h1)
    have m2 := (s.mat_extend_lt tl ex A h2)
    set S := (s.extend tl ex).fillUniv
    have er : S.rows x.2.2 = S.rows (Classical.choose h).2.2 := by
      show (s.extend tl ex).rows _ = (s.extend tl ex).rows _
      rw [r1, r2, h3]
    have ec : S.cols x.2.2 = S.cols (Classical.choose h).2.2 := by
      show (s.extend tl ex).cols _ = (s.extend tl ex).cols _
      rw [c1, c2, h4]
    have p2 := mres_of_pushes (Pushes.slot (mat := S.mat (s.extendA A tl)) (rows := S.rows) (cols := S.cols) x.2.2 0)
    rw [er, ec] at p2
    refine ⟨_, _, _, _, mres_of_pushes (Pushes.slot _ 0), p2, ?_⟩
    have em : S.mat (s.extendA A tl) (Classical.choose h).2.2 = S.mat (s.extendA A tl) x.2.2 := by
      show (s.extend tl ex).mat _ _ = (s.extend tl ex).mat _ _
      rw [m1, m2, h5]
    rw [em]
  · rw [dif_neg h] at hxe
    exact absurd hxe (by simp)

namespace Shape

/-- **Passing data in a model with passing action slots, linear tests and requests give a success** of the
sentence with requests. -/
theorem compileVT_of_listed (s : Shape) (ts : List TestSpec) (g : GPart) (L : List ℝ) {A : ℕ → FM}
    (hb : ∀ k, Boxed (s.rows k) (s.cols k) (A k)) (hl : s.Lits L A) (he : s.Extra A) (ha : s.ActionChecks A)
    (hsym : s.SymChecks A) (M : Model s A) {Dt : M.WData} (hD : Dt.Matches) (hc : M.ListedChecksAt Dt)
    (hr : M.ReplicaAt ts) (htab : TabSem s A g) :
    (s.compileVT ts g).Holds (envOf L) := by
  unfold compileVT
  rw [holds_exN]
  obtain ⟨Lu, hlen, hu⟩ := exists_reals (fun n : Fin s.nU =>
    A (Nat.unpair n).1 (Nat.unpair (Nat.unpair n).2).1 (Nat.unpair (Nat.unpair n).2).2)
  have hA : ∀ k, SM.eval (prepend Lu (envOf L)) (s.mvar k) = A k := by
    intro k
    rw [eval_mvar]
    refine Boxed.ext (boxed_fbox _ _ _) (hb k) fun i hi j hj => ?_
    simp only [fbox, hi, hj, and_self, ite_true]
    rw [hu (envOf L) ⟨_, s.pair_lt_nU hi hj⟩]
    simp
  have hM : ∀ k, SM.eval (prepend Lu (envOf L)) (s.mvar k) = s.mat A k := by
    intro k; rw [hA, mat, fbox_of_boxed (hb k)]
  refine ⟨Lu, hlen, ?_⟩
  rw [holds_andF]
  intro φ hφ
  rcases List.mem_append.1 hφ with hφ | hφ
  · rcases List.mem_append.1 hφ with hφ | hφ
    · rcases List.mem_append.1 hφ with hφ | hφ
      · rcases List.mem_append.1 hφ with hφ | hφ
        · rcases List.mem_append.1 hφ with hφ | hφ
          · have hA' : (fun k => SM.eval (prepend Lu (envOf L)) (s.mvar k)) = A := funext hA
            exact (s.lits_iff L Lu hlen).2 (hA' ▸ hl) φ hφ
          · exact (M.checks_iff hM hD).2 ⟨hc, he⟩ φ hφ
        · exact (actF_iff hM).2 ha φ hφ
      · exact (Shape.symF_iff hM).2 hsym φ hφ
    · exact (M.replicaF_iff hM hc.slots ts).2 hr φ hφ
  · exact htab _ hM ((M.checks_iff hM hD).2 ⟨hc, he⟩) ha hsym φ hφ

end Shape

section Corner

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)
  {κ : Type} [Fintype κ] (R : κ → C) (D : Bool → C) {z : C} (hz : 𝟙 z = 0)

/-- **The data a branch lists at a realized corner, with requests**: `SkelSupply`, where the listed generators have
the property `Cov` at the leaf bound of the integers, and at every skeleton listing the queries of the layouts with
words of at most `dM` codes whose generators of the plain calculus are read by generators of the whole
category the requests of the grading part `gp` of every completed shape hold at its realized matrices. -/
def SkelSupplyT (prm : PairInts) (dM : ℕ) (bnd : SkelInts → ℕ) (valid : Shape → Bool)
    (tests : Shape → List TestSpec) (gp : Shape → GPart) (Env : List ℝ → Prop)
    (Cov : ℕ → List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y) → Prop) : Prop :=
  ∃ (hs : List DSlot) (Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)),
    Cov prm.2.2.2.1 Gs ∧ (∀ g ∈ Gs, (leaves g.1).length + (leaves g.2.1).length ≤ prm.2.2.2.1) ∧
    hs.length + Gs.length ≤ prm.2.2.2.2.1 ∧ (∀ h ∈ hs, h.Within prm.2.2.2.1 prm.2.2.2.2.2.1) ∧
    ∀ (s₀ : Shape) (A₀ : ℕ → FM), SkelFacts G R D hz prm bnd hs Gs s₀ A₀ → SkelCover s₀ A₀ → QueriesUpTo s₀ dM →
      ∃ (tl : List DSlot) (extra : List (List MTok × List MTok)), (∀ h ∈ tl, Boxed h.1 h.2.1 h.2.2.2) ∧
        tyNorm (.list Prog.slotT) (tl.map DSlot.entry) + tyNorm (.list Prog.extraT) extra ≤ prm.2.2.2.2.2.2 ∧
        valid (s₀.extend tl extra).fillUniv = true ∧
        (∀ L, Env L → (s₀.extend tl extra).fillUniv.Lits L (s₀.extendA A₀ tl)) ∧
        (s₀.extend tl extra).fillUniv.Extra (s₀.extendA A₀ tl) ∧
        RepSem G R D hz (s₀.extend tl extra).fillUniv (s₀.extendA A₀ tl) (tests (s₀.extend tl extra).fillUniv) ∧
        TabSem (s₀.extend tl extra).fillUniv (s₀.extendA A₀ tl) (gp (s₀.extend tl extra).fillUniv)

end Corner

/-- **A passing shape with requests from bounded sharp shapes and the listed data** (Theorem 45.2 with Section 44.2):
as `shape_of_supply`, from `SkelSupplyT`; the sentence with the requests of the grading part `gp` of the completed
shape holds at every environment of `Env`. -/
theorem shape_of_supplyT {E : Type u} [Category.{v} E] [MonoidalCategory E] [Preadditive E] [Linear ℂ E]
    [MonoidalPreadditive E] [MonoidalLinear ℂ E] {d : MonoidalDagger E}
    {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)
    (pnorm : PairInts → ℕ) (bnd : SkelInts → ℕ) (prm : PairInts) (dM : ℕ)
    {D : Bool → TargetRanges d} {κ : Type} (hκ : Fintype κ) {Rm : κ → TargetRanges d}
    (Cov : ℕ → List (Σ X Y : Word (Bool ⊕ κ), real (gl Rm D) X ⟶ real (gl Rm D) Y) → Prop)
    (hall : ∀ (dG cnt litN extraN : ℕ) (hs : List DSlot)
      (Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl Rm D) X ⟶ real (gl Rm D) Y)), Cov dG Gs →
      (∀ g ∈ Gs, (leaves g.1).length + (leaves g.2.1).length ≤ dG) → hs.length + Gs.length ≤ cnt →
      (∀ h ∈ hs, h.Within dG litN) →
      ∃ (s₀ : Shape) (A₀ : ℕ → FM),
        SkelFacts G.ranges Rm D id_zeroRangeOf (prm.1, prm.2.1, prm.2.2.1, dG, cnt, litN, extraN) bnd hs Gs s₀ A₀ ∧
        SkelCover s₀ A₀ ∧ QueriesUpTo s₀ dM ∧
        ∀ (tl : List DSlot) (extra : List (List MTok × List MTok)), (∀ h ∈ tl, Boxed h.1 h.2.1 h.2.2.2) →
          tyNorm (.list Prog.slotT) (tl.map DSlot.entry) + tyNorm (.list Prog.extraT) extra ≤ extraN →
          tyNorm Prog.shapeT (s₀.extend tl extra) ≤ pnorm (prm.1, prm.2.1, prm.2.2.1, dG, cnt, litN, extraN) ∧
          SkelModel G.ranges Rm D id_zeroRangeOf (s₀.extend tl extra).fillUniv (s₀.extendA A₀ tl))
    (valid : Shape → Bool) (tests : Shape → List TestSpec) (gp : Shape → GPart) (Env : List ℝ → Prop)
    (hsup : SkelSupplyT G.ranges Rm D id_zeroRangeOf prm dM bnd valid tests gp Env Cov) :
    ∃ s₀ : Shape, tyNorm Prog.shapeT s₀ ≤ pnorm prm ∧ valid s₀.fillUniv = true ∧
      ∀ L, Env L → (s₀.fillUniv.compileVT (tests s₀.fillUniv) (gp s₀.fillUniv)).Holds (envOf L) := by
  obtain ⟨hd, Gs, hcov, hw, hc, hh, hsk⟩ := hsup
  obtain ⟨s₀, A₀, hF, hC, hQ, hext⟩ := hall _ _ _ _ hd Gs hcov hw hc hh
  obtain ⟨tl, extra, hbt, hsz, hv, hLits, hExtra, hR, hTab⟩ := hsk s₀ A₀ hF hC hQ
  obtain ⟨hnorm, hbx, ha, hsym, Mo, Da, hD, hch, hT⟩ := hext tl extra hbt hsz
  exact ⟨s₀.extend tl extra, hnorm, hv, fun L hL =>
    Shape.compileVT_of_listed _ _ _ L hbx (hLits L hL) hExtra ha hsym Mo hD hch
      (replicaAt_of_repSem G.ranges Rm D id_zeroRangeOf Mo hT hR) hTab⟩

end SymPlGH.Decision.Compile.Bal
