module

public import SymPlGH.Decision.Compile.Bal.OddCol.SumCall
public import SymPlGH.Decision.Bounded.PairSumSizes
public import SymPlGH.Decision.Compile.Bal.OddCol.NatCut
public import SymPlGH.Decision.Compile.Bal.OddCol.AllBridge

/-!
# The realized sizes of the letters of the cut table (Section 44)

Theorem 43.9 with
Section 44: the letters
of the shape, the realized carriers, the named objects of a graded realization and the bridges of all simple units are
realized within one size.

* `oddTableK_pos`, `le_oddDmS`, `le_inBound`: the reference bound of the table is positive, and the bound of the
  input letters is within the size `oddDmS` of the graded realization;
* `bimDims_le_of_gl`: the sizes of the realized letters of a shape are within a bound of the realized letters;
* `card_detGlT_le`, `card_detGl_le`: the moved letters and remainders of the sum of the corners of the detector setups
  are realized within `max (pDl (n + k) (k (p³ + 1))) (pRm (n + k) (k (p³ + 1)) k)` coordinates (Theorem 43.9), in `T_c`
  and in the natural category, when the chains compressed by each corner are within `p^ℓ k`, with at most `n` chains
  and at most `k` corners;
* `card_natOuter_le`: the outer letters of a graded table of the natural category are within a bound of the carriers,
  the named objects and the bridges;
* `legal_of_B_mem`, `card_objV_le`: the named objects of a graded realization are within its size and a bound of its
  input letters;
* `card_inCorner_le`, `card_natReal_flat_le`: the input letters at the corner objects of token words;
* `card_natUnit_le`, `card_allBridges_le`, `card_allBridges_I`: the bridges of all simple units;
* `card_shape_le`, `length_sumFac_le`, `le_of_mem_sumFac`, `length_letsOf`, `length_objList`, `card_CLu_eq`,
  `card_CLu_le`: the counts of the letters of the shape, of the factors, of the named objects and of the cut
  letters.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.IdempotentCompletion
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Graded SymPlGH.Decision.Loops SymPlGH.Decision.Loops.Cut
open SymPlGH.Decision.Compile.Bal.Graded SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open SymPlGH.Tensor.Symmetry SymPlGH.Decision.Bounded

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

universe u v

/-- The reference bound `q^(2q)` of the table is positive. -/
theorem oddTableK_pos (q : ℕ) : 0 < oddTableK q := by
  unfold oddTableK
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  · exact pow_pos hq _

/-- **The bound of the input letters, the bridges, the carriers and the reference is within `oddDmS`**: the objects
`Z v̄` of the input letters contain the input letters. -/
theorem le_oddDmS {k ℓ p : ℕ} (hk : 0 < k) : max 1 p ^ (2 * k + 1) * k ≤ oddDmS k ℓ p k := by
  refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
  unfold inDimS strDimS
  exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (pow_pos (lt_of_lt_of_le Nat.one_pos (le_max_left _ _)) _) hk)

/-- The realized carriers, the reference and the bridges within the bound of the input letters. -/
theorem le_inBound {k p : ℕ} (hk : 0 < k) : p ≤ max 1 p ^ (2 * k + 1) * k ∧ k ≤ max 1 p ^ (2 * k + 1) * k ∧
    max 1 p ^ k * k ≤ max 1 p ^ (2 * k + 1) * k := by
  have h1 : 0 < max 1 p := lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  refine ⟨?_, Nat.le_mul_of_pos_left _ (pow_pos h1 _), Nat.mul_le_mul_right _ (Nat.pow_le_pow_right h1 (by omega))⟩
  calc p ≤ max 1 p := le_max_right _ _
    _ ≤ max 1 p ^ (2 * k + 1) := Nat.le_self_pow (by omega) _
    _ ≤ max 1 p ^ (2 * k + 1) * k := Nat.le_mul_of_pos_right _ hk

/-! ### The letters of a shape -/

section Shape

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)
  {κ : Type} [Fintype κ] (R : κ → C) (D : Bool → C) (z : C)

/-- **The sizes of the realized letters of a shape are within a bound of the realized letters**, the other numbers
naming a zero object (`Bounded.bimDims_le` at a zero object). -/
theorem bimDims_le_of_gl {c : ℕ} (hz : 𝟙 z = 0) (hc : ∀ l, Fintype.card (G.obj (gl R D l)).bim.ι ≤ c) :
    ∀ c' ∈ bimDims G R D z, c' ≤ c :=
  Bounded.bimDims_le G R D z (fun b => hc (.inl b)) (fun l => hc (.inr l))
    ((card_obj_eq_zero G hz).trans_le (Nat.zero_le _))

end Shape

/-! ### The letters of the sum of the corners of the detector setups -/

section Det

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} (Od : OddDetectorData d)
  (rows : ∀ X : C, d.toComplexDagger.RowState X) (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))
  (Q : CentralDuals Od.R.tcRangeCentralLetters)
  (sums : ∀ (n : ℕ) (A : Fin n → C), ∃ (X : C) (O : OrthDecomp d X n A), ∀ j x, (Od.Xs x).Natural (O.ι j))
  (Us : UnitSplit (naturalDagger Od.Xs))
  {ι : Type} [Fintype ι] (a : ι → Fin Us.m) [∀ c, Fact (UnitProj (naturalDagger Od.Xs) (Us.o (a c)))]
  (hs : ∀ c, SimpleUnit (tcDagger Od.Xs Od.gens) (tcUnit (Us.o (a c))))
  (hsep : CornerSep fun c => tcUnit (gens := Od.gens) (Us.o (a c)))

/-- **The letters and remainders of the sum of the corners are realized within the bounds of the sum** (Theorem 43.9)
at the realization of the symmetric ranges of the sum in `T_c`. -/
theorem card_detGlT_le {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)
    [Fact (UnitProj (tcDagger Od.Xs Od.gens) (oSum fun c => tcUnit (gens := Od.gens) (Us.o (a c))))]
    {n p k : ℕ} (hn : Fintype.card Od.Γ ≤ n) (hk : F.k ≤ k) (hι : Fintype.card ι ≤ k) (hkp : k ≤ p)
    (hw : ∀ c (w : List Od.Γ), Fintype.card ((tcRealization Od G).ranges.obj (cmpRange (tcUnit (Us.o (a c)))
      (listObj (fun q => incl (tcDagger Od.Xs Od.gens) (Od.chainTc q).obj) w))).bim.ι ≤ p ^ w.length * k) :
    ∀ l, Fintype.card ((tcSymReal Od G (oSum fun c => tcUnit (gens := Od.gens) (Us.o (a c)))).obj
      (gl (detR Od rows fin Q sums Us a hs hsep) (detD Od rows fin Q sums Us a hs hsep) l)).bim.ι ≤
      max (pDl (n + k) (k * (p ^ 3 + 1))) (pRm (n + k) (k * (p ^ 3 + 1)) k) := by
  have hz := fun c => Od.letter_card_leE (tcRealization Od G) (hw c) hkp
  rintro (b | x)
  · exact le_max_of_le_left (card_sumLetter_le hsep ((tcRealization Od G).ranges.restrictFull
      (SymRange (tcDagger Od.Xs Od.gens) (oSum fun c => tcUnit (gens := Od.gens) (Us.o (a c)))))
      (tc_hasOrthSums sums) (detU Od rows fin Q Us a hs) id hn hι hz b)
  · exact le_max_of_le_right (card_sumRem_le hsep ((tcRealization Od G).ranges.restrictFull
      (SymRange (tcDagger Od.Xs Od.gens) (oSum fun c => tcUnit (gens := Od.gens) (Us.o (a c)))))
      (tc_hasOrthSums sums) (detU Od rows fin Q Us a hs) id (tcChain Od) hn hk hι hw hz (some x))

/-- **The moved letters and remainders of the sum of the corners are realized within the bounds of the sum** at the
realization of the symmetric ranges of the sum in the natural category (`exists_detGR`). -/
theorem card_detGl_le {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)
    {n p k : ℕ} (hn : Fintype.card Od.Γ ≤ n) (hk : F.k ≤ k) (hι : Fintype.card ι ≤ k) (hkp : k ≤ p)
    (hw : ∀ c (w : List Od.Γ), Fintype.card ((tcRealization Od G).ranges.obj (cmpRange (tcUnit (Us.o (a c)))
      (listObj (fun q => incl (tcDagger Od.Xs Od.gens) (Od.chainTc q).obj) w))).bim.ι ≤ p ^ w.length * k) :
    ∀ l, Fintype.card (((G.toNatural Od.Xs).ranges.restrictFull (SymRange (naturalDagger Od.Xs)
      (oSum fun c => tcUnit (gens := Od.gens) (Us.o (a c))).hom)).ranges.obj
        (gl (fun x => symMove (oSum fun c => tcUnit (Us.o (a c))) (detR Od rows fin Q sums Us a hs hsep x))
          (fun b => symMove (oSum fun c => tcUnit (Us.o (a c))) (detD Od rows fin Q sums Us a hs hsep b)) l)).bim.ι ≤
      max (pDl (n + k) (k * (p ^ 3 + 1))) (pRm (n + k) (k * (p ^ 3 + 1)) k) := by
  have : Fact (UnitProj (tcDagger Od.Xs Od.gens) (oSum fun c => tcUnit (gens := Od.gens) (Us.o (a c)))) :=
    ⟨unitProj_oSum (fun c => Fact.out) fun _ _ hne => hsep.orth hne⟩
  rintro (b | x)
  · exact card_detGlT_le Od rows fin Q sums Us a hs hsep G hn hk hι hkp hw (.inl b)
  · exact card_detGlT_le Od rows fin Q sums Us a hs hsep G hn hk hι hkp hw (.inr x)

end Det

/-! ### The outer letters of a graded table of the natural category -/

section Outer

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  (Od : OddDetectorData d) (G₀ : BimFunctor d F)
  (e : 𝟙_ (NaturalComponent Od.Xs Od.gens) ⟶ 𝟙_ (NaturalComponent Od.Xs Od.gens))
  [Fact (UnitProj (tcDagger Od.Xs Od.gens) e)]
  {κ : Type} [Fintype κ] (R : κ → TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (D : Bool → TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y))
  (gc : GradedChecks (d := DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs) e.hom))
    (symMoveGens e R D (listedGens Gs)))
  (inp : GradedInputs (symMoveGens e R D (listedGens Gs)) gc) [Fintype inp.ι]
  (Oc : Bool → BimCat F)
  (UB : UnitBridges (DaggerKaroubi.monoidalDagger (naturalDagger Od.Xs))
    (𝟙 (𝟙_ (TargetRanges (naturalDagger Od.Xs)))))

/-- **The outer letters of a graded table of the natural category are within a bound** of the carriers, of the named
objects and of the bridges. -/
theorem card_natOuter_le {Dm : ℕ} (hOc : ∀ b, Fintype.card (Oc b).bim.ι ≤ Dm)
    (hobj : ∀ o ∈ objList gc inp, Fintype.card ((natReal Od G₀).obj (widen (objV gc inp o))).bim.ι ≤ Dm)
    (hbr : ∀ i, Fintype.card ((natReal Od G₀).obj (natUnit Od (UB.Db i))).bim.ι ≤ Dm ∧
      Fintype.card ((natReal Od G₀).obj (natUnit Od (UB.Db' i))).bim.ι ≤ Dm) :
    ∀ M ∈ natOuter Od G₀ Oc (gOb Od e R D Gs gc inp (brObs Od UB)), Fintype.card M.bim.ι ≤ Dm := by
  intro M hM
  rcases List.mem_append.1 hM with h | h
  · rcases List.mem_cons.1 h with rfl | h
    · exact hOc false
    · rcases List.mem_cons.1 h with rfl | h
      · exact hOc true
      · cases h
  · obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 h
    rcases List.mem_append.1 hY with h' | h'
    · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 h'
      exact hobj o ho
    · rcases List.mem_append.1 h' with h'' | h''
      · obtain ⟨j, hj⟩ := List.mem_ofFn.1 h''
        rw [← hj]
        exact (hbr _).1
      · obtain ⟨j, hj⟩ := List.mem_ofFn.1 h''
        rw [← hj]
        exact (hbr _).2

/-- **A named object of a listed rule code is the object of a legal rule.** -/
theorem legal_of_B_mem {r : Rule gc.Φ.n} (h : ObjName.B r ∈ objList gc inp) : r.Legal gc.Φ := by
  unfold objList at h
  rcases List.mem_append.1 h with h | h
  · rcases List.mem_append.1 h with h | h
    · rcases List.mem_append.1 h with h | h
      · rcases List.mem_append.1 h with h | h
        · obtain ⟨_, -, h⟩ := List.mem_map.1 h
          cases h
        · obtain ⟨_, -, h⟩ := List.mem_map.1 h
          cases h
      · obtain ⟨⟨x, hx⟩, -, h⟩ := List.mem_map.1 h
        cases h
        exact (Classical.choose_spec (FactorsC.exists_of_mem_allRules gc.Φ hx)).1
    · obtain ⟨_, -, h⟩ := List.mem_map.1 h
      cases h
  · obtain ⟨_, -, h⟩ := List.mem_map.1 h
    cases h

end Outer

/-! ### The named objects of a graded realization -/

section Named

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  (Od : OddDetectorData d) (G₀ : BimFunctor d F)
  (e : 𝟙_ (NaturalComponent Od.Xs Od.gens) ⟶ 𝟙_ (NaturalComponent Od.Xs Od.gens))
  [Fact (UnitProj (tcDagger Od.Xs Od.gens) e)]
  {κ : Type} [Fintype κ] (R : κ → TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (D : Bool → TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y))

/-- **The named objects of a graded realization are within its size** and a bound of its input letters. -/
theorem card_objV_le {fac : List ℕ} {N W Wo E Dm DZ : ℕ}
    (GR : GradedRealization (DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs) e.hom))
      (fun x => symMove e (R x)) (fun b => symMove e (D b)) (symMoveGens e R D (listedGens Gs))
      ((G₀.toNatural Od.Xs).ranges.restrictFull (SymRange (naturalDagger Od.Xs) e.hom)).ranges fac N W Wo E Dm)
    [Fintype GR.inp.ι]
    (hZ : ∀ y, Fintype.card ((natReal Od G₀).obj (widen (GR.inp.Z y))).bim.ι ≤ DZ) :
    ∀ o ∈ objList GR.gc GR.inp, Fintype.card ((natReal Od G₀).obj (widen (objV GR.gc GR.inp o))).bim.ι ≤
      max Dm DZ := by
  intro o ho
  cases o with
  | s a => exact (GR.dim_s a).1.trans (le_max_left _ _)
  | sb a => exact (GR.dim_s a).2.trans (le_max_left _ _)
  | B r =>
    have hr := legal_of_B_mem Od e R D Gs GR.gc GR.inp ho
    show Fintype.card ((natReal Od G₀).obj (widen (dite (r.Legal GR.gc.Φ) (fun h => (GR.gc.Rs.B r h).X)
      (fun _ => 𝟙_ _)))).bim.ι ≤ _
    rw [dite_eq_left hr]
    exact (GR.dim_B r hr).trans (le_max_left _ _)
  | Z y => exact (hZ y).trans (le_max_right _ _)
  | A y => exact (GR.dim_A y).trans (le_max_left _ _)

end Named

/-! ### The input letters at the corner objects of token words -/

section Corner

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)

/-- **The corner object of a token word is realized within the bound of its cut path** (Section 44). -/
theorem card_inCorner_le {g : LoopGraph} (S : CutSetting g d) (a : Fin S.m) [Fact (UnitProj d (S.o a))] {p kr : ℕ}
    (hp : ∀ t, Fintype.card (G.obj (S.tobj t)).bim.ι ≤ p) (hk : F.k ≤ kr) (X : List (Tok S.m S.Γ))
    (hX : S.FitsFrom a a X) : Fintype.card (G.ranges.obj (S.inCorner a X hX).obj).bim.ι ≤ p ^ X.length * kr := by
  obtain ⟨e', he'⟩ := S.exists_iso_inCorner a X hX
  exact (card_le_of_isometry G.ranges e' he').trans (card_path_le G S hp hk X)

variable (Od : OddDetectorData d) {ι : Type} {o : ι → (𝟙_ (NaturalCat Od.Xs) ⟶ 𝟙_ (NaturalCat Od.Xs))}
  [∀ c, Fact (UnitProj (naturalDagger Od.Xs) (o c))]

/-- **A range of a corner, flattened and widened, is realized within the size of its corner object.** -/
theorem card_natReal_flat_le (e : 𝟙_ (NaturalCat Od.Xs) ⟶ 𝟙_ (NaturalCat Od.Xs))
    [Fact (UnitProj (naturalDagger Od.Xs) e)]
    (h : ∀ c (X : TargetRanges (naturalDagger Od.Xs)), Absorbs (naturalDagger Od.Xs) (o c) X →
      SymRange (naturalDagger Od.Xs) e X) (c : ι)
    (Y : TargetRanges (Corner.dagger (d := naturalDagger Od.Xs) (o := o c))) :
    Fintype.card ((natReal Od G).obj (widen (flatSAt e h c Y))).bim.ι ≤
      Fintype.card ((G.toNatural Od.Xs).ranges.obj Y.obj.X.obj).bim.ι :=
  card_ranges_le _ _

end Corner

/-! ### The bridges of all simple units -/

section Bridges

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)
  (Od : OddDetectorData d)

/-- **The identity range of a range of the natural category is realized within the size of the range.** -/
theorem card_natUnit_le (Y : TargetRanges (naturalDagger Od.Xs)) :
    Fintype.card ((natReal Od G).obj (natUnit Od Y)).bim.ι ≤ Fintype.card ((G.toNatural Od.Xs).ranges.obj Y).bim.ι :=
  card_ranges_le _ _

variable {hL hR : ℕ} (L : LetterData (naturalDagger Od.Xs) hL hR) (Us : UnitSplit (naturalDagger Od.Xs))
  (τ : (naturalDagger Od.Xs).toComplexDagger.RowState (𝟙_ (NaturalCat Od.Xs)))
  (org : Fin Us.m → Fin Us.m) (horg : ∀ a, (fullGraph L Us).Reachable a (org a)) (hfix : ∀ a, org (org a) = org a)

/-- **The bridges of all simple units are realized within `max 1 p ^ k` times the reference** (Section 44): the
empty bridges are ranges of simple units, the others cut paths of fewer than `m ≤ k` occurrences. -/
theorem card_allBridges_le {p kr k : ℕ}
    (hp : ∀ t, Fintype.card ((G.toNatural Od.Xs).obj ((L.joinSetting Us).tobj t)).bim.ι ≤ p) (hkr : F.k ≤ kr)
    (hk : Us.m ≤ k) (i : Fin Us.m) :
    Fintype.card ((natReal Od G).obj (natUnit Od ((allBridges L Us τ org horg hfix).Db i))).bim.ι ≤
        max 1 p ^ k * kr ∧
      Fintype.card ((natReal Od G).obj (natUnit Od ((allBridges L Us τ org horg hfix).Db' i))).bim.ι ≤
        max 1 p ^ k * kr := by
  have h1 : 1 ≤ max 1 p ^ k := Nat.one_le_pow _ _ (lt_of_lt_of_le Nat.one_pos (le_max_left 1 p))
  have hunit : ∀ a₀, Fintype.card ((G.toNatural Od.Xs).ranges.obj
      (unitObj ((L.joinSetting Us).o_proj a₀))).bim.ι ≤ max 1 p ^ k * kr := fun a₀ => by
    refine (card_ranges_le _ _).trans ?_
    change Fintype.card ((G.toNatural Od.Xs).obj (𝟙_ (NaturalCat Od.Xs))).bim.ι ≤ _
    rw [card_unit_obj_eq]
    calc F.k ≤ kr := hkr
      _ = 1 * kr := (one_mul _).symm
      _ ≤ max 1 p ^ k * kr := Nat.mul_le_mul_right _ h1
  have hpath : ∀ X : List (Tok Us.m L.Γ), X.length ≤ k →
      Fintype.card ((G.toNatural Od.Xs).ranges.obj ((L.joinSetting Us).path X)).bim.ι ≤ max 1 p ^ k * kr :=
    fun X hX => (card_path_le (G.toNatural Od.Xs) (L.joinSetting Us) hp hkr X).trans (Nat.mul_le_mul_right _
      ((Nat.pow_le_pow_left (le_max_right 1 p) _).trans
        (Nat.pow_le_pow_right (lt_of_lt_of_le Nat.one_pos (le_max_left 1 p)) hX)))
  refine ⟨(card_natUnit_le G Od _).trans ?_, (card_natUnit_le G Od _).trans ?_⟩
  · change Fintype.card ((G.toNatural Od.Xs).ranges.obj (bDb L Us (org i) (relIdx L Us org horg i))).bim.ι ≤ _
    rcases relIdx L Us org horg i with _ | b
    · exact hunit _
    · exact hpath _ ((bpath_spec L Us (org i) b).2.2.1.le.trans hk)
  · change Fintype.card ((G.toNatural Od.Xs).ranges.obj (bDb' L Us (org i) (relIdx L Us org horg i))).bim.ι ≤ _
    rcases relIdx L Us org horg i with _ | b
    · exact hunit _
    · exact hpath _ ((length_dualW _ _).le.trans ((bpath_spec L Us (org i) b).2.2.1.le.trans hk))

/-- The bridge indices of all simple units are the simple units. -/
theorem card_allBridges_I :
    @Fintype.card (allBridges L Us τ org horg hfix).I (allBridges L Us τ org horg hfix).fin = Us.m :=
  Fintype.card_fin _

end Bridges


/-! ### The counts of the cut table -/

section Counts

/-- **The letters of the shape of the sum of the corners**: `2 + 2^(2q + 1)` codes for at most `2q` chains. -/
theorem card_shape_le {Γ : Type} [Fintype Γ] {q : ℕ} (h : Fintype.card Γ ≤ 2 * q) :
    2 + Fintype.card (Finset Γ × Bool) ≤ 2 + 2 ^ (2 * q + 1) := by
  rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_bool, pow_succ]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) h)) _

/-- The factors of a family of corners: at most `b` at each corner. -/
theorem length_sumFac_le {ι : Type} [Fintype ι] {fac : ι → List ℕ} {b : ℕ} (h : ∀ c, (fac c).length ≤ b) :
    (sumFac fac).length ≤ Fintype.card ι * b := by
  unfold sumFac
  rw [List.length_flatMap]
  refine (List.sum_le_length_nsmul _ b fun m hm => ?_).trans ?_
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hm
    exact h _
  · simp

/-- The orders of the factors of a family of corners. -/
theorem le_of_mem_sumFac {ι : Type} [Fintype ι] {fac : ι → List ℕ} {b : ℕ} (h : ∀ c, ∀ f ∈ fac c, f ≤ b) :
    ∀ f ∈ sumFac fac, f ≤ b := by
  intro f hf
  obtain ⟨j, -, hj⟩ := List.mem_flatMap.1 hf
  exact h _ f hj

/-- There are `2 n` cut letters for `n` bridges. -/
theorem length_letsOf (n : ℕ) : (letsOf n).length = 2 * n := by
  have h : ∀ l : List (Fin n), (l.flatMap fun i => [(i, true), (i, false)]).length = 2 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
      simp only [List.length_cons, List.length_nil]
      omega
  unfold letsOf
  rw [h, List.length_finRange]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {κ Λ : Type} {R : κ → C} {D : Λ → C}
  {G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)}

/-- **The number of the named objects**: two grading letters per factor, each with `s` and `s̄`, the listed rule
codes, and the input letters with their objects. -/
theorem length_objList (gc : GradedChecks (d := d) G) (inp : GradedInputs G gc) [Fintype inp.ι] :
    (objList gc inp).length =
      4 * gc.Φ.n + (allRules (FactorsC.fac gc.Φ)).length + 2 * Fintype.card inp.ι := by
  unfold objList
  simp only [List.length_append, List.length_map, List.length_attach, Finset.length_toList, Finset.card_univ,
    length_letsOf]
  ring

end Counts

section CountsCut

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} (Od : OddDetectorData d)
  (UB : UnitBridges (DaggerKaroubi.monoidalDagger (naturalDagger Od.Xs))
    (𝟙 (𝟙_ (TargetRanges (naturalDagger Od.Xs)))))

/-- The cut letters of the bridges: two carriers and the unit path between any two bridge indices. -/
theorem card_CLu_eq : Fintype.card (CLu Od UB) =
    2 * (@Fintype.card UB.I UB.fin * @Fintype.card UB.I UB.fin) +
      @Fintype.card UB.I UB.fin * @Fintype.card UB.I UB.fin := by
  let _ : Fintype UB.I := UB.fin
  have e : Fintype.card (CLu Od UB) = Fintype.card (((Bool ⊕ Empty) × UB.I × UB.I) ⊕ (UB.I × UB.I)) :=
    Fintype.card_congr (Equiv.refl _)
  rw [e, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_sum, Fintype.card_bool,
    Fintype.card_empty]

/-- **The cut letters of the bridges** are at most `3 k²` for at most `k` bridge indices. -/
theorem card_CLu_le {k : ℕ} (h : @Fintype.card UB.I UB.fin ≤ k) : Fintype.card (CLu Od UB) ≤ 3 * k ^ 2 := by
  rw [card_CLu_eq]
  nlinarith [Nat.mul_le_mul h h]

end CountsCut

end SymPlGH.Decision.Compile.Bal.OddCol
