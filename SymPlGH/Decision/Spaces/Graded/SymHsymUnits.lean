module

public import SymPlGH.Decision.Spaces.Graded.SymHsymLift
public import SymPlGH.Decision.Spaces.Graded.SharpCall
public import SymPlGH.Decision.Spaces.Graded.SymEsComp

/-!
# The symmetric maps of the sharp data have bounded expressions at a target with several simple units
(Lemmas 43.1 and 43.8)

Lemma 43.1 (ordinary fibres and their sizes: in `𝒮` the unit's endomorphisms make up a commutative
matrix star algebra over `K`; by naturality with the unit each minimal projection acts the same way on either
side of any object; restricting to a summand is monoidal, the at most `k` restrictions are jointly faithful,
and every summand is rigid with simple unit; the list is first computed and then evaluated at the concrete
matrices supplied), with Lemma 43.8 (`𝒮_m` is the symmetry that the swaps, the cups and all target states on
symmetric words of length at most `m` generate) and Section 44 (the graded test over the sum of corners so
obtained), for the symmetry `stSpaces fin r s m` at a target `K` whose unit need not be simple.

The unit of `K` is a sum of orthogonal simple units `o_i` (`exists_simpleUnits`), so every map `f` between words is
`Σ_i f ≫ lact o_i`. At each `o_i` the cut of a symmetric map to the corner lies in the symmetry of the corner at the
same `m` (`cnMap_mem_stSpaces`); the corner has an ordinary fibre (`exists_cornerFibre`), so the cut is a combination
of the listed values of the universal list of one reading (`mem_span_lvalC`); each listed value is the cut of the same
expression read in `K` with the cups, the flips and the read-back basis states of the corner (`liftTab`,
`genC_corner`), whose value lies in the span of maps with expressions of size `2 |l| + 1` in the generators of the
sharp data (`lvalA_mem_span`: the read-back states are combinations of the listed basis states); and the action
`lact o_i` on a word is `λ⁻¹ (o_i ▷ W) λ` with `o_i` a combination of the listed states on the empty word
(`lact_mem_span`). Reading back the cut gives `f ≫ lact o_i`.

* `symEsU p m L = symEs p m L + 9`: the expression bound, computable (`symEsU_computable`);
* `hsym_stSpaces_units`: **every symmetric map between words of at most `L` leaves in all is a combination of maps
  with generating expressions of size at most `symEsU p m L`** in the generators of the sharp data, when `K` has
  faithful positive functionals, finite-dimensional Hom spaces, exchanged conjugate cups and states on nonempty words
  spanning at most `p ^ wlen` dimensions — the hypothesis `hsym` of `genAll_of_sharp`;
* `genAll_sharpData_units`: `genAll_sharpData` at such a target.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Graded

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Fibres SymPlGH.Decision.Compile
open SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Univ SymPlGH.Decision.Bounded

attribute [local instance] SymPlGH.karoubiLinear
attribute [local instance] SymPlGH.IdempotentCompletion.monoidal
attribute [local instance] SymPlGH.CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] SymPlGH.CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

universe u v

/-! ### The expression bound -/

/-- **The expression bound of the symmetric maps at a target with several simple units**: the bound `symEs p m L` of
one reading, plus the cost of the action of a simple unit. -/
def symEsU (p m L : ℕ) : ℕ := symEs p m L + 9

/-- `symEsU` is computable as a function of the tuple of its arguments. -/
theorem symEsU_computable : Computable fun x : ℕ × ℕ × ℕ => symEsU x.1 x.2.1 x.2.2 :=
  (Primrec.nat_add.to_comp.comp symEs_computable (Computable.const 9)).of_eq fun _ => rfl

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [Preadditive K] [Linear ℂ K]
  [MonoidalPreadditive K] [MonoidalLinear ℂ K] {dK : MonoidalDagger K} {D : Bool → K}
  (Z : CentralLetters D dK) {r : 𝟙_ K ⟶ D false ⊗ D true} {s : 𝟙_ K ⟶ D true ⊗ D false}

/-! ### The generators of the corner read in `K` -/

section Table

variable (fin : ∀ X Y : K, FiniteDimensional ℂ (X ⟶ Y)) (o : 𝟙_ K ⟶ 𝟙_ K) [Fact (UnitProj dK o)]

variable (r s) in
/-- **The generators of the universal symmetric shape for the corner of `o`, read in `K`**: the cups, and in the slot
of a state the read-back basis state of the corner. -/
def symIdxVK : (g : Bool ⊕ (List Bool × ℕ)) → (real D (symIdxW g).1 ⟶ real D (symIdxW g).2)
  | .inl true => s
  | .inl false => r
  | .inr (l, i) => cnLift dK D o (padState (D := cnL dK D o) (Corner.finiteDimensional fin) l i)

variable (r s) in
/-- **The table of the generators of the universal symmetric shape for the corner of `o`, read in `K`**: the cups and
the read-back basis states of the corner, then the four flips. -/
def liftTab (p m : ℕ) (k : ℕ) : Option (Σ U V : Word Bool, real D U ⟶ real D V) :=
  if h : k < (symIdx p m).length then
    some ⟨(symIdxW (symIdx p m)[k]).1, (symIdxW (symIdx p m)[k]).2, symIdxVK (dK := dK) r s fin o (symIdx p m)[k]⟩
  else if k < (symIdx p m).length + 4 then
    some (flipC Z (decide ((k - (symIdx p m).length) / 2 = 0)) (decide ((k - (symIdx p m).length) % 2 = 0)))
  else none

/-- The corner map of an index value is the index value of the corner letters. -/
theorem cnMap_symIdxVK : ∀ g : Bool ⊕ (List Bool × ℕ),
    cnMap (dK := dK) (o := o) (Zk := Z) (symIdxVK (dK := dK) r s fin o g) =
      symIdxV (D := cnL dK D o) (Corner.finiteDimensional fin) (ccup o (rngState dK r)) (ccup o (rngState dK s)) g
  | .inl true => cnMap_state' Z s
  | .inl false => cnMap_state' Z r
  | .inr (_, _) => cnMap_cnLift Z _

/-- **The table of the corner is the cut of the table read in `K`.** -/
theorem genC_corner (p m k : ℕ) :
    genC (d := Corner.dagger (d := dK) (o := o)) (Corner.finiteDimensional fin) (cmpLetters o (rangeLetters dK Z))
        (ccup o (rngState dK r)) (ccup o (rngState dK s)) p m k =
      (liftTab Z r s fin o p m k).map
        (termMapSig (fun {U V} (g : real D U ⟶ real D V) => cnMap (dK := dK) (o := o) (Zk := Z) g)) := by
  unfold genC liftTab
  by_cases hk : k < (symIdx p m).length
  · rw [dite_of hk, dite_of hk, Option.map_some]
    simp only [termMapSig, cnMap_symIdxVK]
  · rw [dite_of_not hk, dite_of_not hk]
    by_cases hk' : k < (symIdx p m).length + 4
    · rw [ite_of hk', ite_of hk', Option.map_some]
      simp only [termMapSig, flipC, cnMap_hb' Z]
    · rw [ite_of_not hk', ite_of_not hk']
      rfl

variable {κ : Type} {R : κ → K} {E : Decompositions κ Bool R D} {bs : RemainderMaps κ Bool R D}
  {lΛ : List Bool} {lκ : List κ} {lidx : ∀ i j : Option κ, List (bs.idx i j)}

/-- **A state of `K` on a listed word lies in the span of the listed basis states.** -/
theorem state_mem_span {m : ℕ} {l : List Bool} (hl : l ∈ boolLists m) (t : 𝟙_ K ⟶ real D (canonL l)) :
    t ∈ Submodule.span ℂ (genTSet dK R (symSharpGens fin Z r s m E bs lΛ lκ lidx) 1 .empty (canonL l)) := by
  have := fin (𝟙_ K) (real D (canonL l))
  refine Submodule.span_mono ?_ ((Module.finBasis ℂ (𝟙_ K ⟶ real D (canonL l))).mem_span t)
  rintro _ ⟨i, rfl⟩
  exact genT_stGens (g := ⟨.empty, canonL l, Module.finBasis ℂ (𝟙_ K ⟶ real D (canonL l)) i⟩)
    (List.mem_append_right _ (List.mem_flatMap.2 ⟨l, hl, List.mem_ofFn.2 ⟨i, rfl⟩⟩))

/-- **Every entry of the table read in `K` lies in the span of the generators of the sharp data**: the cups and flips
are listed, and the read-back states are combinations of the listed basis states. -/
theorem liftTab_mem_span (hΛ : ∀ a, a ∈ lΛ) (p m : ℕ) :
    ∀ k x, liftTab Z r s fin o p m k = some x →
      x.2.2 ∈ Submodule.span ℂ (genTSet dK R (symSharpGens fin Z r s m E bs lΛ lκ lidx) 1 x.1 x.2.1) := by
  intro k x hx
  unfold liftTab at hx
  by_cases hk : k < (symIdx p m).length
  · rw [dite_of hk, Option.some.injEq] at hx
    subst hx
    have hg := List.getElem_mem hk
    generalize (symIdx p m)[k] = g at hg ⊢
    rcases g with b | ⟨l, i⟩
    · cases b
      · exact Submodule.subset_span (genT_stGens (g := ⟨.empty, .tensor (.letter false) (.letter true), r⟩)
          (List.mem_append_left _ (by simp [cupsList])))
      · exact Submodule.subset_span (genT_stGens (g := ⟨.empty, .tensor (.letter true) (.letter false), s⟩)
          (List.mem_append_left _ (by simp [cupsList])))
    · have hl : l ∈ boolLists m := by
        simp only [symIdx, List.mem_append, List.mem_cons, List.not_mem_nil, reduceCtorEq, or_self,
          List.mem_flatMap, List.mem_map, List.mem_range, false_or] at hg
        obtain ⟨l', hl', i', -, he⟩ := hg
        cases he
        exact hl'
      exact state_mem_span Z fin hl _
  · rw [dite_of_not hk] at hx
    by_cases hk' : k < (symIdx p m).length + 4
    · rw [ite_of hk', Option.some.injEq] at hx
      subst hx
      exact Submodule.subset_span (genT_flipC (E := E) (bs := bs) (lκ := lκ) (lidx := lidx) hΛ _ _)
    · rw [ite_of_not hk'] at hx
      exact absurd hx (by simp)

end Table

/-! ### The action of a unit endomorphism -/

section Action

variable (fin : ∀ X Y : K, FiniteDimensional ℂ (X ⟶ Y)) {κ : Type} {R : κ → K} {E : Decompositions κ Bool R D}
  {bs : RemainderMaps κ Bool R D} {lΛ : List Bool} {lκ : List κ} {lidx : ∀ i j : Option κ, List (bs.idx i j)}

/-- **The action of an endomorphism of the unit on a word lies in the span of maps with expressions of size `8`**: it
is `λ⁻¹ (q ▷ W) λ`, and `q` is a combination of the listed basis states on the empty word (Lemma 43.8: all target
states on symmetric words of length at most `m`, the empty word included). -/
theorem lact_mem_span (m : ℕ) (q : 𝟙_ K ⟶ 𝟙_ K) (W : Word Bool) :
    lact q (real D W) ∈ Submodule.span ℂ (genTSet dK R (symSharpGens fin Z r s m E bs lΛ lκ lidx) 8 W W) := by
  set G := symSharpGens fin Z r s m E bs lΛ lκ lidx
  have hq : q ∈ Submodule.span ℂ (genTSet dK R G 1 .empty .empty) :=
    state_mem_span Z fin (l := []) (by cases m <;> simp [boolLists]) q
  have hT : real (gl R D) (.tensor .empty (symW κ W)) = 𝟙_ K ⊗ real D W := by
    rw [real_tensor, real_symW]
  -- `q ▷ W`
  have h1 : q ⊗ₘ 𝟙 (real D W) ∈ Submodule.span ℂ
      {t | GenT dK R D G 3 (.tensor .empty (symW κ W)) (.tensor .empty (symW κ W)) hT hT t} := by
    refine spanC_tensor (S := genTSet dK R G 1 .empty .empty) (T := {𝟙 (real D W)})
      (fun a ha b hb => ?_) hq (Submodule.subset_span rfl)
    rw [Set.mem_singleton_iff] at hb
    subst hb
    exact Submodule.subset_span ((GenT.tensor (mem_genTSet.1 ha) (GenT.id (d := dK) (G := G) (symW κ W)
      (real_symW R D W)) hT hT).mono (by omega))
  -- followed by `λ`
  have h2 : (q ⊗ₘ 𝟙 (real D W)) ≫ (λ_ (real D W)).hom ∈ Submodule.span ℂ
      {t | GenT dK R D G 5 (.tensor .empty (symW κ W)) (symW κ W) hT (real_symW R D W) t} := by
    refine spanC_comp (T := {(λ_ (real D W)).hom}) (fun a ha b hb => ?_) h1 (Submodule.subset_span rfl)
    rw [Set.mem_singleton_iff] at hb
    subst hb
    exact Submodule.subset_span ((GenT.comp ha (GenT.leftUnitor (d := dK) (G := G) (symW κ W) (real_symW R D W)
      hT)).mono (by omega))
  -- preceded by `λ⁻¹`
  have h3 : (λ_ (real D W)).inv ≫ (q ⊗ₘ 𝟙 (real D W)) ≫ (λ_ (real D W)).hom ∈
      Submodule.span ℂ (genTSet dK R G 8 W W) := by
    refine spanC_comp (S := {(λ_ (real D W)).inv}) (fun a ha b hb => ?_) (Submodule.subset_span rfl) h2
    rw [Set.mem_singleton_iff] at ha
    subst ha
    exact Submodule.subset_span (mem_genTSet.2 ((GenT.comp (GenT.leftUnitor_inv (d := dK) (G := G) (symW κ W)
      (real_symW R D W) hT) hb).mono (by omega)))
  have e : lact q (real D W) = (λ_ (real D W)).inv ≫ (q ⊗ₘ 𝟙 (real D W)) ≫ (λ_ (real D W)).hom := by
    rw [lact, tensorHom_id]
  rw [e]
  exact h3

end Action

/-! ### One simple unit -/

section Unit

variable {κ : Type} {R : κ → K} {E : Decompositions κ Bool R D} {bs : RemainderMaps κ Bool R D}
  {lΛ : List Bool} {lκ : List κ} {lidx : ∀ i j : Option κ, List (bs.idx i j)}

/-- **A symmetric map followed by the action of a simple unit is a combination of maps with expressions of size
`symEsU p m L`** (Lemma 43.1): its cut to the corner is a combination of the listed values of one reading, each the
cut of the same expression read in `K`, and the read-back cut is the map followed by the action. -/
theorem comp_lact_mem_span (rows : ∀ X : K, dK.toComplexDagger.RowState X)
    (fin : ∀ X Y : K, FiniteDimensional ℂ (X ⟶ Y)) (hc : ConjugateCups K dK D r s)
    (hex : s ≫ Z.hb true (D false) = r) {p : ℕ}
    (hK : ∀ w : Word Bool, NoEmpty w → Module.finrank ℂ (𝟙_ K ⟶ real D w) ≤ p ^ wlen w) (m L : ℕ)
    (hΛ : ∀ a, a ∈ lΛ) {o : 𝟙_ K ⟶ 𝟙_ K} [Fact (UnitProj dK o)] (hs : SimpleUnit dK o) {U W : Word Bool}
    (hUW : wleaves U + wleaves W ≤ L) {f : real D U ⟶ real D W} (hf : f ∈ (stSpaces (d := dK) fin r s m).S U W) :
    f ≫ lact o (real D W) ∈
      Submodule.span ℂ (genTSet dK R (symSharpGens fin Z r s m E bs lΛ lκ lidx) (symEsU p m L) U W) := by
  set G := symSharpGens fin Z r s m E bs lΛ lκ lidx
  obtain ⟨φ⟩ := exists_cornerFibre Z rows fin hc hex hs hK
  have hunit := Corner.unit_scalarSimple (d := dK) hs.ne_zero hs.minimal
  have hsz := corner_size Z fin hunit hK
  have hp : ∀ l ∈ boolLists m, Module.finrank ℂ (𝟙_ (Corner dK o) ⟶ real (cnL dK D o) (canonL l)) ≤
      p ^ l.length := fun l _ => by simpa [wlen_canonL] using hsz (canonL l)
  have hspan := mem_span_lvalC φ (Corner.finiteDimensional fin) m hp U W (cnMap_mem_stSpaces Z fin m hf)
  have hmap := Submodule.mem_map_of_mem (f := cnLiftL dK D o U W) hspan
  rw [Submodule.map_span] at hmap
  rw [← cnLift_cnMap Z f, ← cnLiftL_apply]
  refine Submodule.span_le.2 ?_ hmap
  rintro _ ⟨g, ⟨l, hl, rfl⟩, rfl⟩
  -- the listed value of the corner is the cut of the same expression read in `K`
  have e1 : lvalC (d := Corner.dagger (d := dK) (o := o)) (cmpLetters o (rangeLetters dK Z))
      (ccup o (rngState dK r)) (ccup o (rngState dK s)) p (Corner.finiteDimensional fin) m U W l =
      cnMap (dK := dK) (o := o) (Zk := Z) (lvalA dK (liftTab Z r s fin o p m) U W l) := by
    rw [lvalC_eq_lvalA]
    exact (lvalA_map (cnMap_termMapLaws Z) (genC_corner Z fin o p m) U W l).symm
  rw [cnLiftL_apply, e1, cnLift_cnMap]
  -- the length of the token list
  have hU : wE U ∈ wordsD 2 L := wE_mem_wordsD L U (by have := wdepth_lt_wleaves U; omega)
  have hW : wE W ∈ wordsD 2 L := wE_mem_wordsD L W (by have := wdepth_lt_wleaves W; omega)
  have hlen := length_le_symTok (p := p) (m := m) hU hW hl
  have h1 := lvalA_mem_span (G := G) (liftTab_mem_span Z fin o hΛ p m) U W l
  have h2 := lact_mem_span Z fin (r := r) (s := s) (E := E) (bs := bs) (lΛ := lΛ) (lκ := lκ) (lidx := lidx) m o W
  have key : ∀ a ∈ genTSet dK R G (2 * l.length + 1) U W, ∀ b ∈ genTSet dK R G 8 W W,
      a ≫ b ∈ Submodule.span ℂ (genTSet dK R G (symEsU p m L) U W) := fun a ha b hb =>
    Submodule.subset_span (mem_genTSet.2 ((GenT.comp (mem_genTSet.1 ha) (mem_genTSet.1 hb)).mono
      (by unfold symEsU symEs; omega)))
  exact spanC_comp key h1 h2

end Unit

/-! ### All simple units -/

variable {Z}

/-- **The symmetric maps of the sharp data between words of at most `L` leaves in all are combinations of maps with
generating expressions of size at most `symEsU p m L`** (Lemmas 43.1 and 43.8, at a target whose unit need not be
simple): the hypothesis `hsym` of `genAll_of_sharp` for the symmetry `stSpaces fin r s m`, the passages
`centralPassages R Z` and the symmetric generators `stGens fin r s m`, when `K` has faithful positive functionals,
finite-dimensional Hom spaces, conjugate cups exchanged by the half-braiding, and its states on words of `j ≥ 1`
letters span at most `p ^ j` dimensions. Every map is the sum of its products with the simple units of the unit. -/
theorem hsym_stSpaces_units (rows : ∀ X : K, dK.toComplexDagger.RowState X)
    (fin : ∀ X Y : K, FiniteDimensional ℂ (X ⟶ Y)) (hc : ConjugateCups K dK D r s)
    (hex : s ≫ Z.hb true (D false) = r) {p : ℕ}
    (hK : ∀ w : Word Bool, 0 < wlen w → Module.finrank ℂ (𝟙_ K ⟶ real D w) ≤ p ^ wlen w) (m : ℕ)
    {κ : Type} {R : κ → K} {E : Decompositions κ Bool R D} {bs : RemainderMaps κ Bool R D}
    {lΛ : List Bool} {lκ : List κ} {lidx : ∀ i j : Option κ, List (bs.idx i j)} (hΛ : ∀ a, a ∈ lΛ)
    (L : ℕ) :
    ∀ U W : Word Bool, wleaves U + wleaves W ≤ L → ∀ f ∈ (stSpaces (d := dK) fin r s m).S U W,
      f ∈ Submodule.span ℂ {t | GenT dK R D (symSharpGens fin Z r s m E bs lΛ lκ lidx) (symEsU p m L)
        (symW κ U) (symW κ W) (real_symW R D U) (real_symW R D W) t} := by
  intro U W hUW f hf
  obtain ⟨a, o, hs, -, hsum, -⟩ := exists_simpleUnits (d := dK) rows fin
  have hK' : ∀ w : Word Bool, NoEmpty w → Module.finrank ℂ (𝟙_ K ⟶ real D w) ≤ p ^ wlen w :=
    fun w hw => hK w (wlen_pos_of_noEmpty hw)
  have e : f = ∑ i, f ≫ lact (o i) (real D W) := by
    rw [← Preadditive.comp_sum, ← Model.lactK_sum, hsum, Model.lactK_one, Category.comp_id]
  rw [e]
  refine Submodule.sum_mem _ fun i _ => ?_
  have : Fact (UnitProj dK (o i)) := ⟨(hs i).proj⟩
  exact comp_lact_mem_span Z rows fin hc hex hK' m L hΛ (hs i) hUW hf

/-- **Every map of bounded length has a bounded expression in the generators of the bounded sharp data at a target
whose unit need not be simple** (Section 43 and Lemmas 43.8 and 43.1): `genAll_sharpData` with the symmetric maps
spanned through the simple units of the unit (`hsym_stSpaces_units`) in place of one ordinary fibre. -/
theorem genAll_sharpData_units (rows : ∀ X : K, dK.toComplexDagger.RowState X)
    (fin : ∀ X Y : K, FiniteDimensional ℂ (X ⟶ Y)) (hc : ConjugateCups K dK D r s)
    (hex : s ≫ Z.hb true (D false) = r) {p₀ : ℕ}
    (hK : ∀ w : Word Bool, 0 < wlen w → Module.finrank ℂ (𝟙_ K ⟶ real D w) ≤ p₀ ^ wlen w) {m : ℕ}
    {κ : Type} {R : κ → K} {bs : RemainderMaps κ Bool R D} {E : Decompositions κ Bool R D} {lκ : List κ}
    {lidx : ∀ i j : Option κ, List (bs.idx i j)} (hκ : ∀ l, l ∈ lκ) (hidx : ∀ i j (x : bs.idx i j), x ∈ lidx i j)
    (hcan : ∀ i j (x : bs.idx i j), ∃ l : List Bool, bs.word x = canonL l ∧ l.length ≤ m)
    (hA : AppendChecks (stSpaces (d := dK) fin r s m) bs (centralPassages R Z) E (listGens (stGens fin r s m)))
    {Bk e d₀ N : ℕ} (hBk : ∀ i l, (E.blocks i l).length ≤ Bk)
    (hEl : ∀ i l, ∀ x ∈ E.blocks i l, wleaves x.2.1 ≤ e)
    (hH : ∀ i U j V, wlen U + wlen V ≤ 2 + (e + 1) * d₀ → H (stSpaces (d := dK) fin r s m) bs i U j V = ⊤)
    (hN : ∀ i U j V, wlen U + wlen V ≤ 2 + (e + 1) * d₀ →
      Module.finrank ℂ (normal R D i U ⟶ normal R D j V) ≤ N) :
    GenAll dK R D (sharpGens (centralPassages R Z) E bs (stGens fin r s m) [true, false] lκ lidx)
      (sharpBound Bk e d₀ N (symEsU p₀ m (3 + (e + 1) * d₀ + (m + 1)))) d₀ := by
  have := fin
  have hΛ : ∀ a : Bool, a ∈ [true, false] := by decide
  refine genAll_of_sharp (mb := m + 1) hA.unitary hA.isometric hΛ hκ hidx hBk hEl ?_ hH hN ?_
  · intro i j x
    obtain ⟨l, hl, hlm⟩ := hcan i j x
    rw [hl]
    exact (wleaves_canonL_le l).trans (by omega)
  · exact hsym_stSpaces_units rows fin hc hex hK m hΛ _

end SymPlGH.Decision.Spaces.Graded
