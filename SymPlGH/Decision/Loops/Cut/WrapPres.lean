module

public import SymPlGH.Decision.Loops.Cut.MoveGen
public import SymPlGH.Decision.Loops.Cut.Odd
public import SymPlGH.Decision.Loops.Cut.Charts
public import SymPlGH.Decision.Loops.Cut.LoopGrading
public import SymPlGH.Decision.Spaces.Graded.PresMerge
public import SymPlGH.Decision.Spaces.Graded.GCut
public import SymPlGH.Decision.Spaces.Pair.CornerRemainders

/-!
# The uncut chain words at a simple unit (Section 44)

Theorem 44.4, the alphabet: the two symmetric letters and each whole remainder are restricted to `o` at both
ends. Conversely an object supported at `o` with chain length at most `b` embeds in a sum of alphabet words of
length at most `C(b) = 1 + b`: the pair comparisons are applied to the uncut chain words, replacing dual
chains by chains, and one chain at a time is inserted into the increasing remainder, which gives at most `b`
symmetric letters and one remainder; then the two outside ends are restricted, as for a pair comparison. No
chain is commuted with a simple unit.

* `cornerMove_cmp_listObj`: an uncut chain word of `T_c` restricted to `o` at both ends, moved to the natural corner,
  is the uncut chain word restricted to `o`;
* `ChainRow`: an object of the natural corner at `o_a` embedded isometrically in a sum of uncut chain words of length
  at most `b`, restricted to `o_a` at both ends; the wraps by cut paths (`chainRow_wrap`, Section 44) and the
  moved letters of the corner of `T_c` (`chainRow_move`) are chain rows;
* `NormalColumns`: the restricted normal words of the pair data (a central word followed by a strictly increasing
  chain word, restricted to `o` as a whole) decompose isometrically into remainders followed by at most as many
  symmetric letters as central letters;
* `ChainRow.toWords`: **The alphabet words of Section 44, with `e = 1`**: a chain row of length `b`
  embeds isometrically in a sum of
  words of at most `b + 1` letters of the alphabet: the pair reduction of each uncut chain word (`exists_reductionL`,
  at most one central letter per chain), restricted at its two outside ends, then the normal columns, each normal word
  read through its letters (`listW`); `ChainRow.exists_pres`: hence a presentation by the words of at most `b + 1`
  letters (`listWords`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Loops.Cut

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.IdempotentCompletion
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Graded SymPlGH.Decision.Compile.Bal

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

universe u v

/-! ### Isometric embeddings read in the ranges of identities and in a corner -/

section Transfer

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [Preadditive K] [Linear ℂ K]
  [MonoidalPreadditive K] [MonoidalLinear ℂ K] {dK : MonoidalDagger K}

/-- **An isometric embedding is one between the ranges of identities.** -/
theorem RowIso.incl {ι : Type*} {A : K} {B : ι → K} {xs : List ι} (h : RowIso dK A B xs) :
    RowIso (DaggerKaroubi.monoidalDagger dK) (incl dK A) (fun x => incl dK (B x)) xs := by
  obtain ⟨f, hf, hs⟩ := h
  refine ⟨f.map fun p => ⟨p.1, fullMap rfl rfl p.2⟩, by rw [← hf, List.map_map]; rfl, ?_⟩
  apply und_injective
  rw [gram, und_listSum_map, List.map_map]
  exact hs

variable {w : 𝟙_ K ⟶ 𝟙_ K} [hu : Fact (UnitProj dK w)]

/-- **An isometric embedding between objects absorbed by `w`** is one in the corner of `w`. -/
theorem RowIso.to_corner {ι : Type*} {A : TargetRanges dK} {B : ι → TargetRanges dK} {xs : List ι}
    (hA : Absorbs dK w A) (hB : ∀ x, Absorbs dK w (B x)) (h : RowIso (DaggerKaroubi.monoidalDagger dK) A B xs) :
    RowIso (Corner.dagger (d := dK) (o := w)) (⟨A, hA⟩ : Corner dK w) (fun x => (⟨B x, hB x⟩ : Corner dK w))
      xs := by
  obtain ⟨f, hf, hs⟩ := h
  refine ⟨f.map fun p => ⟨p.1, ObjectProperty.homMk p.2⟩, by rw [← hf, List.map_map]; rfl, ?_⟩
  apply ObjectProperty.hom_ext
  change _ = 𝟙 A
  rw [← hs]
  clear hs hf
  induction f with
  | nil => rfl
  | cons p f ih =>
    rw [List.map_cons, gram_cons, gram_cons, ← ih]
    rfl

/-- **The product of two ranges of identities** is the range of the identity of the product. -/
def inclTensor (X Y : K) : incl dK X ⊗ incl dK Y ⟶ incl dK (X ⊗ Y) :=
  fullMap (incl_tensor_p X Y) rfl (𝟙 _)

/-- The tensor inclusion is unitary. -/
theorem inclTensor_unitary (X Y : K) :
    IsUnitary (DaggerKaroubi.monoidalDagger dK) (inclTensor (dK := dK) X Y) :=
  fullMap_unitary (incl_tensor_p X Y) rfl ⟨isIso_id _, by
    show dK.adjoint (𝟙 (X ⊗ Y)) ≫ 𝟙 (X ⊗ Y) = 𝟙 (X ⊗ Y)
    rw [dK.adjoint_id, Category.comp_id]⟩

end Transfer

/-! ### Moving isometric embeddings to the ranges of the natural corner -/

section Move

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {Ξ : Type} {Xs : Ξ → DetectorPassage d}
  {gens : Set (NaturalCat Xs)}

/-- **A unit projection of the natural category as one of `T_c`** (the unit of `T_c` is that of the natural
category). -/
def tcUnit (u : 𝟙_ (NaturalCat Xs) ⟶ 𝟙_ (NaturalCat Xs)) : 𝟙_ (NaturalComponent Xs gens) ⟶ 𝟙_ (NaturalComponent Xs gens) :=
  ObjectProperty.homMk u

/-- The transported unit `tcUnit u` is a unit projection whenever `u` is one. -/
instance tcUnit_fact {u : 𝟙_ (NaturalCat Xs) ⟶ 𝟙_ (NaturalCat Xs)} [h : Fact (UnitProj (naturalDagger Xs) u)] :
    Fact (UnitProj (tcDagger Xs gens) (tcUnit (gens := gens) u)) :=
  ⟨⟨ObjectProperty.hom_ext _ h.out.idem, ObjectProperty.hom_ext _ h.out.sa⟩⟩

variable (o : 𝟙_ (NaturalComponent Xs gens) ⟶ 𝟙_ (NaturalComponent Xs gens)) [Fact (UnitProj (tcDagger Xs gens) o)]

/-- Moving ranges commutes with Gram maps. -/
theorem rangeMoveMap_gram {ι : Type*} {P : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))}
    {F : ι → TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))} (f : List (Σ x : ι, P ⟶ F x)) :
    gram (DaggerKaroubi.monoidalDagger (Corner.dagger (d := naturalDagger Xs) (o := o.hom)))
        (f.map fun p => (⟨p.1, rangeMoveMap o p.2⟩ : Σ x : ι, rangeMove o P ⟶ rangeMove o (F x))) =
      rangeMoveMap o (gram (DaggerKaroubi.monoidalDagger (Corner.dagger (d := tcDagger Xs gens) (o := o))) f) := by
  induction f with
  | nil => rfl
  | cons p f ih =>
    rw [List.map_cons, gram_cons, gram_cons, ih]
    rfl

/-- **An isometric embedding moves** to the ranges of the natural corner. -/
theorem RowIso.rangeMove {ι : Type*} {P : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))}
    {F : ι → TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))} {xs : List ι}
    (h : RowIso (DaggerKaroubi.monoidalDagger (Corner.dagger (d := tcDagger Xs gens) (o := o))) P F xs) :
    RowIso (DaggerKaroubi.monoidalDagger (Corner.dagger (d := naturalDagger Xs) (o := o.hom)))
      (rangeMove o P) (fun x => rangeMove o (F x)) xs := by
  obtain ⟨f, hf, hs⟩ := h
  refine ⟨f.map fun p => ⟨p.1, rangeMoveMap o p.2⟩, by rw [← hf, List.map_map]; rfl, ?_⟩
  rw [rangeMoveMap_gram, hs]
  rfl

end Move

/-! ### The uncut chain words of the odd detector data -/

section Odd

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} (Od : OddDetectorData d)

/-- The full chains as ranges of the natural category. -/
abbrev fullChain (p : Od.Γ) : TargetRanges (naturalDagger Od.Xs) :=
  incl (naturalDagger Od.Xs) (Od.chainTc p).obj.obj

/-- The uncut chain words. -/
abbrev uncutW (w : List Od.Γ) : TargetRanges (naturalDagger Od.Xs) := listObj (fullChain Od) w

/-- The full chains as ranges of `T_c`. -/
abbrev tcChain (p : Od.Γ) : TargetRanges (tcDagger Od.Xs Od.gens) :=
  incl (tcDagger Od.Xs Od.gens) (Od.chainTc p).obj

/-- The uncut chain words of `T_c` are the uncut chain words of the natural category. -/
theorem tcRange_listObj : ∀ w : List Od.Γ, tcRange (listObj (tcChain Od) w) = uncutW Od w
  | [] => rfl
  | p :: w => by
    rw [show listObj (tcChain Od) (p :: w) = tcChain Od p ⊗ listObj (tcChain Od) w from rfl, tcRange_tensor,
      tcRange_listObj w]
    rfl

variable (o : 𝟙_ (NaturalComponent Od.Xs Od.gens) ⟶ 𝟙_ (NaturalComponent Od.Xs Od.gens))
  [Fact (UnitProj (tcDagger Od.Xs Od.gens) o)]

/-- **An uncut chain word of `T_c` restricted to `o` at both ends, moved to the natural corner, is the uncut chain word
restricted to `o`** (Theorem 44.4: each whole remainder). -/
theorem cornerMove_cmp_listObj (w : List Od.Γ) :
    (cornerMove o).obj (cmp o (listObj (tcChain Od) w)) = cmp o.hom (uncutW Od w) := by
  rw [← tcRange_listObj Od w]
  rfl

end Odd

/-! ### Chain rows at a simple unit -/

section Wraps

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {g : LoopGraph} (Od : OddDetectorData d)
  {m : ℕ} {oN : Fin m → (𝟙_ (NaturalCat Od.Xs) ⟶ 𝟙_ (NaturalCat Od.Xs))}
  {o_proj : ∀ i, UnitProj (naturalDagger Od.Xs) (oN i)} {o_orth : ∀ i j, i ≠ j → oN i ≫ oN j = 0}
  {o_sum : ∑ i, oN i = 𝟙 _} {cls : Fin m → Fin g.nv} {z : g.Pos → (𝟙_ (NaturalCat Od.Xs) ⟶ 𝟙_ _)}
  {z_proj : ∀ c, UnitProj (naturalDagger Od.Xs) (z c)} {o_le : ∀ i, oN i ≫ z (g.part (cls i)) = oN i}
  {U : Bool → NaturalCat Od.Xs} {k ℓ : ℕ} (a : Fin m) [Fact (UnitProj (naturalDagger Od.Xs) (oN a))]

/-- **An object of the ranges of the natural corner at `o_a` embedded isometrically in a sum of uncut chain words of
length at most `b`, restricted to `o_a` at both ends** (Theorem 44.4: each whole remainder is restricted to `o` at
both ends). -/
def ChainRow (A : TargetRanges (Corner.dagger (d := naturalDagger Od.Xs) (o := oN a))) (b : ℕ) : Prop :=
  ∃ ws : List (List Od.Γ), (∀ w ∈ ws, w.length ≤ b) ∧
    RowIso (DaggerKaroubi.monoidalDagger (Corner.dagger (d := naturalDagger Od.Xs) (o := oN a))) A
      (fun w => incl (Corner.dagger (d := naturalDagger Od.Xs) (o := oN a)) (cmp (oN a) (uncutW Od w))) ws

/-- Chain rows are monotone in the length bound. -/
theorem ChainRow.mono {A : TargetRanges (Corner.dagger (d := naturalDagger Od.Xs) (o := oN a))} {b b' : ℕ}
    (h : ChainRow Od a A b) (hb : b ≤ b') : ChainRow Od a A b' := by
  obtain ⟨ws, hws, hR⟩ := h
  exact ⟨ws, fun w hw => (hws w hw).trans hb, hR⟩

/-- The unit is the empty chain word, restricted to `o_a`. -/
theorem chainRow_unit : ChainRow Od a (𝟙_ (TargetRanges (Corner.dagger (d := naturalDagger Od.Xs) (o := oN a)))) 0 := by
  refine ⟨[[]], by simp, ⟨[⟨[], fullMap rfl rfl
    ((Corner.dagger (d := naturalDagger Od.Xs) (o := oN a)).adjoint (cmpUnitMap (oN a)))⟩], rfl, ?_⟩⟩
  simp only [gram, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  exact fullMap_isometry _ _ (isUnitary_adjoint' cmpUnitMap_unitary).1

variable (F : CutFacts (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U) k ℓ)
  (sums : HasOrthSums (naturalDagger Od.Xs))

/-- **An uncut chain word of length `j` restricted to `o_a` has chain length at most `j`** (Section 44): it is a range
of the uncut word, which is the orthogonal sum of its cut chain words. -/
theorem CL_cmp_uncut (w : List Od.Γ) : (F.chainLengths sums).CL (cmpRange (oN a) (uncutW Od w)) w.length := by
  refine ChainLengths.CL.emb ⟨cmpι _ _, cmpι_iso _⟩ ?_
  refine (F.CL_iff sums).2 ⟨_, fun W hW => ?_,
    (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).row_uncut w⟩
  exact ⟨((oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).cutWords_spec w W hW).1.le,
    ((oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).cutWords_spec w W hW).2⟩

include F sums in
/-- **The wrap of a restricted uncut chain word by a cut path at `o_a`** (Section 44: `s A s̄` has chain length at
most `2 b_s + a`): `s (Z s̄)` embeds isometrically in a sum of uncut chain words of length at most
`2 |s| + |Z|` restricted to `o_a` at both ends. -/
theorem chainRow_wrapChain {X : List (Tok m Od.Γ)}
    (hX : (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).FitsFrom a a X) (hX0 : X ≠ [])
    (w : List Od.Γ) :
    ChainRow Od a
      (incl (Corner.dagger (d := naturalDagger Od.Xs) (o := oN a))
          ((oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).pathCorner a X hX hX0) ⊗
        (incl (Corner.dagger (d := naturalDagger Od.Xs) (o := oN a)) (cmp (oN a) (uncutW Od w)) ⊗
          incl (Corner.dagger (d := naturalDagger Od.Xs) (o := oN a))
            ((oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).pathCorner a (dualW Tok.dual X)
              (CutSetting.fits_dualW (S := oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U) X hX)
              ((oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).dualW_ne_nil hX0))))
      (2 * X.length + w.length) := by
  set S := oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U with hSdef
  set Zw : Corner (naturalDagger Od.Xs) (oN a) := cmp (oN a) (uncutW Od w)
  set P1 := S.pathCorner a X hX hX0
  set P2 := S.pathCorner a (dualW Tok.dual X) (CutSetting.fits_dualW (S := S) X hX) (S.dualW_ne_nil hX0)
  set Q : Corner (naturalDagger Od.Xs) (oN a) := P1 ⊗ (Zw ⊗ P2)
  -- the chain length of the wrap
  have hCL : (F.chainLengths sums).CL Q.obj (2 * X.length + w.length) :=
    F.CL_wrap sums X (CL_cmp_uncut Od a F sums w)
  obtain ⟨ws', hws', hR⟩ := F.CL_uncut sums hCL
  -- restriction to `o_a` at both ends
  have hl : lact (unitK (naturalDagger Od.Xs) (oN a)) Q.obj = 𝟙 _ := lact_corner Q
  have hr : ract (unitK (naturalDagger Od.Xs) (oN a)) Q.obj = 𝟙 _ := ract_corner Q
  have hR2 : RowIso (DaggerKaroubi.monoidalDagger (naturalDagger Od.Xs)) Q.obj
      (fun w' => cmpRange (oN a) (S.uncut w')) ws' :=
    RowIso.factor (fun w' => cmpι (oN a) (S.uncut w')) (fun w' f => by
      rw [cmpι_proj]
      unfold cproj
      rw [← Category.assoc, ← lact_natural, hl, Category.id_comp, ← ract_natural, hr, Category.id_comp]) hR
  have hR4 := (RowIso.to_corner Q.property (fun w' => (cmp (oN a) (uncutW Od w')).property) hR2).incl
  -- the products of the ranges of identities
  have he : IsIsometry (DaggerKaroubi.monoidalDagger (Corner.dagger (d := naturalDagger Od.Xs) (o := oN a)))
      ((incl (Corner.dagger (d := naturalDagger Od.Xs) (o := oN a)) P1 ◁
          inclTensor (dK := Corner.dagger (d := naturalDagger Od.Xs) (o := oN a)) Zw P2) ≫
        inclTensor (dK := Corner.dagger (d := naturalDagger Od.Xs) (o := oN a)) P1 (Zw ⊗ P2)) :=
    (IsIsometry.whiskerLeft _ (IsIsometry.of_unitary
      (inclTensor_unitary (dK := Corner.dagger (d := naturalDagger Od.Xs) (o := oN a)) Zw P2))).comp
      (IsIsometry.of_unitary
        (inclTensor_unitary (dK := Corner.dagger (d := naturalDagger Od.Xs) (o := oN a)) P1 (Zw ⊗ P2)))
  exact ⟨ws', hws', RowIso.comp he hR4⟩

include F sums in
/-- **The wrap of a chain row of length `b`** by a cut path `s` at `o_a` (Section 44: `s A s̄` for the unit and every
alphabet letter `A` has chain length at most `2 b_s + a`). -/
theorem chainRow_wrap {X : List (Tok m Od.Γ)}
    (hX : (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).FitsFrom a a X) (hX0 : X ≠ [])
    {A : TargetRanges (Corner.dagger (d := naturalDagger Od.Xs) (o := oN a))} {b : ℕ} (hA : ChainRow Od a A b) :
    ChainRow Od a
      (incl (Corner.dagger (d := naturalDagger Od.Xs) (o := oN a))
          ((oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).pathCorner a X hX hX0) ⊗
        (A ⊗ incl (Corner.dagger (d := naturalDagger Od.Xs) (o := oN a))
            ((oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).pathCorner a (dualW Tok.dual X)
              (CutSetting.fits_dualW (S := oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U) X hX)
              ((oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).dualW_ne_nil hX0))))
      (2 * X.length + b) := by
  obtain ⟨ws, hws, hR⟩ := hA
  have h1 := (hR.whiskerRight (incl (Corner.dagger (d := naturalDagger Od.Xs) (o := oN a))
      ((oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).pathCorner a (dualW Tok.dual X)
        (CutSetting.fits_dualW (S := oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U) X hX)
        ((oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).dualW_ne_nil hX0)))).whiskerLeft
    (incl (Corner.dagger (d := naturalDagger Od.Xs) (o := oN a))
      ((oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U).pathCorner a X hX hX0))
  obtain ⟨vs, hvs, hR'⟩ := h1.bind (fun v : List Od.Γ => v.length ≤ 2 * X.length + b) fun w hw => by
    obtain ⟨vs, hvs, hRw⟩ := chainRow_wrapChain Od a F sums hX hX0 w
    exact ⟨vs, fun v hv => (hvs v hv).trans (by have := hws w hw; omega), hRw⟩
  exact ⟨vs, hvs, hR'⟩

/-- **A range of the corner of `T_c` embedded in restricted uncut chain words, moved** (the letters of the alphabet,
Theorem 44.4: each alphabet letter, including the duals, has chain length at most `a`). -/
theorem chainRow_move {Y : TargetRanges (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := tcUnit (oN a)))} {b : ℕ}
    (h : ∃ ws : List (List Od.Γ), (∀ w ∈ ws, w.length ≤ b) ∧
      RowIso (DaggerKaroubi.monoidalDagger (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := tcUnit (oN a)))) Y
        (fun w => incl (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := tcUnit (oN a)))
          (cmp (tcUnit (oN a)) (listObj (tcChain Od) w))) ws) :
    ChainRow Od a (rangeMove (tcUnit (oN a)) Y) b := by
  obtain ⟨ws, hws, hR⟩ := h
  have hR' := RowIso.rangeMove (tcUnit (oN a)) hR
  have e : (fun w => rangeMove (tcUnit (oN a)) (incl (Corner.dagger (d := tcDagger Od.Xs Od.gens)
      (o := tcUnit (oN a))) (cmp (tcUnit (oN a)) (listObj (tcChain Od) w)))) =
      fun w => incl (Corner.dagger (d := naturalDagger Od.Xs) (o := oN a)) (cmp (oN a) (uncutW Od w)) :=
    funext fun w => congrArg (incl (Corner.dagger (d := naturalDagger Od.Xs) (o := oN a)))
      (cornerMove_cmp_listObj Od (tcUnit (oN a)) w)
  rw [e] at hR'
  exact ⟨ws, hws, hR'⟩

end Wraps

/-! ### Words of lists of letters -/

section ListWords

variable {τ : Type}

/-- **The word of a list of letters**, nested to the right. -/
def listW : List τ → Word τ
  | [] => .empty
  | l :: w => .tensor (.letter l) (listW w)

/-- The word of a list has one more leaf than entries. -/
theorem wleaves_listW : ∀ w : List τ, wleaves (listW w) = w.length + 1
  | [] => rfl
  | _ :: w => by
    simp only [listW, wleaves, wleaves_listW w, List.length_cons]
    omega

/-- The words of the lists of at most `L` letters. -/
def listWords [Finite τ] [DecidableEq τ] (L : ℕ) : Finset (Word τ) :=
  (List.finite_length_le τ L).toFinset.image listW

/-- The word of a list of length at most `L` occurs in `listWords L`. -/
theorem listW_mem [Finite τ] [DecidableEq τ] {L : ℕ} {w : List τ} (hw : w.length ≤ L) : listW w ∈ listWords L :=
  Finset.mem_image.2 ⟨w, (Set.Finite.mem_toFinset _).2 hw, rfl⟩

/-- Every member of `listWords L` has at most `L + 1` leaves. -/
theorem wleaves_of_mem_listWords [Finite τ] [DecidableEq τ] {L : ℕ} {P : Word τ} (hP : P ∈ listWords L) :
    wleaves P ≤ L + 1 := by
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hP
  rw [wleaves_listW]
  have h : w.length ≤ L := by simpa using hw
  omega

/-- The symmetric word of `U` has as many letters as `U`. -/
theorem wlen_symW {κ Λ : Type} : ∀ U : Word Λ, Fibres.wlen (symW κ U) = Fibres.wlen U
  | .empty => rfl
  | .letter _ => rfl
  | .tensor U V => by simp only [Fibres.wlen, wlen_symW U, wlen_symW V]

/-- The flattened word has as many entries as letters. -/
theorem length_flatW {κ Λ : Type} : ∀ X : Word (Λ ⊕ κ), (Cut.flatW X).length = Fibres.wlen X
  | .empty => rfl
  | .letter _ => rfl
  | .tensor X Y => by simp only [Cut.flatW, Fibres.wlen, List.length_append, length_flatW X, length_flatW Y]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {κ Λ : Type} (R : κ → C) (D : Λ → C)

/-- The word of a list of letters is read as the list. -/
theorem real_listW : ∀ w : List (Λ ⊕ κ), real (gl R D) (listW w) = Cut.realL R D w
  | [] => rfl
  | l :: w => congrArg (gl R D l ⊗ ·) (real_listW w)

variable {R D} {dC : MonoidalDagger C}

/-- **A normal word read through its letters**: the remainder `R_i` followed by the symmetric word `V`, read as the
word of its list of letters, by an isometry. -/
def normalToList (i : κ) (V : Word Λ) :
    R i ⊗ real D V ⟶ real (gl R D) (listW (Cut.flatW (.tensor (.letter (.inr i)) (symW κ V)))) :=
  eqToHom (congrArg (R i ⊗ ·) (real_symW R D V).symm) ≫
    Cut.phiW R D (.tensor (.letter (.inr i)) (symW κ V)) ≫ eqToHom (real_listW R D _).symm

/-- The map from a normal word to its list form is an isometry. -/
theorem normalToList_isometry (i : κ) (V : Word Λ) : IsIsometry dC (normalToList (R := R) (D := D) i V) :=
  (isIsometry_eqToHom _).comp
    ((show IsIsometry dC (Cut.phiW R D _) from Cut.phiW_u _).comp (isIsometry_eqToHom _))

/-- The flattened normal word has one more entry than its symmetric part. -/
theorem length_normal_flatW (i : κ) (V : Word Λ) :
    (Cut.flatW (.tensor (.letter (.inr i)) (symW κ V) : Word (Λ ⊕ κ))).length = Fibres.wlen V + 1 := by
  rw [length_flatW]
  simp only [Fibres.wlen, wlen_symW]
  omega

end ListWords

/-! ### Embeddings into the words of the alphabet -/

section Alphabet

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} (Od : OddDetectorData d)

/-- **The restricted normal words of the pair data decompose into normal words of the alphabet** (Section 44: since
symmetric letters commute with `o` by naturality, the target is precisely a sum of restricted normal words): every
central word `zs` followed by a strictly increasing chain word `S`, restricted to `o` at both ends, embeds
isometrically in a sum of remainders followed by words of at most `|zs|` symmetric letters. -/
def NormalColumns (o : 𝟙_ (NaturalComponent Od.Xs Od.gens) ⟶ 𝟙_ (NaturalComponent Od.Xs Od.gens))
    [Fact (UnitProj (tcDagger Od.Xs Od.gens) o)] {κ Λ : Type}
    (Rm : κ → TargetRanges (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := o)))
    (Dl : Λ → TargetRanges (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := o)))
    (Zc : Od.Γ → TargetRanges (tcDagger Od.Xs Od.gens)) : Prop :=
  ∀ zs S : List Od.Γ, S.Pairwise (· < ·) → ∃ c : List (Σ q : κ × Word Λ,
      incl (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := o)) (cmp o (listObj Zc zs ⊗ listObj (tcChain Od) S)) ⟶
        Rm q.1 ⊗ real Dl q.2),
    IsoColumn (DaggerKaroubi.monoidalDagger (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := o))) c ∧
      ∀ x ∈ c, Fibres.wlen x.1.2 ≤ zs.length

/-- **The alphabet of the corner of `T_c` has normal columns** (Theorem 44.4: the two symmetric letters and each
whole remainder are restricted to `o` at both ends): the remainders `R_{S,ε} = L^ε ⊗ o P_S o` and the symmetric
letters of a
pair setup of the corner, whose central letters pass `o` (`PairSetup.exists_normalColumnO`). -/
theorem normalColumns_corner (o : 𝟙_ (NaturalComponent Od.Xs Od.gens) ⟶ 𝟙_ (NaturalComponent Od.Xs Od.gens))
    [Fact (UnitProj (tcDagger Od.Xs Od.gens) o)] {Λ' : Type} {Zl : Λ' → TargetRanges (tcDagger Od.Xs Od.gens)}
    (U : PairSetup (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := o)) (fun l => cmp o (Zl l)))
    (lt : Od.Γ → Λ') (sc : HasOrthSums (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := o)))
    (hZ : ∀ l, lact (unitK (tcDagger Od.Xs Od.gens) o) (Zl l) = ract (unitK (tcDagger Od.Xs Od.gens) o) (Zl l)) :
    NormalColumns Od o (U.remObjO lt sc (tcChain Od)) (U.letter lt sc) (fun p => Zl (lt p)) := fun zs S hS => by
  obtain ⟨c, hc, hl, -⟩ := U.exists_normalColumnO lt sc (tcChain Od) hZ zs S hS
  exact ⟨c, hc, hl⟩

/-- The remainders of the alphabet of the corner: `2^{|Γ|+1}` of them. -/
theorem card_cornerRemainders : Fintype.card (Finset Od.Γ × Bool) = 2 ^ (Fintype.card Od.Γ + 1) := by
  rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_bool, pow_succ]

variable {m : ℕ} {oN : Fin m → (𝟙_ (NaturalCat Od.Xs) ⟶ 𝟙_ (NaturalCat Od.Xs))} (a : Fin m)
  [Fact (UnitProj (naturalDagger Od.Xs) (oN a))] {κ Λ : Type}
  (Rm : κ → TargetRanges (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := tcUnit (oN a))))
  (Dl : Λ → TargetRanges (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := tcUnit (oN a))))

/-- **The moved remainders** in the ranges of the natural corner at `o_a`. -/
abbrev aR : κ → TargetRanges (Corner.dagger (d := naturalDagger Od.Xs) (o := oN a)) :=
  fun i => rangeMove (tcUnit (oN a)) (Rm i)

/-- **The moved symmetric letters** in the ranges of the natural corner at `o_a`. -/
abbrev aD : Λ → TargetRanges (Corner.dagger (d := naturalDagger Od.Xs) (o := oN a)) :=
  fun b => rangeMove (tcUnit (oN a)) (Dl b)

/-- The realized word over the moved letters is the moved realized word. -/
theorem real_aMove (X : Word (Λ ⊕ κ)) :
    real (gl (aR Od a Rm) (aD Od a Dl)) X = rangeMove (tcUnit (oN a)) (real (gl Rm Dl) X) :=
  real_move (tcUnit (oN a)) Rm Dl X

variable {Od a Rm Dl} {Zc : Od.Γ → TargetRanges (tcDagger Od.Xs Od.gens)}

/-- **A restricted uncut chain word embeds in a sum of words of the alphabet** (Section 44): the pair reduction of
the uncut word (at most one central letter per chain), restricted at its two outside ends, then the normal columns,
each normal word read through its letters; the words have at most `|w| + 1` letters. -/
theorem exists_cmp_uncut_words
    (hPD : PairData (DaggerKaroubi.monoidalDagger (tcDagger Od.Xs Od.gens)) (tcChain Od) Zc)
    (hN : NormalColumns Od (tcUnit (oN a)) Rm Dl Zc) (w : List Od.Γ) :
    ∃ ls : List (List (Λ ⊕ κ)), (∀ l ∈ ls, l.length ≤ w.length + 1) ∧
      RowIso (DaggerKaroubi.monoidalDagger (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := tcUnit (oN a))))
        (incl (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := tcUnit (oN a)))
          (cmp (tcUnit (oN a)) (listObj (tcChain Od) w)))
        (fun l => real (gl Rm Dl) (listW l)) ls := by
  obtain ⟨zs, S, f, hf, hS, hzs⟩ := exists_reductionL hPD w
  obtain ⟨c, hc, hcl⟩ := hN zs S hS
  have hc' : RowIso (DaggerKaroubi.monoidalDagger (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := tcUnit (oN a))))
      (incl (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := tcUnit (oN a)))
        (cmp (tcUnit (oN a)) (listObj Zc zs ⊗ listObj (tcChain Od) S)))
      (fun q : κ × Word Λ => Rm q.1 ⊗ real Dl q.2) (c.map Sigma.fst) := ⟨c, rfl, hc⟩
  have he : IsIsometry (DaggerKaroubi.monoidalDagger (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := tcUnit (oN a))))
      (fullMap (A := incl (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := tcUnit (oN a)))
          (cmp (tcUnit (oN a)) (listObj (tcChain Od) w)))
        (B := incl (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := tcUnit (oN a)))
          (cmp (tcUnit (oN a)) (listObj Zc zs ⊗ listObj (tcChain Od) S))) rfl rfl (cmpMap (tcUnit (oN a)) f)) :=
    fullMap_isometry rfl rfl (cmpMap_isometry hf)
  have hR := (RowIso.comp he hc').map
    (fun q : κ × Word Λ => Cut.flatW (.tensor (.letter (.inr q.1)) (symW κ q.2) : Word (Λ ⊕ κ)))
    (G := fun l => real (gl Rm Dl) (listW l)) (fun q => normalToList q.1 q.2)
    fun q _ => normalToList_isometry q.1 q.2
  refine ⟨_, ?_, hR⟩
  intro l hl
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hl
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hq
  rw [length_normal_flatW]
  have := hcl x hx
  omega

/-- **The alphabet words of Section 44**: a chain row of length `b` embeds isometrically in a sum of words of at most `b
+ 1` letters
of the alphabet (`C(b) = 1 + b`). -/
theorem ChainRow.toWords
    (hPD : PairData (DaggerKaroubi.monoidalDagger (tcDagger Od.Xs Od.gens)) (tcChain Od) Zc)
    (hN : NormalColumns Od (tcUnit (oN a)) Rm Dl Zc)
    {A : TargetRanges (Corner.dagger (d := naturalDagger Od.Xs) (o := oN a))} {b : ℕ} (h : ChainRow Od a A b) :
    ∃ ls : List (List (Λ ⊕ κ)), (∀ l ∈ ls, l.length ≤ b + 1) ∧
      RowIso (DaggerKaroubi.monoidalDagger (Corner.dagger (d := naturalDagger Od.Xs) (o := oN a))) A
        (fun l => real (gl (aR Od a Rm) (aD Od a Dl)) (listW l)) ls := by
  obtain ⟨ws, hws, hR⟩ := h
  refine hR.bind (fun l : List (Λ ⊕ κ) => l.length ≤ b + 1) fun w hw => ?_
  obtain ⟨ls, hls, hRw⟩ := exists_cmp_uncut_words hPD hN w
  have hR' := RowIso.rangeMove (tcUnit (oN a)) hRw
  have e1 : rangeMove (tcUnit (oN a)) (incl (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := tcUnit (oN a)))
      (cmp (tcUnit (oN a)) (listObj (tcChain Od) w))) =
      incl (Corner.dagger (d := naturalDagger Od.Xs) (o := oN a)) (cmp (oN a) (uncutW Od w)) :=
    congrArg (incl (Corner.dagger (d := naturalDagger Od.Xs) (o := oN a)))
      (cornerMove_cmp_listObj Od (tcUnit (oN a)) w)
  have e2 : (fun l => rangeMove (tcUnit (oN a)) (real (gl Rm Dl) (listW l))) =
      fun l => real (gl (aR Od a Rm) (aD Od a Dl)) (listW l) :=
    funext fun l => (real_aMove Od a Rm Dl (listW l)).symm
  rw [e1, e2] at hR'
  exact ⟨ls, fun l hl => (hls l hl).trans (by have := hws w hw; omega), hR'⟩

/-- **A presentation by words of the alphabet** (Section 44) of a chain row of length `L`: its words have at
most `L + 1` letters, its summands at most `Σ_P dim Hom(A, P)` over these words (`exists_pres`), when every map
between two of these words lies in `T`. -/
theorem ChainRow.exists_pres [Finite Λ] [Finite κ] [DecidableEq Λ] [DecidableEq κ]
    (hPD : PairData (DaggerKaroubi.monoidalDagger (tcDagger Od.Xs Od.gens)) (tcChain Od) Zc)
    (hN : NormalColumns Od (tcUnit (oN a)) Rm Dl Zc)
    (T : WordCat (gl (aR Od a Rm) (aD Od a Dl))
      (DaggerKaroubi.monoidalDagger (Corner.dagger (d := naturalDagger Od.Xs) (o := oN a))))
    {A : TargetRanges (Corner.dagger (d := naturalDagger Od.Xs) (o := oN a))} {L : ℕ}
    [∀ P : Word (Λ ⊕ κ), FiniteDimensional ℂ (A ⟶ real (gl (aR Od a Rm) (aD Od a Dl)) P)]
    (hT : ∀ P ∈ listWords (τ := Λ ⊕ κ) (L + 1), ∀ Q ∈ listWords (τ := Λ ⊕ κ) (L + 1),
      ∀ g : real (gl (aR Od a Rm) (aD Od a Dl)) P ⟶ real (gl (aR Od a Rm) (aD Od a Dl)) Q, g ∈ T.S P Q)
    (h : ChainRow Od a A L) :
    ∃ p : Pres T A, Fintype.card p.ι ≤ ∑ P ∈ listWords (τ := Λ ⊕ κ) (L + 1),
        Module.finrank ℂ (A ⟶ real (gl (aR Od a Rm) (aD Od a Dl)) P) ∧
      ∀ i, wleaves (p.P i) ≤ L + 2 := by
  obtain ⟨ls, hls, f, hf, hs⟩ := h.toWords hPD hN
  obtain ⟨p, hcard, hmem⟩ := SymPlGH.Decision.Spaces.Graded.exists_pres T (listWords (τ := Λ ⊕ κ) (L + 1))
    (f.map fun q => (⟨listW q.1, q.2⟩ : Σ P : Word (Λ ⊕ κ), A ⟶ real (gl (aR Od a Rm) (aD Od a Dl)) P))
    (fun q hq => by
      obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
      exact listW_mem (hls q'.1 (hf ▸ List.mem_map_of_mem hq')))
    (by rw [List.map_map]; exact hs) hT
  exact ⟨p, hcard, fun i => wleaves_of_mem_listWords (hmem i)⟩

end Alphabet

end SymPlGH.Decision.Loops.Cut
