module

public import SymPlGH.Paper.Section15StepsNumberingsRules
public import SymPlGH.Paper.Section15StepsNumberingsSum
public import SymPlGH.Paper.Section15StepsLiftsRulesConcrete
public import SymPlGH.Paper.Section15StepsBundlesPlacePartRenum
public import SymPlGH.Paper.Section15StepsBundlesPlacePartShortest
public import SymPlGH.Paper.Section15StepsBundlesEqualRealisable

/-!
# Section 15.11, Lemma 15.60 ((11e) Numberings)

**Lemma 15.60.** The projection onto the numberings acts alike from the left and from the right on every bimodule of
Steps 7 to 11 and commutes with every map of those steps; so every statement of those steps holds for the
restrictions to the numberings. For numberings the place projections are orthogonal with the sum `1`, and
`𝒩 ⊗ X̲ = ⊕_c X^♮_c`.

* `placeBraid_at`: the numbers of a given place `c = (𝔩, 𝔯)` moved to the front by a realisable renumbering;
* `numberedPart_exists`: at every place `c` the lift `X^♮_c` with the isometry `W_c` onto `Θ̲_c (𝒩 ⊗ X̲)` of
  Lemma 15.59;
* `numberings_place_part`, `numberings_place_part_short`: at every place `c` of the numberings, `J_c = Dᴴ W_c` is an
  isometry from the restriction of the lift `X^♮_c` of Lemma 15.59 to the numberings onto `Θ_c (𝒩 ⊗ X̲)`;
* `numberings_restriction` (Lemma 15.60, the restriction): on the list algebra, on every wire with lists adjoined and
  on every lift with a realisation, at every place, the numberings act alike from both sides by an orthogonal
  projection; maps between strings and lifted maps commute with it; the passages through the strings commute with it
  (15.relrule at `P ⊗ 1`); (15.relrule) holds for the restrictions `E = F P_T` of realisable maps `F` with lists that
  are idempotents, and the anchor rule (L5) for the restrictions of realisable maps with lists;
* `numberings_bundle_sum` (Lemma 15.60, the sum over the places): for numberings the place projections are
  orthogonal with the sum `1`, so are the projections `Θ_c` of `𝒩 ⊗ X̲`, and `J_c = Dᴴ W_c` identifies the restriction
  of the lift at `c` with `Θ_c (𝒩 ⊗ X̲)`: `𝒩 ⊗ X̲ = ⊕_c X^♮_c`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
open SymPlGH.Evaluation.Odd.Codes (slotPoint)
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (lxfer : LocalToFine D period M.X hl hr) (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)

section Front

include xfer conj keep positive in
/-- **The numbers of a given place moved to the front** (proof of Lemma 15.59, `𝒩 = 𝒪 ⊗ ℛ`): for the place
`c = (𝔩, 𝔯)` of the distinguished classes, a realisable renumbering `β : 𝒪 ⊗ ℛ → 𝒩`, with realisable inverse, natural
for the passages of all wires through the lists, carrying the place of `𝒪`, constant on `ℛ`, to `c` and the labels at
the two numbers of `𝒪` to those at `𝔩` and `𝔯`. -/
theorem placeBraid_at {k : ℕ} (sort : Fin (k + 2) → Bool) (l r : Fin (k + 2)) (hl0 : sort l = false)
    (hr0 : sort r = true) (a : (shoreFamily M).X (sort l)) (b : (shoreFamily M).X (sort r))
    (ha : HEq a S.charts.left.referenceClass) (hb : HEq b S.charts.right.referenceClass) :
    ∃ (rest : Fin k → Bool)
      (β : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup (CodeFamily.appendSort rest bundleSort)) ℂ)
      (p0 : (shoreFamily M).Tup bundleSort → ℂ),
      IsPlace M bundleSort p0 ∧ ListIso β ∧ ListPassNatural β ∧
      ((shoreKindCharts M).listChart (CodeFamily.appendSort rest bundleSort)).Realisable
        ((shoreKindCharts M).listChart sort) β ∧
      ((shoreKindCharts M).listChart sort).Realisable
        ((shoreKindCharts M).listChart (CodeFamily.appendSort rest bundleSort)) βᴴ ∧
      β *ᵥ (shoreFamily M).appendedConst rest bundleSort p0 = place (shoreFamily M) sort l r a b ∧
      (∀ (a : (shoreFamily M).X false) (a' : (shoreFamily M).X (sort l)), HEq a a' →
        β *ᵥ (shoreFamily M).appendedConst rest bundleSort (slotPoint (shoreFamily M) bundleSort 0 a) =
          slotPoint (shoreFamily M) sort l a') ∧
      (∀ (b : (shoreFamily M).X true) (b' : (shoreFamily M).X (sort r)), HEq b b' →
        β *ᵥ (shoreFamily M).appendedConst rest bundleSort (slotPoint (shoreFamily M) bundleSort 1 b) =
          slotPoint (shoreFamily M) sort r b') := by
  obtain ⟨rest, β0, h1, h2, h3, h4, h5⟩ := placeFront_exists M xfer conj keep positive sort l r hl0 hr0
  let β : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup (CodeFamily.appendSort rest bundleSort)) ℂ := β0
  have h1' : ListIso β := h1
  have h2' : ListPassNatural β := h2
  have h3' : ((shoreKindCharts M).listChart (CodeFamily.appendSort rest bundleSort)).Realisable
      ((shoreKindCharts M).listChart sort) β := h3
  let a0 : (shoreFamily M).X false := cast (congrArg (shoreFamily M).X hl0) a
  let b0 : (shoreFamily M).X true := cast (congrArg (shoreFamily M).X hr0) b
  have ha0 : HEq a0 a := cast_heq _ _
  have hb0 : HEq b0 b := cast_heq _ _
  have sA : ∀ (a₁ : (shoreFamily M).X false) (a' : (shoreFamily M).X (sort l)), HEq a₁ a' →
      β *ᵥ (shoreFamily M).appendedConst rest bundleSort (slotPoint (shoreFamily M) bundleSort 0 a₁) =
        slotPoint (shoreFamily M) sort l a' := fun a₁ a' h => h4 a₁ a' h
  have sB : ∀ (b₁ : (shoreFamily M).X true) (b' : (shoreFamily M).X (sort r)), HEq b₁ b' →
      β *ᵥ (shoreFamily M).appendedConst rest bundleSort (slotPoint (shoreFamily M) bundleSort 1 b₁) =
        slotPoint (shoreFamily M) sort r b' := fun b₁ b' h => h5 b₁ b' h
  refine ⟨rest, β, place (shoreFamily M) bundleSort 0 1 a0 b0,
    ⟨0, 1, rfl, rfl, a0, b0, ha0.trans ha, hb0.trans hb, rfl⟩, h1', h2', h3', h3'.adjoint C conj keep, ?_, sA, sB⟩
  show β *ᵥ (shoreFamily M).appendedConst rest bundleSort ((shoreFamily M).frameProd bundleSort
      (slotPoint (shoreFamily M) bundleSort 0 a0) (slotPoint (shoreFamily M) bundleSort 1 b0)) =
    (shoreFamily M).frameProd sort (slotPoint (shoreFamily M) sort l a) (slotPoint (shoreFamily M) sort r b)
  rw [← frameProd_appendedConst, brd_listIso_frameProd h1', sA a0 a ha0, sB b0 b hb0]

end Front

section Bundle

variable {pc : (shoreFamily M).Tup bundleSort → ℂ} {hpc : IsPlace M bundleSort pc}
  (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
    (d := d) hpc)

/-- **Lemma 15.59 at every place of a list algebra**: for every place `c = (𝔩, 𝔯)` of `𝒩` the lift `X^♮_c` with the
isometry `W_c` onto the part `Θ̲_c (𝒩 ⊗ X̲)` of the bundle, carrying the left action of `𝒩` on the lift to that on
`𝒩 ⊗ X̲`. -/
theorem numberedPart_exists {n : ℕ} (sort : Fin (n + 2) → Bool) (l r : Fin (n + 2)) (hl : sort l = false)
    (hr : sort r = true) :
    Nonempty (NumberedPart (L := B.L) (partBim M xfer roots conj keep positive d B) l r hl hr) := by
  obtain ⟨l0, r0, hl0, hr0, a1, b1, ha1, hb1, -⟩ := id hpc
  let a : (shoreFamily M).X (sort l) := cast (congrArg (shoreFamily M).X (hl0.trans hl.symm)) a1
  let b : (shoreFamily M).X (sort r) := cast (congrArg (shoreFamily M).X (hr0.trans hr.symm)) b1
  have ha : HEq a S.charts.left.referenceClass := (cast_heq _ _).trans ha1
  have hb : HEq b S.charts.right.referenceClass := (cast_heq _ _).trans hb1
  have hpN : IsPlace M sort (place (shoreFamily M) sort l r a b) := ⟨l, r, hl, hr, a, b, ha, hb, rfl⟩
  obtain ⟨rest, β, p0, hp0, hβ, hn, hreal, hrealH, hplace, hsl, hsr⟩ :=
    placeBraid_at M xfer conj keep positive sort l r hl hr a b ha hb
  have e := isPlace_bundle_unique M hp0 hpc
  subst e
  have hpB : IsPlace M sort (β *ᵥ (shoreFamily M).appendedConst rest bundleSort p0) := hplace ▸ hpN
  cases n with
  | zero =>
      obtain ⟨h1, h2, h3, -⟩ := bundlePart_place_bimodule_short M xfer roots conj keep positive d B sort rest hβ hn
        hreal hrealH hpB l r hl hr hsl hsr
      exact ⟨⟨_, placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB,
        placeWShort M xfer roots conj keep positive d B sort rest (β := β), h1, h2, h3⟩⟩
  | succ k =>
      obtain ⟨h1, h2, h3, -⟩ := bundlePart_place_bimodule M xfer roots conj keep positive d B sort rest hβ hn
        hreal hrealH hpB l r hl hr hsl hsr
      exact ⟨⟨_, placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB,
        placeW M xfer roots conj keep positive d B sort rest (β := β), h1, h2, h3⟩⟩

/-- **Lemma 15.60 at a place of a list algebra with further numbers: the restriction of the lift at the place to the
numberings is the part of the bundle at the place.** For the place `c = (𝔩, 𝔯)` of the numberings there are a
renumbering `β` carrying the labels at the two numbers of `𝒪` to those at `𝔩` and `𝔯` and the lift `X^♮_c` at `c`
(`placeLift`, Lemma 15.59) such that `J_c = Dᴴ W_c`, `D = ι ⊗ 1`, is an isometry from the restriction `P_{X_c} X^♮_c`
of the lift to the numberings onto `Θ_c (𝒩 ⊗ X̲)`. -/
theorem numberings_place_part {k : ℕ} (sort : Fin (k + 1 + 2) → Bool) {k' : ℕ}
    (R : (shoreFamily M).SlotResolution sort k') (l r : Fin (k + 1 + 2)) (hl : sort l = false) (hr : sort r = true) :
    ∃ (rest : Fin (k + 1) → Bool)
      (β : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup (CodeFamily.appendSort rest bundleSort)) ℂ)
      (hβ : ListIso β) (hn : ListPassNatural β)
      (hreal : ((shoreKindCharts M).listChart (CodeFamily.appendSort rest bundleSort)).Realisable
        ((shoreKindCharts M).listChart sort) β)
      (hrealH : ((shoreKindCharts M).listChart sort).Realisable
        ((shoreKindCharts M).listChart (CodeFamily.appendSort rest bundleSort)) βᴴ)
      (hpB : IsPlace M sort (β *ᵥ (shoreFamily M).appendedConst rest bundleSort pc)),
      (∀ (a : (shoreFamily M).X false) (a' : (shoreFamily M).X (sort l)), HEq a a' →
        β *ᵥ (shoreFamily M).appendedConst rest bundleSort (slotPoint (shoreFamily M) bundleSort 0 a) =
          slotPoint (shoreFamily M) sort l a') ∧
      (∀ (b : (shoreFamily M).X true) (b' : (shoreFamily M).X (sort r)), HEq b b' →
        β *ᵥ (shoreFamily M).appendedConst rest bundleSort (slotPoint (shoreFamily M) bundleSort 1 b) =
          slotPoint (shoreFamily M) sort r b') ∧
      ((numCoord R B.L)ᴴ * placeW M xfer roots conj keep positive d B sort rest (β := β))ᴴ *
          ((numCoord R B.L)ᴴ * placeW M xfer roots conj keep positive d B sort rest (β := β)) =
        (placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).l (numUnit R) ∧
      ((numCoord R B.L)ᴴ * placeW M xfer roots conj keep positive d B sort rest (β := β)) *
          ((numCoord R B.L)ᴴ * placeW M xfer roots conj keep positive d B sort rest (β := β))ᴴ =
        numTheta R (partBim M xfer roots conj keep positive d B) l r ∧
      ((numCoord R B.L)ᴴ * placeW M xfer roots conj keep positive d B sort rest (β := β)) *
          (placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).l (numUnit R) =
        (numCoord R B.L)ᴴ * placeW M xfer roots conj keep positive d B sort rest (β := β) := by
  obtain ⟨l0, r0, hl0, hr0, a1, b1, ha1, hb1, -⟩ := id hpc
  let a : (shoreFamily M).X (sort l) := cast (congrArg (shoreFamily M).X (hl0.trans hl.symm)) a1
  let b : (shoreFamily M).X (sort r) := cast (congrArg (shoreFamily M).X (hr0.trans hr.symm)) b1
  have ha : HEq a S.charts.left.referenceClass := (cast_heq _ _).trans ha1
  have hb : HEq b S.charts.right.referenceClass := (cast_heq _ _).trans hb1
  have hpN : IsPlace M sort (place (shoreFamily M) sort l r a b) := ⟨l, r, hl, hr, a, b, ha, hb, rfl⟩
  obtain ⟨rest, β, p0, hp0, hβ, hn, hreal, hrealH, hplace, hsl, hsr⟩ :=
    placeBraid_at M xfer conj keep positive sort l r hl hr a b ha hb
  have e := isPlace_bundle_unique M hp0 hpc
  subst e
  have hpB : IsPlace M sort (β *ᵥ (shoreFamily M).appendedConst rest bundleSort p0) := hplace ▸ hpN
  obtain ⟨h1, h2, h3, -⟩ := bundlePart_place_bimodule M xfer roots conj keep positive d B sort rest hβ hn
    hreal hrealH hpB l r hl hr hsl hsr
  let Wc : NumberedPart (L := B.L) (partBim M xfer roots conj keep positive d B) l r hl hr :=
    ⟨_, placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB,
      placeW M xfer roots conj keep positive d B sort rest (β := β), h1, h2, h3⟩
  exact ⟨rest, β, hβ, hn, hreal, hrealH, hpB, hsl, hsr, Wc.J_gram (R := R), Wc.J_range (R := R), Wc.J_fix (R := R)⟩

/-- **Lemma 15.60 at a place of a list algebra with no further numbers: the restriction of the lift at the place to
the numberings is the part of the bundle at the place** (`placeLiftShort`, Lemma 15.59). -/
theorem numberings_place_part_short (sort : Fin (0 + 2) → Bool) {k' : ℕ}
    (R : (shoreFamily M).SlotResolution sort k') (l r : Fin (0 + 2)) (hl : sort l = false) (hr : sort r = true) :
    ∃ (rest : Fin 0 → Bool)
      (β : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup (CodeFamily.appendSort rest bundleSort)) ℂ)
      (hβ : ListIso β) (hn : ListPassNatural β)
      (hreal : ((shoreKindCharts M).listChart (CodeFamily.appendSort rest bundleSort)).Realisable
        ((shoreKindCharts M).listChart sort) β)
      (hrealH : ((shoreKindCharts M).listChart sort).Realisable
        ((shoreKindCharts M).listChart (CodeFamily.appendSort rest bundleSort)) βᴴ)
      (hpB : IsPlace M sort (β *ᵥ (shoreFamily M).appendedConst rest bundleSort pc)),
      (∀ (a : (shoreFamily M).X false) (a' : (shoreFamily M).X (sort l)), HEq a a' →
        β *ᵥ (shoreFamily M).appendedConst rest bundleSort (slotPoint (shoreFamily M) bundleSort 0 a) =
          slotPoint (shoreFamily M) sort l a') ∧
      (∀ (b : (shoreFamily M).X true) (b' : (shoreFamily M).X (sort r)), HEq b b' →
        β *ᵥ (shoreFamily M).appendedConst rest bundleSort (slotPoint (shoreFamily M) bundleSort 1 b) =
          slotPoint (shoreFamily M) sort r b') ∧
      ((numCoord R B.L)ᴴ * placeWShort M xfer roots conj keep positive d B sort rest (β := β))ᴴ *
          ((numCoord R B.L)ᴴ * placeWShort M xfer roots conj keep positive d B sort rest (β := β)) =
        (placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).l (numUnit R) ∧
      ((numCoord R B.L)ᴴ * placeWShort M xfer roots conj keep positive d B sort rest (β := β)) *
          ((numCoord R B.L)ᴴ * placeWShort M xfer roots conj keep positive d B sort rest (β := β))ᴴ =
        numTheta R (partBim M xfer roots conj keep positive d B) l r ∧
      ((numCoord R B.L)ᴴ * placeWShort M xfer roots conj keep positive d B sort rest (β := β)) *
          (placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).l (numUnit R) =
        (numCoord R B.L)ᴴ * placeWShort M xfer roots conj keep positive d B sort rest (β := β) := by
  obtain ⟨l0, r0, hl0, hr0, a1, b1, ha1, hb1, -⟩ := id hpc
  let a : (shoreFamily M).X (sort l) := cast (congrArg (shoreFamily M).X (hl0.trans hl.symm)) a1
  let b : (shoreFamily M).X (sort r) := cast (congrArg (shoreFamily M).X (hr0.trans hr.symm)) b1
  have ha : HEq a S.charts.left.referenceClass := (cast_heq _ _).trans ha1
  have hb : HEq b S.charts.right.referenceClass := (cast_heq _ _).trans hb1
  have hpN : IsPlace M sort (place (shoreFamily M) sort l r a b) := ⟨l, r, hl, hr, a, b, ha, hb, rfl⟩
  obtain ⟨rest, β, p0, hp0, hβ, hn, hreal, hrealH, hplace, hsl, hsr⟩ :=
    placeBraid_at M xfer conj keep positive sort l r hl hr a b ha hb
  have e := isPlace_bundle_unique M hp0 hpc
  subst e
  have hpB : IsPlace M sort (β *ᵥ (shoreFamily M).appendedConst rest bundleSort p0) := hplace ▸ hpN
  obtain ⟨h1, h2, h3, -⟩ := bundlePart_place_bimodule_short M xfer roots conj keep positive d B sort rest hβ hn
    hreal hrealH hpB l r hl hr hsl hsr
  let Wc : NumberedPart (L := B.L) (partBim M xfer roots conj keep positive d B) l r hl hr :=
    ⟨_, placeBimShort M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB,
      placeWShort M xfer roots conj keep positive d B sort rest (β := β), h1, h2, h3⟩
  exact ⟨rest, β, hβ, hn, hreal, hrealH, hpB, hsl, hsr, Wc.J_gram (R := R), Wc.J_range (R := R), Wc.J_fix (R := R)⟩

/-- **Lemma 15.60, the sum over the places.** For the algebra of numberings (a slot resolution `R` of the lists with
as many numbers as labels): the place projections are orthogonal projections with the sum `1`; the projections `Θ_c`
of `𝒩 ⊗ X̲` are orthogonal projections with the sum `1`; and for every place `c` the map `J_c = Dᴴ W_c`, `D = ι ⊗ 1`,
is an isometry from the restriction `P_{X_c} X^♮_c` of the lift at `c` to the numberings onto `Θ_c (𝒩 ⊗ X̲)`, the maps
at two places have orthogonal ranges, and their ranges add up to `𝒩 ⊗ X̲`: **with a numbering adjoined, a bundle is
the orthogonal sum, over the places, of the lifts**, `𝒩 ⊗ X̲ = ⊕_c X^♮_c`. -/
theorem numberings_bundle_sum {n : ℕ} (sort : Fin (n + 2) → Bool) {k : ℕ} (R : (shoreFamily M).SlotResolution sort k)
    (full : Fintype.card (shoreFamily M).Pt = n + 2) :
    -- the place projections of the numberings
    (∀ (a : (shoreFamily M).X false) (b : (shoreFamily M).X true),
      (∀ l r, numPlace R a b l r * numPlace R a b l r = numPlace R a b l r ∧
        (numPlace R a b l r)ᴴ = numPlace R a b l r) ∧
      (∀ l r l' r', (l, r) ≠ (l', r') → numPlace R a b l r * numPlace R a b l' r' = 0) ∧
      ∑ l ∈ Finset.univ.filter (fun l => sort l = false), ∑ r ∈ Finset.univ.filter (fun r => sort r = true),
        numPlace R a b l r = 1) ∧
    -- they are the restrictions of the place projections of the lists
    (∀ (l r : Fin (n + 2)) (hl : sort l = false) (hr : sort r = true) (a : (shoreFamily M).X (sort l))
      (b : (shoreFamily M).X (sort r)),
      R.ι * numPlace R (cast (congrArg (shoreFamily M).X hl) a) (cast (congrArg (shoreFamily M).X hr) b) l r =
        listRight (shoreFamily M) sort (place (shoreFamily M) sort l r a b) * R.ι) ∧
    -- the projections `Θ_c` of the bundle
    (∀ l r, numTheta R (partBim M xfer roots conj keep positive d B) l r *
        numTheta R (partBim M xfer roots conj keep positive d B) l r =
          numTheta R (partBim M xfer roots conj keep positive d B) l r ∧
      (numTheta R (partBim M xfer roots conj keep positive d B) l r)ᴴ =
        numTheta R (partBim M xfer roots conj keep positive d B) l r) ∧
    (∀ l r l' r', (l, r) ≠ (l', r') → numTheta R (partBim M xfer roots conj keep positive d B) l r *
      numTheta R (partBim M xfer roots conj keep positive d B) l' r' = 0) ∧
    ∑ l ∈ Finset.univ.filter (fun l => sort l = false), ∑ r ∈ Finset.univ.filter (fun r => sort r = true),
      numTheta R (partBim M xfer roots conj keep positive d B) l r = 1 ∧
    -- the sum of the lifts
    ∃ Wf : ∀ (l r : Fin (n + 2)) (hl : sort l = false) (hr : sort r = true),
        NumberedPart (L := B.L) (partBim M xfer roots conj keep positive d B) l r hl hr,
      (∀ l r hl hr, ((Wf l r hl hr).J R)ᴴ * (Wf l r hl hr).J R = (Wf l r hl hr).bim.l (numUnit R) ∧
        (Wf l r hl hr).J R * ((Wf l r hl hr).J R)ᴴ = numTheta R (partBim M xfer roots conj keep positive d B) l r ∧
        (Wf l r hl hr).J R * (Wf l r hl hr).bim.l (numUnit R) = (Wf l r hl hr).J R) ∧
      (∀ l r hl hr l' r' hl' hr', (l, r) ≠ (l', r') → ((Wf l r hl hr).J R)ᴴ * (Wf l' r' hl' hr').J R = 0) ∧
      ∑ l ∈ Finset.univ.filter (fun l => sort l = false), ∑ r ∈ Finset.univ.filter (fun r => sort r = true),
        (if hl : sort l = false then if hr : sort r = true then
          (Wf l r hl hr).J R * ((Wf l r hl hr).J R)ᴴ else 0 else 0) = 1 := by
  have hM : MixedLiteral (shoreFamily M) := shoreFamily_mixedLiteral M
  let Wf : ∀ (l r : Fin (n + 2)) (hl : sort l = false) (hr : sort r = true),
      NumberedPart (L := B.L) (partBim M xfer roots conj keep positive d B) l r hl hr :=
    fun l r hl hr => Classical.choice (numberedPart_exists M xfer roots conj keep positive d B sort l r hl hr)
  refine ⟨fun a b => ⟨fun l r => ⟨numPlace_idem R hM a b l r, numPlace_herm R hM a b l r⟩,
      fun l r l' r' h => numPlace_orth R hM full a b l r l' r' h, numPlace_sum R full a b⟩,
    fun l r hl hr a b => ι_mul_numPlace R l r hl hr a b,
    fun l r => ⟨numTheta_idem R _ hM l r, numTheta_herm R _ hM l r⟩,
    fun l r l' r' h => numTheta_orth R _ hM full l r l' r' h, numTheta_sum R _ full,
    Wf, fun l r hl hr => ⟨(Wf l r hl hr).J_gram, (Wf l r hl hr).J_range, (Wf l r hl hr).J_fix⟩,
    fun l r hl hr l' r' hl' hr' h => (Wf l r hl hr).J_orth hM full (Wf l' r' hl' hr') h,
    numberedParts_sum full Wf⟩

end Bundle

section Restriction

include lxfer in
/-- **Lemma 15.60, the restriction to the numberings.** Let `R` be a slot resolution of the lists `sort` (the
numberings), `P = ι ιᴴ` the projection onto the numberings and `p = P 1`. Then:

* on the list algebra, and on every wire with lists adjoined (every string and every carrier passing the lists), `p`
  acts alike from the left and from the right, by `P ⊗ 1`; every map between strings commuting with the two actions
  commutes with it;
* at every place, for the passages of Lemma 15.39, on the lift of every object of grade zero with a realisation `p`
  acts alike from the left and from the right, by an orthogonal projection `P_X`; every lifted map commutes with it;
  the passage of the lift through every string commutes with it, `R_{X,T} (1 ⊗ P_T) = R_{X,T} (P_X ⊗ 1) =
  (P_T ⊗ 1) R_{X,T}`;
* (15.relrule) for the restrictions: for every realisable map `F` of `𝒩 ⊗ T` commuting with the two actions whose
  restriction `E = F P_T` is an idempotent, `R_{X,T} (1 ⊗ E) = (E ⊗ 1) R_{X,T}`;
* (L5) for the restrictions: for every realisable `F : 𝒩 ⊗ T → 𝒩 ⊗ T'` with lists commuting with the two actions and
  every numbered anchor `g` (`P_T g = g = g P`, equivariant for numbered coefficients, `F g ≠ 0`) that the lift passes
  unchanged, with `F g`, at the unit `p` of the numberings, the restriction `F₀ = P_{T'} F` and its adjoint satisfy
  (15.anchor). -/
theorem numberings_restriction {n : ℕ} (sort : Fin (n + 2) → Bool) {k : ℕ}
    (R : (shoreFamily M).SlotResolution sort k) :
    (listLeft (shoreFamily M) sort (numUnit R) = numProj R ∧ listRight (shoreFamily M) sort (numUnit R) = numProj R) ∧
    (∀ (Y : Type) [Fintype Y] [DecidableEq Y] (Pc : (shoreFamily M).Carrier Y),
      adjLeft (Y := Y) (shoreFamily M) sort (numUnit R) = numProj R ⊗ₖ (1 : Matrix Y Y ℂ) ∧
        adjRight (shoreFamily M) sort Pc (numUnit R) = numProj R ⊗ₖ (1 : Matrix Y Y ℂ)) ∧
    (∀ (T T' : List Bool) (f : Matrix ((shoreFamily M).Tup sort × strType q T') ((shoreFamily M).Tup sort × strType q T) ℂ),
      ActsCommute M sort T T' f →
        f * (numProj R ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) =
          (numProj R ⊗ₖ (1 : Matrix (strType q T') (strType q T') ℂ)) * f) ∧
    ∀ (pc : (shoreFamily M).Tup sort → ℂ) (hpc : IsPlace M sort pc)
      (X : GradeZeroRange M d sort pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)))
      (Y : Lifted X) (m : ℕ) (ρ : Matrix ((shoreFamily M).Tup sort × strType q (realPow m)) Y.Λ.L ℂ) (ν : ℝ),
      IsRealisation Y m ρ ν →
      -- the numberings act alike on the lift, by an orthogonal projection
      (Y.Λ.bim.l (numUnit R) = Y.Λ.bim.r (numUnit R) ∧
        Y.Λ.bim.l (numUnit R) * Y.Λ.bim.l (numUnit R) = Y.Λ.bim.l (numUnit R) ∧
        (Y.Λ.bim.l (numUnit R))ᴴ = Y.Λ.bim.l (numUnit R)) ∧
      -- every lifted map commutes with it
      (∀ (X' : GradeZeroRange M d sort pc
          (fun T => Corner.bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)))
        (Y' : Lifted X') (f : Matrix X'.Xo X.Xo ℂ) (fl : Matrix Y'.Λ.L Y.Λ.L ℂ), IsLiftOf Y Y' f fl →
          fl * Y.Λ.bim.l (numUnit R) = Y'.Λ.bim.l (numUnit R) * fl ∧
            fl * Y.Λ.bim.r (numUnit R) = Y'.Λ.bim.r (numUnit R) * fl) ∧
      -- the passages through the strings commute with it
      (∀ T : List Bool,
        Y.R T * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ (numProj R ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ))) =
            Y.R T * (Y.Λ.bim.l (numUnit R) ⊗ₖ
              (1 : Matrix ((shoreFamily M).Tup sort × strType q T) ((shoreFamily M).Tup sort × strType q T) ℂ)) ∧
          Y.R T * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ (numProj R ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ))) =
            ((numProj R ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Y.R T) ∧
      -- (15.relrule) for the restrictions
      (∀ (T : List Bool) (Fm : Matrix ((shoreFamily M).Tup sort × strType q T) ((shoreFamily M).Tup sort × strType q T) ℂ),
        (shoreKindCharts M).Realisable sort T T Fm → ActsCommute M sort T T Fm →
        Fm * (numProj R ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) *
            (Fm * (numProj R ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ))) =
          Fm * (numProj R ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) →
        relRule Y T (Fm * (numProj R ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)))) ∧
      -- (L5) for the restrictions
      (∀ (T T' : List Bool)
        (Fm : Matrix ((shoreFamily M).Tup sort × strType q T') ((shoreFamily M).Tup sort × strType q T) ℂ)
        (g : Matrix ((shoreFamily M).Tup sort × strType q T) ((shoreFamily M).Tup sort) ℂ),
        (shoreKindCharts M).Realisable sort T T' Fm → ActsCommute M sort T T' Fm →
        (numProj R ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) * g = g → g * numProj R = g →
        (∀ η, numProj R *ᵥ η = η →
          g * listLeft (shoreFamily M) sort η = adjLeft (shoreFamily M) sort η * g) →
        (∀ η, numProj R *ᵥ η = η → g * listRight (shoreFamily M) sort η =
          adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) η * g) →
        Fm * g ≠ 0 → LiftPassesUnchangedAt Y T g (numUnit R) → LiftPassesUnchangedAt Y T' (Fm * g) (numUnit R) →
        anchorRule Y T T' ((numProj R ⊗ₖ (1 : Matrix (strType q T') (strType q T') ℂ)) * Fm) ∧
          anchorRule Y T' T ((numProj R ⊗ₖ (1 : Matrix (strType q T') (strType q T') ℂ)) * Fm)ᴴ) := by
  refine ⟨⟨listLeft_numUnit R, listRight_numUnit R⟩,
    fun Y _ _ Pc => ⟨adjLeft_numUnit R, adjRight_numUnit R Pc⟩,
    fun T T' f hf => numProj_kron_comm R f fun η => (hf η).1, ?_⟩
  intro pc hpc X Y m ρ ν hρ
  have hal := lift_numUnit_alike R Y hρ
  refine ⟨hal, fun X' Y' f fl hfl => hfl.1 (numUnit R),
    fun T => liftPassage_numUnit R Y.Λ T (Y.isPass T) hal.1, ?_, ?_⟩
  · intro T Fm hFr hFc hEE
    exact rule_L4_numberings R lxfer xfer roots conj keep positive hpc Y hal.1 T Fm hFr hFc hEE
  · intro T T' Fm g hFr hFc hPg hgP hgl hgr hFg hpg hpFg
    exact rule_L5_numberings_of_rule_L5 R Y (Corner.bothSides_rule_L5 M lxfer xfer roots conj keep positive d hpc Y)
      hal.1 T T' Fm g hFr hFc hPg hgP hgl hgr hFg hpg hpFg

end Restriction

end SymPlGH.Paper.Section15Steps
