module

public import SymPlGH.Evaluation.Odd.Chains.ChartData
public import SymPlGH.Evaluation.Odd.Chains.ShoreWords

/-!
# The chart data in the opened category and in the words of the support pair (Section 44)

See Theorem 44.3 and its proof (the charts, the right multiplications by the positions, the full support of
the sources) and Section 44 (the inclusions of `N`, `N'` and the change of realization are arrows of the natural
category); see also Lemma 15.16 (the inputs read in the words, a supported actual map being the restriction of an
actual map).

The chart data `ChainData.ChartData` of the odd branch live on the chain datum of the word category of the support
pair. They are computed in the opened category `C` on the inputs `I` of Lemma 15.16:

* `WireData.letter`, `coev`, `midCut`, `outerCut`: the letters `W`, `Wᵛ` of a wire, the coevaluation of `Y Yᵛ`
  (`cap^*` at `W`, `cup` at `Wᵛ`), the middle cut by `z` acting between the two letters and the outer cuts;
* `WireData.AlgebraPre zo zp`: one algebra of the charts through its left action on the letters (the fields of
  `ChainData.AlgebraChart` without actuality);
* `ReadWords.Shores.liftCut`, `liftTheta`, `liftAlgebra`: the maps of `Y Yᵛ` and the algebras of the charts in `C`
  read in the words of shores on the wire, on the chain datum of any two shores of the words (`Shores.inputs`): they
  involve the wire and the positions only;
* `ReadWords.SupportPairPre.ChartPre`: the two algebras and the maps `Ψ` into the product of the descended probes
  of the two shores;
* `ReadWords.SupportPairPre.ChartPre.toWords`: **the chart data of the chain datum of the words** (`ChainData.ChartData` of
  `(r195ToWords I act …).chainData`), from chart data in `C` whose maps are actual in the words.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces.Pair
  SymPlGH.Decision.Spaces
open EndAlgebra EndAlgebra.FrobeniusProbe

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

namespace EndAlgebra.FrobeniusProbe.WireData

variable (Wi : WireData d)

/-- The letters of a wire: `W` (`false`) and `Wᵛ` (`true`). -/
def letter : Bool → C
  | false => Wi.W
  | true => Wi.Wd

/-- **The coevaluation of `Y Yᵛ`**: `cap^*` at `W`, `cup` at `Wᵛ`. -/
def coev : ∀ b : Bool, 𝟙_ C ⟶ Wi.letter b ⊗ Wi.letter (!b)
  | false => d.adjoint Wi.cap
  | true => Wi.cup

/-- **The middle cut** of `Y Yᵛ` by an endomorphism `z` of the unit, acting between the two letters. -/
def midCut (b : Bool) (z : 𝟙_ C ⟶ 𝟙_ C) : Wi.letter b ⊗ Wi.letter (!b) ⟶ Wi.letter b ⊗ Wi.letter (!b) :=
  ract z (Wi.letter b) ▷ Wi.letter (!b)

/-- **The outer cut** of `Y Yᵛ`: `z` on the left and `z'` on the right. -/
def outerCut (b : Bool) (z z' : 𝟙_ C ⟶ 𝟙_ C) : Wi.letter b ⊗ Wi.letter (!b) ⟶ Wi.letter b ⊗ Wi.letter (!b) :=
  lact z _ ≫ ract z' _

/-- **One algebra of the charts in the opened category** (Section 44), read through its
left action on the letters, with own positions `zo` and opposite positions `zp`: the projection `π` of `Y Yᵛ` onto
the image of the algebra, fixing the coevaluation; the middle cut by an own position commutes with it; an
opposite position has a constant positive expectation on it (Theorem 15.11); the change `θ` between the
realizations through `W Wᵛ` and `Wᵛ W`; the full support of the sources of the maps into the descended probes. -/
structure AlgebraPre {ho hp : ℕ} (zo : Fin ho → (𝟙_ C ⟶ 𝟙_ C)) (zp : Fin hp → (𝟙_ C ⟶ 𝟙_ C)) where
  π : ∀ b : Bool, Wi.letter b ⊗ Wi.letter (!b) ⟶ Wi.letter b ⊗ Wi.letter (!b)
  π_idem : ∀ b, π b ≫ π b = π b
  π_sa : ∀ b, d.adjoint (π b) = π b
  π_coev : ∀ b, Wi.coev b ≫ π b = Wi.coev b
  π_mid : ∀ b i, Wi.midCut b (zo i) ≫ π b = π b ≫ Wi.midCut b (zo i)
  π_exp : ∀ b x, ∃ c : ℝ, 0 < c ∧ π b ≫ Wi.midCut b (zp x) ≫ π b = (c : ℂ) • π b
  θ : Wi.letter false ⊗ Wi.letter true ⟶ Wi.letter true ⊗ Wi.letter false
  θ_left : θ ≫ d.adjoint θ = π false
  θ_right : d.adjoint θ ≫ θ = π true
  θ_coev : ∃ s : ℂ, s ≠ 0 ∧ Wi.coev false ≫ θ = s • Wi.coev true
  supp : ∀ (b : Bool) (o : Fin ho) (x x' : Fin hp) (i : Fin ho) (p : 𝟙_ C ⟶ 𝟙_ C), p ≫ p = p →
    d.adjoint p = p → p ≠ 0 → p ≫ (zo o ≫ zp x') = p →
    lact (zo o ≫ zp x) _ ≫ π b ≫ Wi.midCut b (zo i) ≫ ract p _ ≠ 0

end EndAlgebra.FrobeniusProbe.WireData

namespace ReadWords

variable {act' : ActualClass d}

namespace Shores

variable {σ : Type} (Sh : Shores act' σ) (act : ActualClass (dagger Sh.read d))
  (cup_actual : Sh.liftWire.cup ∈ act.actual) (cap_actual : Sh.liftWire.cap ∈ act.actual)
  (seed_actual : Sh.liftWire.seed ∈ act.actual) {hL hR : ℕ} {zL : Fin hL → (𝟙_ C ⟶ 𝟙_ C)}
  {zR : Fin hR → (𝟙_ C ⟶ 𝟙_ C)} (zL_idem : ∀ i j, zL i ≫ zL j = if i = j then zL i else 0)
  (zR_idem : ∀ i j, zR i ≫ zR j = if i = j then zR i else 0)
  (zL_sum : ∑ i, zL i = 𝟙 (𝟙_ C)) (zR_sum : ∑ j, zR j = 𝟙 (𝟙_ C))
  (zL_actual : ∀ i, Sh.hmU (zL i) ∈ act.actual) (zR_actual : ∀ j, Sh.hmU (zR j) ∈ act.actual)
  (left : ShoreData act Sh.liftWire Sh.liftDim (fun i => Sh.hmU (zL i)) (fun j => Sh.hmU (zR j)))
  (right : ShoreData act Sh.liftWire Sh.liftDim (fun j => Sh.hmU (zR j)) (fun i => Sh.hmU (zL i)))
  (finite : ActualFiniteRays act)

/-- The chain datum of the inputs of two shores of the words. -/
abbrev inputsChain : ChainData (dagger Sh.read d) act :=
  (Sh.inputs act cup_actual cap_actual seed_actual zL_idem zR_idem zL_sum zR_sum zL_actual zR_actual left right
    finite).chainData

local notation "Dw" => inputsChain Sh act cup_actual cap_actual seed_actual zL_idem zR_idem zL_sum zR_sum zL_actual
  zR_actual left right finite

/-- **A map of `Y Yᵛ` in `C` read in the words.** -/
def liftCut : ∀ b : Bool, (Sh.Wi.letter b ⊗ Sh.Wi.letter (!b) ⟶ Sh.Wi.letter b ⊗ Sh.Wi.letter (!b)) →
    ((Dw).letter b ⊗ (Dw).letter (!b) ⟶ (Dw).letter b ⊗ (Dw).letter (!b))
  | false, f => hm f
  | true, f => hm f

/-- The change of realization in `C`, read in the words. -/
def liftTheta (f : Sh.Wi.letter false ⊗ Sh.Wi.letter true ⟶ Sh.Wi.letter true ⊗ Sh.Wi.letter false) :
    (Dw).letter false ⊗ (Dw).letter true ⟶ (Dw).letter true ⊗ (Dw).letter false :=
  hm f

variable {Sh act cup_actual cap_actual seed_actual zL_idem zR_idem zL_sum zR_sum zL_actual zR_actual left right
  finite}

/-- **One algebra of the charts read in the words** of the shores: its projections and change of realization are
those of `C`, whatever the two shores of the words. -/
def liftAlgebra {ho hp : ℕ} {zo : Fin ho → (𝟙_ C ⟶ 𝟙_ C)} {zp : Fin hp → (𝟙_ C ⟶ 𝟙_ C)}
    (zo' : Fin ho → (𝟙_ (Words Sh.read) ⟶ 𝟙_ (Words Sh.read)))
    (zp' : Fin hp → (𝟙_ (Words Sh.read) ⟶ 𝟙_ (Words Sh.read)))
    (hzo : ∀ i, (zo' i).hom = zo i) (hzp : ∀ x, (zp' x).hom = zp x) (P : Sh.Wi.AlgebraPre zo zp)
    (hπ : ∀ b, liftCut Sh act cup_actual cap_actual seed_actual zL_idem zR_idem zL_sum zR_sum zL_actual zR_actual
      left right finite b (P.π b) ∈ act.actual)
    (hθ : liftTheta Sh act cup_actual cap_actual seed_actual zL_idem zR_idem zL_sum zR_sum zL_actual zR_actual
      left right finite P.θ ∈ act.actual) :
    (Dw).AlgebraChart zo' zp' where
  π b := liftCut Sh act cup_actual cap_actual seed_actual zL_idem zR_idem zL_sum zR_sum zL_actual zR_actual left
    right finite b (P.π b)
  π_actual := hπ
  π_idem b := by
    cases b
    · ext; exact P.π_idem false
    · ext; exact P.π_idem true
  π_sa b := by
    cases b
    · ext; exact P.π_sa false
    · ext; exact P.π_sa true
  π_coev b := by
    cases b
    · ext; exact P.π_coev false
    · ext; exact P.π_coev true
  π_mid b i := by
    have h := P.π_mid b i
    rw [← hzo i] at h
    cases b
    · ext; exact h
    · ext; exact h
  π_exp b x := by
    obtain ⟨c, hc, h⟩ := P.π_exp b x
    rw [← hzp x] at h
    refine ⟨c, hc, ?_⟩
    cases b
    · ext; exact h
    · ext; exact h
  θ := liftTheta Sh act cup_actual cap_actual seed_actual zL_idem zR_idem zL_sum zR_sum zL_actual zR_actual left right
    finite P.θ
  θ_actual := hθ
  θ_left := by ext; exact P.θ_left
  θ_right := by ext; exact P.θ_right
  θ_coev := by
    obtain ⟨s, hs, h⟩ := P.θ_coev
    exact ⟨s, hs, by ext; exact h⟩
  supp b o x x' i p hp hs hne hle := by
    intro h0
    have h := P.supp b o x x' i p.hom (congrArg InducedCategory.Hom.hom hp)
      (congrArg InducedCategory.Hom.hom hs) (fun h' => hne (InducedCategory.hom_ext h'))
      (by have e := congrArg InducedCategory.Hom.hom hle; rw [← hzo o, ← hzp x']; exact e)
    rw [← hzo o, ← hzp x, ← hzo i] at h
    apply h
    have h1 := congrArg InducedCategory.Hom.hom h0
    cases b
    · exact h1
    · exact h1

end Shores

/-- **The chart data in the opened category** (Theorem 44.3, Section 44 and Theorem 15.11) on the inputs of
Lemma 15.16, at the position `c₀` of the two shores: the algebra `N` (own positions `z^L`) and `N'` (own positions
`z^R`), and the maps `Ψ` of `Y Yᵛ` into the product of the descended probes of the two shores, supported on the
diagonal corner `z_{c₀} Y Yᵛ z_{c₀}`, carrying the coevaluation to a multiple of the product of the units cut at
`c₀` and isometric up to a positive scalar on the corner (Section 44 and Lemma 15.16). -/
structure SupportPairPre.ChartPre (I : SupportPairPre d act') (c₀ : Fin I.hL × Fin I.hR) where
  A : I.Wi.AlgebraPre I.zL I.zR
  B : I.Wi.AlgebraPre I.zR I.zL
  Ψ : ∀ b : Bool, I.Wi.letter b ⊗ I.Wi.letter (!b) ⟶ I.left.probe.obj ⊗ I.right.probe.obj
  Ψ_supp : ∀ b, I.Wi.outerCut b (I.zL c₀.1 ≫ I.zR c₀.2) (I.zL c₀.1 ≫ I.zR c₀.2) ≫ Ψ b = Ψ b
  Ψ_coev : ∀ b, ∃ s : ℂ, s ≠ 0 ∧
    I.Wi.coev b ≫ Ψ b =
      s • ((I.zL c₀.1 ≫ I.zR c₀.2) ≫ (λ_ (𝟙_ C)).inv ≫ (I.left.probe.unit ⊗ₘ I.right.probe.unit))
  Ψ_iso : ∀ b : Bool, ∃ κ : ℝ, 0 < κ ∧
    I.Wi.outerCut b (I.zL c₀.1 ≫ I.zR c₀.2) (I.zL c₀.1 ≫ I.zR c₀.2) ≫ Ψ b ≫ d.adjoint (Ψ b) ≫
        I.Wi.outerCut b (I.zL c₀.1 ≫ I.zR c₀.2) (I.zL c₀.1 ≫ I.zR c₀.2) =
      (κ : ℂ) • I.Wi.outerCut b (I.zL c₀.1 ≫ I.zR c₀.2) (I.zL c₀.1 ≫ I.zR c₀.2)

variable (I : SupportPairPre d act') (act : ActualClass (dagger (r195Read I) d))
  (cup_actual : (liftWire I).cup ∈ act.actual) (cap_actual : (liftWire I).cap ∈ act.actual)
  (seed_actual : (liftWire I).seed ∈ act.actual)
  (zL_actual : ∀ i, hmU I (I.zL i) ∈ act.actual) (zR_actual : ∀ j, hmU I (I.zR j) ∈ act.actual)
  (left : ShoreActual I false act) (right : ShoreActual I true act) (finite : ActualFiniteRays act)

/-- The chain datum of the inputs read in the words. -/
abbrev wordsChain : ChainData (dagger (r195Read I) d) act :=
  (r195ToWords I act cup_actual cap_actual seed_actual zL_actual zR_actual left right finite).chainData

/-- **A map of `Y Yᵛ` in `C` read in the words.** -/
abbrev liftCut : ∀ b : Bool, (I.Wi.letter b ⊗ I.Wi.letter (!b) ⟶ I.Wi.letter b ⊗ I.Wi.letter (!b)) →
    ((wordsChain I act cup_actual cap_actual seed_actual zL_actual zR_actual left right finite).letter b ⊗
        (wordsChain I act cup_actual cap_actual seed_actual zL_actual zR_actual left right finite).letter (!b) ⟶
      (wordsChain I act cup_actual cap_actual seed_actual zL_actual zR_actual left right finite).letter b ⊗
        (wordsChain I act cup_actual cap_actual seed_actual zL_actual zR_actual left right finite).letter (!b)) :=
  I.toShores.liftCut act cup_actual cap_actual seed_actual I.zL_idem I.zR_idem I.zL_sum I.zR_sum zL_actual zR_actual
    (shoreToWords I false act left) (shoreToWords I true act right) finite

/-- **A map of `Y Yᵛ` into the product of the probes in `C`, read in the words.** -/
def liftProd : ∀ b : Bool, (I.Wi.letter b ⊗ I.Wi.letter (!b) ⟶ I.left.probe.obj ⊗ I.right.probe.obj) →
    ((wordsChain I act cup_actual cap_actual seed_actual zL_actual zR_actual left right finite).letter b ⊗
        (wordsChain I act cup_actual cap_actual seed_actual zL_actual zR_actual left right finite).letter (!b) ⟶
      (wordsChain I act cup_actual cap_actual seed_actual zL_actual zR_actual left right finite).P.obj ⊗
        (wordsChain I act cup_actual cap_actual seed_actual zL_actual zR_actual left right finite).Q.obj)
  | false, f => hm f
  | true, f => hm f

/-- The change of realization in `C`, read in the words. -/
abbrev liftTheta (f : I.Wi.letter false ⊗ I.Wi.letter true ⟶ I.Wi.letter true ⊗ I.Wi.letter false) :
    (wordsChain I act cup_actual cap_actual seed_actual zL_actual zR_actual left right finite).letter false ⊗
        (wordsChain I act cup_actual cap_actual seed_actual zL_actual zR_actual left right finite).letter true ⟶
      (wordsChain I act cup_actual cap_actual seed_actual zL_actual zR_actual left right finite).letter true ⊗
        (wordsChain I act cup_actual cap_actual seed_actual zL_actual zR_actual left right finite).letter false :=
  I.toShores.liftTheta act cup_actual cap_actual seed_actual I.zL_idem I.zR_idem I.zL_sum I.zR_sum zL_actual
    zR_actual (shoreToWords I false act left) (shoreToWords I true act right) finite f

variable {I act cup_actual cap_actual seed_actual zL_actual zR_actual left right finite}

/-- **One algebra of the charts read in the words.** -/
abbrev liftAlgebra {ho hp : ℕ} {zo : Fin ho → (𝟙_ C ⟶ 𝟙_ C)} {zp : Fin hp → (𝟙_ C ⟶ 𝟙_ C)}
    (zo' : Fin ho → (𝟙_ (Words (r195Read I)) ⟶ 𝟙_ (Words (r195Read I))))
    (zp' : Fin hp → (𝟙_ (Words (r195Read I)) ⟶ 𝟙_ (Words (r195Read I))))
    (hzo : ∀ i, (zo' i).hom = zo i) (hzp : ∀ x, (zp' x).hom = zp x) (P : I.Wi.AlgebraPre zo zp)
    (hπ : ∀ b, liftCut I act cup_actual cap_actual seed_actual zL_actual zR_actual left right finite b (P.π b) ∈
      act.actual)
    (hθ : liftTheta I act cup_actual cap_actual seed_actual zL_actual zR_actual left right finite P.θ ∈ act.actual) :
    (wordsChain I act cup_actual cap_actual seed_actual zL_actual zR_actual left right finite).AlgebraChart zo' zp' :=
  Shores.liftAlgebra (Sh := I.toShores) (act := act) (cup_actual := cup_actual) (cap_actual := cap_actual)
    (seed_actual := seed_actual) (zL_idem := I.zL_idem) (zR_idem := I.zR_idem) (zL_sum := I.zL_sum)
    (zR_sum := I.zR_sum) (zL_actual := zL_actual) (zR_actual := zR_actual) (left := shoreToWords I false act left)
    (right := shoreToWords I true act right) (finite := finite) zo' zp' hzo hzp P hπ hθ

/-- **The chart data of the chain datum of the words** (Section 44): chart data in the opened
category, whose projections, changes of realization and maps `Ψ` are actual in the words. -/
def SupportPairPre.ChartPre.toWords {c₀ : Fin I.hL × Fin I.hR} (CP : I.ChartPre c₀)
    (hπA : ∀ b, liftCut I act cup_actual cap_actual seed_actual zL_actual zR_actual left right finite b (CP.A.π b) ∈
      act.actual)
    (hθA : liftTheta I act cup_actual cap_actual seed_actual zL_actual zR_actual left right finite CP.A.θ ∈
      act.actual)
    (hπB : ∀ b, liftCut I act cup_actual cap_actual seed_actual zL_actual zR_actual left right finite b (CP.B.π b) ∈
      act.actual)
    (hθB : liftTheta I act cup_actual cap_actual seed_actual zL_actual zR_actual left right finite CP.B.θ ∈
      act.actual)
    (hΨ : ∀ b, liftProd I act cup_actual cap_actual seed_actual zL_actual zR_actual left right finite b (CP.Ψ b) ∈
      act.actual) :
    (wordsChain I act cup_actual cap_actual seed_actual zL_actual zR_actual left right finite).ChartData c₀ where
  A := liftAlgebra (fun i => hmU I (I.zL i)) (fun j => hmU I (I.zR j)) (fun _ => rfl) (fun _ => rfl) CP.A hπA hθA
  B := liftAlgebra (fun j => hmU I (I.zR j)) (fun i => hmU I (I.zL i)) (fun _ => rfl) (fun _ => rfl) CP.B hπB hθB
  Ψ b := liftProd I act cup_actual cap_actual seed_actual zL_actual zR_actual left right finite b (CP.Ψ b)
  Ψ_actual := hΨ
  Ψ_supp b := by
    have h := CP.Ψ_supp b
    cases b
    · ext; exact h
    · ext; exact h
  Ψ_coev b := by
    obtain ⟨s, hs, h⟩ := CP.Ψ_coev b
    refine ⟨s, hs, ?_⟩
    cases b
    · ext; exact h
    · ext; exact h
  Ψ_iso b := by
    obtain ⟨κ, hκ, h⟩ := CP.Ψ_iso b
    refine ⟨κ, hκ, ?_⟩
    cases b
    · ext; exact h
    · ext; exact h

end ReadWords

end SymPlGH.Evaluation.Odd.Chains
