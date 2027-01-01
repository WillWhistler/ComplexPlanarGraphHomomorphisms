module

public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinActCode
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The action square of the action with the pin moved past `Wᵛ` (Lemma 15.17)

Lemma 15.17 (old naturality), Lemma 15.17.

A map from a word `Y₁ · V · Y₂` to the pair `Y₁ Y₂`, natural for the passages of a code through its source and its
target, read with the coordinate of `V` in the middle (`midReadAt`), satisfies the middle square (`midReadAt_square`):
the code passes the pair as it passes `Y₁`, `V` and `Y₂`. The action with the pin moved past `Wᵛ` (`cellPinAct`) is the
reading in the middle of `cellPinMatK` (`cellPinAct_eq_midReadAt`), so it has the action square for every outer code
(`cellPinAct_oldSquare`) and, from the square of the realization of its middle map with the cut crossing of the code,
for every new code (`cellPinAct_newSquare`): the code passes `Wᵛ`, the opened word of `X₁ X₂` (its pins, then its
letters) and `W`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

section Generic



variable {V U T Z Y₁ Y₂ : Type} [Fintype V] [DecidableEq V] [Fintype U]
  [DecidableEq U] [Fintype T] [DecidableEq T] [Fintype Z] [DecidableEq Z] [Fintype Y₁] [DecidableEq Y₁]
  [Fintype Y₂] [DecidableEq Y₂]

/-- **The action of the coordinates of the word in the middle of the pair**: the entry of `N` from
`(y', v, z')` to `(y, z)`, scaled by `κ`. -/
def midReadAt (κ : ℂ) (σ : Z ≃ (Y₁ × V) × Y₂) (τ : T ≃ Y₁ × Y₂) (N : Matrix T Z ℂ) (v : V) :
    Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ :=
  fun y u => κ * N (τ.symm y) (σ.symm ((u.1, v), u.2))

/-- **The middle square of an action read in the middle** (Lemma 15.17): when `N` is natural for the passages
`Wt` of the target and `Ws` of the source, which are the passages through `W Wᵛ` and through `W · word · Wᵛ`, the code
passes the pair as it passes `W`, the word and `Wᵛ`. -/
theorem midReadAt_square {R₁ : Matrix (Y₁ × U) (U × Y₁) ℂ} {R₂ : Matrix (Y₂ × U) (U × Y₂) ℂ}
    {Wd : Matrix (V × U) (U × V) ℂ} {Wt : Matrix (T × U) (U × T) ℂ} {Ws : Matrix (Z × U) (U × Z) ℂ}
    {N : Matrix T Z ℂ} (σ : Z ≃ (Y₁ × V) × Y₂) (τ : T ≃ Y₁ × Y₂) (κ : ℂ)
    (hN : ∀ a b (t : T) (z : Z), ∑ t', Wt (t, a) (b, t') * N t' z = ∑ z', N t z' * Ws (z', a) (b, z))
    (Pb : U → U → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ)
    (hPb : ∀ a c, Pb a c = passageBlock (successiveCarrierPassage R₁ R₂) a c)
    (hWt : ∀ a c y y', Pb a c y y' = Wt (τ.symm y, a) (c, τ.symm y'))
    (hWs : ∀ z a c z', Ws (σ.symm z, a) (c, σ.symm z') =
      successiveCarrierPassage (successiveCarrierPassage R₁ Wd) R₂ (z, a) (c, z'))
    (a c : U) (v : V) :
    Pb a c * midReadAt κ σ τ N v =
      ∑ h₁, ∑ h₂, ∑ v', Wd (v', h₂) (h₁, v) •
        (midReadAt κ σ τ N v' * (passageBlock R₁ h₁ c ⊗ₖ passageBlock R₂ a h₂)) := by
  have hWt' : ∀ y a c y', Wt (τ.symm y, a) (c, τ.symm y') = successiveCarrierPassage R₁ R₂ (y, a) (c, y') :=
    fun y a c y' => ((hWt a c y y').symm.trans (congrFun (congrFun (hPb a c) y) y'))
  rw [hPb]
  ext y u
  have hL : (passageBlock (successiveCarrierPassage R₁ R₂) a c * midReadAt κ σ τ N v) y u =
      κ * ∑ z, N (τ.symm y) (σ.symm z) *
        successiveCarrierPassage (successiveCarrierPassage R₁ Wd) R₂ (z, a) (c, ((u.1, v), u.2)) := by
    have e := hN a c (τ.symm y) (σ.symm ((u.1, v), u.2))
    have e1 : (passageBlock (successiveCarrierPassage R₁ R₂) a c * midReadAt κ σ τ N v) y u =
        κ * ∑ t', Wt (τ.symm y, a) (c, t') * N t' (σ.symm ((u.1, v), u.2)) := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Fintype.sum_equiv τ.symm _ _ fun y' => ?_
      rw [show passageBlock (successiveCarrierPassage R₁ R₂) a c y y' =
        successiveCarrierPassage R₁ R₂ (y, a) (c, y') from rfl, ← hWt']
      simp only [midReadAt]
      ring
    rw [e1, e, ← Equiv.sum_comp σ.symm]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hWs]
  rw [hL]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, midReadAt,
    Matrix.kroneckerMap_apply, passageBlock, successiveCarrierPassage_apply, Fintype.sum_prod_type,
    Finset.mul_sum, Finset.sum_mul]
  -- reorder the right side `(h₁, h₂, v', y₁, y₂)` to `(y₁, v', y₂, h₂, h₁)`
  conv_rhs => rw [Finset.sum_comm]
  conv_rhs => enter [2, a1]; rw [Finset.sum_comm]
  conv_rhs => enter [2, a1, 2, a2]; rw [Finset.sum_comm]
  conv_rhs => enter [2, a1, 2, a2, 2, a3]; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  conv_rhs => enter [2, a1]; rw [Finset.sum_comm]
  conv_rhs => enter [2, a1, 2, a2]; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring


end Generic

section Single

variable {q : ℕ} {period : ℕ} [NeZero period] {K : Type} [Fintype K] [DecidableEq K]
  (f : Fin (Charged.dLetters period) → Matrix (Fin q × K) (K × Fin q) ℂ)

/-- **The passage through a word of one letter is the passage through the letter.** -/
theorem listCable_single_apply (a : Fin (Charged.dLetters period)) (x x' : Fin q) (k k' : K) :
    listCable f [a] ((x, ()), k) (k', (x', ())) = f a (x, k) (k', x') := by
  change successiveCarrierPassage (f a) (coordinateCodeExchange (D := K) (X := Unit)) ((x, ()), k) (k', (x', ())) = _
  rw [successiveCarrierPassage_apply, Finset.sum_eq_single k]
  · simp [coordinateCodeExchange, Matrix.one_apply]
  · intro h _ hh
    have hh' : k ≠ h := fun e => hh e.symm
    simp [coordinateCodeExchange, hh']
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- The passage through a word of one letter, on `Fin q × Unit`. -/
abbrev letterUnitPass (a : Fin (Charged.dLetters period)) : Matrix ((Fin q × Unit) × K) (K × (Fin q × Unit)) ℂ :=
  successiveCarrierPassage (f a) (coordinateCodeExchange (D := K) (X := Unit))

/-- **The middle square of a map natural for the passages through the words `a₁ · V · a₂` and `a₁ a₂` of two
letters `a₁`, `a₂` and a middle `V`**, read on `Fin q`. -/
theorem midReadAt_letters {V : Type} [Fintype V] [DecidableEq V] (a₁ a₂ : Fin (Charged.dLetters period))
    {Wd : Matrix (V × K) (K × V) ℂ}
    {N : Matrix (WordIdx (fun _ : Fin (Charged.dLetters period) => q) [a₁] ×
        WordIdx (fun _ : Fin (Charged.dLetters period) => q) [a₂])
      ((WordIdx (fun _ : Fin (Charged.dLetters period) => q) [a₁] × V) ×
        WordIdx (fun _ : Fin (Charged.dLetters period) => q) [a₂]) ℂ}
    (h : OnePassHom (successiveCarrierPassage (successiveCarrierPassage (listCable f [a₁]) Wd) (listCable f [a₂]))
      (successiveCarrierPassage (listCable f [a₁]) (listCable f [a₂])) N) (c a : K) (v : V) :
    passageBlock (successiveCarrierPassage (f a₁) (letterUnitPass f a₂)) a c *
        midReadAt 1 (((Equiv.prodPUnit (Fin q)).prodCongr (Equiv.refl V)).prodCongr (Equiv.refl (Fin q × Unit)))
          ((Equiv.prodPUnit (Fin q)).prodCongr (Equiv.refl (Fin q × Unit))) N v =
      ∑ h₁, ∑ h₂, ∑ v', Wd (v', h₂) (h₁, v) •
        (midReadAt 1 (((Equiv.prodPUnit (Fin q)).prodCongr (Equiv.refl V)).prodCongr (Equiv.refl (Fin q × Unit)))
          ((Equiv.prodPUnit (Fin q)).prodCongr (Equiv.refl (Fin q × Unit))) N v' *
          (passageBlock (f a₁) h₁ c ⊗ₖ passageBlock (letterUnitPass f a₂) a h₂)) := by
  refine midReadAt_square (R₁ := f a₁) (R₂ := letterUnitPass f a₂) (Wd := Wd)
    (Wt := successiveCarrierPassage (listCable f [a₁]) (listCable f [a₂]))
    (Ws := successiveCarrierPassage (successiveCarrierPassage (listCable f [a₁]) Wd) (listCable f [a₂])) _ _ 1
    (fun a b t z => ?_) _ (fun _ _ => rfl) (fun a c y y' => ?_) (fun z a c z' => ?_) a c v
  · have e := congrFun (congrFun (h a b) t) z
    rw [Matrix.mul_apply, Matrix.mul_apply] at e
    exact e
  · obtain ⟨y₁, y₂⟩ := y
    obtain ⟨y₁', y₂'⟩ := y'
    change successiveCarrierPassage (f a₁) (letterUnitPass f a₂) ((y₁, y₂), a) (c, (y₁', y₂')) =
      successiveCarrierPassage (listCable f [a₁]) (listCable f [a₂]) (((y₁, ()), y₂), a) (c, ((y₁', ()), y₂'))
    rw [successiveCarrierPassage_apply, successiveCarrierPassage_apply]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [listCable_single_apply]
    rfl
  · obtain ⟨⟨y₁, v₀⟩, y₂⟩ := z
    obtain ⟨⟨y₁', v₀'⟩, y₂'⟩ := z'
    change successiveCarrierPassage (successiveCarrierPassage (listCable f [a₁]) Wd) (listCable f [a₂])
        ((((y₁, ()), v₀), y₂), a) (c, (((y₁', ()), v₀'), y₂')) =
      successiveCarrierPassage (successiveCarrierPassage (f a₁) Wd) (letterUnitPass f a₂)
        (((y₁, v₀), y₂), a) (c, ((y₁', v₀'), y₂'))
    rw [successiveCarrierPassage_apply, successiveCarrierPassage_apply]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [successiveCarrierPassage_apply, successiveCarrierPassage_apply]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    refine Finset.sum_congr rfl fun h' _ => ?_
    rw [listCable_single_apply]

end Single

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.EActY Notation.PBY Notation.CBaseY Notation.AlphY Notation.PosEY



/-- The coordinates of the source of `cellPinMatK` on `Fin q`. -/
abbrev cellPinSigma (X : Detectors.Alpha.AWords (LObjY)) :
    ((WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period [true]) × openedIdx S (keptWord Y X)) ×
      WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period [false])) ≃
      (Fin q × openedIdx S (keptWord Y X)) × (Fin q × Unit) :=
  ((Equiv.prodPUnit (Fin q)).prodCongr (Equiv.refl _)).prodCongr (Equiv.refl _)

/-- The coordinates of the pair `Wᵛ W` on `Fin q`. -/
abbrev cellPinTau :
    (WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period [true]) ×
      WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period [false])) ≃ Fin q × (Fin q × Unit) :=
  (Equiv.prodPUnit (Fin q)).prodCongr (Equiv.refl _)

variable {Y}

/-- **The action with the pin moved is the reading in the middle of `cellPinMatK`.** -/
theorem cellPinAct_eq_midReadAt {X₁ X₂ : Detectors.Alpha.AWords (LObjY)} (r : cellWv Y ⊗ X₁ ⟶ cellWv Y)
    (l : X₂ ⊗ cellW Y ⟶ cellW Y) :
    cellPinAct Y r l = midReadAt 1 (cellPinSigma Y (X₁ ⊗ X₂)) cellPinTau (cellPinMatK Y (cellMidTheta Y r l)) := by
  funext x y u
  rw [midReadAt, one_mul, cellPinAct_eq_K]
  rfl


/-- **The action square of the action with the pin moved for an outer code** (Lemma 15.17): the code passes
the pair `Wᵛ W` as it passes `Wᵛ`, the opened word of `X₁ X₂` (its pins, then its letters) and `W`. -/
theorem cellPinAct_oldSquare {X₁ X₂ : Detectors.Alpha.AWords (LObjY)} {r : cellWv Y ⊗ X₁ ⟶ cellWv Y}
    {l : X₂ ⊗ cellW Y ⟶ cellW Y} (hr : r.hom ∈ (EActY).actual) (hl : l.hom ∈ (EActY).actual) (o : Bool)
    (a c : S.outer.X o) (v : openedIdx S (keptWord Y (X₁ ⊗ X₂))) :
    passageBlock (successiveCarrierPassage ((chargedDCarrier period S.V S.W (Charged.dletter period false
        Degree.negOne)).pass o) (letterUnitPass (fun b => (chargedDCarrier period S.V S.W b).pass o)
          (Charged.dletter period false Degree.one))) a c * cellPinAct Y r l v =
      ∑ h₁, ∑ h₂, ∑ v', oldCable S o (keptWord Y (X₁ ⊗ X₂)) (v', h₂) (h₁, v) • (cellPinAct Y r l v' *
        (passageBlock ((chargedDCarrier period S.V S.W (Charged.dletter period false Degree.negOne)).pass o) h₁ c ⊗ₖ
          passageBlock (letterUnitPass (fun b => (chargedDCarrier period S.V S.W b).pass o)
            (Charged.dletter period false Degree.one)) a h₂)) := by
  rw [cellPinAct_eq_midReadAt]
  have h := cellPinMatK_oldSquare (cellMidTheta_actual Y hr hl) o
  exact midReadAt_letters (fun b => (chargedDCarrier period S.V S.W b).pass o)
    (Charged.dletter period false Degree.negOne) (Charged.dletter period false Degree.one)
    (Wd := oldCable S o (keptWord Y (X₁ ⊗ X₂))) h c a v

/-- **The action square of the action with the pin moved for a new code** (Lemma 15.17), from the square of
the realization of its middle map with the cut crossing of the code: the code passes the pair `Wᵛ W` as it passes
`Wᵛ`, the opened word of `X₁ X₂` and `W`. -/
theorem cellPinAct_newSquare {X₁ X₂ : Detectors.Alpha.AWords (LObjY)} {r : cellWv Y ⊗ X₁ ⟶ cellWv Y}
    {l : X₂ ⊗ cellW Y ⟶ cellW Y} (hr : r.hom ∈ (EActY).actual) (hl : l.hom ∈ (EActY).actual) {Os : OpenedCode S}
    (Xs : RealizedCode (onePairRead Y) Os)
    (sq : (kPairRead Y).beside ((onePairRead Y).wire Xs.l) (Y.realizeWire (cellMidTheta Y r l)) ≫
        (kPairRead Y).place (Xs.cutCab (WireTree.ofList ((AlphY).rword (cellWv Y ⊗ cellW Y)))) =
      (kPairRead Y).place (Xs.cutCab (WireTree.ofList ((AlphY).rword ((cellWv Y ⊗ (X₁ ⊗ X₂)) ⊗ cellW Y)))) ≫
        (kPairRead Y).beside' ((onePairRead Y).wire Xs.l) (Y.realizeWire (cellMidTheta Y r l)))
    (a c : Os.code.H) (v : openedIdx S (keptWord Y (X₁ ⊗ X₂))) :
    passageBlock (successiveCarrierPassage (Os.letterPass (Charged.dletter period false Degree.negOne))
        (letterUnitPass Os.letterPass (Charged.dletter period false Degree.one))) a c * cellPinAct Y r l v =
      ∑ h₁, ∑ h₂, ∑ v', Os.cable (keptWord Y (X₁ ⊗ X₂)) (v', h₂) (h₁, v) • (cellPinAct Y r l v' *
        (passageBlock (Os.letterPass (Charged.dletter period false Degree.negOne)) h₁ c ⊗ₖ
          passageBlock (letterUnitPass Os.letterPass (Charged.dletter period false Degree.one)) a h₂)) := by
  rw [cellPinAct_eq_midReadAt]
  exact midReadAt_letters Os.letterPass _ _ (cellPinMatK_newSquare (cellMidTheta_actual Y hr hl) Xs sq) c a v

end RNatCell

end SymPlGH.Evaluation.Odd.Record
