module

public import SymPlGH.Paper.Section14PlusCrossWrapChiTerm
public import SymPlGH.Paper.Section14PlusCrossWrapChiRot

/-!
# The typed crossings of a wrap of a rotation by a string of old letters at `D⁺` carry its numbers and factor
(Lemma 14.51)

At a wrap of a rotation of `D⁺` by a port `qp` whose string `Z` is of old letters, every side that is a map `β` has the
law of its colour wires (`PlusSideLawW`): its colour passes `Z` from its left by the bent crossing of the read cup of
`Z`, the table entry of the crossing of the colour with `Z^∨` and the read cap of `Z`, and its dual colour passes `Z`
by the table entry of the crossing of the colour with `Z` (`plusSideLawW_of`). Hence, with the readers replaced at
coordinates agreeing with the kinds by those of the colour letters, at every right lift and at labels whose readers
read the numbers `ns` of the positions of `Z`, the typed crossings of the wrap carry the readers of `Z` at `ns` from
their input (after the colour wires) to their output (before them) and these readers factor through them
(`plusRotChiW_crossXFac`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.StepsDiscs
open SymPlGH.Paper.Section14Composite

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

set_option quotPrecheck false
set_option hygiene false

local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
local notation "𝐓𝐃" => plusTDatum X R ex
local notation "𝐥𝐰" => plusTD_laws X R ex
local notation "𝐓" => (fun _ : ℕ => true)
local notation "𝐈" => plusTypedImage X R ex
local notation "𝐡𝐝" => (plusCore X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K)
  (conj := starRingEnd (routeLetters X).K.K)

variable (Cat : PlusCatalogue (plusDataAt X R ex)) (ws : WordProgram)

set_option maxHeartbeats 32000000 in
/-- **The law of the colour wires of a side passing a string of old letters at `D⁺`** (Lemma 14.51): for the colour
`A` of the side `s` and the table entries `E₁` of the crossing of `A` with `Z^∨` and `E₂` of its crossing with `Z`,
`P` replacing the readers of the colour letters and keeping those of the letters of `Z` and their duals, the letters
of `Z` and their duals being lines. -/
theorem plusSideLawW_of (s : Bool) (qp : ℕ × Bool) (hqp : qp.1 < Cat.n1 ws) (Z : Word)
    (hpw : portWordAt (Cat.plusProgram ws) qp = Z) (hcF : Cat.colourLetter s false = colourAt X R s false)
    (hZo : ∀ y ∈ Z, y.1 ∈ (routeLetters X).oldLetters)
    (hx : ∀ y ∈ Z, ∀ l, (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l (plusLo X R ex y)))
    (hx' : ∀ y ∈ Z, ∀ l, (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l (plusLo X R ex (dualLetter y))))
    {E₁ : OExpr (plusRD X R ex).signature ((WordNode.dualWord Z ++ [Cat.colourLetter s false]).map (plusLo X R ex))
      ((Cat.colourLetter s false :: WordNode.dualWord Z).map (plusLo X R ex))}
    (hE₁ : (plusX X R ex).table Cat.crossLabel (WordNode.dualWord Z ++ [Cat.colourLetter s false])
      (Cat.colourLetter s false :: WordNode.dualWord Z) = some E₁)
    {E₂ : OExpr (plusRD X R ex).signature ((Z ++ [Cat.colourLetter s false]).map (plusLo X R ex))
      ((Cat.colourLetter s false :: Z).map (plusLo X R ex))}
    (hE₂ : (plusX X R ex).table Cat.crossLabel (Z ++ [Cat.colourLetter s false]) (Cat.colourLetter s false :: Z) =
      some E₂)
    (P : Fin (plusRD X R ex).letters → Bool) (hPZ : ∀ a ∈ (Z ++ WordNode.dualWord Z).map (plusLo X R ex), P a = false)
    (hPA : P (plusLo X R ex (Cat.colourLetter s false)) = true)
    (hPA' : P (plusLo X R ex (Cat.colourLetter s true)) = true) (ns : ℕ → ℕ) :
    PlusSideLawW X R ex Cat ws qp Z P ns s := by
  have hcup : (plusX X R ex).cup Z = some (readCup (plusLo X R ex) (letterCupOf (plusLo X R ex) 𝐡𝐝) Z) := rfl
  have hcap : (plusX X R ex).cap Z = some (readCap (plusLo X R ex) (letterCapOf (plusLo X R ex) 𝐡𝐝) Z) := by
    show some (wordCapAt _ _ (fun _ => false) Z) = _
    rw [wordCapAt_noRail]
  have hZd : ∀ y ∈ WordNode.dualWord Z, y.1 ∈ (routeLetters X).oldLetters := by
    intro y hy
    simp only [WordNode.dualWord, List.mem_map, List.mem_reverse] at hy
    obtain ⟨x, hx₀, rfl⟩ := hy
    exact hZo x hx₀
  have hXD : readDropK P (crossDualXW (c'₀ := plusLo X R ex (Cat.colourLetter s true))
      (c'₁ := plusLo X R ex (Cat.colourLetter s true)) (plusRC X R ex (Cat.colourLetter s false))
      (crossLeftXW (Y := Z.map (plusLo X R ex)) (Record.Direct.castTarget (by simp) (castSource (List.map_append ..) E₂)))
      (plusRK X R ex (Cat.colourLetter s false))) =
      dropReads 𝐓 (crossDualXW (plusRC X R ex (Cat.colourLetter s false))
      (crossLeftXW (Y := Z.map (plusLo X R ex)) (Record.Direct.castTarget (by simp) (castSource (List.map_append ..) E₂)))
      (plusRK X R ex (Cat.colourLetter s false))) := by
    refine readDropK_eq_dropReads_true P _ ?_
    have hE := readLettersOf_plusTableRead X R ex s Z hZo _ hcF Cat.crossLabel hE₂
    have e1 := readLettersOf_plusRC X R ex (Cat.colourLetter s false)
    have e2 := readLettersOf_plusRK X R ex (Cat.colourLetter s false)
    intro a ha
    erw [readLettersOf_crossDualXW, readLettersOf_crossLeftXW, readLettersOf_castTarget, readLettersOf_castSource,
      e1, e2] at ha
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with (ha | ha) | ha | (ha | ha)
    · rw [ha]; exact hPA
    · rw [ha]; exact hPA'
    · rw [hE a ha]; exact hPA
    · rw [ha]; exact hPA'
    · rw [ha]; exact hPA
  have hσA : (𝐓𝐋𝐔).σ (plusLo X R ex (Cat.colourLetter s false)) = 1 :=
    plusX_σ_strand X R ex s _ (by rw [hcF]; rfl)
  have hσA' : (𝐓𝐋𝐔).σ (plusLo X R ex (Cat.colourLetter s true)) = 1 :=
    plusX_σ_strand X R ex s _ (by
      have e : (Cat.colourLetter s true).1 = (Cat.colourLetter s false).1 := by
        simp [PlusCatalogue.colourLetter]
      rw [e, hcF]; rfl)
  refine ⟨_, _, expandVars_crossRight_word Cat ws (plusX X R ex) s false hpw
      (expandVars_crossPinv_word Cat ws (plusX X R ex) s false hqp hpw hcup hE₁ hcap),
    expandVars_crossDualExpr_word Cat ws (plusX X R ex) s hpw (plusX_cup_eq X R ex _)
      (expandVars_crossLeft_word Cat ws (plusX X R ex) s false hqp hpw hE₂) (plusX_cap_eq X R ex _),
    hσA, hσA', ?_, ?_, ?_, ?_⟩
  · have e := readDropK_plusXRW X R ex P s Z _ hcF hZd Cat.crossLabel hE₁ hPZ hPA
    erw [e]
    exact length_readSlots_plusXRWd X R ex Z E₁
  · erw [hXD]
    exact readSlots_dropReads_true _
  · exact fun κ h => plusXRW_crossXFac X R ex s Z _ hcF hZd hx hx' Cat.crossLabel hE₁ P hPZ hPA κ h ns
  · intro κ
    erw [hXD]
    intro h
    exact plusXDW_crossXFac X R ex s Z hZo _ hcF Cat.crossLabel hE₂ κ h (fun k => some (ns k))

set_option maxHeartbeats 32000000 in
/-- **The typed crossings of a wrap of a rotation by a string of old letters, their colour readers replaced, carry the
numbers of the string and factor** (Lemma 14.51, `rotChi oR oL` of one port `qp` of a string `Z` of old letters): for
the expansion `chiE₀` of the crossings, the port `wP` of the wrap having the colour wires of the two sides, its readers
replaced at coordinates `Q` agreeing with the kinds by those of the letters of `P` (the colour letters of the sides
that are maps, not the letters of `Z` or their duals), with the table entries of the crossings of the colour of each
such side with `Z^∨` and with `Z`, at every right lift and at labels whose readers read the numbers `ns` of the
positions of `Z` (`crossReadsPat`), the readers of `Z` at `ns` after the port pass to the readers of `Z` at `ns`
before the rest and factor through the typed crossings; the letters of `Z` and their duals are lines. -/
theorem plusRotChiW_crossXFac (oR oL : Option (RotSide (plusDataAt X R ex))) (qp : ℕ × Bool)
    (hqp : qp.1 < Cat.n1 ws) (Z : Word) (hpw : portWordAt (Cat.plusProgram ws) qp = Z)
    (P : Fin (plusRD X R ex).letters → Bool)
    (hside : ∀ sp : RotSide (plusDataAt X R ex), (oR = some sp ∨ oL = some sp) →
      Cat.colourLetter sp.side false = colourAt X R sp.side false ∧
      P (plusLo X R ex (Cat.colourLetter sp.side false)) = true ∧
      P (plusLo X R ex (Cat.colourLetter sp.side true)) = true ∧
      (∃ E₁ : OExpr (plusRD X R ex).signature
          ((WordNode.dualWord Z ++ [Cat.colourLetter sp.side false]).map (plusLo X R ex))
          ((Cat.colourLetter sp.side false :: WordNode.dualWord Z).map (plusLo X R ex)),
        (plusX X R ex).table Cat.crossLabel (WordNode.dualWord Z ++ [Cat.colourLetter sp.side false])
          (Cat.colourLetter sp.side false :: WordNode.dualWord Z) = some E₁) ∧
      (∃ E₂ : OExpr (plusRD X R ex).signature ((Z ++ [Cat.colourLetter sp.side false]).map (plusLo X R ex))
          ((Cat.colourLetter sp.side false :: Z).map (plusLo X R ex)),
        (plusX X R ex).table Cat.crossLabel (Z ++ [Cat.colourLetter sp.side false])
          (Cat.colourLetter sp.side false :: Z) = some E₂))
    (hZo : ∀ y ∈ Z, y.1 ∈ (routeLetters X).oldLetters)
    (hx : ∀ y ∈ Z, ∀ l, (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l (plusLo X R ex y)))
    (hx' : ∀ y ∈ Z, ∀ l, (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l (plusLo X R ex (dualLetter y))))
    (hPZ : ∀ a ∈ (Z ++ WordNode.dualWord Z).map (plusLo X R ex), P a = false)
    {wP u : List (Fin (plusRD X R ex).letters)}
    (hwP : wP.length = (rotSideColours Cat oR).length + (rotSideColours Cat oL).length)
    (chiE₀ : OExpr (plusRD X R ex).signature (wP ++ Z.map (plusLo X R ex)) (Z.map (plusLo X R ex) ++ u))
    (hχ : ∃ pχ, CExpr.expandVars (plusX X R ex) (Cat.plusProgram ws) (flatten Cat ws (rotChi Cat ws oR oL qp)) =
      some (⟨_, _, chiE₀⟩, pχ))
    (Q : ℕ → Bool) (hK : KindDrops Q P chiE₀) (κ : Equiv.Perm (ClassVariant D DL DR C))
    (h : Expr.Untwisted (𝐓𝐋𝐔).σ (dropReads Q chiE₀)) (ns : ℕ → ℕ) :
    ∀ ℓ, (𝐓𝐃).ConsistentNode (𝐥𝐰) (LiftedLetters.typedImage 𝐈 κ _ h) ℓ →
      LayerReads (crossReadsPat Z.length ns) (LiftedLetters.typedImage 𝐈 κ _ h) ℓ →
      CrossXFac (𝐥𝐰) (colPos wP.length (fun k => some (ns k))) (strPos Z.length (fun k => some (ns k)))
        (LiftedLetters.typedImage 𝐈 κ _ h) ℓ :=
  plusRotChiW_crossXFac_of X R ex Cat ws oR oL qp Z P ns (fun sp hsp => by
      obtain ⟨hcF, hPA, hPA', ⟨E₁, hE₁⟩, ⟨E₂, hE₂⟩⟩ := hside sp hsp
      exact plusSideLawW_of X R ex Cat ws sp.side qp hqp Z hpw hcF hZo hx hx' hE₁ hE₂ P hPZ hPA hPA' ns)
    hwP chiE₀ hχ Q hK κ h

end SymPlGH.Paper.Section14Record
