module

public import SymPlGH.Paper.Section14PlusCrossWrapChiRight
public import SymPlGH.Paper.Section14PlusWrapCrossGateChi

/-!
# The typed crossings of a string crossing the branch at `D⁺` carry its numbers and factor (Lemma 14.51)

A string `Z` of old letters crossing the branch of a subtree (`chiTerm` of one port `q` whose string is `Z`) has the
crossings `chiGXW XR XD`: the loop, then the branch, pass `Z` from its left (`XR`, the bent crossing of `Z`), then the
dual colour (`XD`). At `D⁺`, with the readers replaced at coordinates agreeing with the kinds (`KindDrops`) by those of
the colour letters, at every right lift and at labels whose readers read the numbers `ns` of the positions of `Z`
(`crossReadsPat`), the typed crossings carry the readers of `Z` at `ns` from their input (after the port) to their
output (before the rest) and these readers factor through them (`plusChiTermW_crossXFac`).

* `sigma_readDropK`, `readDropK_chiGXW`, `length_readSlots_plusXRWd`: the readers of the pieces;
* `plusChiTermW_crossXFac`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.StepsDiscs
open SymPlGH.Paper.Section14Composite

section Drop

variable {n : ℕ} {S : CouponSignature n}

/-- An expression with its source and target cast is heterogeneously equal to the expression. -/
theorem heq_castTS {u u' v v' : List (Fin n)} (h₁ : u = u') (h₂ : v = v') (e : OExpr S u v) :
    HEq (Record.Direct.castTarget h₂ (castSource h₁ e)) e := by
  subst h₁ h₂
  rfl

/-- Casting the target keeps the reader slots. -/
theorem readSlots_castTarget' {u v v' : List (Fin n)} (h : v = v') (e : Expr S u v) :
    readSlots (Record.Direct.castTarget h e) = readSlots e := by
  subst h
  rfl

/-- The readers of the dual colour passing a whole string. -/
theorem readLettersOf_crossDualXW {Y : List (Fin n)} {c c₁ c'₀ c'₁ : Fin n} (cA : OExpr S [] [c₁, c'₁])
    (L : OExpr S ([] ++ (Y ++ [c₁])) ([c] ++ Y)) (kA : OExpr S [c'₀, c] []) :
    readLettersOf (crossDualXW cA L kA) = readLettersOf cA ++ (readLettersOf L ++ readLettersOf kA) := by
  simp [crossDualXW, readLettersOf, readLettersOf_castSource]

/-- The readers of the colour passing a whole string from its right. -/
theorem readLettersOf_crossLeftXW {Y : List (Fin n)} {c c₁ : Fin n} (E : OExpr S (Y ++ [c]) ([c₁] ++ Y)) :
    readLettersOf (crossLeftXW E) = readLettersOf E := by
  simp [crossLeftXW, readLettersOf, readLettersOf_castSource]

/-- Expressions equal with their words have their readers replaced alike. -/
theorem sigma_readDropK (P : Fin n → Bool) {u v u' v' : List (Fin n)} {e : Expr S u v} {e' : Expr S u' v'}
    (h : (⟨u, v, e⟩ : Σ u v, OExpr S u v) = ⟨u', v', e'⟩) :
    (⟨u, v, readDropK P e⟩ : Σ u v, OExpr S u v) = ⟨u', v', readDropK P e'⟩ := by
  cases h
  rfl

/-- The crossings of a whole string crossing the branch have their readers replaced piece by piece. -/
theorem readDropK_chiGXW (P : Fin n → Bool) {Y : List (Fin n)} {c₀ c₁ c'₀ c'₁ : Fin n}
    (XR : OExpr S (([] ++ ([c₀] ++ Y)) ++ []) (Y ++ [c₁])) (XD : OExpr S ([c'₀] ++ (Y ++ [])) ([] ++ (Y ++ [c'₁])))
    (h₁ : [c'₀] ++ ((([] ++ ([c₀] ++ Y)) ++ []) ++ [c₁]) = ([c'₀] ++ [c₀]) ++ (Y ++ [c₁]))
    (h₂ : ([c'₀] ++ (Y ++ [])) ++ ([c₁] ++ [c₁]) = [c'₀] ++ ((Y ++ [c₁]) ++ [c₁])) :
    readDropK P (chiGXW XR XD h₁ h₂) = chiGXW (readDropK P XR) (readDropK P XD) h₁ h₂ := by
  unfold chiGXW
  show Expr.comp (readDropK P (Expr.tensor (Expr.tensor (Expr.id [c'₀]) (Expr.id [c₀])) XR))
    (readDropK P (castSource _ _)) = _
  rw [readDropK_castSource]
  show _ = Expr.comp _ (castSource _ (Expr.comp _ (castSource _ _)))
  congr 2
  show Expr.comp (readDropK P (Expr.tensor (Expr.id [c'₀]) (Expr.tensor XR (Expr.id [c₁]))))
    (readDropK P (castSource _ _)) = _
  rw [readDropK_castSource]
  rfl

end Drop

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

set_option maxHeartbeats 4000000 in
/-- **The typed dual colour passing a string of old letters, its readers replaced, carries the numbers of the string
and factors** (Lemma 14.51): at every right lift, at every consistent label, for every slots `p` of the string. -/
theorem plusXDW_crossXFac (s : Bool) (Z : Word) (hZ : ∀ y ∈ Z, y.1 ∈ (routeLetters X).oldLetters) (A : Letter)
    (hA : A = colourAt X R s false) (l : ℕ)
    {E₂ : OExpr (plusRD X R ex).signature ((Z ++ [A]).map (plusLo X R ex)) ((A :: Z).map (plusLo X R ex))}
    (hE₂ : (plusX X R ex).table l (Z ++ [A]) (A :: Z) = some E₂) (κ : Equiv.Perm (ClassVariant D DL DR C))
    (h : Expr.Untwisted (𝐓𝐋𝐔).σ (dropReads 𝐓 (crossDualXW (plusRC X R ex A)
      (crossLeftXW (Y := Z.map (plusLo X R ex)) (Record.Direct.castTarget (by simp) (castSource (List.map_append ..) E₂)))
      (plusRK X R ex A)))) (p : ℕ → Option ℕ) :
    ∀ ℓ, (𝐓𝐃).ConsistentNode (𝐥𝐰) (LiftedLetters.typedImage 𝐈 κ _ h) ℓ →
      CrossXFac (𝐥𝐰) (colPos 1 p) (strPos Z.length p) (LiftedLetters.typedImage 𝐈 κ _ h) ℓ := by
  subst hA
  obtain ⟨hsq, hW⟩ := plusCrossDualXW_table_laws X R ex s Z hZ l hE₂
    (E := Record.Direct.castTarget (by simp) (castSource (List.map_append ..) E₂))
    (heq_castTS _ _ _) 𝐓 (fun _ _ => rfl) κ h
  intro ℓ hc
  refine crossXFac_of_square ?_ (hW ℓ hc)
  have e1 := hsq p ℓ hc
  rw [List.length_map] at e1
  have hl : ((𝐓𝐋𝐔).word (Z.map (plusLo X R ex))
      (leftLift (𝐓𝐋𝐔).σ (Z.map (plusLo X R ex)) κ)).length = Z.length := by
    rw [LiftedLetters.length_word, List.length_map]
  rw [(𝐓𝐃).selAtO_congr (𝐥𝐰) _ (colPos 1 p) (appPos 1 (fun _ => none) (appPos Z.length p fun _ => none))
      (fun k hk => by
        rw [LiftedLetters.length_word] at hk
        simp only [List.length_append, List.length_map, List.length_singleton, List.length_nil] at hk
        unfold colPos appPos
        split_ifs <;> first | rfl | omega),
    (𝐓𝐃).selAtO_congr (𝐥𝐰) _ (strPos Z.length p) (appPos Z.length p (fun _ => none)) (fun k _ => rfl)]
  exact e1

/-- The readers of the colour passing a string from its left, its colour readers replaced: those of the read cup and
the read cap of the string. -/
theorem length_readSlots_plusXRWd (Z : Word) {A : Letter}
    (E : OExpr (plusRD X R ex).signature ((WordNode.dualWord Z ++ [A]).map (plusLo X R ex))
      ((A :: WordNode.dualWord Z).map (plusLo X R ex))) :
    (readSlots (crossRightXW (crossPinvXW (Y := Z.map (plusLo X R ex)) (Yd := (WordNode.dualWord Z).map (plusLo X R ex))
      (c := plusLo X R ex A) (c₁ := plusLo X R ex A)
      (Record.Direct.castTarget (List.map_append ..) (readCup (plusLo X R ex) (letterCupOf (plusLo X R ex) 𝐡𝐝) Z))
      (Record.Direct.castTarget (by simp) (castSource (List.map_append ..) (dropReads 𝐓 E)))
      (castSource (List.map_append ..) (readCap (plusLo X R ex) (letterCapOf (plusLo X R ex) 𝐡𝐝) Z))))).length =
      4 * Z.length := by
  have r1 : (readSlots (readCup (plusLo X R ex) (letterCupOf (plusLo X R ex) 𝐡𝐝) Z)).length = 2 * Z.length := by
    rw [show readSlots (readCup (plusLo X R ex) (letterCupOf (plusLo X R ex) 𝐡𝐝) Z) = _ from
      Section14Composite.readSlots_readCup_lc _ _ Z]
    simp
  have r2 : (readSlots (readCap (plusLo X R ex) (letterCapOf (plusLo X R ex) 𝐡𝐝) Z)).length = 2 * Z.length := by
    rw [show readSlots (readCap (plusLo X R ex) (letterCapOf (plusLo X R ex) 𝐡𝐝) Z) = _ from
      Section14Composite.readSlots_readCap_lc _ _ Z]
    simp
  simp only [crossRightXW, crossPinvXW, readSlots, readSlots_castSource, readSlots_castTarget, readSlots_castTarget',
    List.length_append, List.length_map, List.length_nil, readSlots_dropReads_true, r1, r2]
  omega

variable (Cat : PlusCatalogue (plusDataAt X R ex)) (ws : WordProgram)

set_option maxHeartbeats 32000000 in
/-- **The typed crossings of a string crossing the branch, their colour readers replaced, carry the numbers of the
string and factor** (Lemma 14.51, `chiTerm` of one port `q` of a string `Z` of old letters): for the expansion `chiE₀`
of the crossings, its readers replaced at coordinates `Q` agreeing with the kinds by those of the letters of `P` (the
colour letters, not the letters of `Z` or their duals), at every right lift and at labels whose readers read the numbers
`ns` of the positions of `Z` (`crossReadsPat`), the readers of `Z` at `ns` after the port pass to the readers of `Z` at
`ns` before the rest and factor through the typed crossings; the letters of `Z` and their duals are lines. -/
theorem plusChiTermW_crossXFac (s : Bool) (qp : ℕ × Bool) (hqp : qp.1 < Cat.n1 ws) (Z : Word)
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
    (hPA' : P (plusLo X R ex (Cat.colourLetter s true)) = true)
    {wP u : List (Fin (plusRD X R ex).letters)}
    (chiE₀ : OExpr (plusRD X R ex).signature (wP ++ Z.map (plusLo X R ex)) (Z.map (plusLo X R ex) ++ u))
    (hχ : ∃ pχ, CExpr.expandVars (plusX X R ex) (Cat.plusProgram ws) (flatten Cat ws (chiTerm Cat ws s [qp])) =
      some (⟨_, _, chiE₀⟩, pχ))
    (Q : ℕ → Bool) (hK : KindDrops Q P chiE₀) (κ : Equiv.Perm (ClassVariant D DL DR C))
    (h : Expr.Untwisted (𝐓𝐋𝐔).σ (dropReads Q chiE₀)) (ns : ℕ → ℕ) :
    ∀ ℓ, (𝐓𝐃).ConsistentNode (𝐥𝐰) (LiftedLetters.typedImage 𝐈 κ _ h) ℓ →
      LayerReads (crossReadsPat Z.length ns) (LiftedLetters.typedImage 𝐈 κ _ h) ℓ →
      CrossXFac (𝐥𝐰) (colPos wP.length (fun k => some (ns k))) (strPos Z.length (fun k => some (ns k)))
        (LiftedLetters.typedImage 𝐈 κ _ h) ℓ := by
  -- the expansion
  have hcup : (plusX X R ex).cup Z = some (readCup (plusLo X R ex) (letterCupOf (plusLo X R ex) 𝐡𝐝) Z) := rfl
  have hcap : (plusX X R ex).cap Z = some (readCap (plusLo X R ex) (letterCapOf (plusLo X R ex) 𝐡𝐝) Z) := by
    show some (wordCapAt _ _ (fun _ => false) Z) = _
    rw [wordCapAt_noRail]
  have hexp := expandVars_chiTerm_word Cat ws (plusX X R ex) s
    (expandVars_crossRight_word Cat ws (plusX X R ex) s false hpw
      (expandVars_crossPinv_word Cat ws (plusX X R ex) s false hqp hpw hcup hE₁ hcap))
    (expandVars_crossDualExpr_word Cat ws (plusX X R ex) s hpw (plusX_cup_eq X R ex _)
      (expandVars_crossLeft_word Cat ws (plusX X R ex) s false hqp hpw hE₂) (plusX_cap_eq X R ex _))
  obtain ⟨pχ, hχ'⟩ := hχ
  have he0 := hχ'.symm.trans hexp
  have hs1 := sigma_readDropK P (Prod.mk.inj (Option.some.inj he0)).1
  erw [readDropK_chiGXW] at hs1
  -- the readers of the dual colour are all replaced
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
  erw [hXD] at hs1
  have hs1' : (⟨_, _, readDropK P chiE₀⟩ : Σ u v, OExpr (plusRD X R ex).signature u v) =
      ⟨_, _, chiGXW (c'₀ := plusLo X R ex (Cat.colourLetter s true)) (c'₁ := plusLo X R ex (Cat.colourLetter s true))
        (readDropK P (plusXRW X R ex (Cat.colourLetter s false) Z E₁))
        (dropReads 𝐓 (crossDualXW (plusRC X R ex (Cat.colourLetter s false))
          (crossLeftXW (Y := Z.map (plusLo X R ex))
            (Record.Direct.castTarget (by simp) (castSource (List.map_append ..) E₂)))
          (plusRK X R ex (Cat.colourLetter s false)))) (by simp) (by simp)⟩ := hs1
  have hdr : dropReads Q chiE₀ = readDropK P chiE₀ := dropReads_eq_readDropK Q P chiE₀ hK
  revert h
  rw [hdr]
  intro h
  have hσA : (𝐓𝐋𝐔).σ (plusLo X R ex (Cat.colourLetter s false)) = 1 :=
    plusX_σ_strand X R ex s _ (by rw [hcF]; rfl)
  have hσA' : (𝐓𝐋𝐔).σ (plusLo X R ex (Cat.colourLetter s true)) = 1 :=
    plusX_σ_strand X R ex s _ (by
      have e : (Cat.colourLetter s true).1 = (Cat.colourLetter s false).1 := by
        simp [PlusCatalogue.colourLetter]
      rw [e, hcF]; rfl)
  refine transfer_sigma (fun u v e => ∀ (h : Expr.Untwisted (𝐓𝐋𝐔).σ e) ℓ,
      (𝐓𝐃).ConsistentNode (𝐥𝐰) (LiftedLetters.typedImage 𝐈 κ e h) ℓ →
      LayerReads (crossReadsPat Z.length ns) (LiftedLetters.typedImage 𝐈 κ e h) ℓ →
      ∀ k, u.length = k + Z.length →
      CrossXFac (𝐥𝐰) (colPos k (fun k => some (ns k))) (strPos Z.length (fun k => some (ns k)))
        (LiftedLetters.typedImage 𝐈 κ e h) ℓ) hs1'.symm ?_ h |> fun H ℓ hc hr => H ℓ hc hr wP.length (by simp)
  intro h' ℓ hc hr k hk
  have hk3 : k = 3 := by
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map] at hk
    omega
  subst hk3
  have hR : Expr.Untwisted (𝐓𝐋𝐔).σ _ := h'.1.2
  have hD : Expr.Untwisted (𝐓𝐋𝐔).σ _ := ((untwisted_castSource _ _).mp ((untwisted_castSource _ _).mp h'.2).2).1
  obtain ⟨XRS, XDS, h1', h2', hRS, hDS, hchi⟩ := sigma_typedImage_chiGXW 𝐈 _ _ _ _ κ hσA hσA hσA' hσA' hR hD
  have hlY : ((𝐓𝐋𝐔).word (Z.map (plusLo X R ex)) (leftLift (𝐓𝐋𝐔).σ (Z.map (plusLo X R ex)) κ)).length =
      Z.length := by rw [LiftedLetters.length_word, List.length_map]
  have hRlaw := transfer_sigma (fun u v e => ∀ ℓ, (𝐓𝐃).ConsistentNode (𝐥𝐰) e ℓ →
      LayerReads (crossReadsPat Z.length ns) e ℓ →
      CrossXFac (𝐥𝐰) (colPos 1 (fun k => some (ns k))) (strPos Z.length (fun k => some (ns k))) e ℓ) hRS.symm
    (plusXRW_crossXFac X R ex s Z _ hcF hZd hx hx' Cat.crossLabel hE₁ P hPZ hPA κ hR ns)
  have hDlaw := transfer_sigma (fun u v e => ∀ ℓ, (𝐓𝐃).ConsistentNode (𝐥𝐰) e ℓ →
      CrossXFac (𝐥𝐰) (colPos 1 (fun k => some (ns k))) (strPos Z.length (fun k => some (ns k))) e ℓ) hDS.symm
    (plusXDW_crossXFac X R ex s Z hZo _ hcF Cat.crossLabel hE₂ κ hD (fun k => some (ns k)))
  have hRs : (readSlots XRS).length = 4 * Z.length := by
    refine transfer_sigma (fun _ _ e => (readSlots e).length = 4 * Z.length) hRS.symm ?_
    show (readSlots (LiftedLetters.typedImage 𝐈 κ _ hR)).length = _
    refine (congrArg List.length (readSlots_typedImage (I := 𝐈) _ _ _)).trans ?_
    have e := readDropK_plusXRW X R ex P s Z _ hcF hZd Cat.crossLabel hE₁ hPZ hPA
    erw [e]
    exact length_readSlots_plusXRWd X R ex Z E₁
  refine transfer_sigma (fun u v e => ∀ ℓ, (𝐓𝐃).ConsistentNode (𝐥𝐰) e ℓ →
      LayerReads (crossReadsPat Z.length ns) e ℓ →
      CrossXFac (𝐥𝐰) (colPos 3 (fun k => some (ns k))) (strPos Z.length (fun k => some (ns k))) e ℓ) hchi.symm
    (fun ℓ hc hr => ?_) ℓ hc hr
  have := crossXFac_chiGXW_reads h1' h2' Z.length ns hRs
    (fun ℓR hcR hrR => by simp only [LiftedLetters.length_word, List.length_map]; exact hRlaw ℓR hcR hrR)
    (fun ℓD hcD => by simp only [LiftedLetters.length_word, List.length_map]; exact hDlaw ℓD hcD) ℓ hc hr
  simp only [LiftedLetters.length_word, List.length_map] at this
  exact this

local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a

set_option maxHeartbeats 16000000 in
/-- **The law of the typed crossings of a string crossing the branch** (Lemma 14.51, `PlusGateChi` at `chiTerm` of one
port `q` whose string `x :: X'` consists of old letters): for the expansion `chiE₀` of the crossings, its readers
replaced at coordinates `Q` agreeing with the kinds by those of the colour letters, when the labels of the crossings
in the gate labels `μP` read the numbers `ns` of the positions of the string (`CrossLayerReads`), the typed crossings
carry the slots `some ∘ ns` of the string to `some ∘ ns` and factor. -/
theorem plusGateChi_chiTerm (ρ : Equiv.Perm (ClassVariant D DL DR C)) (s : Bool) (qp : ℕ × Bool)
    (hqp : qp.1 < Cat.n1 ws) (x : Letter) (X' : List Letter)
    (hpw : portWordAt (Cat.plusProgram ws) qp = x :: X') (hcF : Cat.colourLetter s false = colourAt X R s false)
    (hZo : ∀ y ∈ x :: X', y.1 ∈ (routeLetters X).oldLetters)
    (hx : ∀ y ∈ x :: X', ∀ l, (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l (plusLo X R ex y)))
    (hx' : ∀ y ∈ x :: X', ∀ l, (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l (plusLo X R ex (dualLetter y))))
    {E₁ : OExpr (plusRD X R ex).signature
      ((WordNode.dualWord (x :: X') ++ [Cat.colourLetter s false]).map (plusLo X R ex))
      ((Cat.colourLetter s false :: WordNode.dualWord (x :: X')).map (plusLo X R ex))}
    (hE₁ : (plusX X R ex).table Cat.crossLabel (WordNode.dualWord (x :: X') ++ [Cat.colourLetter s false])
      (Cat.colourLetter s false :: WordNode.dualWord (x :: X')) = some E₁)
    {E₂ : OExpr (plusRD X R ex).signature (((x :: X') ++ [Cat.colourLetter s false]).map (plusLo X R ex))
      ((Cat.colourLetter s false :: (x :: X')).map (plusLo X R ex))}
    (hE₂ : (plusX X R ex).table Cat.crossLabel ((x :: X') ++ [Cat.colourLetter s false])
      (Cat.colourLetter s false :: (x :: X')) = some E₂)
    (P : Fin (plusRD X R ex).letters → Bool)
    (hPZ : ∀ a ∈ ((x :: X') ++ WordNode.dualWord (x :: X')).map (plusLo X R ex), P a = false)
    (hPA : P (plusLo X R ex (Cat.colourLetter s false)) = true)
    (hPA' : P (plusLo X R ex (Cat.colourLetter s true)) = true)
    {wP u Cw : List (Fin (plusRD X R ex).letters)} (eP : OExpr (plusRD X R ex).signature wP wP)
    (cupE : OExpr (plusRD X R ex).signature [] Cw)
    (chiE₀ : OExpr (plusRD X R ex).signature (wP ++ bandLeftW (plusLo X R ex) (x :: X'))
      (bandLeftW (plusLo X R ex) (x :: X') ++ u))
    (hχ : ∃ pχ, CExpr.expandVars (plusX X R ex) (Cat.plusProgram ws) (flatten Cat ws (chiTerm Cat ws s [qp])) =
      some (⟨_, _, chiE₀⟩, pχ))
    (Q : ℕ → Bool) (hK : KindDrops Q P chiE₀)
    (h₁ : (wP ++ bandLeftW (plusLo X R ex) (x :: X')) ++
      bandRightW (fun y => plusLo X R ex (dualLetter y)) (x :: X') = wP ++ Cw)
    (hQ : (bandLeftW (plusLo X R ex) (x :: X') ++ u) ++ bandRightW (fun y => plusLo X R ex (dualLetter y)) (x :: X') =
      [plusLo X R ex x] ++ ((bandLeftW (plusLo X R ex) X' ++
        (u ++ bandRightW (fun y => plusLo X R ex (dualLetter y)) X')) ++ [plusLo X R ex (dualLetter x)]))
    (hchi : Expr.Untwisted (𝐓𝐋𝐔).σ (dropReads Q chiE₀)) (ns : ℕ → ℕ)
    (μP : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝)
        (bandCastOut hQ (wrapYGate eP cupE (idsE (bandRightW (fun y => plusLo X R ex (dualLetter y)) (x :: X')))
          (dropReads Q chiE₀) h₁)))
    (hreads : CrossLayerReads (x :: X').length ns (dropReads Q chiE₀)
      (castSourceLabInv h₁ _ (bandCastOutLabInv (𝐫𝐝) hQ _ μP).2.2).2.1) :
    PlusGateChi X R ex ρ x X' eP cupE (dropReads Q chiE₀) h₁ hQ hchi (fun k => some (ns k)) (fun k => some (ns k))
      μP :=
  plusGateChi_of_law X R ex ρ x X' eP cupE (dropReads Q chiE₀) h₁ hQ hchi ns
    (plusChiTermW_crossXFac X R ex Cat ws s qp hqp (x :: X') hpw hcF hZo hx hx' hE₁ hE₂ P hPZ hPA hPA' chiE₀ hχ Q hK
      _ hchi ns) μP hreads

end SymPlGH.Paper.Section14Record
