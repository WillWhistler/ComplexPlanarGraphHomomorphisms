module

public import SymPlGH.Paper.Section14PlusKeyGateMapCross
public import SymPlGH.Paper.Section14PlusKeyGateMapCup
public import SymPlGH.Paper.Section14PlusKeyGateChiEval
public import SymPlGH.Paper.Section14PlusKeyGatePinvEval
public import SymPlGH.Paper.Section14PlusKeyGateDualEval
public import SymPlGH.Paper.Section14PlusGateSlots
public import SymPlGH.Paper.Section14PlusWrapCrossNilChi

/-!
# The crossings of a crossing wrap read with mirrors, their colour readers replaced (Lemma 14.36, Lemma 14.51)

At a crossing wrap of `D⁺` by a port whose string `Z` has several letters, the crossings `χ` expand to the crossings
of the colour wires with the whole string (`expandVars_chiTerm_word`, `expandVars_rotChi_of`). Replacing the readers
of the colour letters (the colour turns of Lemma 14.36) and reading the result in the datum with mirrors acts part by
part: the read cup and the read cap of `Z` are kept, with the cups and caps of the letters read with mirrors; the read
cup and the read cap of the colour become its genuine cup and cap beside identities; the table entries of the
crossings of the colour with `Z^∨` and with `Z` are replaced and read with mirrors in place.

* `mapSig_readDropK_chiGXW_word`, `mapSig_readDropK_sideChiGXW_word`, `mapSig_readDropK_rotShape`: the replacement and
  the change of signature at the crossings of a whole string;
* `eval_of_idOnly`, `eval_rotShape`: an expression of identities evaluates to the identity, and the crossings of a
  wrap of a rotation to the two rows of the crossing grid;
* `plusCross_chiTerm_mirrorDrop`: **the crossings of a string crossing the branch, their colour readers replaced and
  read with mirrors**;
* `plusCross_sideChi_mirrorDrop`, `plusCross_rotChi_mirrorDrop`: **the same at the wraps of a rotation**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsDiscs

section Generic

variable {n : ℕ} {S S' : CouponSignature n} (f : Fin S.coupons → Fin S'.coupons)
  (hin : ∀ k, S'.input (f k) = S.input k) (hout : ∀ k, S'.output (f k) = S.output k) (P : Fin n → Bool)

/-- The replacement by kind and the change of signature commute with a cast of the source. -/
theorem mapSig_readDropK_castSource {u u' v : List (Fin n)} (h : u = u') (e : Expr S u v) :
    Expr.mapSig f hin hout (readDropK P (castSource h e)) = castSource h (Expr.mapSig f hin hout (readDropK P e)) := by
  subst h
  rfl

/-- The replacement by kind and the change of signature commute with a cast of the target. -/
theorem mapSig_readDropK_castTarget {u v v' : List (Fin n)} (h : v = v') (e : Expr S u v) :
    Expr.mapSig f hin hout (readDropK P (SymPlGH.Record.Direct.castTarget h e)) =
      SymPlGH.Record.Direct.castTarget h (Expr.mapSig f hin hout (readDropK P e)) := by
  subst h
  rfl

/-- **The crossings of a whole string crossing the branch, their readers replaced and their signature changed**:
the same crossings of the parts, the bent crossing of the colour and the dual colour bent along its cup and cap. -/
theorem mapSig_readDropK_chiGXW_word {Y Yd : List (Fin n)} {c₀ c₁ cm cc c'₀ c'₁ : Fin n}
    (rc : OExpr S [] (Y ++ Yd)) (E₁ : OExpr S (Yd ++ [c₀]) ([c₁] ++ Yd)) (rk : OExpr S (Yd ++ Y) [])
    (cA : OExpr S [] [cm, c'₁]) (E₂ : OExpr S (Y ++ [cm]) ([cc] ++ Y)) (kA : OExpr S [c'₀, cc] [])
    (h₁ : [c'₀] ++ ((([] ++ ([c₀] ++ Y)) ++ []) ++ [c₁]) = ([c'₀] ++ [c₀]) ++ (Y ++ [c₁]))
    (h₂ : ([c'₀] ++ (Y ++ [])) ++ ([c₁] ++ [c₁]) = [c'₀] ++ ((Y ++ [c₁]) ++ [c₁])) :
    Expr.mapSig f hin hout (readDropK P
      (chiGXW (crossRightXW (crossPinvXW rc E₁ rk)) (crossDualXW cA (crossLeftXW E₂) kA) h₁ h₂)) =
      chiGXW (crossRightXW (crossPinvXW (Expr.mapSig f hin hout (readDropK P rc))
          (Expr.mapSig f hin hout (readDropK P E₁)) (Expr.mapSig f hin hout (readDropK P rk))))
        (crossDualXW (Expr.mapSig f hin hout (readDropK P cA))
          (crossLeftXW (Expr.mapSig f hin hout (readDropK P E₂))) (Expr.mapSig f hin hout (readDropK P kA))) h₁ h₂ := by
  rw [readDropK_chiGXW, mapSig_chiGXW, readDropK_crossRightXW, mapSig_crossRightXW, readDropK_crossPinvXW,
    mapSig_crossPinvXW, mapSig_readDropK_crossDualXW, readDropK_crossLeftXW, mapSig_crossLeftXW]

/-- **The crossings of the colour wires of one side with a whole string, their readers replaced and their signature
changed.** -/
theorem mapSig_readDropK_sideChiGXW_word {Y Yd : List (Fin n)} {c₀ c₁ cm cc c'₀ c'₁ : Fin n}
    (rc : OExpr S [] (Y ++ Yd)) (E₁ : OExpr S (Yd ++ [c₀]) ([c₁] ++ Yd)) (rk : OExpr S (Yd ++ Y) [])
    (cA : OExpr S [] [cm, c'₁]) (E₂ : OExpr S (Y ++ [cm]) ([cc] ++ Y)) (kA : OExpr S [c'₀, cc] [])
    (h : ([c'₀] ++ (Y ++ [])) ++ [c₁] = [c'₀] ++ (Y ++ [c₁])) :
    Expr.mapSig f hin hout (readDropK P
      (sideChiGXW (crossRightXW (crossPinvXW rc E₁ rk)) (crossDualXW cA (crossLeftXW E₂) kA) h)) =
      sideChiGXW (crossRightXW (crossPinvXW (Expr.mapSig f hin hout (readDropK P rc))
          (Expr.mapSig f hin hout (readDropK P E₁)) (Expr.mapSig f hin hout (readDropK P rk))))
        (crossDualXW (Expr.mapSig f hin hout (readDropK P cA))
          (crossLeftXW (Expr.mapSig f hin hout (readDropK P E₂))) (Expr.mapSig f hin hout (readDropK P kA))) h := by
  rw [readDropK_sideChiGXW, mapSig_sideChiGXW, readDropK_crossRightXW, mapSig_crossRightXW, readDropK_crossPinvXW,
    mapSig_crossPinvXW, mapSig_readDropK_crossDualXW, readDropK_crossLeftXW, mapSig_crossLeftXW]

/-- **The crossings of a wrap of a rotation, their readers replaced and their signature changed**, part by part. -/
theorem mapSig_readDropK_rotShape {wR wL uL vL uR vR : List (Fin n)} (eIR : Expr S wR wR) (eL : Expr S uL vL)
    (eR : Expr S uR vR) (eIL : Expr S wL wL) (h : uR ++ wL = wR ++ vL) :
    Expr.mapSig f hin hout (readDropK P (Expr.comp (Expr.tensor eIR eL) (castSource h (Expr.tensor eR eIL)))) =
      Expr.comp (Expr.tensor (Expr.mapSig f hin hout (readDropK P eIR)) (Expr.mapSig f hin hout (readDropK P eL)))
        (castSource h (Expr.tensor (Expr.mapSig f hin hout (readDropK P eR))
          (Expr.mapSig f hin hout (readDropK P eIL)))) := by
  show Expr.comp _ (Expr.mapSig f hin hout (readDropK P (castSource h _))) = _
  rw [mapSig_readDropK_castSource]
  rfl

/-- The replacement by kind and the change of signature keep an expression of identities. -/
theorem idOnly_mapSig_readDropK : ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.IdOnly e →
    Expr.IdOnly (Expr.mapSig f hin hout (readDropK P e))
  | _, _, .coupon _, h => h.elim
  | _, _, .id _, _ => trivial
  | _, _, .read _, h => h.elim
  | _, _, .comp a b, h => ⟨idOnly_mapSig_readDropK a h.1, idOnly_mapSig_readDropK b h.2⟩
  | _, _, .tensor a b, h => ⟨idOnly_mapSig_readDropK a h.1, idOnly_mapSig_readDropK b h.2⟩

/-- The expansion of the identity of a port is an expression of identities. -/
theorem idOnly_of_expandVars_identity {S₀ : CouponSignature n} (Xe : CompressedExpansion S₀) (ws : WordProgram)
    (p : ℕ × Bool) {E : Σ u v, OExpr S₀ u v} {qs : List ℕ}
    (h : CExpr.expandVars Xe ws (.identity p) = some (E, qs)) : Expr.IdOnly E.2.2 := by
  simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  trivial

/-- **The expansions of the identities of ports are expressions of identities.** -/
theorem idOnly_of_expandVars_idPorts {P₀ : PlusData} (Cat : PlusCatalogue P₀) (ws : WordProgram)
    (Xe : CompressedExpansion P₀.R.signature) :
    ∀ (ps : List (ℕ × Bool)) {E : Σ u v, OExpr P₀.R.signature u v} {qs : List ℕ},
      CExpr.expandVars Xe (Cat.plusProgram ws) (Cat.idPorts ws ps) = some (E, qs) → Expr.IdOnly E.2.2
  | [], _, _, h => idOnly_of_expandVars_identity Xe _ _ h
  | [_], _, _, h => idOnly_of_expandVars_identity Xe _ _ h
  | p :: p' :: ps, _, _, h => by
      obtain ⟨u, v, u', v', e, e', pf, pg, h₁, h₂, rfl, -⟩ := expandVars_tensor_inv
        (show CExpr.expandVars Xe (Cat.plusProgram ws) (.tensor (.identity p) (Cat.idPorts ws (p' :: ps))) = _ from h)
      exact ⟨idOnly_of_expandVars_identity Xe _ p h₁, idOnly_of_expandVars_idPorts Cat ws Xe (p' :: ps) h₂⟩

/-- The replacement by kind and the change of signature are carried along an equality of expressions up to their
words. -/
theorem sigma_mapSig_readDropK {u v u' v' : List (Fin n)} {e : Expr S u v} {e' : Expr S u' v'}
    (h : (⟨u, v, e⟩ : Σ a b, Expr S a b) = ⟨u', v', e'⟩) :
    (⟨u, v, Expr.mapSig f hin hout (readDropK P e)⟩ : Σ a b, Expr S' a b) =
      ⟨u', v', Expr.mapSig f hin hout (readDropK P e')⟩ := by
  cases h
  rfl

/-- The first regrouping of the words of the crossings of a string crossing the branch. -/
theorem chiGXW_words₁ (Y : List (Fin n)) (c₀ c₁ c'₀ : Fin n) :
    [c'₀] ++ ((([] ++ ([c₀] ++ Y)) ++ []) ++ [c₁]) = ([c'₀] ++ [c₀]) ++ (Y ++ [c₁]) := by simp

/-- The second regrouping of the words of the crossings of a string crossing the branch. -/
theorem chiGXW_words₂ (Y : List (Fin n)) (c₁ c'₀ : Fin n) :
    ([c'₀] ++ (Y ++ [])) ++ ([c₁] ++ [c₁]) = [c'₀] ++ ((Y ++ [c₁]) ++ [c₁]) := by simp

/-- The regrouping of the words of the crossings of the colour wires of one side with a string. -/
theorem sideChiGXW_words (Y : List (Fin n)) (c₁ c'₀ : Fin n) :
    ([c'₀] ++ (Y ++ [])) ++ [c₁] = [c'₀] ++ (Y ++ [c₁]) := by simp

end Generic


section Plus

open SymPlGH.Paper.Section14Composite
open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections
  SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (wsr : WordProgram)

set_option quotPrecheck false
set_option hygiene false

local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
local notation "𝐖" => (concreteCat X).plusProgram wsr
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐏𝐜" => plusColF X
local notation "𝐡𝐝" => (plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
  (conj := starRingEnd (routeLetters X).K.K)
local notation "𝐀" => (concreteCat X).colourLetter

/-- The cup of a letter of the expansion, read with mirrors. -/
abbrev plusCupM (a : Letter) : OExpr (𝐔).withMirrors.signature [] [𝐥𝐨 a, 𝐥𝐨 (dualLetter a)] :=
  (𝐔).toMirrors (letterCupOf (𝐥𝐨) (𝐡𝐝) a)

/-- The cap of a letter of the expansion, read with mirrors. -/
abbrev plusCapM (a : Letter) : OExpr (𝐔).withMirrors.signature [𝐥𝐨 (dualLetter a), 𝐥𝐨 a] [] :=
  (𝐔).toMirrors (letterCapOf (𝐥𝐨) (𝐡𝐝) a)

variable {X}

/-- **The colour passing a whole string from its left, its colour readers replaced and read with mirrors**: the read
cup and the read cap of the string are kept (their letter cups and caps read with mirrors), the table entry of the
crossing of the colour with the dual string is replaced and read with mirrors in place. -/
theorem plusXRW_mirrorDrop (s : Bool) {Z : Word}
    (hZ : ∀ a ∈ Z, (𝐏𝐜) (𝐥𝐨 a) = false ∧ (𝐏𝐜) (𝐥𝐨 (dualLetter a)) = false)
    (E₁ : OExpr (𝐔).signature ((WordNode.dualWord Z ++ [𝐀 s false]).map (𝐥𝐨))
      ((𝐀 s false :: WordNode.dualWord Z).map (𝐥𝐨))) :
    (𝐔).toMirrors (readDropK (𝐏𝐜) (crossRightXW (crossPinvXW (Y := Z.map (𝐥𝐨))
      (Yd := (WordNode.dualWord Z).map (𝐥𝐨)) (c := 𝐥𝐨 (𝐀 s false)) (c₁ := 𝐥𝐨 (𝐀 s false))
      (SymPlGH.Record.Direct.castTarget (List.map_append ..) (readCup (𝐥𝐨) (letterCupOf (𝐥𝐨) (𝐡𝐝)) Z))
      (SymPlGH.Record.Direct.castTarget (by simp) (castSource (List.map_append ..) E₁))
      (castSource (List.map_append ..) (wordCapAt (𝐥𝐨) (letterCapOf (𝐥𝐨) (𝐡𝐝)) (fun _ => false) Z))))) =
    crossRightXW (crossPinvXW (Y := Z.map (𝐥𝐨)) (Yd := (WordNode.dualWord Z).map (𝐥𝐨)) (c := 𝐥𝐨 (𝐀 s false))
      (c₁ := 𝐥𝐨 (𝐀 s false))
      (SymPlGH.Record.Direct.castTarget (List.map_append ..) (readCup (𝐥𝐨) (plusCupM X) Z))
      (SymPlGH.Record.Direct.castTarget (by simp) (castSource (List.map_append ..)
        ((𝐔).toMirrors (readDropK (𝐏𝐜) E₁))))
      (castSource (List.map_append ..) (readCap (𝐥𝐨) (plusCapM X) Z))) := by
  unfold RecordDatum.toMirrors
  erw [readDropK_crossRightXW, mapSig_crossRightXW, readDropK_crossPinvXW, mapSig_crossPinvXW,
    mapSig_readDropK_castTarget, mapSig_readDropK_castTarget, mapSig_readDropK_castSource,
    mapSig_readDropK_castSource, mapSig_readDropK_readCup (𝐏𝐜) (𝐥𝐨) (𝐡𝐝) _ _ _ Z hZ,
    mapSig_readDropK_wordCapAt (𝐏𝐜) (𝐥𝐨) (𝐡𝐝) _ _ _ _ Z hZ, wordCapAt_noRail]
  rfl

/-- **The dual colour passing a whole string, its colour readers replaced and read with mirrors**: the read cup and the
read cap of the colour become its genuine cup and cap (read with mirrors) beside identities, the table entry of the
crossing of the colour with the string is replaced and read with mirrors in place. -/
theorem plusXDW_mirrorDrop (s : Bool) {Z : Word}
    (E₂ : OExpr (𝐔).signature ((Z ++ [𝐀 s false]).map (𝐥𝐨)) ((𝐀 s false :: Z).map (𝐥𝐨))) :
    (𝐔).toMirrors (readDropK (𝐏𝐜) (crossDualXW (c'₀ := 𝐥𝐨 (𝐀 s true)) (c'₁ := 𝐥𝐨 (𝐀 s true))
      (readCup (𝐥𝐨) (letterCupOf (𝐥𝐨) (𝐡𝐝)) [𝐀 s false])
      (crossLeftXW (Y := Z.map (𝐥𝐨)) (c := 𝐥𝐨 (𝐀 s false)) (c₁ := 𝐥𝐨 (𝐀 s false))
        (SymPlGH.Record.Direct.castTarget (by simp) (castSource (List.map_append ..) E₂)))
      (wordCapAt (𝐥𝐨) (letterCapOf (𝐥𝐨) (𝐡𝐝)) (fun _ => false) [𝐀 s false]))) =
    crossDualXW (c'₀ := 𝐥𝐨 (𝐀 s true)) (c'₁ := 𝐥𝐨 (𝐀 s true))
      (Expr.comp (wordCup (𝐥𝐨) (plusCupM X) [𝐀 s false]) (idsLike _))
      (crossLeftXW (Y := Z.map (𝐥𝐨)) (c := 𝐥𝐨 (𝐀 s false)) (c₁ := 𝐥𝐨 (𝐀 s false))
        (SymPlGH.Record.Direct.castTarget (by simp) (castSource (List.map_append ..)
          ((𝐔).toMirrors (readDropK (𝐏𝐜) E₂)))))
      (Expr.comp (idsLike _) (wordCap (𝐥𝐨) (plusCapM X) [𝐀 s false])) := by
  unfold RecordDatum.toMirrors
  erw [mapSig_readDropK_crossDualXW, readDropK_crossLeftXW, mapSig_crossLeftXW, mapSig_readDropK_castTarget,
    mapSig_readDropK_castSource,
    mapSig_readDropK_readCup_colour (𝐏𝐜) (𝐥𝐨) (𝐡𝐝) _ _ _ (𝐀 s false) (colF_colourAt s false) (colF_colourAt s true),
    mapSig_readDropK_wordCapAt_colour (𝐏𝐜) (𝐥𝐨) (𝐡𝐝) _ _ _ (𝐀 s false) (colF_colourAt s false)
      (colF_colourAt s true)]
  rfl

variable {wsr}

set_option maxHeartbeats 1600000 in
/-- **The crossings of a string crossing the branch, their colour readers replaced and read with mirrors** (Lemma
14.36, Lemma 14.51): at a port `p` of a string `Z` of letters other than colours, when the crossings `χ` of the wrap
expand to `chiE` and the coordinates `Q` agree with the colour bits at the kinds of `chiE`, the expression of the
crossings in `plusCrossEM` is, up to its words, `chiGXW` of the colour passing `Z` from its left (the read cup and the
read cap of `Z` kept, the table entry `E₁` of the colour with `Z^∨` replaced in place) and of the dual colour passing
it (the genuine cup and cap of the colour beside identities, the table entry `E₂` of the colour with `Z` replaced in
place). -/
theorem plusCross_chiTerm_mirrorDrop (s : Bool) {p : ℕ × Bool} (hp : p.1 < (concreteCat X).n1 wsr) {Z : Word}
    (hpw : portWordAt (𝐖) p = Z)
    (hZ : ∀ a ∈ Z, (𝐏𝐜) (𝐥𝐨 a) = false ∧ (𝐏𝐜) (𝐥𝐨 (dualLetter a)) = false)
    {E₁ : OExpr (𝐔).signature ((WordNode.dualWord Z ++ [𝐀 s false]).map (𝐥𝐨))
      ((𝐀 s false :: WordNode.dualWord Z).map (𝐥𝐨))}
    (hE₁ : (𝐗).table (concreteCat X).crossLabel (WordNode.dualWord Z ++ [𝐀 s false])
      (𝐀 s false :: WordNode.dualWord Z) = some E₁)
    {E₂ : OExpr (𝐔).signature ((Z ++ [𝐀 s false]).map (𝐥𝐨)) ((𝐀 s false :: Z).map (𝐥𝐨))}
    (hE₂ : (𝐗).table (concreteCat X).crossLabel (Z ++ [𝐀 s false]) (𝐀 s false :: Z) = some E₂)
    {u v : List (Fin (𝐔).letters)} {chiE : OExpr (𝐔).signature u v} {pχ : List ℕ}
    (hχ : CExpr.expandVars (𝐗) (𝐖) (flatten (concreteCat X) wsr (chiTerm (concreteCat X) wsr s [p])) =
      some (⟨u, v, chiE⟩, pχ))
    (Q : ℕ → Bool) (hk : KindDrops Q (𝐏𝐜) chiE) :
    (⟨u, v, (𝐔).toMirrors (dropReads Q chiE)⟩ : Σ a b, OExpr (𝐔).withMirrors.signature a b) =
      ⟨_, _, chiGXW
        (crossRightXW (crossPinvXW (Y := Z.map (𝐥𝐨)) (Yd := (WordNode.dualWord Z).map (𝐥𝐨)) (c := 𝐥𝐨 (𝐀 s false))
          (c₁ := 𝐥𝐨 (𝐀 s false))
          (SymPlGH.Record.Direct.castTarget (List.map_append ..) (readCup (𝐥𝐨) (plusCupM X) Z))
          (SymPlGH.Record.Direct.castTarget (by simp) (castSource (List.map_append ..)
            ((𝐔).toMirrors (readDropK (𝐏𝐜) E₁))))
          (castSource (List.map_append ..) (readCap (𝐥𝐨) (plusCapM X) Z))))
        (crossDualXW (c'₀ := 𝐥𝐨 (𝐀 s true)) (c'₁ := 𝐥𝐨 (𝐀 s true))
          (Expr.comp (wordCup (𝐥𝐨) (plusCupM X) [𝐀 s false]) (idsLike _))
          (crossLeftXW (Y := Z.map (𝐥𝐨)) (c := 𝐥𝐨 (𝐀 s false)) (c₁ := 𝐥𝐨 (𝐀 s false))
            (SymPlGH.Record.Direct.castTarget (by simp) (castSource (List.map_append ..)
              ((𝐔).toMirrors (readDropK (𝐏𝐜) E₂)))))
          (Expr.comp (idsLike _) (wordCap (𝐥𝐨) (plusCapM X) [𝐀 s false])))
        (chiGXW_words₁ _ _ _ _) (chiGXW_words₂ _ _ _)⟩ := by
  have hx := expandVars_chiTerm_word (concreteCat X) wsr (𝐗) s (p := p) (Z := Z)
    (expandVars_crossRight_word (concreteCat X) wsr (𝐗) s false hpw
      (expandVars_crossPinv_word (concreteCat X) wsr (𝐗) s false hp hpw (rc := readCup (𝐥𝐨) (letterCupOf (𝐥𝐨) (𝐡𝐝)) Z)
        rfl hE₁ (rk := wordCapAt (𝐥𝐨) (letterCapOf (𝐥𝐨) (𝐡𝐝)) (fun _ => false) Z) rfl))
    (expandVars_crossDualExpr_word (concreteCat X) wsr (𝐗) s hpw
      (cA := readCup (𝐥𝐨) (letterCupOf (𝐥𝐨) (𝐡𝐝)) [𝐀 s false]) rfl
      (expandVars_crossLeft_word (concreteCat X) wsr (𝐗) s false hp hpw hE₂)
      (kA := wordCapAt (𝐥𝐨) (letterCapOf (𝐥𝐨) (𝐡𝐝)) (fun _ => false) [𝐀 s false]) rfl)
  have hs := (Prod.mk.inj (Option.some.inj (hχ.symm.trans hx))).1
  rw [dropReads_eq_readDropK Q _ chiE hk]
  refine (sigma_mapSig_readDropK (S := (𝐔).signature) _ _ _ _ hs).trans ?_
  refine congrArg (fun e => (⟨_, _, e⟩ : Σ a b, OExpr (𝐔).withMirrors.signature a b)) ?_
  erw [readDropK_chiGXW, mapSig_chiGXW]
  exact congrArg₂ (fun a b => chiGXW a b _ _) (plusXRW_mirrorDrop s hZ E₁) (plusXDW_mirrorDrop s E₂)

end Plus

end SymPlGH.Paper.Section14Record

namespace SymPlGH.Paper.StepsDiscs.GateValue

open SymPlGH SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.Section14Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}
  {n : ℕ} {H : Type} [Group H] {T : LiftedLetters R n H} {S : CouponSignature n}
  (C : GateData T S)

/-- **An expression of identities evaluates to the identity** of its source, at unit labels. -/
theorem eval_of_idOnly {u v : List (Fin n)} (e : Expr S u v) (he : Expr.IdOnly e)
    (ℓ : Expr.Labels R.Perms C.readers e) (h : LabOne e ℓ) (hp : wordPerm T.σ u = wordPerm T.σ v) :
    eval C e ℓ h hp = ids C u := by
  induction e with
  | coupon _ => exact he.elim
  | id u => exact eval_id C u ℓ h
  | read _ => exact he.elim
  | comp a b iha ihb =>
      obtain rfl := Expr.IdOnly.eq a he.1
      obtain rfl := Expr.IdOnly.eq b he.2
      rw [eval_comp C a b ℓ h rfl rfl, iha he.1, ihb he.2]
      exact ids_comp (ids C _)
  | tensor a b iha ihb =>
      obtain rfl := Expr.IdOnly.eq a he.1
      obtain rfl := Expr.IdOnly.eq b he.2
      rw [eval_tensor C a b ℓ h rfl rfl, iha he.1, ihb he.2, ids_tensor_ids]

/-- **The crossings of a wrap of a rotation act by the two rows of the crossing grid**: the crossings `SL` of the left
side beside identities `eIR` of the colour wires of the right side, then those `SR` of the right side beside identities
`eIL` of the colour wires of the left side. -/
theorem eval_rotShape {wR wL CL' YL Y CR' : List (Fin n)} (eIR : Expr S wR wR) (SL : Expr S CL' (YL ++ wL))
    (SR : Expr S (wR ++ YL) (Y ++ CR')) (eIL : Expr S wL wL) (hIR : Expr.IdOnly eIR) (hIL : Expr.IdOnly eIL)
    (e : (wR ++ YL) ++ wL = wR ++ (YL ++ wL))
    (ℓ : Expr.Labels R.Perms C.readers (Expr.comp (Expr.tensor eIR SL) (castSource e (Expr.tensor SR eIL))))
    (h : LabOne _ ℓ) (hp : wordPerm T.σ CL' = wordPerm T.σ (YL ++ wL))
    (hq : wordPerm T.σ (wR ++ YL) = wordPerm T.σ (Y ++ CR')) :
    eval C _ ℓ h (stackPerm e hp hq) = stackSteps
      (eval C SR (castSourceLabInv e _ ℓ.2.2).2.1 (one_castSource C e _ _ h.2.2).2.1 hq)
      (eval C SL ℓ.2.1.2.2 h.2.1.2.2 hp) wR wL := by
  have h₁ : wordPerm T.σ (wR ++ CL') = wordPerm T.σ (wR ++ (YL ++ wL)) := by
    rw [wordPerm_append, wordPerm_append, hp]
  rw [eval_comp C _ _ ℓ h h₁ (h₁.symm.trans (stackPerm e hp hq)), eval_castSource,
    eval_tensor C _ _ _ _ rfl hp, eval_tensor C _ _ _ _ hq rfl, eval_of_idOnly C eIR hIR, eval_of_idOnly C eIL hIL]
  rfl

/-- At unit labels, an expression without readers has one value. -/
theorem eval_eq_of_noReads {u v : List (Fin n)} (e : Expr S u v) (hn : readSlots e = [])
    (ℓ ℓ' : Expr.Labels R.Perms C.readers e) (h : LabOne e ℓ) (h' : LabOne e ℓ')
    (hp hp' : wordPerm T.σ u = wordPerm T.σ v) : eval C e ℓ h hp = eval C e ℓ' h' hp' := by
  obtain rfl := labOne_eq_of_readSlots e ℓ ℓ' h h' (fun i hi => by rw [hn] at hi; exact absurd hi List.not_mem_nil)
  rfl

/-- At unit labels, an expression whose readers read the same numbers has one value. -/
theorem eval_eq_of_layerReads {u v : List (Fin n)} (e : Expr S u v) {f : ℕ → ℕ}
    (ℓ ℓ' : Expr.Labels R.Perms C.readers e) (h : LabOne e ℓ) (h' : LabOne e ℓ')
    (hr : LayerReads f e ℓ) (hr' : LayerReads f e ℓ')
    (hp hp' : wordPerm T.σ u = wordPerm T.σ v) : eval C e ℓ h hp = eval C e ℓ' h' hp' := by
  obtain rfl := labOne_eq_of_layerReads h h' hr hr'
  rfl

section ChiWord

variable {Y Yd : List (Fin n)} {c₀ c₁ cm cc c'₀ c'₁ : Fin n}
  (rc : OExpr S [] (Y ++ Yd)) (E₁ : OExpr S (Yd ++ [c₀]) ([c₁] ++ Yd)) (rk : OExpr S (Yd ++ Y) [])
  (cA : OExpr S [] [cm, c'₁]) (E₂ : OExpr S (Y ++ [cm]) ([cc] ++ Y)) (kA : OExpr S [c'₀, cc] [])

/-- The readers of the colour passing a whole string from its left, inside the crossings of the string crossing the
branch: the bent crossing in the second row. -/
theorem layerReads_chiGXW_XR {f : ℕ → ℕ} (XR : OExpr S (([] ++ ([c₀] ++ Y)) ++ []) (Y ++ [c₁]))
    (XD : OExpr S ([c'₀] ++ (Y ++ [])) ([] ++ (Y ++ [c'₁])))
    (h₁ : [c'₀] ++ ((([] ++ ([c₀] ++ Y)) ++ []) ++ [c₁]) = ([c'₀] ++ [c₀]) ++ (Y ++ [c₁]))
    (h₂ : ([c'₀] ++ (Y ++ [])) ++ ([c₁] ++ [c₁]) = [c'₀] ++ ((Y ++ [c₁]) ++ [c₁]))
    (ℓ : Expr.Labels R.Perms C.readers (chiGXW XR XD h₁ h₂)) (hr : LayerReads f _ ℓ) :
    LayerReads f XR ℓ.2.1.2.2 := by
  unfold chiGXW at ℓ hr
  have hA := ((layerReads_tensor _ _ _).mp ((layerReads_comp _ _ ℓ).mp hr).1).2
  exact layerReads_congr (fun m _ => by simp [readSlots]) hA

/-- The readers of the read cup and the read cap of the bent crossing of a whole string beside the identities. -/
theorem layerReads_crossRightXW_pinv {f : ℕ → ℕ}
    (ℓ : Expr.Labels R.Perms C.readers (crossRightXW (crossPinvXW rc E₁ rk))) (hr : LayerReads f _ ℓ) :
    let h₁ : Y ++ ((Yd ++ [c₀]) ++ Y) = (Y ++ Yd) ++ ([c₀] ++ Y) := by simp
    let h₂ : Y ++ ([c₁] ++ (Yd ++ Y)) = Y ++ (([c₁] ++ Yd) ++ Y) := by simp
    let last := Expr.tensor (Expr.id Y) (Expr.tensor (Expr.id [c₁]) rk)
    let rest := Expr.comp (Expr.tensor (Expr.id Y) (Expr.tensor E₁ (Expr.id Y))) (castSource h₂ last)
    let ℓp := ℓ.2.1.2.1
    let ℓ₂ := castSourceLabInv h₁ rest ℓp.2.2
    let ℓ₃ := castSourceLabInv h₂ last ℓ₂.2.2
    LayerReads f rc ℓp.2.1.2.1 ∧
      LayerReads (fun m => f (m + ((readSlots rc).length + (readSlots E₁).length))) rk ℓ₃.2.2.2.2 := by
  intro h₁ h₂ last rest ℓp ℓ₂ ℓ₃
  have hX : LayerReads f (crossPinvXW rc E₁ rk) ℓp := by
    unfold crossRightXW at ℓ hr
    exact ((layerReads_tensor _ _ _).mp ((layerReads_comp _ _ ℓ).mp hr).1).1
  unfold crossPinvXW at ℓp hX
  obtain ⟨hA, hB⟩ := (layerReads_comp _ _ ℓp).mp hX
  refine ⟨((layerReads_tensor _ _ _).mp hA).1, ?_⟩
  have hB' := (layerReads_castSource h₁ rest ℓp.2.2 ℓ₂
    (SymPlGH.Paper.StepsDiscs.castSourceLabInv_heq h₁ rest ℓp.2.2).symm).mp hB
  have hC := ((layerReads_comp _ _ ℓ₂).mp hB').2
  have hC' := (layerReads_castSource h₂ last ℓ₂.2.2 ℓ₃
    (SymPlGH.Paper.StepsDiscs.castSourceLabInv_heq h₂ last ℓ₂.2.2).symm).mp hC
  have hD := ((layerReads_tensor _ _ _).mp ((layerReads_tensor _ _ _).mp hC').2).2
  refine layerReads_congr (fun m _ => ?_) hD
  simp only [readSlots, List.length_append, List.length_map, List.length_nil]
  congr 1
  omega

/-- The number of readers of the colour passing a whole string from its left. -/
theorem length_readSlots_crossRightXW_pinv :
    (readSlots (crossRightXW (crossPinvXW rc E₁ rk))).length =
      (readSlots rc).length + (readSlots E₁).length + (readSlots rk).length := by
  simp only [crossRightXW, crossPinvXW, readSlots, readSlots_castSource, List.length_append, List.length_map,
    List.length_nil]
  omega

set_option maxHeartbeats 1600000 in
/-- **The crossings of a whole string crossing the branch act by the branch grid of the bent crossing and the dual
crossing** (Lemma 14.51), at unit labels whose readers read the numbers of their positions (`crossReadsPat`): the read
cup and the read cap of the string at their places, the crossings and the cup and cap of the colour without readers. -/
theorem eval_chiGXW_word (m : ℕ) (ns : ℕ → ℕ) (hrc : (readSlots rc).length = 2 * m) (hE₁ : readSlots E₁ = [])
    (hrk : (readSlots rk).length = 2 * m) (hcA : readSlots cA = []) (hE₂ : readSlots E₂ = [])
    (hkA : readSlots kA = [])
    (h₁ : [c'₀] ++ ((([] ++ ([c₀] ++ Y)) ++ []) ++ [c₁]) = ([c'₀] ++ [c₀]) ++ (Y ++ [c₁]))
    (h₂ : ([c'₀] ++ (Y ++ [])) ++ ([c₁] ++ [c₁]) = [c'₀] ++ ((Y ++ [c₁]) ++ [c₁]))
    (ℓ : Expr.Labels R.Perms C.readers
      (chiGXW (crossRightXW (crossPinvXW rc E₁ rk)) (crossDualXW cA (crossLeftXW E₂) kA) h₁ h₂))
    (h : LabOne _ ℓ)
    (hP : wordPerm T.σ (([c'₀] ++ [c₀]) ++ (([] ++ ([c₀] ++ Y)) ++ [])) =
      wordPerm T.σ (([] ++ (Y ++ [c'₁])) ++ ([c₁] ++ [c₁])))
    (hr : CrossLayerReads m ns _ ℓ)
    (ℓrc : Expr.Labels R.Perms C.readers rc) (hlrc : LabOne rc ℓrc) (hrrc : LayerReads (crossReadsPat m ns) rc ℓrc)
    (ℓE₁ : Expr.Labels R.Perms C.readers E₁) (hlE₁ : LabOne E₁ ℓE₁)
    (ℓrk : Expr.Labels R.Perms C.readers rk) (hlrk : LabOne rk ℓrk)
    (hrrk : LayerReads (fun i => crossReadsPat m ns (i + 2 * m)) rk ℓrk)
    (ℓcA : Expr.Labels R.Perms C.readers cA) (hlcA : LabOne cA ℓcA)
    (ℓE₂ : Expr.Labels R.Perms C.readers E₂) (hlE₂ : LabOne E₂ ℓE₂)
    (ℓkA : Expr.Labels R.Perms C.readers kA) (hlkA : LabOne kA ℓkA)
    (pc : wordPerm T.σ [] = wordPerm T.σ (Y ++ Yd)) (pe : wordPerm T.σ (Yd ++ [c₀]) = wordPerm T.σ ([c₁] ++ Yd))
    (pk : wordPerm T.σ (Yd ++ Y) = wordPerm T.σ []) (pcA : wordPerm T.σ [] = wordPerm T.σ [cm, c'₁])
    (pE₂ : wordPerm T.σ (Y ++ [cm]) = wordPerm T.σ ([cc] ++ Y))
    (pkA : wordPerm T.σ [c'₀, cc] = wordPerm T.σ []) :
    eval C _ ℓ h hP = branchSteps
      (dualCross Y [c'₀] [c'₁] (eval C cA ℓcA hlcA pcA) (eval C E₂ ℓE₂ hlE₂ pE₂) (eval C kA ℓkA hlkA pkA))
      (pinv Y c₀ c₁ (eval C rc ℓrc hlrc pc) (eval C E₁ ℓE₁ hlE₁ pe) (eval C rk ℓrk hlrk pk)) [c'₀] [c₀] [c₁] := by
  have hlen : (readSlots (crossRightXW (crossPinvXW rc E₁ rk))).length = 4 * m := by
    rw [length_readSlots_crossRightXW_pinv, hrc, hE₁, hrk]
    simp only [List.length_nil]
    omega
  have hXR := layerReads_chiGXW_XR C _ _ h₁ h₂ ℓ hr
  obtain ⟨hR1, hR2⟩ := layerReads_crossRightXW_pinv C rc E₁ rk _ hXR
  rw [eval_chiGXW_branch C _ _ h₁ h₂ ℓ h (crossRightPerm (pinvPerm pc pe pk)) (dualCrossPerm pcA pE₂ pkA) m ns hlen
    hr]
  rw [eval_crossRightXW C _ _ _ (pinvPerm pc pe pk), eval_crossPinvXW C rc E₁ rk _ _ pc pe pk,
    eval_crossDualXW C cA (crossLeftXW E₂) kA _ _ pcA pE₂ pkA, eval_crossLeftXW C E₂ _ _ pE₂]
  try dsimp only
  rw [eval_eq_of_layerReads C rc _ ℓrc _ hlrc hR1 hrrc, eval_eq_of_noReads C E₁ hE₁ _ ℓE₁ _ hlE₁,
    eval_eq_of_layerReads C rk _ ℓrk _ hlrk (layerReads_congr (fun i _ => by rw [hrc, hE₁]; rfl) hR2) hrrk,
    eval_eq_of_noReads C cA hcA _ ℓcA _ hlcA, eval_eq_of_noReads C E₂ hE₂ _ ℓE₂ _ hlE₂,
    eval_eq_of_noReads C kA hkA _ ℓkA _ hlkA]

set_option maxHeartbeats 1600000 in
/-- **The crossings of a whole string crossing the branch act by the branch grid** (Lemma 14.51), at the labels that
the crossings induce on their parts: at unit labels whose readers read the numbers of their positions
(`crossReadsPat`), the read cup and the read cap of the string read the numbers of their places. -/
theorem exists_eval_chiGXW_word (m : ℕ) (ns : ℕ → ℕ) (hrc : (readSlots rc).length = 2 * m)
    (hE₁ : readSlots E₁ = []) (hrk : (readSlots rk).length = 2 * m) (hcA : readSlots cA = [])
    (hE₂ : readSlots E₂ = []) (hkA : readSlots kA = [])
    (h₁ : [c'₀] ++ ((([] ++ ([c₀] ++ Y)) ++ []) ++ [c₁]) = ([c'₀] ++ [c₀]) ++ (Y ++ [c₁]))
    (h₂ : ([c'₀] ++ (Y ++ [])) ++ ([c₁] ++ [c₁]) = [c'₀] ++ ((Y ++ [c₁]) ++ [c₁]))
    (ℓ : Expr.Labels R.Perms C.readers
      (chiGXW (crossRightXW (crossPinvXW rc E₁ rk)) (crossDualXW cA (crossLeftXW E₂) kA) h₁ h₂))
    (h : LabOne _ ℓ)
    (hP : wordPerm T.σ (([c'₀] ++ [c₀]) ++ (([] ++ ([c₀] ++ Y)) ++ [])) =
      wordPerm T.σ (([] ++ (Y ++ [c'₁])) ++ ([c₁] ++ [c₁])))
    (hr : CrossLayerReads m ns _ ℓ)
    (pc : wordPerm T.σ [] = wordPerm T.σ (Y ++ Yd)) (pe : wordPerm T.σ (Yd ++ [c₀]) = wordPerm T.σ ([c₁] ++ Yd))
    (pk : wordPerm T.σ (Yd ++ Y) = wordPerm T.σ []) (pcA : wordPerm T.σ [] = wordPerm T.σ [cm, c'₁])
    (pE₂ : wordPerm T.σ (Y ++ [cm]) = wordPerm T.σ ([cc] ++ Y))
    (pkA : wordPerm T.σ [c'₀, cc] = wordPerm T.σ []) :
    ∃ (ℓrc : Expr.Labels R.Perms C.readers rc) (hlrc : LabOne rc ℓrc)
      (ℓE₁ : Expr.Labels R.Perms C.readers E₁) (hlE₁ : LabOne E₁ ℓE₁)
      (ℓrk : Expr.Labels R.Perms C.readers rk) (hlrk : LabOne rk ℓrk)
      (ℓcA : Expr.Labels R.Perms C.readers cA) (hlcA : LabOne cA ℓcA)
      (ℓE₂ : Expr.Labels R.Perms C.readers E₂) (hlE₂ : LabOne E₂ ℓE₂)
      (ℓkA : Expr.Labels R.Perms C.readers kA) (hlkA : LabOne kA ℓkA),
      LayerReads (crossReadsPat m ns) rc ℓrc ∧ LayerReads (fun i => crossReadsPat m ns (i + 2 * m)) rk ℓrk ∧
      eval C _ ℓ h hP = branchSteps
        (dualCross Y [c'₀] [c'₁] (eval C cA ℓcA hlcA pcA) (eval C E₂ ℓE₂ hlE₂ pE₂) (eval C kA ℓkA hlkA pkA))
        (pinv Y c₀ c₁ (eval C rc ℓrc hlrc pc) (eval C E₁ ℓE₁ hlE₁ pe) (eval C rk ℓrk hlrk pk)) [c'₀] [c₀] [c₁] := by
  have hlen : (readSlots (crossRightXW (crossPinvXW rc E₁ rk))).length = 4 * m := by
    rw [length_readSlots_crossRightXW_pinv, hrc, hE₁, hrk]
    simp only [List.length_nil]
    omega
  have hXR := layerReads_chiGXW_XR C _ _ h₁ h₂ ℓ hr
  obtain ⟨hR1, hR2⟩ := layerReads_crossRightXW_pinv C rc E₁ rk _ hXR
  have e₀ := eval_chiGXW_branch C _ _ h₁ h₂ ℓ h (crossRightPerm (pinvPerm pc pe pk)) (dualCrossPerm pcA pE₂ pkA) m ns
    hlen hr
  try dsimp only at e₀
  rw [eval_crossRightXW C _ _ _ (pinvPerm pc pe pk), eval_crossPinvXW C rc E₁ rk _ _ pc pe pk] at e₀
  try dsimp only at e₀
  rw [eval_crossDualXW C cA (crossLeftXW E₂) kA _ _ pcA pE₂ pkA] at e₀
  try dsimp only at e₀
  rw [eval_crossLeftXW C E₂ _ _ pE₂] at e₀
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, hR1,
    layerReads_congr (fun i _ => by rw [hrc, hE₁]; rfl) hR2, e₀⟩

end ChiWord

end SymPlGH.Paper.StepsDiscs.GateValue
