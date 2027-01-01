module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkRootOracle
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkRootStrips
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkRootKinds
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkRootLabels

/-!
# The oracle at the root of an entry of `D⁺` through the private expression

The oracle of the base of the route on the private expression fits the expression under the strip pair and the reading
by reference at the strips (`oracleFits_routeOracleExt_strips`; the field `hfit` of the root data): its values have
the lengths of the turn coordinates when the kinds fit, and the value of every strip is the strip value of a node
carrying the strip word. At a tuple of the domain the oracle is reached (`privRoot_hdef_kinds`; the field `hdef`): the
turns of the oracle are slots of the readers of the kinds of their coordinates (`forall₂_kinds_routeOracleExt`), so
some consistent labelling agrees with the tuple and with the turns (`exists_consistent_agrees`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Route

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ} (C : EvenDatumCore K' e names dimOf)
  {L : ExactFieldPresentation} (f : ℂ → L.K) (conj : L.K →+* L.K) (rail : Letter → Bool)
  (table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))
  {RT : RecordDatum L} {G : Type} [Group G] [Fintype G] (TL : LiftedLetters RT (C.datum f conj).letters G)
  (hreaders₀ : ∀ l a, RT.readerCount (TL.lo l a) = (C.datum f conj).readerCount a) (ws : WordProgram)
  (P : DecoProgram) (turns : List (ℕ × DecoSel (C.datum f conj) ℕ)) (val : ℕ → RT.Perms)
  (isLeaf : ℕ → Bool) (c : CExpr (C.datum f conj).signature) (tl : Letter → G → Letter)
  (loT : Letter → Fin RT.letters)

local notation "𝒳" => C.routeExpansion f conj rail table

local notation "𝒸" => letterCupOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj))

/-- **The oracle of the base of the route fits the expression under the strip pair and the reading by reference at
the strips** (the field `hfit` of the root data of an entry), under the hypotheses of
`stripShapes_routeOracleExt` and the fit of the kinds at every word node. -/
theorem oracleFits_routeOracleExt_strips (stripL : ℕ → Bool) (hleaf : ∀ l, isLeaf l = true → stripL l = false)
    (hmate : ∀ y, TL.σ ((𝒳).letterOf (dualLetter y)) = (TL.σ ((𝒳).letterOf y))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (TL.σ ((𝒳).letterOf x) * l) = dualLetter (tl x l))
    (htab : ∀ l u v e, table l u v = some e →
      (isLeaf l = false → ReadsInRunAt TL e) ∧ (isLeaf l = true → ∃ Z, LeafReads TL (𝒳).letterOf e Z))
    {E : Σ u v, OExpr (C.datum f conj).signature u v} {ps : List ℕ} (hE : CExpr.expandVars 𝒳 ws c = some (E, ps))
    (hlet : WordNodesFit TL 𝒳 ws (fun _ J off => NodeLetterFit 𝒳 ws (turnCoords 𝒳 𝒸 ws) turns P J off) 1 c 0)
    (hone : WordNodesFit TL 𝒳 ws (fun _ J off => ∀ l s t, J = .table l s t → stripL l = false →
      RefsOneLetter P ((turns.lookup off).getD (.lit []))) 1 c 0)
    (hkind : KindsFitC TL 𝒳 ws (turnCoords 𝒳 𝒸 ws) tl loT hreaders₀ turns P 1 c 0)
    {α : Type} (wl : Letter → α) (fw : Letter → α) (hwl : ∀ y l, wl (tl y l) = fw y)
    (stripOf : ℕ → Word → Word → Option (List α))
    (hst : WordNodesFit TL 𝒳 ws (fun _ J off => ∀ l s t, J = .table l s t → stripL l = true → ∃ j,
      turns.lookup off = some (stripRefsAt P j off) ∧
      stripOf l (portWordAt ws s) (portWordAt ws t) = some ((P.word j).map fun t => fw t.1) ∧
      2 * P.len j + (portWordAt ws s).length = (portWordAt ws t).length) 1 c 0)
    (D : DecoReading RT) (hD : DualStarts D) :
    OracleFits (turnCoords 𝒳 𝒸 ws) (decoAlg (typedDecoProgram TL (𝒳).letterOf tl P) D)
      (routeOracleExt C f conj rail table TL hreaders₀ ws P turns val isLeaf c)
      (fun g σ => StripPairW ws stripL g (DecoSel.den (typedDecoProgram TL (𝒳).letterOf tl P) D σ) ∧
        StripRefAt ws (typedDecoProgram TL (𝒳).letterOf tl P) wl stripL stripOf g σ) c 0 := by
  obtain ⟨hs, hw⟩ := stripShapes_routeOracleExt C f conj rail table TL hreaders₀ ws P turns val isLeaf c tl stripL
    hleaf hmate hdual htab hE hlet hone wl fw hwl stripOf hst D hD
  exact oracleFits_routeOracleExt_and C f conj rail table TL hreaders₀ ws P turns val isLeaf c D hE hkind
    (StripPairW ws stripL) (StripRefAt ws (typedDecoProgram TL (𝒳).letterOf tl P) wl stripL stripOf) hw hs

end Route

end SymPlGH.Record.Direct

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner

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

local notation "𝐟" => rangeSection (routeLetters X).K
local notation "𝐜" => starRingEnd (routeLetters X).K.K
local notation "𝐑𝐓" => plusTDatum X R ex
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐦𝐚𝐭" => routeMat (plusCore X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
local notation "𝐝" => textLabelCount (plusTDatum X R ex)
local notation "𝐜𝐨𝐝𝐞" => textLabelCode (plusTDatum X R ex)
local notation "𝐡𝐝₀" => (plusCore X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K)
  (conj := starRingEnd (routeLetters X).K.K)
local notation "𝐂𝐎𝐍𝐒" => (plusTDatum X R ex).LiftConsistentNode (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
  ((𝐓𝐋𝐔).passage (plusTD_laws X R ex)) (𝐦𝐚𝐭) (plusTwist X R ex) (plusAct X R ex) (𝐫𝐝) 1
local notation "𝐗" => datumExpansionAt (plusLo X R ex) (𝐡𝐝₀) rail tbl

/-- **The oracle of the base is reached at a tuple of the domain of the private expression** (the
field `hdef` of the root data of an entry): when the kinds fit at every word node, at a reading whose letters are the
typed letters, some labelling consistent at the root lift agrees with the tuple at the variables and with the turns of
the oracle at the turn coordinates. -/
theorem privRoot_hdef_kinds (rail : Letter → Bool)
    (tbl : ℕ → (u v : Word) → Option (OExpr (plusRD X R ex).signature (u.map (plusLo X R ex)) (v.map (plusLo X R ex))))
    (ws : WordProgram) (P : DecoProgram) (turns : List (ℕ × DecoSel (plusRD X R ex) ℕ)) (val : ℕ → (𝐑𝐓).Perms)
    (isLeaf : ℕ → Bool) (c : CExpr (plusRD X R ex).signature) (tl : Letter → Equiv.Perm (ClassVariant D DL DR C) → Letter)
    (loT : Letter → Fin (𝐑𝐓).letters) (Dr : DecoReading (𝐑𝐓)) (hD : Dr.lo = loT)
    {E : OExpr (plusRD X R ex).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (𝐗) ws c = some (⟨[], [], E⟩, ps))
    (hkind : KindsFitC (𝐓𝐋𝐔) (𝐗) ws (turnCoords (𝐗) (letterCupOf (plusLo X R ex) (𝐡𝐝₀)) ws) tl loT (𝐡𝐫) turns P 1 c 0)
    (z : Fin ps.length → Fin 𝐝)
    (hz : RouteDom (𝐫𝐝) (𝐜𝐨𝐝𝐞)
      (fun k ρ => (plusTDatum X R ex).LiftNatural (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
        ((𝐓𝐋𝐔).passage (plusTD_laws X R ex)) (𝐦𝐚𝐭) (plusTwist X R ex) ρ k)
      (fun g => wordPerm (𝐓𝐋𝐔).σ (outLettersC (𝐗) ws g)) c (List.ofFn z)) :
    ∃ ℓ, (𝐂𝐎𝐍𝐒) E ℓ ∧ Agrees (𝐜𝐨𝐝𝐞) (plusReaders_le X R ex) E ℓ ps (List.ofFn z) ∧
      Agrees (𝐜𝐨𝐝𝐞) (plusReaders_le X R ex) E ℓ (wordCoords ws (𝐗)
        (turnCoords (𝐗) (letterCupOf (plusLo X R ex) (𝐡𝐝₀)) ws) c)
        (oracleTurns (readerCount_le_textLabelCount (𝐑𝐓)) (decoAlg (typedDecoProgram (𝐓𝐋𝐔) (plusLo X R ex) tl P) Dr)
          (routeOracleExt (plusCore X R ex) 𝐟 𝐜 rail tbl (𝐓𝐋𝐔) (𝐡𝐫) ws P turns val isLeaf c) c 0) :=
  exists_consistent_agrees (plusTDatum X R ex) (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
    ((𝐓𝐋𝐔).passage (plusTD_laws X R ex)) (𝐦𝐚𝐭) (plusTwist X R ex) (plusAct X R ex) (𝐫𝐝)
    (plusRD_readerCount_pos X R ex) (𝐜𝐨𝐝𝐞) (plusReaders_le X R ex) (𝐗) ws
    (turnCoords (𝐗) (letterCupOf (plusLo X R ex) (𝐡𝐝₀)) ws)
    (fun g => wordPerm (𝐓𝐋𝐔).σ (outLettersC (𝐗) ws g))
    (fun g _ _ hg => outPC_eq_wordPerm (𝐓𝐋𝐔) (𝐗) ws g hg)
    (turnCoords_lt (fun _ => rfl)) (fun g _ => turnCoords_nodup _ _ ws g) hE hz
    (forall₂_kinds_routeOracleExt (plusCore X R ex) 𝐟 𝐜 rail tbl (𝐓𝐋𝐔) (𝐡𝐫) ws P turns val isLeaf c tl loT
      (readerCount_le_textLabelCount (𝐑𝐓)) Dr hD hE hkind)

end SymPlGH.Paper.Section14Record
