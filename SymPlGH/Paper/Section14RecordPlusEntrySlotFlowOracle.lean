module

public import SymPlGH.Paper.Section14RecordPlusEntrySlotFlowTurns
public import SymPlGH.Paper.Section14RecordPlusDatumData
public import SymPlGH.Even.Direct.Route.RouteOracleExt
public import SymPlGH.Even.Direct.Route.RouteSlotKinds
public import SymPlGH.Even.Direct.LetterFitEntries
public import SymPlGH.Even.Direct.Route.RouteTransports

/-!
# The oracle of the walk on `D⁺` with read caps (Section 14.10, Lemma 14.47; proof of Lemma 14.23)

The expansion of the letters of the datum of `D⁺` is the expansion of its even datum with no rail letter
(`plusX_eq_route`): every cap is a read cap. The walk reads its oracle as the walk of the route does (`plusOracleR`):
an oracle table of untyped terms over a decorated program, keyed by the offsets of the word nodes, with members named
by numbers and read by `val`, typed at the lifts of the turn coordinates, and extended above them by the typed terms of
the table. It has no repeated reference (`noDupRef_plusOracleR`), and the oracle table of the base holds it at every
offset (`otAt_plusOracleR`). The oracle table `wordTurns` has the letter fit at every word node (`hlet_wordTurns`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
open SymPlGH.Evaluation.Odd.Record.EvenProg (NoDupRef)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

/-- **The expansion of the letters of the datum of `D⁺` is the expansion of its even datum with no rail letter.** -/
theorem plusX_eq_route : plusX X R ex = (plusCore X R ex).routeExpansion (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K) (fun _ => false) (plusTableT X R ex) := rfl

variable {RT : RecordDatum (routeLetters X).K} {G : Type} [Group G] [Fintype G]
  (TL : LiftedLetters RT (plusRD X R ex).letters G)
  (hreaders₀ : ∀ l a, RT.readerCount (TL.lo l a) = (plusRD X R ex).readerCount a) (ws : WordProgram)
  (P : DecoProgram) (turns : List (ℕ × DecoSel (plusRD X R ex) ℕ)) (val : ℕ → RT.Perms)
  (c : CExpr (plusRD X R ex).signature)

/-- **The oracle of the walk on the expansion with read caps**: the typed oracle at the lifts of the turn coordinates
at the offsets of the word nodes, the typed terms of the oracle table above them; no node is a leaf coupon. -/
def plusOracleR : ℕ → DecoSel RT RT.Perms :=
  routeOracleExt (plusCore X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
    (fun _ => false) (plusTableT X R ex) TL hreaders₀ ws P turns val (fun _ => false) c

/-- **The oracle of the walk on the expansion has no repeated reference.** -/
theorem noDupRef_plusOracleR (off : ℕ) : NoDupRef (plusOracleR X R ex TL hreaders₀ ws P turns val c off) :=
  noDupRef_routeOracleExt _ _ _ _ _ TL hreaders₀ ws P turns val _ c off

/-- **The oracle table of the base holds the oracle of the walk on the expansion at every offset**, when the letters
of the oracle table fit the word nodes, the table entries read in their runs, and every table node refers to one
letter. -/
theorem otAt_plusOracleR
    (hmate : ∀ y, TL.σ ((plusX X R ex).letterOf (dualLetter y)) = (TL.σ ((plusX X R ex).letterOf y))⁻¹)
    (htab : ∀ l u v e, plusTableT X R ex l u v = some e → ReadsInRunAt TL e)
    {E : Σ u v, OExpr (plusRD X R ex).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (plusX X R ex) ws c = some (E, ps))
    (hlet : WordNodesFit TL (plusX X R ex) ws (fun _ J off => NodeLetterFit (plusX X R ex) ws
      (turnCoords (plusX X R ex) (letterCupOf (R := plusRD X R ex) (plusLo X R ex)
        ((plusCore X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K)
          (conj := starRingEnd (routeLetters X).K.K))) ws) turns P J off) 1 c 0)
    (hone : WordNodesFit TL (plusX X R ex) ws (fun _ J off => ∀ l s t, J = .table l s t →
      RefsOneLetter P ((turns.lookup off).getD (.lit []))) 1 c 0) (off : ℕ) :
    EvenProg.otAt (tdOTabMix TL (plusX X R ex).letterOf hreaders₀ P (turns.map fun p => (p.1, p.2.map val))
        (wordLeftOffsets TL (plusX X R ex) ws c) (wordLeafFlags (fun _ => false) c)) off =
      (plusOracleR X R ex TL hreaders₀ ws P turns val c off).tokens :=
  otAt_routeOracleExt _ _ _ _ _ TL hreaders₀ ws P turns val (fun _ => false) c (fun _ => false)
    (fun _ h => by simp at h) hmate
    (fun l u v e he => ⟨fun _ => htab l u v e he, fun h => by simp at h⟩) hE hlet
    (WordNodesFit.mono (h := fun _ _ _ h l s t hJ _ => h l s t hJ) 1 c 0 hone) off

/-! ## The letters read by the table entries -/

theorem keyExpr_readLetters (key : PlusKey) (h : key ∈ plusKeysAt X R ex) :
    Expr.readLetters (keyExpr X R ex key h) = [] := by
  simp only [keyExpr, readLetters_castTarget, readLetters_castSource]; rfl

theorem crossOneR_readLetters (s c inv : Bool) (y : Letter) :
    ∀ e, crossOneR X R ex s c inv y = some e → Expr.readLetters e = [] := by
  unfold crossOneR
  split
  · intro e he
    obtain rfl := Option.some.inj he
    rw [readLetters_castSource, readLetters_castTarget, keyExpr_readLetters]
  · intro e he
    cases he

theorem crossOneL_readLetters (s c inv : Bool) (y : Letter) :
    ∀ e, crossOneL X R ex s c inv y = some e → Expr.readLetters e = [] := by
  unfold crossOneL
  split
  · intro e he
    obtain rfl := Option.some.inj he
    rw [readLetters_castSource, readLetters_castTarget, keyExpr_readLetters]
  · intro e he
    cases he

theorem crossWordR_readLetters (s c inv : Bool) : ∀ (Y : Word) {e : OExpr (plusRD X R ex).signature _ _},
    crossWordR X R ex s c inv Y = some e → Expr.readLetters e = []
  | [], e, he => by
      simp only [crossWordR, Option.some.injEq] at he
      subst he
      simp only [readLetters_castSource]; rfl
  | y :: Y, e, he => by
      simp only [crossWordR, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he
      obtain ⟨e₁, he₁, e₂, he₂, rfl⟩ := he
      simp only [readLetters_castSource, readLetters_castTarget, Expr.readLetters,
        crossOneR_readLetters X R ex s c inv y e₁ he₁, crossWordR_readLetters s c inv Y he₂]
      rfl

theorem crossWordL_readLetters (s c inv : Bool) : ∀ (Y : Word) {e : OExpr (plusRD X R ex).signature _ _},
    crossWordL X R ex s c inv Y = some e → Expr.readLetters e = []
  | [], e, he => by
      simp only [crossWordL, Option.some.injEq] at he
      subst he
      simp only [readLetters_castTarget]; rfl
  | y :: Y, e, he => by
      simp only [crossWordL, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he
      obtain ⟨e₁, he₁, e₂, he₂, rfl⟩ := he
      simp only [readLetters_castSource, readLetters_castTarget, Expr.readLetters,
        crossOneL_readLetters X R ex s c inv y e₁ he₁, crossWordL_readLetters s c inv Y he₂]
      rfl

theorem plusTableX_readLetters (l : ℕ) (u v : Word) {e : OExpr (plusRD X R ex).signature _ _}
    (he : plusTableX X R ex l u v = some e) : Expr.readLetters e = [] := by
  unfold plusTableX at he
  split at he
  · split_ifs at he with h₁ h₂ h₃
    · obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp he
      rw [readLetters_castSource, readLetters_castTarget, crossWordR_readLetters X R ex _ _ _ _ he']
    · obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp he
      rw [readLetters_castSource, readLetters_castTarget, crossWordL_readLetters X R ex _ _ _ _ he']
  · cases he

/-- **A read crossing reads its colour, the first letter of its target.** -/
theorem crossTable_readLetters (u v : Word) {e : OExpr (plusRD X R ex).signature _ _}
    (he : crossTable X R ex u v = some e) : Expr.readLetters e = [plusLo X R ex (v.headD (0, false))] := by
  obtain ⟨s, Y, rfl, rfl, -, e', he', hee⟩ := crossTable_shape X R ex he
  obtain ⟨e₀, he₀, rfl⟩ := Option.map_eq_some_iff.mp he'
  rw [eq_of_heq hee]
  simp only [Expr.readLetters, crossWordR_readLetters X R ex s false false Y he₀, boundedRead]
  rfl

/-- **Every entry of the table of the expansion reads the first letter of its target** at the label of the
transports (a read crossing its colour, a transport entry its new current) and has no entry at any other label. -/
theorem plusTableT_readLetters (l : ℕ) (u v : Word) {e : OExpr (plusRD X R ex).signature _ _}
    (he : plusTableT X R ex l u v = some e) :
    Expr.readLetters e = if l = plusTrLabel X R then [plusLo X R ex (v.headD (0, false))] else [] := by
  obtain ⟨hl, hc | ⟨-, ht⟩⟩ := plusTableT_cases X R ex he
  · rw [if_pos hl]
    exact crossTable_readLetters X R ex u v hc
  · rw [if_pos hl]
    unfold transTable at ht
    obtain ⟨Y, N, hu, hv, hee⟩ := transportTableAt_shape _ _ _ _ _ _ _ ht
    have hr : Expr.readLetters e = [plusLo X R ex (trW (routeTr (routeKeyData X R)) Y N, false)] := by
      rw [readLetters_heq (by rw [hu]; simp [transportShape_source]) (by rw [hv]; simp) hee,
        readLetters_transportRead]
    rw [hr, hv]
    rfl

/-- **The table entries of the expansion read the letters the oracle table names**, at every word program. -/
theorem plusX_table_readLetters (ws : WordProgram) (l : ℕ) (s t : ℕ × Bool)
    (E : Σ u v, OExpr (plusRD X R ex).signature u v) (ps : List ℕ)
    (hE : CExpr.expandVars (plusX X R ex) ws (.table l s t) = some (E, ps)) :
    Expr.readLetters E.2.2 = if l = plusTrLabel X R then
      [(plusX X R ex).letterOf ((portWordAt ws t).headD (0, false))] else [] := by
  simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hE
  obtain ⟨e, he, rfl, -⟩ := hE
  exact plusTableT_readLetters X R ex l _ _ he

/-! ## The letter fit of the oracle table -/

omit [Fintype G] in
/-- **The letter fit of the oracle table of the expansion** at every word node read at every right lift
(`hlet` of `otAt_plusOracleR`): the cups of the expansion are read cups, its caps read caps, its transport entries read
their new currents and its read crossings their colours. -/
theorem hlet_wordTurns (ws : WordProgram) (Pd : DecoProgram) (lab : NodeLab (plusRD X R ex))
    (c : CExpr (plusRD X R ex).signature)
    (hPd : eraseDecorated Pd = ws) (hports : c.PortsBelow ws.length) (ρ : G) :
    WordNodesFit TL (plusX X R ex) (eraseDecorated (Pd ++ wordExtras ws lab c))
      (fun _ J off => NodeLetterFit (plusX X R ex) (eraseDecorated (Pd ++ wordExtras ws lab c))
        (turnCoords (plusX X R ex) (letterCupOf (R := plusRD X R ex) (plusLo X R ex)
          ((plusCore X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K)
            (conj := starRingEnd (routeLetters X).K.K))) (eraseDecorated (Pd ++ wordExtras ws lab c)))
        (wordTurns ws (plusTrLabel X R) Pd.length c) (Pd ++ wordExtras ws lab c) J off) ρ c 0 :=
  wordNodesFit_of_lettersAt TL (fun _ => rfl) (readSlots_letterCupOf _ _) (wordTurns ws (plusTrLabel X R) Pd.length c)
    c ρ 0
    (lettersReadAt_wordTurns (plusX X R ex) (plusTrLabel X R) (letterCap := letterCapOf (plusLo X R ex)
        ((plusCore X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K)
          (conj := starRingEnd (routeLetters X).K.K))) (fun _ => rfl) (readSlots_letterCupOf _ _) (fun _ => rfl)
      (readSlots_letterCapOf _ _) Pd lab c hPd hports (plusX_table_readLetters X R ex ws))

end SymPlGH.Paper.Section14Record
