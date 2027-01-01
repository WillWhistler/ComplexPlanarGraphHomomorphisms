module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkRootFitTurns
public import SymPlGH.Even.Direct.CupCapLifts
public import SymPlGH.Even.Direct.Typed.TypedHandleWalk
public import SymPlGH.Even.Direct.Route.RouteMergedBuild
public import SymPlGH.Even.Direct.Route.RouteNodeIntervals
public import SymPlGH.Even.Direct.MidSegKeys

/-!
# The typed values of the oracle of the evaluation expression at its word nodes (Section 14.10, Step
'decorations')

At the oracle table of the evaluation expression (`privTurns`) over its decorated program, the table value at a read
cup is the cup list of one segment, the node of its port (or its leaf of its own), and at a read cap off the rail words
the cap list of that segment; the segments spell the port words, and the lifts of the turn coordinates run along the
letters of the values (`wordNodesFit_liftsRunAt_cupCap`). With the input values of the transports, the values have the
shapes of the oracle values at every word node (`privRoot_shapeAt_privTurns`), so the oracle of the base has the typed
letters and shapes of its values at every word node, read caps off the rail words included
(`privRoot_typed_privTurns`, from `wordNodesFit_turnLettersT_oracleShapeT`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ} (C : EvenDatumCore K' e names dimOf)
  {L : ExactFieldPresentation} (f : ℂ → L.K) (conj : L.K →+* L.K) (rail : Letter → Bool)
  (table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))
  {RT : RecordDatum L} {G : Type} [Group G] [Fintype G] (TL : LiftedLetters RT (C.datum f conj).letters G)
  (hreaders₀ : ∀ l a, RT.readerCount (TL.lo l a) = (C.datum f conj).readerCount a) (ws : WordProgram)
  (trL : ℕ) (slL dlL : ℕ → Bool) (cb : ℕ → ℕ) (tl : Letter → G → Letter)
  (val : ℕ → RT.Perms) (Pd : DecoProgram) (lab : NodeLab (C.datum f conj)) (c : CExpr (C.datum f conj).signature)
  (Q : DecoProgram)

local notation "𝒳" => C.routeExpansion f conj rail table

local notation "𝒸" => letterCupOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj))

local notation "𝒶" => letterCapOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj))

local notation "𝐏₀" => Pd ++ wordExtras ws lab c ++ Q

local notation "𝐰" => eraseDecorated (Pd ++ wordExtras ws lab c ++ Q)

local notation "𝐭𝐮" => privTurns ws rail trL slL dlL cb Pd.length c

/-- **The segment of a read cup or cap of the evaluation expression spells its port word** in the decorated program
followed by any nodes: the node read (`segNode`) has the word of the port node. -/
theorem segWord_segNode_privP0 (hPd : eraseDecorated Pd = ws) {o : ℕ × ℕ × CExpr (C.datum f conj).signature}
    (ho : o ∈ wordNodesFrom c 0 0) {q : ℕ × Bool} (hJ : o.2.2 = .cup q ∨ o.2.2 = .cap q) (hql : q.1 < ws.length)
    {M : Type} (m : M) :
    segWord (𝐏₀) [(segNode ws Pd.length o.1 q, q.2, m)] = portWordAt (𝐰) q := by
  obtain ⟨hl, -⟩ := getElem_wordNodesFrom c ho
  have hws := length_eq_of_erase hPd
  have hlt : segNode ws Pd.length o.1 q < (Pd ++ wordExtras ws lab c).length := by
    have hlen : (Pd ++ wordExtras ws lab c).length = Pd.length + (wordNodesFrom c 0 0).length := by
      simp [wordExtras]
    unfold segNode
    split_ifs <;> omega
  have hx : wordExtraLetter ws o.2.2 = (portWordAt ws (q.1, false)).headD (0, false) := by
    rcases hJ with h | h <;> rw [h] <;> rfl
  have hW := word_segNode Pd lab c hPd ho hx hql
  have hword : (𝐰).word (segNode ws Pd.length o.1 q) = ws.word q.1 := by
    rw [← word_eraseDecorated, DecoProgram.word_append _ _ hlt, hW]
  have hpw : portWordAt (𝐰) q = portWordAt ws q := by
    obtain ⟨M', hM⟩ := erase_extras_append Pd lab c Q hPd
    rw [hM]
    exact portWordAt_append ws _ hql
  rw [hpw]
  simp only [segWord, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, pw,
    portWordAt, hword]

/-- **The table values of the evaluation expression have the shapes of the oracle values at every word node**
(`ShapeAt`, the read caps accepted off the rail words): at a read cup the cup list and at a read cap
off the rail words the cap list of the segment of its port, spelling the port word; the lifts of the turn coordinates
along the letters of the values (`wordNodesFit_liftsRunAt_cupCap` at the letter fit `hlet_privTurns`); the input
values of the transports given. -/
theorem privRoot_shapeAt_privTurns
    (hmate : ∀ y, TL.σ ((𝒳).letterOf (dualLetter y)) = (TL.σ ((𝒳).letterOf y))⁻¹)
    (hPd : eraseDecorated Pd = ws) (hports : c.PortsBelow ws.length)
    (htab : ∀ l s t, ∀ (E : Σ u v, OExpr (C.datum f conj).signature u v) (ps : List ℕ),
      CExpr.expandVars 𝒳 ws (.table l s t) = some (E, ps) →
        Expr.readLetters E.2.2 = islReads trL slL dlL (𝒳).letterOf l (portWordAt ws t))
    (hlp : ∀ e ∈ wordNodesFrom c 0 0, ∀ l s t, e.2.2 = .table l s t → l ≠ trL →
      IslNodes ws slL dlL cb (𝐏₀) e.1 l t)
    (Ir : ℕ → DecoSel RT RT.Perms)
    (htrI : WordNodesFit TL 𝒳 (𝐰) (fun ρ J off => ∀ l s t, J = .table l s t → l = trL →
      ∃ i g fb, Ir off = .ref i g fb ∧
        pw (eraseDecorated (typedDecoProgram TL (𝒳).letterOf tl (𝐏₀))) i (!fb) =
          typedWordAt TL (𝒳).letterOf tl (portWordAt (𝐰) s)
            (leftLift TL.σ ((portWordAt (𝐰) s).map (𝒳).letterOf) ρ)) 1 c 0)
    {E : Σ u v, OExpr (C.datum f conj).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars 𝒳 (𝐰) c = some (E, ps)) :
    WordNodesFit TL 𝒳 (𝐰) (ShapeAt (T := TL) 𝒳 tl (𝐏₀) (turnCoords 𝒳 𝒸 (𝐰)) trL
      (fun q => railWord rail (portWordAt (𝐰) q) = false) (tableOracle (𝐭𝐮) val) Ir) 1 c 0 := by
  have hl := wordNodesFit_liftsRunAt_cupCap (P := 𝐏₀) TL (X := 𝒳) (letterCup := 𝒸) (letterCap := 𝒶) (rail := rail)
    (fun _ => rfl) (fun _ => rfl) (fun a => readSlots_letterCupOf _ _ a) (fun a => readSlots_letterCapOf _ _ a) hmate
    (𝐭𝐮) c 1 0 hE
    (hlet_privTurns rail trL slL dlL cb 𝒳 TL (fun _ => rfl) (fun a => readSlots_letterCupOf _ _ a) (fun _ => rfl)
      (fun a => readSlots_letterCapOf _ _ a) Pd lab c Q hPd hports htab hlp 1)
  have hs : WordNodesFit TL 𝒳 (𝐰) (fun _ J off =>
      (∀ q, J = .cup q → ∃ ks, tableOracle (𝐭𝐮) val off = cupSegs ks ∧ segWord (𝐏₀) ks = portWordAt (𝐰) q) ∧
      (∀ q, J = .cap q → railWord rail (portWordAt (𝐰) q) = false →
        ∃ ks, tableOracle (𝐭𝐮) val off = capSegs ks ∧ segWord (𝐏₀) ks = portWordAt (𝐰) q)) 1 c 0 := by
    apply wordNodesFit_of_shapesAt TL 𝒳 _ _ 1 c 0
    apply shapesAt_of_wordNodes _ c 0 0
    intro o ho
    have hp := portsBelow_of_mem_wordNodes ws.length c 0 0 hports o ho
    have hpw : ∀ q : ℕ × Bool, q.1 < ws.length → portWordAt (𝐰) q = portWordAt ws q := fun q hq => by
      obtain ⟨M', hM⟩ := erase_extras_append Pd lab c Q hPd
      rw [hM]
      exact portWordAt_append ws _ hq
    have hval : tableOracle (𝐭𝐮) val o.1 = (privTurnAt ws rail trL slL dlL cb Pd.length o.1 o.2.2).map val := by
      unfold tableOracle
      rw [lookup_privTurns ws rail trL slL dlL cb Pd.length c ho, Option.getD_some]
    refine ⟨fun q hq => ?_, fun q hq hr => ?_⟩
    · rw [hq] at hp
      refine ⟨[(segNode ws Pd.length o.1 q, q.2, val o.1)], ?_,
        segWord_segNode_privP0 C f conj ws Pd lab c Q hPd ho (Or.inl hq) hp _⟩
      rw [hval, hq]
      simp only [privTurnAt, wordTurnAt]
      rw [map_cupSegs]
      rfl
    · rw [hq] at hp
      refine ⟨[(segNode ws Pd.length o.1 q, q.2, val o.1)], ?_,
        segWord_segNode_privP0 C f conj ws Pd lab c Q hPd ho (Or.inr hq) hp _⟩
      rw [hpw q hp] at hr
      rw [hval, hq]
      simp only [privTurnAt, hr, Bool.false_eq_true, ↓reduceIte, wordTurnAt]
      rw [map_cupSegs]
      simp [cupSegs, capSegs]
  refine WordNodesFit.mono (fun ρ J off h => ?_) 1 c 0
    (WordNodesFit.and 1 c 0 (WordNodesFit.and 1 c 0 hs hl) htrI)
  obtain ⟨⟨⟨hcu, hca⟩, hli⟩, htr⟩ := h
  refine ⟨hcu, hca, fun q hq => ?_, htr⟩
  have hq' : J = .cup q ∨ J = .cap q := by rcases hq with h | ⟨h, -⟩ <;> simp [h]
  unfold tableOracle
  rw [SymPlGH.Record.Direct.decoSelLetters_map]
  exact hli q hq'

/-- **The oracle of the base has the typed letters and the shapes of its values at every word node, the read caps off
the rail words included** (the premises `hO` of `privQS_nodesFit` and of the shapes at the read caps
`nodesFit_capShapeQ`): from the shapes of the table values (`privRoot_shapeAt_privTurns`) by
`wordNodesFit_turnLettersT_oracleShapeT`, the oracle being the typed oracle at the offsets of the word nodes
(`routeOracleExt_of_lt`). -/
theorem privRoot_typed_privTurns [RT.PrincipalReaders]
    (hmate : ∀ y, TL.σ ((𝒳).letterOf (dualLetter y)) = (TL.σ ((𝒳).letterOf y))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (TL.σ ((𝒳).letterOf x) * l) = dualLetter (tl x l))
    (hPd : eraseDecorated Pd = ws) (hports : c.PortsBelow ws.length)
    (htab : ∀ l s t, ∀ (E : Σ u v, OExpr (C.datum f conj).signature u v) (ps : List ℕ),
      CExpr.expandVars 𝒳 ws (.table l s t) = some (E, ps) →
        Expr.readLetters E.2.2 = islReads trL slL dlL (𝒳).letterOf l (portWordAt ws t))
    (hlp : ∀ e ∈ wordNodesFrom c 0 0, ∀ l s t, e.2.2 = .table l s t → l ≠ trL →
      IslNodes ws slL dlL cb (𝐏₀) e.1 l t)
    (Ir : ℕ → DecoSel RT RT.Perms)
    (htrI : WordNodesFit TL 𝒳 (𝐰) (fun ρ J off => ∀ l s t, J = .table l s t → l = trL →
      ∃ i g fb, Ir off = .ref i g fb ∧
        pw (eraseDecorated (typedDecoProgram TL (𝒳).letterOf tl (𝐏₀))) i (!fb) =
          typedWordAt TL (𝒳).letterOf tl (portWordAt (𝐰) s)
            (leftLift TL.σ ((portWordAt (𝐰) s).map (𝒳).letterOf) ρ)) 1 c 0)
    (isLeaf : ℕ → Bool) (D : DecoReading RT)
    {E : Σ u v, OExpr (C.datum f conj).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars 𝒳 (𝐰) c = some (E, ps)) :
    WordNodesFit TL 𝒳 (𝐰) (fun ρ J off => (∀ q, J = .cap q → railWord rail (portWordAt (𝐰) q) = false) →
      TurnLettersT TL (𝒳).letterOf tl (𝐰) D.lo (typedDecoProgram TL (𝒳).letterOf tl (𝐏₀)) D J ρ
          (routeOracleExt C f conj rail table TL hreaders₀ (𝐰) (𝐏₀) (𝐭𝐮) val isLeaf c off) ∧
        OracleShapeT TL (𝒳).letterOf tl (𝐰) (typedDecoProgram TL (𝒳).letterOf tl (𝐏₀)) trL (fun _ => false) Ir J ρ
          off (routeOracleExt C f conj rail table TL hreaders₀ (𝐰) (𝐏₀) (𝐭𝐮) val isLeaf c off)) 1 c 0 := by
  have h := wordNodesFit_turnLettersT_oracleShapeT (T := TL) (hreaders := hreaders₀) tl 𝒳 hmate hdual trL
    (fun q => railWord rail (portWordAt (𝐰) q) = false) Ir (𝐏₀) D (turnCoords 𝒳 𝒸 (𝐰)) (tableOracle (𝐭𝐮) val) c
    (privRoot_shapeAt_privTurns C f conj rail table TL ws trL slL dlL cb tl val Pd lab c Q hmate hPd hports htab hlp
      Ir htrI hE)
  refine WordNodesFit.imp_lt TL 𝒳 (𝐰) 1 c 0 (fun ρ J k _ hk h' hok => ?_) h
  rw [routeOracleExt_of_lt C f conj rail table TL hreaders₀ (𝐰) (𝐏₀) (𝐭𝐮) val isLeaf c (by omega)]
  exact h' hok

end SymPlGH.Paper.Section14Record
