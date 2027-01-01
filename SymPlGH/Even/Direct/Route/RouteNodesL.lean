module

public import SymPlGH.Even.Direct.NodeStrandShapes
public import SymPlGH.Even.Direct.Typed.TypedNodesReplay
public import SymPlGH.Evaluation.Odd.Record.LiftedStrandLinks

/-!
# The nodes of a drawing at the lifts are anchored by their strands

Section 14 (every strand of the expansion has a chosen start, at an end or at a cut of a circle, with a variable
`x_τ`; a strand is a path through the nodes with one start; the reads at the strand starts), read in the labelled
frame of Section 13: the nodes of the drawing are read at a right lift, twisted or not.

Every port piece reaches the start of its label when the two pieces of a letter are joined by the cap of its ribbon, a
passage joins pieces of its two letters, two old letters with one label are joined by passages and every label has a
start at a piece of one of its letters, the ribbons at any addresses (`portPieces_anchored_of`). A node read through its
reads whose turn slots are joined to its outputs and whose tables satisfy their links at every lift satisfies the
invariant of the elimination at the lifts with the links and starts of the strands of the node with its reads
(`nodeOKL_reads`). Data in order at every node, with disjoint owned sides, give the invariant of the elimination at the
lifts at the nodes of the drawing with the passages linked, a start for every label and the internal pieces joined
(`anchoring_of_vertexDataL`, `nodesL_anchoring`). After an elimination that empties every row every owned piece reaches
a start (`nodes_pieces_anchored`), so the closed eliminated network has anchored turn slots at every right lift
(`anchoredCL_drawing`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The port pieces of a drawing reach the starts of their labels -/

section PortPieces

variable {K : Type} [Field K] [StarRing K] (Tab : ReplayTable K) (listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (p : MacroState)

/-- **The piece at an index of a row is a piece of the place at that index**, when the lengths of the ribbons are
those of their words. -/
theorem pieceOf_placeAt (len : ℕ → ℕ) {v : MacroVertex} (hlen : ∀ q ∈ v.2, len q.1 = (macroWord p.1 q.1).length)
    {j : ℕ} (hj : j < (v.2.flatMap (portPlaces p)).length) :
    (pieceOf len v.2 j).2 = ((placeAt p v j).1, (placeAt p v j).2) := by
  have hrl : j < rowLen len v.2 := by
    have : (v.2.flatMap (portPlaces p)).length = rowLen len v.2 := by
      simp only [rowLen, List.length_flatMap, length_portPlaces]
      congr 1
      exact List.map_congr_left fun q hq => (hlen q hq).symm
    omega
  have hg := getElem?_flatMap_portPlaces_pieceOf p len v.2 j hlen hrl
  simp only [placeAt, List.getD_eq_getElem?_getD, hg, Option.getD_some]

/-- **Every port piece reaches the start of its label**, the ribbons at the addresses `A` (Section 14): the two pieces
of a letter of the drawing are joined by the cap of its ribbon, a passage of the drawing joins pieces of its two
letters, two old letters with one label are joined by passages, and the label has a start at a piece of one of its
letters. -/
theorem portPieces_anchored_of (well : p.1.WellFormed) (A : ℕ → ℕ) (pc : MacroVertex → ℕ → Bool × ℕ × ℕ)
    (hpc : ∀ v ∈ p.1.2.2, ∀ j, j < (v.2.flatMap (portPlaces p)).length →
      (pc v j).2 = (A (placeAt p v j).1, (placeAt p v j).2))
    (hLC : LabelComponents Tab listOne tsrc p) (hold : ∀ y ∈ drawingPositions p.1, OldPlace Tab p y)
    (hlab : ∀ y ∈ drawingPositions p.1, (positionLabel p y).isSome)
    (Rel : Bool × ℕ × ℕ → Bool × ℕ × ℕ → Prop) (starts : List (Bool × ℕ × ℕ))
    (hcap : ∀ e ∈ p.1.ribbonNames, ∀ i < (macroWord p.1 e).length, Rel (false, A e, i) (true, A e, i))
    (P1 : ∀ v ∈ p.1.2.2, ∀ x y, OldPlace Tab p x → OldPlace Tab p y → PassesAt Tab listOne tsrc p v x y →
      ∃ j j', j < (v.2.flatMap (portPlaces p)).length ∧ j' < (v.2.flatMap (portPlaces p)).length ∧
        placeAt p v j = x ∧ placeAt p v j' = y ∧ Relation.EqvGen Rel (pc v j) (pc v j'))
    (P2 : ∀ l, (∃ y ∈ drawingPositions p.1, positionLabel p y = some l) → ∃ u ∈ p.1.2.2, ∃ j,
      j < (u.2.flatMap (portPlaces p)).length ∧ positionLabel p (placeAt p u j) = some l ∧ pc u j ∈ starts) :
    ∀ e ∈ p.1.ribbonNames, ∀ (b : Bool) (i : ℕ), i < (macroWord p.1 e).length →
      ∃ s ∈ starts, Relation.EqvGen Rel (b, A e, i) s := by
  intro e he b i hi
  have hxd : (e, i) ∈ drawingPositions p.1 := mem_drawingPositions he hi
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (hlab _ hxd)
  obtain ⟨u, hu, j, hj, hlu, hsu⟩ := P2 l ⟨_, hxd, hl⟩
  have hmemD : ∀ {v : MacroVertex}, v ∈ p.1.2.2 → ∀ {x : ℕ × ℕ}, x ∈ v.2.flatMap (portPlaces p) →
      x ∈ drawingPositions p.1 := fun hv x hx => by
    obtain ⟨q, hq, hxq⟩ := List.mem_flatMap.mp hx
    obtain ⟨h1, h2⟩ := mem_portPlaces hxq
    have : x = (x.1, x.2) := rfl
    rw [this, h1]
    exact mem_drawingPositions (well.ports _ hv q hq) (h1 ▸ h2)
  have hxu : placeAt p u j ∈ drawingPositions p.1 := by
    refine hmemD hu ?_
    rw [show placeAt p u j = (u.2.flatMap (portPlaces p))[j] by
      simp only [placeAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]]
    exact List.getElem_mem hj
  have hconn := hLC.1 _ hxd _ hxu (hold _ hxd) (hold _ hxu) l hl hlu
  refine ⟨_, hsu, eqvGen_lift_pieces Rel (Passes Tab listOne tsrc p) (fun x => x ∈ drawingPositions p.1)
    (fun x q => q.2 = (A x.1, x.2))
    (fun x y hxy => by
      obtain ⟨hox, hoy, v, hv, hpa⟩ := hxy
      obtain ⟨a, ha, -⟩ := hoy
      have hlt : y.2 < (macroWord p.1 y.1).length := (List.getElem?_eq_some_iff.mp ha).1
      obtain ⟨h1, h2⟩ := passesAt_mem Tab listOne tsrc p hpa hlt
      exact ⟨hmemD hv h1, hmemD hv h2⟩)
    (fun x _ => ⟨(false, A x.1, x.2), rfl⟩)
    (fun x hx q q' hq hq' => by
      obtain ⟨b1, q2⟩ := q
      obtain ⟨b2, q2'⟩ := q'
      simp only at hq hq'
      subst hq hq'
      obtain ⟨e', j', hj', rfl⟩ : ∃ e' j', j' < (macroWord p.1 e').length ∧ x = (e', j') := by
        obtain ⟨e', he', hx'⟩ := List.mem_flatMap.mp hx
        obtain ⟨j', hj', rfl⟩ := List.mem_map.mp hx'
        exact ⟨e', j', List.mem_range.mp hj', rfl⟩
      have he' : e' ∈ p.1.ribbonNames := by
        obtain ⟨e'', he'', hx'⟩ := List.mem_flatMap.mp hx
        obtain ⟨_, _, h⟩ := List.mem_map.mp hx'
        rw [← (Prod.mk.inj h).1]
        exact he''
      cases b1 <;> cases b2
      · exact Relation.EqvGen.refl _
      · exact Relation.EqvGen.rel _ _ (hcap e' he' j' hj')
      · exact (Relation.EqvGen.rel _ _ (hcap e' he' j' hj')).symm _ _
      · exact Relation.EqvGen.refl _)
    (fun x y hxy => by
      obtain ⟨hox, hoy, v, hv, hpa⟩ := hxy
      obtain ⟨jx, jy, hjx, hjy, hpx, hpy, hrel⟩ := P1 v hv x y hox hoy hpa
      refine ⟨pc v jx, pc v jy, ?_, ?_, hrel⟩
      · rw [hpc v hv jx hjx, hpx]
      · rw [hpc v hv jy hjy, hpy])
    hconn hxd _ _ rfl (hpc u hu j hj)⟩

/-- **Every owned piece of the nodes of a drawing reaches a start** after an elimination that empties every row
(Lemma 14.34): a port piece through its label, a piece of an internal side through its node to a start or to a port
piece; the caps of the removed ribbons join the two pieces of every letter. -/
theorem nodes_pieces_anchored {L : ExactFieldPresentation} {R : RecordDatum L}
    (expr : MacroVertex → CExpr R.signature) (e0 : ℕ)
    (addr : ℕ → ℕ) (k : ℕ) (len : ℕ → ℕ) (well : p.1.WellFormed) (opp : p.1.OppositeEnds)
    (hlen : ∀ e, len e = (macroWord p.1 e).length)
    (hLC : LabelComponents Tab listOne tsrc p) (hold : ∀ y ∈ drawingPositions p.1, OldPlace Tab p y)
    (hlab : ∀ y ∈ drawingPositions p.1, (positionLabel p y).isSome)
    (hrows : ∀ x ∈ eliminate e0 addr k (drawingNodes p.1 expr), x.1 = [])
    (own : List (Bool × ℕ)) (links : List ((Bool × ℕ × ℕ) × (Bool × ℕ × ℕ))) (starts : List (Bool × ℕ × ℕ))
    (P1 : ∀ v ∈ p.1.2.2, ∀ x y, OldPlace Tab p x → OldPlace Tab p y → PassesAt Tab listOne tsrc p v x y →
      ∃ j j', j < (v.2.flatMap (portPlaces p)).length ∧ j' < (v.2.flatMap (portPlaces p)).length ∧
        placeAt p v j = x ∧ placeAt p v j' = y ∧
        Relation.EqvGen (fun a b => (a, b) ∈ links) (pieceOf len v.2 j) (pieceOf len v.2 j'))
    (P2 : ∀ l, (∃ y ∈ drawingPositions p.1, positionLabel p y = some l) → ∃ u ∈ p.1.2.2, ∃ j,
      j < (u.2.flatMap (portPlaces p)).length ∧ positionLabel p (placeAt p u j) = some l ∧
        pieceOf len u.2 j ∈ starts)
    (N1 : ∀ q : Bool × ℕ × ℕ, sideOf q ∈ own → (¬ ∃ v ∈ p.1.2.2, ∃ q' ∈ v.2, sideOf q = (q'.2, q'.1)) →
      q.2.2 < len q.2.1 → (∃ s ∈ starts, Relation.EqvGen (fun a b => (a, b) ∈ links) q s) ∨
        ∃ v ∈ p.1.2.2, ∃ j, j < (v.2.flatMap (portPlaces p)).length ∧
          Relation.EqvGen (fun a b => (a, b) ∈ links) q (pieceOf len v.2 j)) :
    ∀ q : Bool × ℕ × ℕ, sideOf q ∈ own → q.2.2 < len q.2.1 →
      ∃ s ∈ starts, Relation.EqvGen (fun a b => (a, b) ∈ links ++
        (elimRibbons e0 addr k (drawingNodes p.1 expr)).flatMap fun e => capLinks e (len e)) q s := by
  set Rel : Bool × ℕ × ℕ → Bool × ℕ × ℕ → Prop := fun a b => (a, b) ∈ links ++
    (elimRibbons e0 addr k (drawingNodes p.1 expr)).flatMap fun e => capLinks e (len e) with hRel
  have hsub : ∀ a b, (a, b) ∈ links → Rel a b := fun a b h => List.mem_append_left _ h
  have hcap : ∀ e ∈ p.1.ribbonNames, ∀ i < (macroWord p.1 e).length, Rel (false, id e, i) (true, id e, i) := by
    intro e he i hi
    obtain ⟨v, hv, hev⟩ := List.mem_flatMap.mp (opp e he).1
    have hmem : (v.2, expr v) ∈ drawingNodes p.1 expr := List.mem_map.mpr ⟨v, hv, rfl⟩
    have hrib := mem_elimRibbons_of_rows e0 addr k _ hrows _ hmem (e, false) hev
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, hrib, ?_⟩)
    exact List.mem_map.mpr ⟨i, List.mem_range.mpr (by rw [hlen]; exact hi), rfl⟩
  have hlenv : ∀ v ∈ p.1.2.2, ∀ q ∈ v.2, len q.1 = (macroWord p.1 q.1).length := fun _ _ q _ => hlen q.1
  have hport := portPieces_anchored_of Tab listOne tsrc p well id (fun v j => pieceOf len v.2 j)
    (fun v hv j hj => pieceOf_placeAt p len (hlenv v hv) hj) hLC hold hlab Rel starts hcap
    (fun v hv x y hox hoy h => by
      obtain ⟨j, j', hj, hj', hx, hy, hrel⟩ := P1 v hv x y hox hoy h
      exact ⟨j, j', hj, hj', hx, hy, eqvGen_of_imp hsub hrel⟩) P2
  have hrow : ∀ v ∈ p.1.2.2, ∀ j, j < (v.2.flatMap (portPlaces p)).length →
      ∃ s ∈ starts, Relation.EqvGen Rel (pieceOf len v.2 j) s := by
    intro v hv j hj
    have hpe := pieceOf_placeAt p len (hlenv v hv) hj
    have hmem : placeAt p v j ∈ v.2.flatMap (portPlaces p) := by
      rw [show placeAt p v j = (v.2.flatMap (portPlaces p))[j] by
        simp only [placeAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]]
      exact List.getElem_mem hj
    obtain ⟨q', hq', hxq⟩ := List.mem_flatMap.mp hmem
    obtain ⟨h1, h2⟩ := mem_portPlaces hxq
    have he : (placeAt p v j).1 ∈ p.1.ribbonNames := h1 ▸ well.ports _ hv q' hq'
    obtain ⟨s, hs, hrel⟩ := hport _ he (pieceOf len v.2 j).1 (placeAt p v j).2 (h1 ▸ h2)
    refine ⟨s, hs, ?_⟩
    have : pieceOf len v.2 j = ((pieceOf len v.2 j).1, (placeAt p v j).1, (placeAt p v j).2) := by
      rw [← hpe]
    rw [this]
    exact hrel
  intro q hown hlt
  by_cases hp : ∃ v ∈ p.1.2.2, ∃ q' ∈ v.2, sideOf q = (q'.2, q'.1)
  · obtain ⟨v, hv, q', hq', hside⟩ := hp
    obtain ⟨b, e', i⟩ := q
    simp only [sideOf, Prod.mk.injEq] at hside
    obtain ⟨rfl, rfl⟩ := hside
    have he : q'.1 ∈ p.1.ribbonNames := well.ports _ hv q' hq'
    rw [hlen] at hlt
    exact hport q'.1 he q'.2 i hlt
  · rcases N1 q hown hp hlt with ⟨s, hs, hrel⟩ | ⟨v, hv, j, hj, hrel⟩
    · exact ⟨s, hs, eqvGen_of_imp hsub hrel⟩
    · obtain ⟨s, hs, hrel'⟩ := hrow v hv j hj
      exact ⟨s, hs, (eqvGen_of_imp hsub hrel).trans _ _ _ hrel'⟩

end PortPieces

/-! ## A node with its reads at the lifts -/

section NodeReadsL

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (TL : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (TL.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (inProgram outP : CExpr R₀.signature → H)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))

omit [Group H] in
/-- **The tables satisfy their links at every lift exactly when every table node does.** -/
theorem tablesOKL_iff : ∀ c : CExpr R₀.signature,
    LiftedLetters.TablesOKL X ws letterCup tabC tabF tabOrig tabSteps c ↔
      ∀ x ∈ CExpr.tableNodesT c, LiftedLetters.TableAgreeL X ws letterCup tabC tabF tabOrig tabSteps x.1 x.2.1 x.2.2
  | .occ _ => by simp [LiftedLetters.TablesOKL, CExpr.tableNodesT]
  | .read _ => by simp [LiftedLetters.TablesOKL, CExpr.tableNodesT]
  | .select _ => by simp [LiftedLetters.TablesOKL, CExpr.tableNodesT]
  | .identity _ => by simp [LiftedLetters.TablesOKL, CExpr.tableNodesT]
  | .cup _ => by simp [LiftedLetters.TablesOKL, CExpr.tableNodesT]
  | .cap _ => by simp [LiftedLetters.TablesOKL, CExpr.tableNodesT]
  | .table l s t => by simp [LiftedLetters.TablesOKL, CExpr.tableNodesT]
  | .comp f g => by
      simp only [LiftedLetters.TablesOKL, CExpr.tableNodesT, List.mem_append, or_imp, forall_and,
        tablesOKL_iff f, tablesOKL_iff g]
  | .tensor f g => by
      simp only [LiftedLetters.TablesOKL, CExpr.tableNodesT, List.mem_append, or_imp, forall_and,
        tablesOKL_iff f, tablesOKL_iff g]

omit [Group H] in
/-- **The reads of a node satisfy the links of its tables at every lift** when the node does: they add no table. -/
theorem tablesOKL_withReads (letter : ℕ × Bool → Fin R₀.letters) (endOf : ℕ → Bool) (e0 : ℕ) (addr : ℕ → ℕ)
    (row : List (ℕ × Bool)) (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr R₀.signature)
    (h : LiftedLetters.TablesOKL X ws letterCup tabC tabF tabOrig tabSteps c) :
    LiftedLetters.TablesOKL X ws letterCup tabC tabF tabOrig tabSteps
      (withReads letter endOf e0 addr row pieces c) := by
  rw [tablesOKL_iff, tableNodesT_withReads]
  exact (tablesOKL_iff X ws letterCup tabC tabF tabOrig tabSteps c).mp h

/-- **A node read through its reads satisfies the invariant at the lifts with the links of its strands** (Section 14
in the labelled frame of Section 13): with the sides of its ports, a link between the pieces of every two related
letters of its row and a start at the piece of every letter joined to a text variable, in the strand graph of the node
with its reads. The node reads no input, carries the letters of its row, is typed by letters, its turn
slots are joined to its outputs and its tables satisfy their links at every lift. -/
theorem nodeOKL_reads (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (letter : ℕ × Bool → Fin R₀.letters) (endOf : ℕ → Bool) (e0 : ℕ) (addr : ℕ → ℕ) (row : List (ℕ × Bool))
    (nd : row.Nodup) (he0 : portWordAt ws (e0, false) = []) (pieces : List (StrandStart × (ℕ × ℕ × ℕ)))
    (hpieces : ∀ st ∈ pieces, readPort endOf st ∈ row → ReadCut X ws addr letter endOf st)
    (c : CExpr R₀.signature) (hin : inLen ws c = 0)
    (hout : outLettersC X ws c = (rowWord ws addr row).map X.letterOf) (htyp : LetTyped X ws c)
    (hturn : TurnsJoinedL (StrandLink X ws letterCup carries tabOrig tabSteps c) (nTurns X ws letterCup c)
      (rowWord ws addr row).length) (hports : nTurns X ws letterCup c = 0 ∨ row ≠ [])
    (htabs : LiftedLetters.TablesOKL X ws letterCup tabC tabF tabOrig tabSteps c)
    (len : ℕ → ℕ) (hl : ∀ q ∈ row, len q.1 = (portWordAt ws (portAt addr q)).length) :
    LiftedLetters.NodeOKL TL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF len
      (row.map fun q => (q.2, q.1))
      (nodeLinks len row
        (StrandLink X ws letterCup carries tabOrig tabSteps (withReads letter endOf e0 addr row pieces c)))
      (nodeStarts len row
        (StrandLink X ws letterCup carries tabOrig tabSteps (withReads letter endOf e0 addr row pieces c)) ++
        LiftedLetters.fixStarts len row)
      (row, withReads letter endOf e0 addr row pieces c) := by
  set c' := withReads letter endOf e0 addr row pieces c with hc'
  have hL := withReads_links X ws letterCup carries tabOrig tabSteps letter endOf e0 addr row he0 pieces c hpieces hout
  have hin' : inLen ws c' = 0 := (inLen_withReads ws letter endOf e0 addr row pieces c).trans hin
  have hout' : outLettersC X ws c' = (rowWord ws addr row).map X.letterOf := hL.1.trans hout
  have htyp' : LetTyped X ws c' := letTyped_withReads X ws letter endOf e0 addr row he0 pieces c hpieces hout htyp
  have hturn' : TurnsJoinedL (StrandLink X ws letterCup carries tabOrig tabSteps c') (nTurns X ws letterCup c')
      (rowWord ws addr row).length := by
    rw [hc', nTurns_withReads X ws letterCup addr letter endOf e0 row pieces c]
    exact hturn.mono hL.2.1
  have htabs' := tablesOKL_withReads X ws letterCup tabC tabF tabOrig tabSteps letter endOf e0 addr row pieces c htabs
  have hslots : LiftedLetters.SlotsFollowOutputsL TL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC
      tabF c' (rowWord ws addr row) := by
    obtain ⟨src, hlink⟩ := hturn'
    exact LiftedLetters.slots_of_turnsL couponLettersL c' _ hin' hout' htyp' htabs' src hlink
  have hlenW : (rowWord ws addr row).length = rowLen len row := by
    unfold rowWord rowLen
    rw [List.length_flatMap]
    congr 1
    exact List.map_congr_left fun q hq => (hl q hq).symm
  exact LiftedLetters.nodeOKL_of_slots_strands len couponLettersL row nd c' _ hlenW htyp' htabs' hslots
    (by rw [hc', nTurns_withReads X ws letterCup addr letter endOf e0 row pieces c]; exact hports)

end NodeReadsL

/-! ## The nodes of a drawing at the lifts -/

section DrawingL

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (TL : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (TL.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (inProgram outP : CExpr R₀.signature → H)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram) (addr : ℕ → ℕ)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))
  {K : Type} [Field K] [StarRing K] (Tab : ReplayTable K) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)
  (p : MacroState) (expr : MacroVertex → CExpr R₀.signature) (len : ℕ → ℕ)

/-- **The data of a node at the lifts are in order** (Section 14): the node satisfies the invariant of the
elimination at the lifts with them, owns the sides of its ports, links the pieces of the two old letters of every
passage through it, joins every piece of an owned side off its ports to one of its starts or to a port piece, and has
a start at the piece of every letter it reads. -/
def VertexDataOKL (readAt : MacroVertex → ℕ → Prop) (v : MacroVertex) (dv : VertexData) : Prop :=
  LiftedLetters.NodeOKL TL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF len dv.1 dv.2.1
      dv.2.2 (v.2, expr v) ∧
    (∀ q ∈ v.2, (q.2, q.1) ∈ dv.1) ∧
    (∀ x y, OldPlace Tab p x → OldPlace Tab p y → PassesAt Tab listOne tsrc p v x y →
      ∃ j j', j < (v.2.flatMap (portPlaces p)).length ∧ j' < (v.2.flatMap (portPlaces p)).length ∧
        placeAt p v j = x ∧ placeAt p v j' = y ∧
        Relation.EqvGen (fun a b => (a, b) ∈ dv.2.1) (pieceOf len v.2 j) (pieceOf len v.2 j')) ∧
    (∀ q : Bool × ℕ × ℕ, sideOf q ∈ dv.1 → (¬ ∃ q' ∈ v.2, sideOf q = (q'.2, q'.1)) →
      q.2.2 < len q.2.1 → (∃ s ∈ dv.2.2, Relation.EqvGen (fun a b => (a, b) ∈ dv.2.1) q s) ∨
        ∃ j, j < (v.2.flatMap (portPlaces p)).length ∧
          Relation.EqvGen (fun a b => (a, b) ∈ dv.2.1) q (pieceOf len v.2 j)) ∧
    (∀ j, j < (v.2.flatMap (portPlaces p)).length → readAt v j → pieceOf len v.2 j ∈ dv.2.2)

/-- **The facts of the nodes at the lifts for the anchoring** (Section 14): when the nodes have data in order with
disjoint owned sides, fitting lengths and read caps at their ports, and every label of a position of the drawing is
read at a letter of a node carrying it, then the nodes satisfy the invariant of the elimination at the lifts with the
joined data; the pieces of the two old letters of every passage are linked; every label has a start at a piece of one
of its letters; and every owned piece off the ports reaches a start or a port piece. -/
theorem anchoring_of_vertexDataL (readAt : MacroVertex → ℕ → Prop)
    (hP2 : ∀ l, (∃ y ∈ drawingPositions p.1, positionLabel p y = some l) → ∃ u ∈ p.1.2.2, ∃ j,
      j < (u.2.flatMap (portPlaces p)).length ∧ positionLabel p (placeAt p u j) = some l ∧ readAt u j)
    (dat : MacroVertex → VertexData)
    (hok : ∀ v ∈ p.1.2.2, VertexDataOKL TL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF Tab
      listOne tsrc p expr len readAt v (dat v))
    (hdisj : p.1.2.2.Pairwise (fun v w => ∀ s ∈ (dat v).1, s ∉ (dat w).1))
    (hlen : ∀ v ∈ p.1.2.2, LenFits ws len addr v.2)
    (hcaps : ∀ v ∈ p.1.2.2, CapsRead X ws letterCup addr v.2) :
    ∃ (own : List (Bool × ℕ)) (links : List ((Bool × ℕ × ℕ) × (Bool × ℕ × ℕ))) (starts : List (Bool × ℕ × ℕ)),
      LiftedLetters.ElimOKL TL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF len addr own links
        starts (drawingNodes p.1 expr) ∧
      (∀ v ∈ p.1.2.2, ∀ x y, OldPlace Tab p x → OldPlace Tab p y → PassesAt Tab listOne tsrc p v x y →
        ∃ j j', j < (v.2.flatMap (portPlaces p)).length ∧ j' < (v.2.flatMap (portPlaces p)).length ∧
          placeAt p v j = x ∧ placeAt p v j' = y ∧
          Relation.EqvGen (fun a b => (a, b) ∈ links) (pieceOf len v.2 j) (pieceOf len v.2 j')) ∧
      (∀ l, (∃ y ∈ drawingPositions p.1, positionLabel p y = some l) → ∃ u ∈ p.1.2.2, ∃ j,
        j < (u.2.flatMap (portPlaces p)).length ∧ positionLabel p (placeAt p u j) = some l ∧
          pieceOf len u.2 j ∈ starts) ∧
      (∀ q : Bool × ℕ × ℕ, sideOf q ∈ own → (¬ ∃ v ∈ p.1.2.2, ∃ q' ∈ v.2, sideOf q = (q'.2, q'.1)) →
        q.2.2 < len q.2.1 → (∃ s ∈ starts, Relation.EqvGen (fun a b => (a, b) ∈ links) q s) ∨
          ∃ v ∈ p.1.2.2, ∃ j, j < (v.2.flatMap (portPlaces p)).length ∧
            Relation.EqvGen (fun a b => (a, b) ∈ links) q (pieceOf len v.2 j)) := by
  have hlk : ∀ v ∈ p.1.2.2, ∀ x ∈ (dat v).2.1, x ∈ p.1.2.2.flatMap fun w => (dat w).2.1 :=
    fun v hv x hx => List.mem_flatMap.mpr ⟨v, hv, hx⟩
  have hst : ∀ v ∈ p.1.2.2, ∀ x ∈ (dat v).2.2, x ∈ p.1.2.2.flatMap fun w => (dat w).2.2 :=
    fun v hv x hx => List.mem_flatMap.mpr ⟨v, hv, hx⟩
  refine ⟨p.1.2.2.flatMap fun w => (dat w).1, p.1.2.2.flatMap fun w => (dat w).2.1,
    p.1.2.2.flatMap fun w => (dat w).2.2, ⟨p.1.2.2.map dat, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · unfold drawingNodes
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact List.forall₂_same.mpr fun v hv => (hok v hv).1
  · rw [List.pairwise_map]
    exact hdisj
  · intro x hx
    unfold drawingNodes at hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    exact hlen v hv
  · intro x hx
    unfold drawingNodes at hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    exact hcaps v hv
  · intro l hl
    obtain ⟨v, hv, hlv⟩ := List.mem_flatMap.mp hl
    exact ⟨dat v, List.mem_map_of_mem hv, hlv⟩
  · intro s hs
    obtain ⟨v, hv, hsv⟩ := List.mem_flatMap.mp hs
    exact ⟨dat v, List.mem_map_of_mem hv, hsv⟩
  · intro dt hdt q hq
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hdt
    exact List.mem_flatMap.mpr ⟨v, hv, hq⟩
  · intro v hv x y ho ho' hpa
    obtain ⟨j, j', hj, hj', hx, hy, hrel⟩ := (hok v hv).2.2.1 x y ho ho' hpa
    exact ⟨j, j', hj, hj', hx, hy, eqvGen_mem_mono (hlk v hv) hrel⟩
  · intro l hl
    obtain ⟨u, hu, j, hj, hlab, hrd⟩ := hP2 l hl
    exact ⟨u, hu, j, hj, hlab, hst u hu _ ((hok u hu).2.2.2.2 j hj hrd)⟩
  · intro q hq hport hlt
    obtain ⟨v, hv, hqv⟩ := List.mem_flatMap.mp hq
    have hnp : ¬ ∃ q' ∈ v.2, sideOf q = (q'.2, q'.1) := fun ⟨q', hq', he⟩ => hport ⟨v, hv, q', hq', he⟩
    rcases (hok v hv).2.2.2.1 q hqv hnp hlt with ⟨s, hs, hrel⟩ | ⟨j, hj, hrel⟩
    · exact Or.inl ⟨s, hst v hv s hs, eqvGen_mem_mono (hlk v hv) hrel⟩
    · exact Or.inr ⟨v, hv, j, hj, eqvGen_mem_mono (hlk v hv) hrel⟩

/-- **A node read through its reads has data in order at the lifts from its strands** (Section 14): the sides of its
ports, a link between the pieces of every two related letters of its row and a start at the piece of every letter
joined to a text variable, in the strand graph of the node with its reads; when the node reads no input, carries the
letters of its row, is typed by letters, has its turn slots joined to its outputs and tables satisfying their links at
every lift, and the two letters of every passage through it are related. -/
theorem vertexDataOKL_strands (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (letter : ℕ × Bool → Fin R₀.letters) (endOf : ℕ → Bool) (e0 : ℕ) (he0 : portWordAt ws (e0, false) = [])
    (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (hlenE : ∀ e, len e = (macroWord p.1 e).length)
    (readAt : MacroVertex → ℕ → Prop) (v : MacroVertex) (nd : v.2.Nodup)
    (hlenv : ∀ q ∈ v.2, (macroWord p.1 q.1).length = (portWordAt ws (portAt addr q)).length)
    (hpieces : ∀ st ∈ pieces, readPort endOf st ∈ v.2 → ReadCut X ws addr letter endOf st)
    (c : CExpr R₀.signature) (hexpr : expr v = withReads letter endOf e0 addr v.2 pieces c)
    (hin : inLen ws c = 0) (hout : outLettersC X ws c = (rowWord ws addr v.2).map X.letterOf)
    (htyp : LetTyped X ws c)
    (hturn : TurnsJoinedL (StrandLink X ws letterCup carries tabOrig tabSteps c) (nTurns X ws letterCup c)
      (rowWord ws addr v.2).length) (hports : nTurns X ws letterCup c = 0 ∨ v.2 ≠ [])
    (htabs : LiftedLetters.TablesOKL X ws letterCup tabC tabF tabOrig tabSteps c)
    (hP1 : ∀ x y, OldPlace Tab p x → OldPlace Tab p y → PassesAt Tab listOne tsrc p v x y →
      ∃ j j', j < (v.2.flatMap (portPlaces p)).length ∧ j' < (v.2.flatMap (portPlaces p)).length ∧
        placeAt p v j = x ∧ placeAt p v j' = y ∧
        PairJoined (StrandLink X ws letterCup carries tabOrig tabSteps (expr v)) j j')
    (hread : ∀ j, readAt v j → ∃ x ∈ readsOf ws addr endOf v.2 0 pieces, x.1 = j) :
    VertexDataOKL TL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF Tab listOne tsrc p expr len
      readAt v
      (v.2.map fun q => (q.2, q.1),
        nodeLinks len v.2 (StrandLink X ws letterCup carries tabOrig tabSteps (expr v)),
        nodeStarts len v.2 (StrandLink X ws letterCup carries tabOrig tabSteps (expr v)) ++
          LiftedLetters.fixStarts len v.2) := by
  have hrl : rowLen len v.2 = (v.2.flatMap (portPlaces p)).length := by
    simp only [rowLen, List.length_flatMap, length_portPlaces, hlenE]
  have hl : ∀ q ∈ v.2, len q.1 = (portWordAt ws (portAt addr q)).length :=
    fun q hq => (hlenE q.1).trans (hlenv q hq)
  refine ⟨?_, fun q hq => List.mem_map_of_mem hq, fun x y ho ho' hpa => ?_, fun q hq hnp _ => ?_,
    fun j hj hrd => ?_⟩
  · rw [hexpr]
    exact nodeOKL_reads TL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF tabOrig tabSteps
      couponLettersL letter endOf e0 addr v.2 nd he0 pieces hpieces c hin hout htyp hturn hports htabs len hl
  · obtain ⟨j, j', hj, hj', hx, hy, hpj⟩ := hP1 x y ho ho' hpa
    exact ⟨j, j', hj, hj', hx, hy, Relation.EqvGen.rel _ _ (mem_nodeLinks (hrl ▸ hj) (hrl ▸ hj') hpj)⟩
  · obtain ⟨q', hq', he⟩ := List.mem_map.mp hq
    exact absurd ⟨q', hq', he.symm⟩ hnp
  · obtain ⟨x, hx, rfl⟩ := hread j hrd
    obtain ⟨w, hw⟩ := readsOf_varJoined X ws letterCup carries tabOrig tabSteps letter endOf e0 addr v.2 he0 pieces c 0
      hpieces hout x hx
    rw [← hexpr] at hw
    exact List.mem_append_left _ (mem_nodeStarts (hrl ▸ hj) hw)

/-- **A node read through its reads with its strands in order at the lifts** (Section 14): the
node under its reads has its strands in order and tables satisfying their links at every lift; and the two old letters
of every passage through it are related in the strand graph of the node with its reads. -/
def NodeStrandFactsL (c : CExpr R₀.signature) (v : MacroVertex) : Prop :=
  NodeStrandShape X ws addr letterCup carries tabOrig tabSteps c v ∧
    LiftedLetters.TablesOKL X ws letterCup tabC tabF tabOrig tabSteps c ∧
    ∀ x y, OldPlace Tab p x → OldPlace Tab p y → PassesAt Tab listOne tsrc p v x y →
      ∃ j j', j < (v.2.flatMap (portPlaces p)).length ∧ j' < (v.2.flatMap (portPlaces p)).length ∧
        placeAt p v j = x ∧ placeAt p v j' = y ∧
        PairJoined (StrandLink X ws letterCup carries tabOrig tabSteps (expr v)) j j'

/-- **An owner with data in order at the lifts** (Section 14, option of internal sides): its node has data in order at
the lifts whose sides off its ports are internal sides. -/
def OwnerFormL (readAt : MacroVertex → ℕ → Prop) (intlSides : MacroVertex → List (Bool × ℕ)) (v : MacroVertex) :
    Prop :=
  ∃ dv : VertexData, VertexDataOKL TL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF Tab
      listOne tsrc p expr len readAt v dv ∧
    ∀ s ∈ dv.1, (∃ q ∈ v.2, s = (q.2, q.1)) ∨ s ∈ intlSides v

/-- **The nodes of a drawing at the lifts are anchored by their strands** (Section 14 in the labelled frame of Section
13): the nodes satisfy the invariant of the elimination at the lifts with joined owned sides, links and starts; the
pieces of the two old letters of every passage are linked; every label of a position has a start at a piece of a
letter carrying it; and every owned piece off the ports reaches a start or a port piece.
Every node is read through its reads with its strands in order at the lifts, or is an owner with data in order at the
lifts whose sides off its ports are internal; the ports of the drawing are distinct, the internal sides are off the
ports and distinct between nodes, the lengths of the ribbons are those of the words of the drawing, the caps at the
ports are read, and every label of a position is read by a node at a letter carrying it. -/
theorem nodesL_anchoring (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (letter : ℕ × Bool → Fin R₀.letters) (endOf : ℕ → Bool) (e0 : ℕ) (he0 : portWordAt ws (e0, false) = [])
    (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (hlenE : ∀ e, len e = (macroWord p.1 e).length)
    (base : MacroVertex → CExpr R₀.signature) (intlSides : MacroVertex → List (Bool × ℕ))
    (hnd : (p.1.2.2.flatMap (·.2)).Nodup)
    (hlenv : ∀ v ∈ p.1.2.2, ∀ q ∈ v.2, (macroWord p.1 q.1).length = (portWordAt ws (portAt addr q)).length)
    (hcapsU : ∀ v ∈ p.1.2.2, CapsRead X ws letterCup addr v.2)
    (hpieces : ∀ v ∈ p.1.2.2, ∀ st ∈ pieces, readPort endOf st ∈ v.2 → ReadCut X ws addr letter endOf st)
    (hexpr : ∀ v ∈ p.1.2.2, expr v = withReads letter endOf e0 addr v.2 pieces (base v))
    (hP2 : ∀ l, (∃ y ∈ drawingPositions p.1, positionLabel p y = some l) → ∃ u ∈ p.1.2.2, ∃ j,
      j < (u.2.flatMap (portPlaces p)).length ∧ positionLabel p (placeAt p u j) = some l ∧
        readIndex ws addr endOf pieces u j)
    (hint1 : ∀ v ∈ p.1.2.2, ∀ s ∈ intlSides v, ∀ w ∈ p.1.2.2, ∀ q ∈ w.2, s ≠ (q.2, q.1))
    (hint2 : p.1.2.2.Pairwise fun v w => ∀ s ∈ intlSides v, s ∉ intlSides w)
    (hv : ∀ v ∈ p.1.2.2, NodeStrandFactsL X ws addr letterCup carries tabC tabF tabOrig tabSteps Tab listOne tsrc p
        expr (base v) v ∨
      OwnerFormL TL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF Tab listOne tsrc p expr len
        (readIndex ws addr endOf pieces) intlSides v) :
    ∃ (own : List (Bool × ℕ)) (links : List ((Bool × ℕ × ℕ) × (Bool × ℕ × ℕ))) (starts : List (Bool × ℕ × ℕ)),
      LiftedLetters.ElimOKL TL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF len addr own links
        starts (drawingNodes p.1 expr) ∧
      (∀ v ∈ p.1.2.2, ∀ x y, OldPlace Tab p x → OldPlace Tab p y → PassesAt Tab listOne tsrc p v x y →
        ∃ j j', j < (v.2.flatMap (portPlaces p)).length ∧ j' < (v.2.flatMap (portPlaces p)).length ∧
          placeAt p v j = x ∧ placeAt p v j' = y ∧
          Relation.EqvGen (fun a b => (a, b) ∈ links) (pieceOf len v.2 j) (pieceOf len v.2 j')) ∧
      (∀ l, (∃ y ∈ drawingPositions p.1, positionLabel p y = some l) → ∃ u ∈ p.1.2.2, ∃ j,
        j < (u.2.flatMap (portPlaces p)).length ∧ positionLabel p (placeAt p u j) = some l ∧
          pieceOf len u.2 j ∈ starts) ∧
      (∀ q : Bool × ℕ × ℕ, sideOf q ∈ own → (¬ ∃ v ∈ p.1.2.2, ∃ q' ∈ v.2, sideOf q = (q'.2, q'.1)) →
        q.2.2 < len q.2.1 → (∃ s ∈ starts, Relation.EqvGen (fun a b => (a, b) ∈ links) q s) ∨
          ∃ v ∈ p.1.2.2, ∃ j, j < (v.2.flatMap (portPlaces p)).length ∧
            Relation.EqvGen (fun a b => (a, b) ∈ links) q (pieceOf len v.2 j)) := by
  classical
  let strandData : MacroVertex → VertexData := fun v =>
    (v.2.map fun q => (q.2, q.1),
      nodeLinks len v.2 (StrandLink X ws letterCup carries tabOrig tabSteps (expr v)),
      nodeStarts len v.2 (StrandLink X ws letterCup carries tabOrig tabSteps (expr v)) ++
        LiftedLetters.fixStarts len v.2)
  let dat : MacroVertex → VertexData := fun v =>
    if h : ¬ NodeStrandFactsL X ws addr letterCup carries tabC tabF tabOrig tabSteps Tab listOne tsrc p expr (base v)
        v ∧
      OwnerFormL TL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF Tab listOne tsrc p expr len
        (readIndex ws addr endOf pieces) intlSides v then h.2.choose else strandData v
  have hnodup : ∀ v ∈ p.1.2.2, v.2.Nodup := fun v hv => (List.nodup_flatMap.mp hnd).1 v hv
  have hok : ∀ v ∈ p.1.2.2, VertexDataOKL TL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF
      Tab listOne tsrc p expr len (readIndex ws addr endOf pieces) v (dat v) ∧
      ∀ s ∈ (dat v).1, (∃ q ∈ v.2, s = (q.2, q.1)) ∨ s ∈ intlSides v := by
    intro v hvm
    by_cases hA : NodeStrandFactsL X ws addr letterCup carries tabC tabF tabOrig tabSteps Tab listOne tsrc p expr
        (base v) v
    · have hd : dat v = strandData v := dite_eq_right fun h => h.1 hA
      rw [hd]
      obtain ⟨⟨hin, hout, htyp, hturn, hports⟩, htabs, hP1⟩ := hA
      refine ⟨vertexDataOKL_strands TL hreaders code act inProgram outP X ws addr letterCup couponOutL carries tabC tabF
        tabOrig tabSteps Tab listOne tsrc p expr len couponLettersL letter endOf e0 he0 pieces hlenE
        (readIndex ws addr endOf pieces) v (hnodup v hvm) (hlenv v hvm) (hpieces v hvm) (base v) (hexpr v hvm) hin
        hout htyp hturn hports htabs hP1 (fun j hj => hj), fun s hs => Or.inl ?_⟩
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs
      exact ⟨q, hq, rfl⟩
    · have hB := (hv v hvm).resolve_left hA
      have hc : ¬ NodeStrandFactsL X ws addr letterCup carries tabC tabF tabOrig tabSteps Tab listOne tsrc p expr
          (base v) v ∧
        OwnerFormL TL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF Tab listOne tsrc p expr len
          (readIndex ws addr endOf pieces) intlSides v := ⟨hA, hB⟩
      have hd : dat v = hc.2.choose := dite_eq_left hc
      rw [hd]
      exact hc.2.choose_spec
  refine anchoring_of_vertexDataL TL hreaders code act inProgram outP X ws addr letterCup couponOutL carries tabC tabF Tab
    listOne tsrc p expr len (readIndex ws addr endOf pieces) hP2 dat (fun v hv => (hok v hv).1) ?_
    (fun v hv q hq => (hlenE q.1).trans (hlenv v hv q hq)) hcapsU
  have hpw := (List.nodup_flatMap.mp hnd).2
  refine List.Pairwise.imp_of_mem ?_ (hpw.and hint2)
  rintro v w hvm hwm ⟨hvw, hint⟩ s hsv hsw
  rcases (hok v hvm).2 s hsv with ⟨q, hq, rfl⟩ | hiv <;> rcases (hok w hwm).2 _ hsw with ⟨q', hq', he⟩ | hiw
  · have e := Prod.mk.inj he
    have hqq : q = q' := Prod.ext e.2 e.1
    subst hqq
    exact hvw hq hq'
  · exact hint1 w hwm _ hiw v hvm q hq rfl
  · exact hint1 v hvm s hiv w hwm q' hq' he
  · exact hint s hiv hiw

end DrawingL

/-! ## The nodes of a compiled replay at the lifts -/

section ReplayL

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (TL : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (TL.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (inProgram outP : CExpr R₀.signature → H)
  (X : CompressedExpansion R₀.signature)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))
  {K : Type} [Field K] [StarRing K] (Tab : ReplayTable K) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)
  (NT : NodeTables R₀.signature) {K' : Type} [Field K'] [StarRing K'] (TR : ReplayTable K')
  (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ)
  (capOf : MacroState → ℕ → CExpr R₀.signature) (P : MacroState)

/-- **The nodes of a compiled replay are anchored by their strands at the lifts** (Section 14 in
the labelled frame of Section 13): at a well-formed drawing with opposite ends whose ribbons have their words in
the program and whose caps at the ports are read, the nodes read through their reads satisfy the invariant of the
elimination at the lifts, link their passages, start every label and join their internal pieces, when every node has
its strands in order at the lifts or is an owner in the form of internal sides off the ports and distinct between
nodes. -/
theorem nodesL_anchoring_replay (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (well : P.1.WellFormed) (opp : P.1.OppositeEnds)
    (hprog : ∀ e ∈ P.1.ribbonNames, addrOf P e < (progOf P).length ∧
      (eraseDecorated (progOf P)).word (addrOf P e) = macroWord P.1 e)
    (capN : CapsRead X (compressWords progOf addrOf P) letterCup (addrOf P) (P.1.2.2.flatMap (·.2)))
    (intlSides : MacroVertex → List (Bool × ℕ))
    (hint1 : ∀ v ∈ P.1.2.2, ∀ s ∈ intlSides v, ∀ w ∈ P.1.2.2, ∀ q ∈ w.2, s ≠ (q.2, q.1))
    (hint2 : P.1.2.2.Pairwise fun v w => ∀ s ∈ intlSides v, s ∉ intlSides w)
    (hv : ∀ v ∈ P.1.2.2, NodeStrandFactsL X (compressWords progOf addrOf P) (addrOf P) letterCup carries tabC tabF
        tabOrig tabSteps Tab listOne tsrc P (nodeExprReadsC X NT TR progOf addrOf raOf capOf P)
        (nodeExprC NT TR P.1.1 (compressWords progOf addrOf P) (addrOf P) (raOf P) (capOf P) v) v ∨
      OwnerFormL TL hreaders code act inProgram outP X (compressWords progOf addrOf P) letterCup couponOutL carries tabC tabF
        Tab listOne tsrc P (nodeExprReadsC X NT TR progOf addrOf raOf capOf P) (fun e => (macroWord P.1 e).length)
        (readIndex (compressWords progOf addrOf P) (addrOf P) (readEnd (compressDeco progOf addrOf P))
          (startPieces progOf addrOf P)) intlSides v) :
    ∃ (own : List (Bool × ℕ)) (links : List ((Bool × ℕ × ℕ) × (Bool × ℕ × ℕ))) (starts : List (Bool × ℕ × ℕ)),
      LiftedLetters.ElimOKL TL hreaders code act inProgram outP X (compressWords progOf addrOf P) letterCup couponOutL carries
        tabC tabF (fun e => (macroWord P.1 e).length) (addrOf P) own links starts
        (drawingNodes P.1 (nodeExprReadsC X NT TR progOf addrOf raOf capOf P)) ∧
      (∀ v ∈ P.1.2.2, ∀ x y, OldPlace Tab P x → OldPlace Tab P y → PassesAt Tab listOne tsrc P v x y →
        ∃ j j', j < (v.2.flatMap (portPlaces P)).length ∧ j' < (v.2.flatMap (portPlaces P)).length ∧
          placeAt P v j = x ∧ placeAt P v j' = y ∧
          Relation.EqvGen (fun a b => (a, b) ∈ links) (pieceOf (fun e => (macroWord P.1 e).length) v.2 j)
            (pieceOf (fun e => (macroWord P.1 e).length) v.2 j')) ∧
      (∀ l, (∃ y ∈ drawingPositions P.1, positionLabel P y = some l) → ∃ u ∈ P.1.2.2, ∃ j,
        j < (u.2.flatMap (portPlaces P)).length ∧ positionLabel P (placeAt P u j) = some l ∧
          pieceOf (fun e => (macroWord P.1 e).length) u.2 j ∈ starts) ∧
      (∀ q : Bool × ℕ × ℕ, sideOf q ∈ own → (¬ ∃ v ∈ P.1.2.2, ∃ q' ∈ v.2, sideOf q = (q'.2, q'.1)) →
        q.2.2 < (macroWord P.1 q.2.1).length → (∃ s ∈ starts, Relation.EqvGen (fun a b => (a, b) ∈ links) q s) ∨
          ∃ v ∈ P.1.2.2, ∃ j, j < (v.2.flatMap (portPlaces P)).length ∧
            Relation.EqvGen (fun a b => (a, b) ∈ links) q (pieceOf (fun e => (macroWord P.1 e).length) v.2 j)) := by
  set ws := compressWords progOf addrOf P with hws
  have starts : ∀ s ∈ labelStarts P, addrOf P s.1 < (progOf P).length := fun s hs =>
    (hprog s.1 (mem_drawingStarts.mp (labelStarts_mem hs)).1).1
  have inWord : ∀ s ∈ labelStarts P, s.2 < ((eraseDecorated (progOf P)).word (addrOf P s.1)).length := fun s hs => by
    rw [(hprog s.1 (mem_drawingStarts.mp (labelStarts_mem hs)).1).2]
    exact (mem_drawingStarts.mp (labelStarts_mem hs)).2
  have hword : ∀ e ∈ P.1.ribbonNames, ws.word (addrOf P e) = macroWord P.1 e :=
    fun e he => by rw [hws, compressWords_word progOf addrOf P starts (hprog e he).1, (hprog e he).2]
  have he0 : portWordAt ws ((progOf P).length, false) = [] := by
    simp only [portWordAt, Bool.false_eq_true, ↓reduceIte]
    exact compressWords_empty progOf addrOf P starts
  refine nodesL_anchoring TL hreaders code act inProgram outP X ws (addrOf P) letterCup couponOutL carries tabC tabF tabOrig
    tabSteps Tab listOne tsrc P (nodeExprReadsC X NT TR progOf addrOf raOf capOf P) (fun e => (macroWord P.1 e).length)
    couponLettersL (fun q => X.letterOf ((portWordAt ws q).headD (0, false))) (readEnd (compressDeco progOf addrOf P))
    (progOf P).length he0 (startPieces progOf addrOf P) (fun _ => rfl)
    (fun v => nodeExprC NT TR P.1.1 ws (addrOf P) (raOf P) (capOf P) v) intlSides
    (ports_nodup_of_opposite P.1 well opp) (fun v hv q hq => ?_) (fun v hv q hq => capN q (List.mem_flatMap.mpr
      ⟨v, hv, hq⟩)) (fun v _ st hst _ => ?_) (fun _ _ => rfl) (labels_read progOf addrOf P well opp hprog) hint1 hint2
    hv
  · have hr' := well.ports v hv q hq
    unfold portAt portWordAt
    split_ifs <;> simp [length_dualWord, hword q.1 hr']
  · obtain ⟨x, hx, hw⟩ := startPieces_words progOf addrOf P starts inWord st hst
    rw [← hws] at hx hw
    exact readCutAt_of_cut X ws st.2 _ x hx hw _

/-- **The closed eliminated network of a compiled replay has anchored turn slots at every right lift** (Section 14 in
the labelled frame of Section 13): its nodes are anchored by their strands at the lifts (`nodesL_anchoring_replay`),
and an elimination of `k` steps empties every row. -/
theorem anchoredCL_replay (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (hact1 : ∀ t, act t 1 = 1) (well : P.1.WellFormed) (opp : P.1.OppositeEnds)
    (hprog : ∀ e ∈ P.1.ribbonNames, addrOf P e < (progOf P).length ∧
      (eraseDecorated (progOf P)).word (addrOf P e) = macroWord P.1 e)
    (capN : CapsRead X (compressWords progOf addrOf P) letterCup (addrOf P) (P.1.2.2.flatMap (·.2)))
    (hLC : LabelComponents Tab listOne tsrc P) (hold : ∀ y ∈ drawingPositions P.1, OldPlace Tab P y)
    (hlab : ∀ y ∈ drawingPositions P.1, (positionLabel P y).isSome) (k : ℕ)
    (hrows : ∀ x ∈ eliminate (progOf P).length (addrOf P) k
      (drawingNodes P.1 (nodeExprReadsC X NT TR progOf addrOf raOf capOf P)), x.1 = [])
    (intlSides : MacroVertex → List (Bool × ℕ))
    (hint1 : ∀ v ∈ P.1.2.2, ∀ s ∈ intlSides v, ∀ w ∈ P.1.2.2, ∀ q ∈ w.2, s ≠ (q.2, q.1))
    (hint2 : P.1.2.2.Pairwise fun v w => ∀ s ∈ intlSides v, s ∉ intlSides w)
    (hv : ∀ v ∈ P.1.2.2, NodeStrandFactsL X (compressWords progOf addrOf P) (addrOf P) letterCup carries tabC tabF
        tabOrig tabSteps Tab listOne tsrc P (nodeExprReadsC X NT TR progOf addrOf raOf capOf P)
        (nodeExprC NT TR P.1.1 (compressWords progOf addrOf P) (addrOf P) (raOf P) (capOf P) v) v ∨
      OwnerFormL TL hreaders code act inProgram outP X (compressWords progOf addrOf P) letterCup couponOutL carries tabC tabF
        Tab listOne tsrc P (nodeExprReadsC X NT TR progOf addrOf raOf capOf P) (fun e => (macroWord P.1 e).length)
        (readIndex (compressWords progOf addrOf P) (addrOf P) (readEnd (compressDeco progOf addrOf P))
          (startPieces progOf addrOf P)) intlSides v)
    (intl : ℕ → Word → Word → List ℕ) (ρ : H) :
    TL.AnchoredCL hreaders code act inProgram outP X (compressWords progOf addrOf P) letterCup couponOutL carries tabC tabF
      intl ρ (closeNodes (progOf P).length (eliminate (progOf P).length (addrOf P) k
        (drawingNodes P.1 (nodeExprReadsC X NT TR progOf addrOf raOf capOf P)))) := by
  obtain ⟨own, links, starts, HE, P1, P2, N1⟩ := nodesL_anchoring_replay TL hreaders code act inProgram outP X letterCup
    couponOutL carries tabC tabF tabOrig tabSteps Tab listOne tsrc NT TR progOf addrOf raOf capOf P couponLettersL well
    opp hprog capN intlSides hint1 hint2 hv
  have hst : ∀ s ∈ labelStarts P, addrOf P s.1 < (progOf P).length := fun s hs =>
    (hprog s.1 (mem_drawingStarts.mp (labelStarts_mem hs)).1).1
  have hempty : (portWordAt (compressWords progOf addrOf P) ((progOf P).length, false)).length = 0 := by
    rw [portWordAt_empty progOf addrOf P hst]; rfl
  exact TL.eliminate_anchoredCL hreaders code act inProgram outP X (compressWords progOf addrOf P) letterCup couponOutL
    carries tabC tabF (fun e => (macroWord P.1 e).length) (progOf P).length (addrOf P) hact1 hempty own links starts k
    _ HE hrows intl
    (nodes_pieces_anchored Tab listOne tsrc P (nodeExprReadsC X NT TR progOf addrOf raOf capOf P) (progOf P).length
      (addrOf P) k (fun e => (macroWord P.1 e).length) well opp (fun _ => rfl) hLC hold hlab hrows own links starts P1
      P2 N1) ρ

end ReplayL

end SymPlGH.Record.Direct
