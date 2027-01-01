module

public import SymPlGH.Even.Direct.RouteWalk.RouteWalkRoute
public import SymPlGH.Even.Direct.Route.RouteSlotKinds
public import SymPlGH.Even.Direct.TurnStartFacts
public import SymPlGH.Even.Direct.TD.TDOracleMergeW
public import SymPlGH.Even.Direct.Route.RouteVisitPositions
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkPairs
public import SymPlGH.Even.Direct.MapAddrWords
public import SymPlGH.Even.Direct.CompactShared

/-!
# The turns of the walk of a text of the route at its reading and its oracle

See Lemmas 14.36 and 14.37 (the rails are summed letters and carry no
start), read at the typed datum of Lemmas 13.25, 13.27 and 14.37.

The walk of a text of the route (`RouteWalkAt` at the compressed program) reads its decorations at the values of the
shared group words `Ws` (`rwDT`) and its oracle at the values of their extension `Wo` by the words of the merged table
(`rwOr`). The typing table of the twists reads the twists of the words only at the decorations of the program
(`typesTab_congr_tw`), and so does the reading at the typed datum (`tdReading_congr`). When the decorations of the
program address only shared words, the reading at `Ws` is the reading at `Wo` (`tdReading_of_extendsW`, at the walk
`rwDT_eq_oracleWords`), so the facts of the typed oracle read at one list of words apply:

* `rwTurnValues`: the turn tuple of the oracle is at the values of the group words at the kinds of its coordinates
  (`TurnValuesAtK`, from `turnsAtValuesK_route` at the merged table);
* `rwRailSlots`: a reference slot whose label carries no start is the image of the slot `0` of the sort of the default
  letter of its label under one fixed free word, for every tuple (from `turnSlot_of_start_zero`);
* `rwOracleFits`: the oracle fits the expression, the values of its word nodes having as many letters as turn
  coordinates (from the kinds of the turn data, `KindsFitC`) and satisfying a condition at every word node.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The typing table and the reading at the typed datum at the decorations -/

section Congr

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature)
  (st : ℕ × ℕ → H × Fin R₀.letters)

/-- The decoration of a decoration node of a program is a decoration of the program. -/
theorem mem_decos_of_node {P : DecoProgram} {i g j : ℕ} (hn : P.node i = .deco g j) : g ∈ P.decos := by
  rcases node_mem_or_empty P i with h | h
  · rw [hn] at h
    exact mem_decos h
  · rw [hn] at h
    exact absurd h (by simp)

/-- Whether a lift types a node reads the twist only at the decoration of a decoration node. -/
theorem typesAt_congr_tw {tw₁ tw₂ : ℕ → H} (table : List (H × H)) (rows : List (List Bool)) (i : ℕ)
    (nd : DecoNode) (h : ∀ g j, nd = .deco g j → tw₁ g = tw₂ g) (u : H) :
    typesAt T X st tw₁ table rows i nd u = typesAt T X st tw₂ table rows i nd u := by
  cases nd with
  | deco g j => simp only [typesAt, h g j rfl]
  | _ => rfl

/-- Folding the type step depends only on the twists at the decorations of the list. -/
theorem foldl_typesStep_congr_tw {tw₁ tw₂ : ℕ → H} (table : List (H × H)) :
    ∀ (l : List (ℕ × DecoNode)) (acc : List (List Bool)), (∀ x ∈ l, ∀ g j, x.2 = .deco g j → tw₁ g = tw₂ g) →
      l.foldl (typesStep T X st tw₁ table) acc = l.foldl (typesStep T X st tw₂ table) acc
  | [], _, _ => rfl
  | x :: l, acc, h => by
      have hx : typesStep T X st tw₁ table acc x = typesStep T X st tw₂ table acc x := by
        unfold typesStep typesRow
        congr 2
        exact List.map_congr_left fun u _ =>
          typesAt_congr_tw T X st table acc x.1 x.2 (h x List.mem_cons_self) u
      rw [List.foldl_cons, List.foldl_cons, hx]
      exact foldl_typesStep_congr_tw table l _ fun y hy => h y (List.mem_cons_of_mem _ hy)

/-- **The typing table reads the twists of the group words only at the decorations of the program** (Lemma 14.37): a
decoration node composes the twist of its decoration, and no other node reads a twist. -/
theorem typesTab_congr_tw {tw₁ tw₂ : ℕ → H} (P : DecoProgram) (h : ∀ g ∈ P.decos, tw₁ g = tw₂ g) :
    typesTab T X st tw₁ P = typesTab T X st tw₂ P := by
  unfold typesTab
  refine foldl_typesStep_congr_tw T X st _ _ _ fun x hx g j hxg => h g ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hx
  have hxg' : P[i] = .deco g j := hxg
  exact mem_decos (hxg' ▸ List.getElem_mem hi)

/-- **The values of the decorations at the typed datum read the values only at the decorations of the program.** -/
theorem typedDecoVal_congr (vals vals' : ℕ → RT.Perms) (P : DecoProgram) (act : H → RT.Perms → RT.Perms)
    (κ : ℕ → H) (h : ∀ g ∈ P.decos, vals g = vals' g) :
    typedDecoVal vals P act κ = typedDecoVal vals' P act κ := by
  funext k
  unfold typedDecoVal
  split
  · rename_i g j hn
    rw [h g (mem_decos_of_node hn)]
  · rfl

/-- **The reading at the typed datum reads the values only at the decorations of the program**
(Lemmas 13.25 and 14.37): the
decorations of the copies of the decoration nodes are the only values it reads. -/
theorem tdReading_congr (D₀ : DecoReading R₀) (loT : Letter → Fin RT.letters)
    (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
    (vals vals' : ℕ → RT.Perms) (P : DecoProgram) (act : H → RT.Perms → RT.Perms) (κ : ℕ → H)
    (h : ∀ g ∈ P.decos, vals g = vals' g) :
    tdReading D₀ loT untyped hcount vals P act κ = tdReading D₀ loT untyped hcount vals' P act κ := by
  simp only [tdReading, typedDecoVal_congr vals vals' P act κ h]

end Congr

/-! ## The reading at the shared words and at their extension -/

section Words

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  {act : H → RT.Perms → RT.Perms} {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))}
  (hact : ∀ t g, τ t * RT.slotSigma g = RT.slotSigma (act t g) * τ t) (hmul : ∀ t u, τ (t * u) = τ t * τ u)

omit [Fintype H] in
/-- **The twist of a shared group word is its twist in any extension of the shared words.** -/
theorem routeWordTw_of_extendsW (c : CExpr R₀.signature) {Ws Wo : List GroupWordNode} (hext : ExtendsW Ws Wo)
    {g : ℕ} (hg : g < Ws.length) : routeWordTw T X ws c Wo g = routeWordTw T X ws c Ws g :=
  groupWordValue_of_extendsW (liftLeafTwist T (EvenProg.outPC T X ws) c) hext hg

/-- **The twists of the decorations of the typing table at an extension of the shared words are those at the shared
words**, when the decorations of the program address shared words. -/
theorem routeKappaL_of_extendsW (c : CExpr R₀.signature) (mk : StartMarks) (P : DecoProgram)
    {Ws Wo : List GroupWordNode} (hext : ExtendsW Ws Wo) (hdec : ∀ g ∈ P.decos, g < Ws.length) :
    routeKappaL T X ws c mk Wo P = routeKappaL T X ws c mk Ws P := by
  funext i
  unfold routeKappaL
  rw [typesTab_congr_tw T X _ P fun g hg => routeWordTw_of_extendsW T X ws c hext (hdec g hg)]

omit [Fintype H] in
/-- **The value of a shared group word in `G ⋊ H` is its value in any extension of the shared words.** -/
theorem pairValue_of_extendsW {Ws Wo : List GroupWordNode} (leaf : ℕ → RT.Perms × H) (hext : ExtendsW Ws Wo)
    {g : ℕ} (hg : g < Ws.length) : pairValue hact hmul Wo leaf g = pairValue hact hmul Ws leaf g :=
  groupWordValue_of_extendsW _ hext hg

/-- **The reading at the typed datum at an extension of the shared words is the reading at the shared words**
(Lemma 14.37): when the decorations of the program address shared words, their values and the twists
of the typing table are the same at the two lists of words. -/
theorem tdReading_of_extendsW (D₀ : DecoReading R₀) (loT : Letter → Fin RT.letters)
    (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
    (P : DecoProgram) (c : CExpr R₀.signature) (mk : StartMarks) {Ws Wo : List GroupWordNode}
    (hext : ExtendsW Ws Wo) (hdec : ∀ g ∈ P.decos, g < Ws.length) (leaf : ℕ → RT.Perms × H) :
    tdReading D₀ loT untyped hcount (fun h => (pairValue hact hmul Wo leaf h).left) P act
        (routeKappaL T X ws c mk Wo P) =
      tdReading D₀ loT untyped hcount (fun h => (pairValue hact hmul Ws leaf h).left) P act
        (routeKappaL T X ws c mk Ws P) := by
  rw [routeKappaL_of_extendsW T X ws c mk P hext hdec]
  exact tdReading_congr D₀ loT untyped hcount _ _ P act _ fun g hg =>
    congrArg SemidirectProduct.left (pairValue_of_extendsW hact hmul leaf hext (hdec g hg))

end Words

/-! ## The fitting of an oracle at the word nodes -/

section Fits

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)

/-- **An oracle fits an expression when it fits each of its word nodes**: a condition at every word node, read at
the right lifts of the word nodes, giving there the number of letters of the oracle value and the condition `Q'`. -/
theorem oracleFits_of_wordNodesFit (wp : CExpr R₀.signature → List ℕ) (A : SelAlg RT) (O : ℕ → A.Sel)
    (Q' : CExpr R₀.signature → A.Sel → Prop) {Q : H → CExpr R₀.signature → ℕ → Prop}
    (h : ∀ ρ J off, Q ρ J off → (A.den (O off)).length = (wp J).length ∧ Q' J (O off)) :
    ∀ (ρ : H) (c : CExpr R₀.signature) (off : ℕ), WordNodesFit T X ws Q ρ c off → OracleFits wp A O Q' c off
  | ρ, .comp f g, off, hc => ⟨oracleFits_of_wordNodesFit wp A O Q' h ρ f off hc.1,
      oracleFits_of_wordNodesFit wp A O Q' h ρ g _ hc.2⟩
  | ρ, .tensor f g, off, hc => ⟨oracleFits_of_wordNodesFit wp A O Q' h _ f off hc.1,
      oracleFits_of_wordNodesFit wp A O Q' h ρ g _ hc.2⟩
  | ρ, .table _ _ _, off, hc => h ρ _ off hc
  | ρ, .identity _, off, hc => h ρ _ off hc
  | ρ, .cup _, off, hc => h ρ _ off hc
  | ρ, .cap _, off, hc => h ρ _ off hc
  | _, .occ _, _, _ => trivial
  | _, .read _, _, _ => trivial
  | _, .select _, _, _ => trivial

variable [Fintype H] {tl : Letter → H → Letter} {loT : Letter → Fin RT.letters}

/-- **The typed oracle of the route fits the expression** (Lemmas 13.27 and 14.37): the value of every
word node has one selected letter per datum of its turn slots, as many as its turn coordinates when the kinds fit at
every word node (`KindsFitC`), and it satisfies the condition `Qw` at every word node. -/
theorem oracleFits_route (hreaders₀ : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
    (wp : CExpr R₀.signature → List ℕ) (turns : List (ℕ × DecoSel R₀ ℕ)) (P : DecoProgram) (D : DecoReading RT)
    (val : ℕ → RT.Perms) (Qw : CExpr R₀.signature → SelWord RT → Prop) (c : CExpr R₀.signature)
    {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ} (hE : CExpr.expandVars X ws c = some (E, ps))
    (hfit : KindsFitC T X ws wp tl loT hreaders₀ turns P 1 c 0)
    (hQw : WordNodesFit T X ws (fun _ J off => Qw J (DecoSel.den (typedDecoProgram T X.letterOf tl P) D
      (tdOracleL T X.letterOf hreaders₀ P (tableOracle turns val) (slotLiftsC T X ws wp (EvenProg.outPC T X ws) 1 c)
        off))) 1 c 0) :
    OracleFits wp (decoAlg (typedDecoProgram T X.letterOf tl P) D)
      (fun off => tdOracleL T X.letterOf hreaders₀ P (tableOracle turns val)
        (slotLiftsC T X ws wp (EvenProg.outPC T X ws) 1 c) off)
      (fun g σ => Qw g (DecoSel.den (typedDecoProgram T X.letterOf tl P) D σ)) c 0 := by
  have hn := wordNodesFit_nodeSlotLifts X ws wp (T := T) (slotLiftsC T X ws wp (EvenProg.outPC T X ws) 1 c)
    (nWord c) c 1 0 (fun k _ => by rw [Nat.zero_add]) (by omega)
  have hx := wordNodesFit_expands T X ws c 1 0 hE
  refine oracleFits_of_wordNodesFit T X ws wp _ _ _ (fun ρ J off h => ?_) 1 c 0
    (WordNodesFit.and 1 c 0 (WordNodesFit.and 1 c 0 (WordNodesFit.and 1 c 0 hfit hn) hx) hQw)
  obtain ⟨⟨⟨hk, hl, -⟩, E', ps', hE'⟩, hq⟩ := h
  refine ⟨?_, hq⟩
  change (DecoSel.den (typedDecoProgram T X.letterOf tl P) D (typedSelL T X.letterOf hreaders₀ P
    (((turns.lookup off).getD (.lit [])).map val)
    ((slotLiftsC T X ws wp (EvenProg.outPC T X ws) 1 c).getD off []))).length = (wp J).length
  rw [length_den_typedSelL_map hreaders₀ P D val, hl]
  exact (hk E' ps' hE').length_eq.symm

end Fits

/-! ## The reference slots without a start -/

section Rails

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)

/-- **The start slot of a label without a start variable** (Lemmas 14.36 and 14.37): the principal
slot of the reader `0` of
the default letter of the label at the root lift `1`. -/
def railStartSlot (h0 : ∀ a, 0 < RT.readerCount (T.lo 1 a)) (P : DecoProgram) (lab : ℕ × ℕ) :
    Σ s, Fin (RT.slots s) :=
  ⟨RT.letterSort (T.lo 1 (labelDefault X P lab)), RT.readerSlot _ ⟨0, h0 _⟩⟩

variable {tl : Letter → H → Letter} {loT : Letter → Fin RT.letters} {A : H → Matrix RT.Reg RT.Reg L.K}
  {act : H → RT.Perms → RT.Perms} {readers : Fin R₀.letters → ℕ}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a} {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))}
  (hτ : SlotTwist T A act readers hreaders τ)

/-- **A reference slot whose label carries no start is at a fixed position**
(Lemmas 13.27, 14.36 and 14.37): at a reference
datum of the turn data of the route whose label has no start mark, read at a reading starting the label at the slot `0`,
the turn of the tuple read from the typed oracle, a slot of the reader of the kind of its coordinate, has as global slot
the image of the start slot of the label (`railStartSlot`) under the value of the product of the member and the
decorations of the slot (`turnSlot_of_start_zero`); the kind of the coordinate is the reader of the typed letter of the
datum (`hkind_route`). -/
theorem railTurn_route [RT.PrincipalReaders] {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d) (hpos : ∀ a, 0 < readers a)
    (h0 : ∀ a, 0 < RT.readerCount (T.lo 1 a))
    (hreaders₀ : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
    (hlo : ∀ x l, loT (tl x l) = T.lo l (X.letterOf x))
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (X.letterOf x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y)) (D₀ : DecoReading R₀)
    (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
    (code : RT.Perms ↪ Fin d) (c : CExpr R₀.signature) (mk : StartMarks) (words : List GroupWordNode)
    (turns : List (ℕ × DecoSel R₀ ℕ)) (P : DecoProgram) (wp : CExpr R₀.signature → List ℕ)
    (hbase : words[0]? = some .one)
    (htyped : TypedRefsL T X.letterOf (routeStart T X ws c mk (labelDefault X P)) (routeWordTw T X ws c words) P turns
      (slotLiftsC T X ws wp (EvenProg.outPC T X ws) 1 c) c)
    {e : OExpr R₀.signature [] []} {ps : List ℕ} (hE : CExpr.expandVars X ws c = some (⟨[], [], e⟩, ps))
    (hfit : KindsFitC T X ws wp tl loT hreaders₀ turns P 1 c 0) (y : List (Fin d)) {m : ℕ} {dl : ℕ × DecoLetter}
    (hdm : (routeTurnData T tl X ws hreaders₀ c turns P wp)[m]? = some (.inl dl))
    (hnone : mk.1.find? (fun s => s.1 == dl.2.2.1) = none)
    (hzero : ((D₀.start dl.2.2.1 (untyped (loT dl.2.1)) : Fin _) : ℕ) = 0)
    (hm : m < (wordCoords ws X wp c).length) (t : Fin d) (x : Fin RT.letters) (i : Fin (RT.readerCount x))
    (ht : (oracleTurns hr (decoAlg (typedDecoProgram T X.letterOf tl P)
        (tdReading D₀ loT untyped hcount
          (fun h => (pairValue hτ.act hτ.mul words (liftLeaf T code (EvenProg.outPC T X ws) c y) h).left)
          P act (routeKappaL T X ws c mk words P)))
      (fun off => tdOracleL T X.letterOf hreaders₀ P
        (tableOracle turns
          fun m => (pairValue hτ.act hτ.mul words (liftLeaf T code (EvenProg.outPC T X ws) c y) m).left)
        (slotLiftsC T X ws wp (EvenProg.outPC T X ws) 1 c) off) c 0)[m]? = some t)
    (hx : T.kindAt 1 e (wordCoords ws X wp c)[m] = .reader x) (hti : t.val = i.val) :
    (⟨RT.letterSort x, RT.readerSlot x i⟩ : Σ s, Fin (RT.slots s)) =
      turnValue H τ words P (routeTurnData T tl X ws hreaders₀ c turns P wp)
        (liftLeaf T code (EvenProg.outPC T X ws) c y) m (railStartSlot T X h0 P dl.2.2.1) := by
  have htw := pairValue_right_route T X ws hτ.act hτ.mul code c y words
  have hκ : ∀ i u, TypesNode T X.letterOf (routeStart T X ws c mk (labelDefault X P))
      (fun h => (pairValue hτ.act hτ.mul words (liftLeaf T code (EvenProg.outPC T X ws) c y) h).right) P i u →
      TypesNode T X.letterOf (routeStart T X ws c mk (labelDefault X P))
        (fun h => (pairValue hτ.act hτ.mul words (liftLeaf T code (EvenProg.outPC T X ws) c y) h).right) P i
        (routeKappaL T X ws c mk words P i) := by
    rw [htw]
    exact routeKappaL_types T X ws c mk words P
  have htyped' : TypedRefsL T X.letterOf (routeStart T X ws c mk (labelDefault X P))
      (fun h => (pairValue hτ.act hτ.mul words (liftLeaf T code (EvenProg.outPC T X ws) c y) h).right) P turns
      (slotLiftsC T X ws wp (EvenProg.outPC T X ws) 1 c) c := by
    rw [htw]
    exact htyped
  have hst : routeStart T X ws c mk (labelDefault X P) dl.2.2.1 = (1, labelDefault X P dl.2.2.1) := by
    simp [routeStart, hnone]
  obtain ⟨u, i', hu, hui', heq⟩ := turnSlot_of_start_zero hτ (routeStart T X ws c mk (labelDefault X P)) hr hpos
    hreaders₀ hlo hdual hsd D₀ untyped hcount P words hbase (liftLeaf T code (EvenProg.outPC T X ws) c y)
    (routeKappaL T X ws c mk words P) hκ turns (slotLiftsC T X ws wp (EvenProg.outPC T X ws) 1 c) c htyped' m dl hdm
    hzero (railStartSlot T X h0 P dl.2.2.1) (by rw [hst]; rfl) (RT.readerSlot_val _ _)
  have htu : t = u := Option.some.inj (ht.symm.trans hu)
  have hk := hkind_route T X ws wp tl loT hreaders₀ turns P hE hfit m (.inl dl) hdm hm
  have hxl : x = loT dl.2.1 := LabShape.reader.inj (hx.symm.trans hk)
  subst hxl
  have hii : i = i' := Fin.ext (by rw [← hti, htu, hui'])
  subst hii
  exact heq

end Rails

/-! ## The turn data with the ports of the expression moved -/

section Moved

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) {ws ws' : WordProgram}
  {f : ℕ × Bool → ℕ × Bool}

/-- **The lifts of the turn coordinates of a word node with its ports moved** to ports carrying the same words, for
turn coordinates read off the words of the node. -/
theorem nodeSlotLifts_mapAddr (wp wp' : CExpr R₀.signature → List ℕ) (ρ : H) (J : CExpr R₀.signature)
    (hJ : J.PortsMoved ws ws' f) (hwp : wp' (J.mapAddr f) = wp J) :
    nodeSlotLifts T X ws' wp' ρ (J.mapAddr f) = nodeSlotLifts T X ws wp ρ J := by
  unfold nodeSlotLifts
  rw [expandVars_mapAddr X J hJ, hwp]

/-- **The lifts of the turn coordinates of an expression with its ports moved** to ports carrying the same words are
its lifts: the expansions of the word nodes and the output words of the arms of the tensor products are the same. -/
theorem slotLiftsC_mapAddr (wp wp' : CExpr R₀.signature → List ℕ)
    (hwp : ∀ e : CExpr R₀.signature, e.PortsMoved ws ws' f → wp' (e.mapAddr f) = wp e) :
    ∀ (ρ : H) (c : CExpr R₀.signature), c.PortsMoved ws ws' f →
      slotLiftsC T X ws' wp' (EvenProg.outPC T X ws') ρ (c.mapAddr f) =
        slotLiftsC T X ws wp (EvenProg.outPC T X ws) ρ c
  | ρ, .comp g h, hc => by
      show slotLiftsC T X ws' wp' (EvenProg.outPC T X ws') ρ (g.mapAddr f) ++
          slotLiftsC T X ws' wp' (EvenProg.outPC T X ws') ρ (h.mapAddr f) = _
      rw [slotLiftsC_mapAddr wp wp' hwp ρ g hc.1, slotLiftsC_mapAddr wp wp' hwp ρ h hc.2]
      rfl
  | ρ, .tensor g h, hc => by
      show slotLiftsC T X ws' wp' (EvenProg.outPC T X ws') ((EvenProg.outPC T X ws' (h.mapAddr f))⁻¹ * ρ)
          (g.mapAddr f) ++ slotLiftsC T X ws' wp' (EvenProg.outPC T X ws') ρ (h.mapAddr f) = _
      rw [outPC_mapAddr T X h hc.2, slotLiftsC_mapAddr wp wp' hwp _ g hc.1, slotLiftsC_mapAddr wp wp' hwp ρ h hc.2]
      rfl
  | ρ, .table l s t, hc => by
      show [nodeSlotLifts T X ws' wp' ρ ((CExpr.table l s t).mapAddr f)] = _
      rw [nodeSlotLifts_mapAddr T X wp wp' ρ _ hc (hwp _ hc)]
      rfl
  | ρ, .identity q, hc => by
      show [nodeSlotLifts T X ws' wp' ρ ((CExpr.identity q).mapAddr f)] = _
      rw [nodeSlotLifts_mapAddr T X wp wp' ρ _ hc (hwp _ hc)]
      rfl
  | ρ, .cup q, hc => by
      show [nodeSlotLifts T X ws' wp' ρ ((CExpr.cup q).mapAddr f)] = _
      rw [nodeSlotLifts_mapAddr T X wp wp' ρ _ hc (hwp _ hc)]
      rfl
  | ρ, .cap q, hc => by
      show [nodeSlotLifts T X ws' wp' ρ ((CExpr.cap q).mapAddr f)] = _
      rw [nodeSlotLifts_mapAddr T X wp wp' ρ _ hc (hwp _ hc)]
      rfl
  | _, .occ _, _ => rfl
  | _, .read _, _ => rfl
  | _, .select _, _ => rfl

variable [Fintype H]

/-- **The turn data of an expression with its ports moved are its turn data** at the same lifts: the word nodes keep
their offsets. -/
theorem turnDataL_mapAddr (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
    (hreaders₀ : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (turns : List (ℕ × DecoSel R₀ ℕ))
    (lifts : List (List H)) (P : DecoProgram) :
    ∀ (c : CExpr R₀.signature) (off : ℕ),
      turnDataL T lo tl hreaders₀ turns lifts P (c.mapAddr f) off = turnDataL T lo tl hreaders₀ turns lifts P c off
  | .comp g h, off => by
      show turnDataL T lo tl hreaders₀ turns lifts P (g.mapAddr f) off ++
          turnDataL T lo tl hreaders₀ turns lifts P (h.mapAddr f) (off + nWord (g.mapAddr f)) = _
      rw [turnDataL_mapAddr lo tl hreaders₀ turns lifts P g off, nWord_mapAddr,
        turnDataL_mapAddr lo tl hreaders₀ turns lifts P h]
      rfl
  | .tensor g h, off => by
      show turnDataL T lo tl hreaders₀ turns lifts P (g.mapAddr f) off ++
          turnDataL T lo tl hreaders₀ turns lifts P (h.mapAddr f) (off + nWord (g.mapAddr f)) = _
      rw [turnDataL_mapAddr lo tl hreaders₀ turns lifts P g off, nWord_mapAddr,
        turnDataL_mapAddr lo tl hreaders₀ turns lifts P h]
      rfl
  | .table _ _ _, _ => rfl
  | .identity _, _ => rfl
  | .cup _, _ => rfl
  | .cap _, _ => rfl
  | .occ _, _ => rfl
  | .read _, _ => rfl
  | .select _, _ => rfl

/-- **The turn data of the route with the ports of the expression moved** to ports carrying the same words are the
turn data at the original ports (Lemma 14.37: the compilation reads the stored words only at its ports), for turn
coordinates read off the words of the word nodes. -/
theorem routeTurnData_mapAddr (tl : Letter → H → Letter)
    (hreaders₀ : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (c : CExpr R₀.signature)
    (turns : List (ℕ × DecoSel R₀ ℕ)) (P : DecoProgram) (wp wp' : CExpr R₀.signature → List ℕ)
    (hwp : ∀ e : CExpr R₀.signature, e.PortsMoved ws ws' f → wp' (e.mapAddr f) = wp e)
    (hc : c.PortsMoved ws ws' f) :
    routeTurnData T tl X ws' hreaders₀ (c.mapAddr f) turns P wp' = routeTurnData T tl X ws hreaders₀ c turns P wp := by
  show turnDataL T X.letterOf tl hreaders₀ turns
      (slotLiftsC T X ws' wp' (EvenProg.outPC T X ws') 1 (c.mapAddr f)) P (c.mapAddr f) 0 = _
  rw [slotLiftsC_mapAddr T X wp wp' hwp 1 c hc, turnDataL_mapAddr]

/-- **The start of every reference slot accepted by `good` is read at its start variable at the expression with its
ports moved** (Lemmas 14.34 and 14.37; the hypothesis `hstart` of `turnsAtValuesK_route` at the
moved expression): `hstart_of_marks` at the moved expression, the letters of its reference data and their coverage by
the starts (`TurnLabelsStarted`) moved from the turn data at the original ports (`routeTurnData_mapAddr`), the kinds of
its variables being those of the original expression (`varKinds_mapAddr`). -/
theorem hstart_mapAddr [R₀.PrincipalReaders] {d : ℕ} {readers : Fin R₀.letters → ℕ}
    (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
    (hreaders₀ : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (tl : Letter → H → Letter)
    {loT : Letter → Fin RT.letters} (hlo : ∀ x l, loT (tl x l) = T.lo l (X.letterOf x))
    (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
    (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
    (hpos : ∀ a, 0 < R₀.readerCount a) (c : CExpr R₀.signature) (mk : StartMarks) (a₀ : ℕ × ℕ → Fin R₀.letters)
    (κ : ℕ × ℕ → R₀.sorts) {e : OExpr R₀.signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars X ws c = some (⟨[], [], e⟩, ps)) (turns : List (ℕ × DecoSel R₀ ℕ)) (P : DecoProgram)
    (wp wp' : CExpr R₀.signature → List ℕ)
    (hwp : ∀ e : CExpr R₀.signature, e.PortsMoved ws ws' f → wp' (e.mapAddr f) = wp e)
    (hc : c.PortsMoved ws ws' f) (good : ℕ × DecoLetter → Prop)
    (hdata : ∀ (m : ℕ) (dl : ℕ × DecoLetter), (routeTurnData T tl X ws hreaders₀ c turns P wp)[m]? = some (Sum.inl dl) →
      ∃ u : DecoLetter, dl.2.2.1 = u.2.1 ∧ (∃ l : H, dl.2.1 = tl u.1 l) ∧ R₀.letterSort (X.letterOf u.1) = κ u.2.1)
    (hcov : TurnLabelsStarted (routeTurnData T tl X ws hreaders₀ c turns P wp) mk good)
    (hread : ∀ s ∈ mk.1, ∃ a, (CExpr.varKinds c)[s.2]? = some (some a)) (hkind : MarksKinds κ c mk)
    {G : Type} [One G] (code : G ↪ Fin d) (natural : Fin R₀.signature.coupons → H → Prop)
    (outP : CExpr R₀.signature → H) (y : List (Fin d)) (hy : RouteDom readers code natural outP (c.mapAddr f) y)
    (decoVal : ℕ → R₀.Perms) :
    ∀ (m : ℕ) (dl : ℕ × DecoLetter),
      (routeTurnData T tl X ws' hreaders₀ (c.mapAddr f) turns P wp')[m]? = some (Sum.inl dl) → good dl →
      (T.liftKinds 1 e).getD
          (ps.getD (turnStartVar mk.1 (routeTurnData T tl X ws' hreaders₀ (c.mapAddr f) turns P wp') m) 0) .unit =
          .reader (T.lo (routeStart T X ws' (c.mapAddr f) mk a₀ dl.2.2.1).1
            (routeStart T X ws' (c.mapAddr f) mk a₀ dl.2.2.1).2) ∧
        (y[turnStartVar mk.1 (routeTurnData T tl X ws' hreaders₀ (c.mapAddr f) turns P wp') m]?).map Fin.val =
          some ((startsReading X ws' letterCup hpos mk (c.mapAddr f) y [] decoVal).start dl.2.2.1
            (untyped (loT dl.2.1))).val := by
  have hE' : CExpr.expandVars X ws' (c.mapAddr f) = some (⟨[], [], e⟩, ps) := (expandVars_mapAddr X c hc).trans hE
  have hmv := routeTurnData_mapAddr T X tl hreaders₀ c turns P wp wp' hwp hc
  refine hstart_of_marks T tl X ws' hreaders hreaders₀ hlo untyped hcount letterCup hpos (c.mapAddr f) mk a₀ κ hE'
    (routeTurnData T tl X ws' hreaders₀ (c.mapAddr f) turns P wp') good (by rw [hmv]; exact hdata)
    (by rw [hmv]; exact hcov) (by rw [varKinds_mapAddr]; exact hread)
    (by unfold MarksKinds; rw [varKinds_mapAddr]; exact hkind) code natural outP y hy decoVal

end Moved

/-! ## The walk of a text of the route at the reading and the oracle of its tuples -/

section Walk

attribute [local instance] Classical.propDecidable

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)) {L : ExactFieldPresentation} (f : ℂ → L.K)
  (conj : L.K →+* L.K) (s : Letter → Equiv.Perm V) (laws : (C.datum f conj).Laws)
  (C₀ : EvenDatumCore K' e names dimOf)
  (A : Equiv.Perm V → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K)
  (act : Equiv.Perm V → (C.datum f conj).Perms → (C.datum f conj).Perms)
  (readers : Fin (C₀.datum f conj).letters → ℕ)
  (hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLiftedU C f conj s C₀).lo l a) = readers a)
  {d : ℕ} (code : (C.datum f conj).Perms ↪ Fin d) (hrd : ∀ a, (C.datum f conj).readerCount a ≤ d)
  (X : CompressedExpansion (C₀.datum f conj).signature)
  (tl : Letter → Equiv.Perm V → Letter) (loT : Letter → Fin (C.datum f conj).letters)
  (un : Fin (C.datum f conj).letters → Fin (C₀.datum f conj).letters)
  (hcount : ∀ a, (C₀.datum f conj).readerCount (un a) = (C.datum f conj).readerCount a)
  (hreaders₀ : ∀ l a, (C.datum f conj).readerCount ((routeLiftedU C f conj s C₀).lo l a) =
    (C₀.datum f conj).readerCount a)
  {τ : Equiv.Perm V → Equiv.Perm (Σ t, Fin ((C.datum f conj).slots t))}
  (hτ : SlotTwist (routeLiftedU C f conj s C₀) A act readers hreaders τ)
  (P : DecoProgram) (c : CExpr (C₀.datum f conj).signature) (mk : StartMarks)
  (Tm : List (ℕ × DecoSel (C₀.datum f conj) ℕ)) (Ws Wo : List GroupWordNode)
  (wp : CExpr (C₀.datum f conj).signature → List ℕ) (D₀ : List (Fin d) → DecoReading (C₀.datum f conj))

/-- **The typed reading of the walk at a tuple is the reading at the extended words of the merged table**
(Lemma 14.37): the decorations of the program address shared words, which the words of the merged
table extend. -/
theorem rwDT_eq_oracleWords (hext : ExtendsW Ws Wo) (hdec : ∀ g ∈ P.decos, g < Ws.length) (Y : List (Fin d)) :
    rwDT C f conj s C₀ A act readers hreaders code X loT un hcount hτ P c mk Ws D₀ Y =
      tdReading (D₀ Y) loT un hcount (fun h => (pairValue hτ.act hτ.mul Wo (liftLeaf (routeLiftedU C f conj s C₀)
        code (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P)) c Y) h).left) P act
        (routeKappaL (routeLiftedU C f conj s C₀) X (eraseDecorated P) c mk Wo P) :=
  (tdReading_of_extendsW (routeLiftedU C f conj s C₀) X (eraseDecorated P) hτ.act hτ.mul (D₀ Y) loT un hcount P c mk
    hext hdec _).symm

/-- **The turn tuple of the oracle of the walk is at the values of the group words at the kinds of its coordinates**
(Lemmas 13.27 and 14.37): `turnsAtValuesK_route` at the merged table `Tm` with its words `Wo`,
the reading of the walk at the shared words being the reading at `Wo` (`rwDT_eq_oracleWords`), when the merged
values are typed at the lifts of the turn coordinates, the kinds fit at every word node and the start of every
reference slot accepted by `refOff` is read at its start variable, at every tuple of the domain `Dom`. -/
theorem rwTurnValues (hext : ExtendsW Ws Wo) (hdec : ∀ g ∈ P.decos, g < Ws.length) (hbase : Wo[0]? = some .one)
    (hpos : ∀ a, 0 < readers a) (hlo : ∀ x l, loT (tl x l) = (routeLiftedU C f conj s C₀).lo l (X.letterOf x))
    (hdual : ∀ x l, tl (dualLetter x) ((routeLiftedU C f conj s C₀).σ (X.letterOf x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, (C.datum f conj).letterSort (loT (dualLetter y)) = (C.datum f conj).letterSort (loT y))
    (htyped : TypedRefsL (routeLiftedU C f conj s C₀) X.letterOf
      (routeStart (routeLiftedU C f conj s C₀) X (eraseDecorated P) c mk (labelDefault X P))
      (routeWordTw (routeLiftedU C f conj s C₀) X (eraseDecorated P) c Wo) P Tm
      (slotLiftsC (routeLiftedU C f conj s C₀) X (eraseDecorated P) wp
        (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P)) 1 c) c)
    {e₀ : OExpr (C₀.datum f conj).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars X (eraseDecorated P) c = some (⟨[], [], e₀⟩, ps))
    (hfit : KindsFitC (routeLiftedU C f conj s C₀) X (eraseDecorated P) wp tl loT hreaders₀ Tm P 1 c 0)
    (refOff : ℕ × DecoLetter → Bool) (Dom : List (Fin d) → Prop)
    (hstart : ∀ Y, Dom Y → ∀ m dl,
      (routeTurnData (routeLiftedU C f conj s C₀) tl X (eraseDecorated P) hreaders₀ c Tm P wp)[m]? =
        some (.inl dl) → refOff dl = true →
      ((routeLiftedU C f conj s C₀).liftKinds 1 e₀).getD (ps.getD (turnStartVar mk.1
          (routeTurnData (routeLiftedU C f conj s C₀) tl X (eraseDecorated P) hreaders₀ c Tm P wp) m) 0) .unit =
          .reader ((routeLiftedU C f conj s C₀).lo
            (routeStart (routeLiftedU C f conj s C₀) X (eraseDecorated P) c mk (labelDefault X P) dl.2.2.1).1
            (routeStart (routeLiftedU C f conj s C₀) X (eraseDecorated P) c mk (labelDefault X P) dl.2.2.1).2) ∧
        (Y[turnStartVar mk.1
          (routeTurnData (routeLiftedU C f conj s C₀) tl X (eraseDecorated P) hreaders₀ c Tm P wp) m]?).map Fin.val =
          some ((D₀ Y).start dl.2.2.1 (un (loT dl.2.1))).val) :
    ∀ Y, Dom Y →
    TurnValuesAtK (TurnRefOK refOff
        (routeTurnData (routeLiftedU C f conj s C₀) tl X (eraseDecorated P) hreaders₀ c Tm P wp))
      (fun j => ((routeLiftedU C f conj s C₀).liftKinds 1 e₀).getD j .unit) (wordCoords (eraseDecorated P) X wp c) ps
      (turnStartVar mk.1 (routeTurnData (routeLiftedU C f conj s C₀) tl X (eraseDecorated P) hreaders₀ c Tm P wp))
      (turnValue (Equiv.Perm V) τ Wo P
        (routeTurnData (routeLiftedU C f conj s C₀) tl X (eraseDecorated P) hreaders₀ c Tm P wp)
        (liftLeaf (routeLiftedU C f conj s C₀) code
          (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P)) c Y))
      (turnLit (routeTurnData (routeLiftedU C f conj s C₀) tl X (eraseDecorated P) hreaders₀ c Tm P wp)) Y
      (oracleTurns hrd (decoAlg (typedDecoProgram (routeLiftedU C f conj s C₀) X.letterOf tl P)
          (rwDT C f conj s C₀ A act readers hreaders code X loT un hcount hτ P c mk Ws D₀ Y))
        (rwOr C f conj s C₀ A act readers hreaders code X hreaders₀ hτ P c Tm Wo wp Y) c 0) := by
  intro Y hY
  have hlen := (kinds_turnDataL (routeLiftedU C f conj s C₀) X (eraseDecorated P) wp tl loT hreaders₀ Tm P
    (slotLiftsC (routeLiftedU C f conj s C₀) X (eraseDecorated P) wp
      (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P)) 1 c) c 1 0 hfit
    (fun k _ => by rw [Nat.zero_add]) hE).length_eq
  rw [rwDT_eq_oracleWords C f conj s C₀ A act readers hreaders code X loT un hcount hτ P c mk Ws Wo D₀ hext hdec Y]
  exact turnsAtValuesK_route hτ X (eraseDecorated P) hrd hpos hreaders₀ hlo hdual hsd (D₀ Y) un hcount code c mk Wo
    Tm P wp hbase htyped hE hfit Y hlen.symm refOff (hstart Y hY)

/-- **A reference slot of the oracle of the walk whose label carries no start is at a fixed position, for every tuple**
(Lemmas 13.27, 14.36 and 14.37; the hypothesis `hrail` of the walk): at a reference datum
that `refOff` rejects, whose label has no start mark, at readings starting such labels at the slot `0`, the turn of
the tuple read from the oracle of the walk at every tuple is the image of the start slot of the label
(`railStartSlot`) under the free word of the slot (`turnWord`) read at the stored lists of the leaves of the tuple
(`railTurn_route`, `turnValue_eq_lift`). -/
theorem rwRailSlots (hext : ExtendsW Ws Wo) (hdec : ∀ g ∈ P.decos, g < Ws.length) (hbase : Wo[0]? = some .one)
    (hpos : ∀ a, 0 < readers a) (hlo : ∀ x l, loT (tl x l) = (routeLiftedU C f conj s C₀).lo l (X.letterOf x))
    (hdual : ∀ x l, tl (dualLetter x) ((routeLiftedU C f conj s C₀).σ (X.letterOf x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, (C.datum f conj).letterSort (loT (dualLetter y)) = (C.datum f conj).letterSort (loT y))
    (htyped : TypedRefsL (routeLiftedU C f conj s C₀) X.letterOf
      (routeStart (routeLiftedU C f conj s C₀) X (eraseDecorated P) c mk (labelDefault X P))
      (routeWordTw (routeLiftedU C f conj s C₀) X (eraseDecorated P) c Wo) P Tm
      (slotLiftsC (routeLiftedU C f conj s C₀) X (eraseDecorated P) wp
        (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P)) 1 c) c)
    {e₀ : OExpr (C₀.datum f conj).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars X (eraseDecorated P) c = some (⟨[], [], e₀⟩, ps))
    (hfit : KindsFitC (routeLiftedU C f conj s C₀) X (eraseDecorated P) wp tl loT hreaders₀ Tm P 1 c 0)
    (refOff : ℕ × DecoLetter → Bool) (Dom : List (Fin d) → Prop)
    (hunm : ∀ (m : ℕ) (dl : ℕ × DecoLetter),
      (routeTurnData (routeLiftedU C f conj s C₀) tl X (eraseDecorated P) hreaders₀ c Tm P wp)[m]? =
      some (.inl dl) → refOff dl = false → mk.1.find? (fun s => s.1 == dl.2.2.1) = none)
    (hzero : ∀ Y lab a, mk.1.find? (fun s => s.1 == lab) = none → (((D₀ Y).start lab a : Fin _) : ℕ) = 0) :
    ∀ m (_hm : m < (wordCoords (eraseDecorated P) X wp c).length),
      turnLit (routeTurnData (routeLiftedU C f conj s C₀) tl X (eraseDecorated P) hreaders₀ c Tm P wp) m = none →
      ¬ TurnRefOK refOff (routeTurnData (routeLiftedU C f conj s C₀) tl X (eraseDecorated P) hreaders₀ c Tm P wp) m →
      ∃ (w : FreeGroup ℕ) (s₀ : Σ s, Fin ((C.datum f conj).slots s)), ∀ Y, Dom Y →
        ∀ (t : Fin d) (x : Fin (C.datum f conj).letters) (i : Fin ((C.datum f conj).readerCount x)),
          (oracleTurns hrd (decoAlg (typedDecoProgram (routeLiftedU C f conj s C₀) X.letterOf tl P)
              (rwDT C f conj s C₀ A act readers hreaders code X loT un hcount hτ P c mk Ws D₀ Y))
            (rwOr C f conj s C₀ A act readers hreaders code X hreaders₀ hτ P c Tm Wo wp Y) c 0)[m]? = some t →
          (routeLiftedU C f conj s C₀).kindAt 1 e₀ (wordCoords (eraseDecorated P) X wp c)[m] = .reader x →
          t.val = i.val →
            (⟨(C.datum f conj).letterSort x, (C.datum f conj).readerSlot x i⟩ : Σ s, Fin ((C.datum f conj).slots s)) =
              FreeGroup.lift (fun j => twSlotList τ (liftLeaf (routeLiftedU C f conj s C₀) code
                (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P)) c Y j).1
                  (liftLeaf (routeLiftedU C f conj s C₀) code
                    (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P)) c Y j).2) w s₀ := by
  intro m hm _ href
  have h0 : ∀ a, 0 < (C.datum f conj).readerCount ((routeLiftedU C f conj s C₀).lo 1 a) := fun a => by
    rw [hreaders 1 a]
    exact hpos a
  obtain ⟨dl, hdm, hoff⟩ : ∃ dl, (routeTurnData (routeLiftedU C f conj s C₀) tl X (eraseDecorated P) hreaders₀ c Tm P
      wp)[m]? = some (.inl dl) ∧ refOff dl = false := by
    unfold TurnRefOK at href
    by_contra hne
    refine href fun dl hdm => ?_
    cases hb : refOff dl
    · exact absurd ⟨dl, hdm, hb⟩ hne
    · rfl
  refine ⟨turnWord (Equiv.Perm V) Wo P
      (routeTurnData (routeLiftedU C f conj s C₀) tl X (eraseDecorated P) hreaders₀ c Tm P wp) m,
    railStartSlot (routeLiftedU C f conj s C₀) X h0 P dl.2.2.1, fun Y _ t x i ht hx hti => ?_⟩
  rw [rwDT_eq_oracleWords C f conj s C₀ A act readers hreaders code X loT un hcount hτ P c mk Ws Wo D₀ hext hdec Y]
    at ht
  have hnone := hunm m dl hdm hoff
  rw [railTurn_route (routeLiftedU C f conj s C₀) X (eraseDecorated P) hτ hrd hpos h0 hreaders₀ hlo hdual hsd (D₀ Y)
    un hcount code c mk Wo Tm P wp hbase htyped hE hfit Y hdm hnone (hzero Y _ _ hnone) hm t x i ht hx hti,
    turnValue_eq_lift]

/-- **The oracle of the walk fits the text at every tuple** (Lemmas 13.27 and 14.37; the hypothesis
`hfit₀` of the walk): the value of every word node has as many letters as the node has turn coordinates, the kinds
fitting at every word node (`oracleFits_route`), and satisfies the condition `Qw` of the walk on its selected word at
every word node. -/
theorem rwOracleFits (Qw : CExpr (C₀.datum f conj).signature → SelWord (C.datum f conj) → Prop)
    {e₀ : OExpr (C₀.datum f conj).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars X (eraseDecorated P) c = some (⟨[], [], e₀⟩, ps))
    (hfit : KindsFitC (routeLiftedU C f conj s C₀) X (eraseDecorated P) wp tl loT hreaders₀ Tm P 1 c 0)
    (Dom : List (Fin d) → Prop)
    (hQw : ∀ Y, Dom Y → WordNodesFit (routeLiftedU C f conj s C₀) X (eraseDecorated P) (fun _ J off =>
      Qw J (DecoSel.den (typedDecoProgram (routeLiftedU C f conj s C₀) X.letterOf tl P)
        (rwDT C f conj s C₀ A act readers hreaders code X loT un hcount hτ P c mk Ws D₀ Y)
        (rwOr C f conj s C₀ A act readers hreaders code X hreaders₀ hτ P c Tm Wo wp Y off))) 1 c 0) :
    ∀ Y, Dom Y →
    OracleFits wp (decoAlg (typedDecoProgram (routeLiftedU C f conj s C₀) X.letterOf tl P)
        (rwDT C f conj s C₀ A act readers hreaders code X loT un hcount hτ P c mk Ws D₀ Y))
      (rwOr C f conj s C₀ A act readers hreaders code X hreaders₀ hτ P c Tm Wo wp Y)
      (fun g σ => Qw g (DecoSel.den (typedDecoProgram (routeLiftedU C f conj s C₀) X.letterOf tl P)
        (rwDT C f conj s C₀ A act readers hreaders code X loT un hcount hτ P c mk Ws D₀ Y) σ)) c 0 :=
  fun Y hY => oracleFits_route (routeLiftedU C f conj s C₀) X (eraseDecorated P) hreaders₀ wp Tm P
    (rwDT C f conj s C₀ A act readers hreaders code X loT un hcount hτ P c mk Ws D₀ Y)
    (fun m => (pairValue hτ.act hτ.mul Wo (liftLeaf (routeLiftedU C f conj s C₀) code
      (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P)) c Y) m).left) Qw c hE hfit (hQw Y hY)

end Walk

end SymPlGH.Record.Direct
