module

public import SymPlGH.Even.Direct.Table.TableFoldedExtraction
public import SymPlGH.Even.Direct.ShapeFuseNode
public import SymPlGH.Even.Direct.Typed.TypedSteps
public import SymPlGH.Even.Direct.Even.EvenReplayLaws
public import SymPlGH.Even.Direct.Seed.SeedRouteTyped
public import SymPlGH.Even.Direct.RouteCore.RouteCoreShape
public import SymPlGH.Even.Direct.IslandLabels
public import SymPlGH.Even.Direct.Table.TableBankLetters

/-!
# The typing of the route at the replay table of even inputs

See Section 14 (the value of a replay state is read from a table fixed with the
datum, at finitely many types), Lemma 14.34 (an occurrence of kind F is a coupon of the table at
its type; gates, host passages, transports, junctions and the physical coupons carry the list `1`),
Lemmas 14.13 and 14.20 (the transported current and the adjoint products of the currents) and
Lemma 14.37 (the coupons of the island
cores).

At the replay table of even inputs the route typing (`EvenTableInputs.routeTypingAt`) takes the old labels and the
given further labels as the occurrences, each old label at its own type `couponType`, every other label of list `1`,
and the letter transports of the table as its transported currents, which start from bank letters (closed under the
letter transports, `letterTr_mem_bankLetterList`, and off the rails); the coupons of the island cores sit at the shapes
of their kinds (`coreShapeOf`), read off the labels and letters of the replay table, which do not depend on its typing
(`routeTypingAt_coreShape`). With no further label among the physical labels, the island labels and the transport
label:

* the physical labels and the island labels are of list `1` (`physicalOne_routeTypingAt`, `islandOne_routeTypingAt`);
* a further decoder is an occurrence listed at its further types (`routeTypingAt_listOne_decoder`,
  `routeTypingAt_types_decoder`): in an island core a decoder carries its own list variables (Section 14);
* a vacuum label is an occurrence typed at its current only (`vacOne_routeTypingAt`, `vacTypes_routeTypingAt`);
* the typing reads the coupons the fusion and the ungluing write (`fuseRouteTyped_routeTypingAt`): the transport label
  is of list `1` and transports through the letter transports of the table, the current of every vacuum is a bank
  letter, and the adjoint products of two vacua, the vacua and the current cups of the vacua are typed at the types of
  the folded extraction of the table (`couponType_currentCup`);
* a coupon with an old label on the words of its type (`OldTripleAt`) is typed (`tripleTypedAt_routeTypingAt`): an old
  label is no island label, so the clause of the island cores holds at it; over an entrance whose fixed recipes are
  such coupons (`FixedAtTypes`) and whose further decoders are listed at the types of their input words followed by
  the strand, the seed is typed (`seedTyped_routeTypingAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.TwoSorted

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}

namespace EvenTableInputs

variable {E : EvenTableLetters D DL DR C} {St : Bool → Type} {Cat : Type} [∀ s, Fintype (St s)] [Fintype Cat]
  (I : EvenTableInputs E St Cat)

/-- **The typing of the route at the table before the island cores** (for Lemma 14.13): the
occurrences are the old labels, each at its own type, and the further labels at their further types; every other label
is of list `1`; the transported current of a letter is the letter transport of the table; the currents a transport
starts from are the bank letters, closed under the letter transports and off the rails; no pair of words is a type of
an island core coupon. -/
def routeTypingBase (extraLabels : List ℕ) (extraTypes : ℕ → List (Word × Word)) (rail : Letter → Bool)
    (stripShape : Bool → Word → Word → Prop) (hrail : ∀ M ∈ E.bankLetterList, rail (M, false) = false) :
    RouteTyping where
  listOne l := !(decide (l ∈ TableLabel.oldLabelList (Bank := TableBank DL DR) (St := St) (Cat := Cat) ∨
    l ∈ extraLabels))
  types l := if l ∈ TableLabel.oldLabelList (Bank := TableBank DL DR) (St := St) (Cat := Cat) then [I.couponType l]
    else extraTypes l
  extraLabels := extraLabels
  tr := E.letterTr
  rail := rail
  stripShape := stripShape
  coreShape _ _ := False
  cur M := M ∈ E.bankLetterList
  cur_closed _ h x := E.letterTr_mem_bankLetterList x h
  cur_offRail := hrail

/-- **The typing of the route at the table** (for Lemma 14.13): the typing before the island
cores (`routeTypingBase`), with the coupons of the island cores at the shapes of their kinds (`coreShapeOf`) read off
the replay table, whose labels and letters do not depend on its typing. -/
def routeTypingAt (FD : I.FieldDecoderSquares) (extraLabels : List ℕ) (extraTypes : ℕ → List (Word × Word))
    (rail : Letter → Bool) (stripShape : Bool → Word → Word → Prop)
    (hrail : ∀ M ∈ E.bankLetterList, rail (M, false) = false) : RouteTyping :=
  { I.routeTypingBase extraLabels extraTypes rail stripShape hrail with
    coreShape := coreShapeOf (I.replayTable FD (I.routeTypingBase extraLabels extraTypes rail stripShape hrail))
      (I.routeTypingBase extraLabels extraTypes rail stripShape hrail).types
      (I.replayTable FD (I.routeTypingBase extraLabels extraTypes rail stripShape hrail)).islandLabel }

variable {I} {FD : I.FieldDecoderSquares} {extraLabels : List ℕ} {extraTypes : ℕ → List (Word × Word)}
  {rail : Letter → Bool} {stripShape : Bool → Word → Word → Prop}
  {hrail : ∀ M ∈ E.bankLetterList, rail (M, false) = false}

variable (FD) in
/-- **The island core types are those read at the table of every typing** (for Lemma 14.13): the shapes of the kinds
of the island core coupons (`coreShapeOf`) at the listed types of the route catalogue and the island labels. -/
theorem routeTypingAt_coreShape (typing : RouteTyping) :
    (I.routeTypingAt FD extraLabels extraTypes rail stripShape hrail).coreShape =
      coreShapeOf (I.replayTable FD typing) (routeTypes (I.replayTable FD typing) I.couponType extraTypes)
        (I.replayTable FD typing).islandLabel := rfl

/-- An old label is an occurrence of the typing. -/
theorem routeTypingAt_listOne_old {l : ℕ}
    (hl : l ∈ TableLabel.oldLabelList (Bank := TableBank DL DR) (St := St) (Cat := Cat)) :
    (I.routeTypingAt FD extraLabels extraTypes rail stripShape hrail).listOne l = false := by
  simp [routeTypingAt, routeTypingBase, hl]

/-- A label that is neither old nor further is of list `1`. -/
theorem routeTypingAt_listOne_of {l : ℕ}
    (hold : l ∉ TableLabel.oldLabelList (Bank := TableBank DL DR) (St := St) (Cat := Cat)) (hx : l ∉ extraLabels) :
    (I.routeTypingAt FD extraLabels extraTypes rail stripShape hrail).listOne l = true := by
  simp [routeTypingAt, routeTypingBase, hold, hx]

/-- An old label is listed at its own type only. -/
theorem routeTypingAt_types_old {l : ℕ}
    (hl : l ∈ TableLabel.oldLabelList (Bank := TableBank DL DR) (St := St) (Cat := Cat)) :
    (I.routeTypingAt FD extraLabels extraTypes rail stripShape hrail).types l = [I.couponType l] := by
  simp [routeTypingAt, routeTypingBase, hl]

variable (I) in
/-- A coupon `(l, x, y)` of a recipe over the word program `ws` is **old at its type**: its label is old and the words
at its two addresses are the type of its label. -/
def OldTripleAt (ws : WordProgram) (c : ℕ × ℕ × ℕ) : Prop :=
  c.1 ∈ TableLabel.oldLabelList (Bank := TableBank DL DR) (St := St) (Cat := Cat) ∧
    (ws.word c.2.1, ws.word c.2.2) = I.couponType c.1

variable (I) in
/-- **The fixed recipes of an entrance are old coupons at their types** (Lemma 14.20 and Theorem 14.1): every coupon of
the vertex states, the junctions and the edge coupon of the entrance is old at its type over the fixed words. -/
structure FixedAtTypes {FD : I.FieldDecoderSquares} {typing : RouteTyping} {Fld : Type} [Field Fld]
    {ι : Fld →+* E.K.K} {block : ℕ → ℕ → Fld} {field : Bool → ℕ → ℕ → Fld}
    (ent : EntranceCoupons (I.replayTable FD typing) ι block field) : Prop where
  vnode : ∀ s n, n < ent.fieldCount s → ∀ c ∈ recipeTriples (ent.vnode s n), I.OldTripleAt ent.fixedWords c
  jn : ∀ s j, 1 ≤ j → j ≤ ent.N → ∀ c ∈ recipeTriples (ent.jn s j), I.OldTripleAt ent.fixedWords c
  edge : ∀ c ∈ recipeTriples ent.edge, I.OldTripleAt ent.fixedWords c

variable (FD) (typing : RouteTyping)

/-- **The physical labels are of list `1`** (for Lemma 14.13): COPY, the corners and the strips,
when no further label is one
of them. -/
theorem physicalOne_routeTypingAt
    (hx : ∀ l ∈ extraLabels, l ≠ (I.replayTable FD typing).L.copy ∧ (∀ s, l ≠ (I.replayTable FD typing).L.corner s) ∧
      ∀ s, l ≠ (I.replayTable FD typing).strip s) :
    (I.replayTable FD typing).PhysicalOne (I.routeTypingAt FD extraLabels extraTypes rail stripShape hrail) := by
  set Tb := I.replayTable FD typing
  refine ⟨routeTypingAt_listOne_of Tb.physicalLabels.1 fun h => (hx _ h).1 rfl, fun s => ?_, fun s => ?_⟩
  · refine routeTypingAt_listOne_of ?_ fun h => (hx _ h).2.1 s rfl
    cases s
    · exact Tb.physicalLabels.2.1
    · exact Tb.physicalLabels.2.2
  · exact routeTypingAt_listOne_of (Tb.stripDistinct.2 s).2.2.2 fun h => (hx _ h).2.2 s rfl

/-- **A further decoder is an occurrence of the typing** (Lemma 14.37: in an island core a decoder carries its own list
variables). -/
theorem routeTypingAt_listOne_decoder {δ : ℕ} (hδ : δ ∈ extraLabels) :
    (I.routeTypingAt FD extraLabels extraTypes rail stripShape hrail).listOne δ = false := by
  simp [routeTypingAt, routeTypingBase, hδ]

/-- **At a decoder the listed types are the further types** (for Lemma 14.13): a decoder is no old label. -/
theorem routeTypingAt_types_decoder {s : Bool} {δ : ℕ} (hδ : δ ∈ (I.replayTable FD typing).decoders s) :
    (I.routeTypingAt FD extraLabels extraTypes rail stripShape hrail).types δ = extraTypes δ := by
  have hold : δ ∉ TableLabel.oldLabelList (Bank := TableBank DL DR) (St := St) (Cat := Cat) :=
    ((I.replayTable FD typing).decodersApart s δ hδ).1
  simp [routeTypingAt, routeTypingBase, hold]

/-- **The typing at the table contains the shapes of the kinds of the island cores** (for Lemma 14.13): a pair of words
at the shape of a kind read by the table is a type of its label (the hypothesis `hcore` of the retirement,
`RootTree.owner_nodeTypedIn`). -/
theorem routeTypingAt_coreShape_of_shapeAt :
    ∀ k ∈ coreKinds (I.replayTable FD typing), ∀ p,
      coreShapeAt (I.replayTable FD typing) (I.routeTypingAt FD extraLabels extraTypes rail stripShape hrail).types
          (I.replayTable FD typing).islandLabel k p →
        (I.routeTypingAt FD extraLabels extraTypes rail stripShape hrail).coreShape
          (coreLabel (I.replayTable FD typing) (I.replayTable FD typing).islandLabel k) p := by
  intro k hk p h
  rw [routeTypingAt_coreShape FD typing]
  exact coreShapeOf_of_shapeAt hk h

/-- **A vacuum label is an occurrence** (for Lemma 14.13): it is old. -/
theorem vacOne_routeTypingAt : ∀ s, ∀ ω ∈ (I.replayTable FD typing).vacua s,
    (I.routeTypingAt FD extraLabels extraTypes rail stripShape hrail).listOne ω = false :=
  fun s ω hω => routeTypingAt_listOne_old ((I.replayTable FD typing).vacuaOld s ω hω)

/-- A vacuum label of the table is the number of the vacuum of a current. -/
theorem exists_vacuum_of_mem_vacua {s : Bool} {ω : ℕ} (hω : ω ∈ (I.replayTable FD typing).vacua s) :
    ∃ M : TableBank DL DR s, ω = labelNumber (.vacuum s M : TableLabel (TableBank DL DR) St Cat) := by
  obtain ⟨x, hx, rfl⟩ := (TableLabel.mem_numbersWhere _ ω).mp hω
  rcases x with ⟨s', M⟩ | _ | _ | _ | _ | _ | _ | _ | _
  all_goals try (simp [TableLabel.isVacuum] at hx; done)
  simp only [TableLabel.isVacuum, beq_iff_eq] at hx
  subst hx
  exact ⟨M, rfl⟩

/-- The type of the vacuum of a current: the flagged letter of the current. -/
theorem couponType_vacuum (s : Bool) (M : TableBank DL DR s) :
    I.couponType (labelNumber (.vacuum s M : TableLabel (TableBank DL DR) St Cat)) =
      (([] : Word), [(E.bankN s M, true)]) :=
  oldType_number _ _ _ (x := (.vacuum s M : TableLabel (TableBank DL DR) St Cat)) rfl

/-- The type of the adjoint product of two currents: `[(M₁₂, false), (M₂, true), (M₁, true)]`. -/
theorem couponType_productAdjoint (s : Bool) (A B : TableBank DL DR s) :
    I.couponType (labelNumber (.productAdjoint s A B : TableLabel (TableBank DL DR) St Cat)) =
      (([] : Word), [(E.bankN s (E.tableProd s A B), false), (E.bankN s B, true), (E.bankN s A, true)]) :=
  oldType_number _ _ _ (x := (.productAdjoint s A B : TableLabel (TableBank DL DR) St Cat)) rfl

/-- The type of the current cup of a current: the letter of the current read backward, then forward. -/
theorem couponType_currentCup (s : Bool) (M : TableBank DL DR s) :
    I.couponType (labelNumber (.currentCup s M : TableLabel (TableBank DL DR) St Cat)) =
      (([] : Word), [(E.bankN s M, false), (E.bankN s M, true)]) :=
  oldType_number _ _ _ (x := (.currentCup s M : TableLabel (TableBank DL DR) St Cat)) rfl

/-- The type of a completed coupon: its word. -/
theorem couponType_completed (c : Cat) :
    I.couponType (labelNumber (.completed c : TableLabel (TableBank DL DR) St Cat)) = (([] : Word), I.Cpl.word c) :=
  oldType_number _ _ _ (x := (.completed c : TableLabel (TableBank DL DR) St Cat)) rfl

variable {fixed : ∀ n ≤ q, ∃ root : D.presentation.field.K, D.presentation.field.complexEmbedding root =
    balancedCopyScale n}
  {finite : ∀ m (word : Fin m → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite}

/-- **A vacuum label is typed at its current only** (for Lemma 14.13): its one listed type is its own, the flagged
letter of its current. -/
theorem vacTypes_routeTypingAt (hI : I.transportEntry = E.tableTransport) :
    ∀ s, ∀ ω ∈ (I.replayTable FD typing).vacua s,
      ∀ t ∈ (I.routeTypingAt FD extraLabels extraTypes rail stripShape hrail).types ω,
        t = (([] : Word), [((I.tableFoldedExtraction fixed finite FD typing hI).vacLetter ω, true)]) := by
  intro s ω hω t ht
  rw [routeTypingAt_types_old ((I.replayTable FD typing).vacuaOld s ω hω), List.mem_singleton] at ht
  obtain ⟨M, rfl⟩ := I.exists_vacuum_of_mem_vacua FD typing hω
  rw [ht, I.couponType_vacuum s M]
  show _ = (([] : Word), [(I.foldVacLetter (labelNumber (.vacuum s M : TableLabel (TableBank DL DR) St Cat)), true)])
  rw [I.foldVacLetter_vacuum]

/-- **The typing reads the coupons the fusion and the ungluing write** (for Lemma 14.13): the
transport label is of list `1` and transports through the letter transports of the table; the current of every vacuum
is a bank letter; the adjoint products of two vacua of a bank, the vacua and the current cups of the vacua are listed at
the types of the folded extraction of the table. -/
theorem fuseRouteTyped_routeTypingAt (hI : I.transportEntry = E.tableTransport)
    (htr : (I.replayTable FD typing).transportLabel ∉ extraLabels) :
    (I.tableFoldedExtraction fixed finite FD typing hI).FuseRouteTyped
      (I.routeTypingAt FD extraLabels extraTypes rail stripShape hrail) := by
  set Tb := I.replayTable FD typing
  refine ⟨routeTypingAt_listOne_of Tb.transportApart.1 htr, fun W M => rfl, fun s ω hω => ?_,
    fun s ωL hL ωR hR _ => ?_, fun s ω hω _ => ?_, fun s ω hω _ => ?_⟩
  · obtain ⟨M, rfl⟩ := I.exists_vacuum_of_mem_vacua FD typing hω
    show I.foldVacLetter (labelNumber (.vacuum s M : TableLabel (TableBank DL DR) St Cat)) ∈ E.bankLetterList
    rw [I.foldVacLetter_vacuum]
    exact E.mem_bankLetterList.mpr ⟨s, M, rfl⟩
  · obtain ⟨B, rfl⟩ := I.exists_vacuum_of_mem_vacua FD typing hL
    obtain ⟨A, rfl⟩ := I.exists_vacuum_of_mem_vacua FD typing hR
    show (([] : Word), [(I.foldProductLetter (I.foldVacLetter _) (I.foldVacLetter _), false),
      (I.foldVacLetter _, true), (I.foldVacLetter _, true)]) ∈
        (I.routeTypingAt FD extraLabels extraTypes rail stripShape hrail).types
          (I.foldProductAdjoint (I.foldVacLetter _) (I.foldVacLetter _))
    rw [I.foldVacLetter_vacuum, I.foldVacLetter_vacuum, I.foldProductLetter_bankN, I.foldProductAdjoint_bankN,
      routeTypingAt_types_old (I.product_old FD typing (.productAdjoint s A B) rfl fun _ => rfl).1,
      I.couponType_productAdjoint]
    exact List.mem_singleton_self _
  · have h := vacTypes_routeTypingAt (extraLabels := extraLabels) (extraTypes := extraTypes) (rail := rail)
      (stripShape := stripShape) (hrail := hrail) (fixed := fixed) (finite := finite) FD typing hI s ω hω
    rw [routeTypingAt_types_old (Tb.vacuaOld s ω hω)] at h ⊢
    have e := h _ (List.mem_singleton_self _)
    rw [e]
    exact List.mem_singleton_self _
  · obtain ⟨M, rfl⟩ := I.exists_vacuum_of_mem_vacua FD typing hω
    show (([] : Word), [(I.foldVacLetter (labelNumber (.vacuum s M : TableLabel (TableBank DL DR) St Cat)), false),
      (I.foldVacLetter (labelNumber (.vacuum s M : TableLabel (TableBank DL DR) St Cat)), true)]) ∈
        (I.routeTypingAt FD extraLabels extraTypes rail stripShape hrail).types
          (I.foldCurrentCup (labelNumber (.vacuum s M : TableLabel (TableBank DL DR) St Cat)))
    rw [I.foldVacLetter_vacuum, I.foldCurrentCup_vacuum,
      routeTypingAt_types_old (I.product_old FD typing (.currentCup s M) rfl fun _ => rfl).1,
      I.couponType_currentCup]
    exact List.mem_singleton_self _

/-- **A coupon old at its type is typed** (for Lemma 14.13): its label is an occurrence listed at its own type, and
it is not the transport label, COPY, a strip, an island label, a chart or a corner. -/
theorem tripleTypedAt_routeTypingAt {ws : WordProgram} {c : ℕ × ℕ × ℕ} (h : I.OldTripleAt ws c) :
    TripleTypedAt (I.replayTable FD typing) (I.routeTypingAt FD extraLabels extraTypes rail stripShape hrail) ws c := by
  set Tb := I.replayTable FD typing
  obtain ⟨hold, htype⟩ := h
  have hold' : c.1 ∈ Tb.oldLabels := hold
  refine ⟨fun _ => ⟨?_, Or.inl hold'⟩, fun e => (Tb.transportApart.1 (e ▸ hold')).elim,
    fun e => (Tb.physicalLabels.1 (e ▸ hold')).elim, fun s e => ((Tb.stripDistinct.2 s).2.2.2 (e ▸ hold')).elim,
    fun s hs => ((Tb.apart_of_mem_islandLabels hs).1 hold').elim, fun e => (Tb.transportApart.1 (e ▸ hold')).elim,
    fun s hs => (Tb.chartsApart s _ hs).1 hold', Tb.oldLabel_ne_corner hold'⟩
  rw [routeTypingAt_types_old hold, htype]
  exact List.mem_singleton_self _

variable (I) in
/-- **The types of the decoders of the table** (for Lemma 14.13): the field decoder of a state at
the field word of the state followed by the strand, the decoder of a current at the dual of the letter of the current
followed by the strand, the constant decoder of a shore at the strand alone; no type at another label. -/
def decoderTypes (l : ℕ) : List (Word × Word) :=
  match I.tableLabelAt l with
  | some (.fieldDecoder s m) => [(([] : Word), I.fieldWord s m ++ [(E.strandLetter s, false)])]
  | some (.vacuumDecoder s M) => [(([] : Word), [(E.bankN s M, true), (E.strandLetter s, false)])]
  | some (.unitDecoder s) => [(([] : Word), [(E.strandLetter s, false)])]
  | _ => []

variable (I) in
/-- A field decoder label has the single decoder type with empty input and with output the field
    word followed by the strand letter. -/
theorem decoderTypes_fieldDecoder (s : Bool) (m : St s) :
    I.decoderTypes (labelNumber (.fieldDecoder s m : TableLabel (TableBank DL DR) St Cat)) =
      [(([] : Word), I.fieldWord s m ++ [(E.strandLetter s, false)])] := by
  rw [decoderTypes, I.tableLabelAt_number]

variable (I) in
/-- A vacuum decoder label has the single decoder type with empty input and with output the flipped
    bank letter followed by the strand letter. -/
theorem decoderTypes_vacuumDecoder (s : Bool) (M : TableBank DL DR s) :
    I.decoderTypes (labelNumber (.vacuumDecoder s M : TableLabel (TableBank DL DR) St Cat)) =
      [(([] : Word), [(E.bankN s M, true), (E.strandLetter s, false)])] := by
  rw [decoderTypes, I.tableLabelAt_number]

variable (I) in
/-- The unit decoder label has the single decoder type with empty input and with output the strand
    letter. -/
theorem decoderTypes_unitDecoder (s : Bool) :
    I.decoderTypes (labelNumber (.unitDecoder s : TableLabel (TableBank DL DR) St Cat)) =
      [(([] : Word), [(E.strandLetter s, false)])] := by
  rw [decoderTypes, I.tableLabelAt_number]

/-- **The decoder of a vacuum is listed at the dual of the letter of its current followed by the
strand** (for Lemma 14.13): the type of the decoder of the gathered vacuum on its gate. -/
theorem foldVacDecoder_mem_decoderTypes {s : Bool} {ω : ℕ} (hω : ω ∈ (I.replayTable FD typing).vacua s) :
    (([] : Word), [(I.foldVacLetter ω, true), ((I.replayTable FD typing).L.strand s, false)]) ∈
      I.decoderTypes (I.foldVacDecoder ω) := by
  obtain ⟨M, rfl⟩ := mem_vacua (I.replayTable_fit FD typing) s ω hω
  rw [I.foldVacDecoder_vacuum, I.foldVacLetter_vacuum, decoderTypes_vacuumDecoder]
  cases s <;> exact List.mem_singleton_self _

/-- **The seed is typed at the route typing** (for Lemma 14.13): over an entrance whose recipes are
typed and whose fixed recipes are old coupons at their types, when no further label is COPY, a corner or a strip, and
a decoder of the entrance that is a further label lists the type of its input word followed by the strand. COPY, the
strips and the corners are of list `1`, a decoder is written at its type, and every coupon of a fixed recipe is an
occurrence at its own type. -/
theorem seedTyped_routeTypingAt {Fld : Type} [Field Fld] {ι : Fld →+* E.K.K} {block : ℕ → ℕ → Fld}
    {field : Bool → ℕ → ℕ → Fld} (ent : EntranceCoupons (I.replayTable FD typing) ι block field)
    (typed : EntranceTyped (I.replayTable FD typing) ent) (fixedAt : I.FixedAtTypes ent)
    (hx : ∀ l ∈ extraLabels, l ≠ (I.replayTable FD typing).L.copy ∧ (∀ s, l ≠ (I.replayTable FD typing).L.corner s) ∧
      ∀ s, l ≠ (I.replayTable FD typing).strip s)
    (hdec : ∀ s n, n < ent.fieldCount s → ent.dec s n ∈ extraLabels →
      (([] : Word), ent.zword s n ++ [((I.replayTable FD typing).L.strand s, false)]) ∈ extraTypes (ent.dec s n)) :
    SeedTyped (I.replayTable FD typing) (I.routeTypingAt FD extraLabels extraTypes rail stripShape hrail) ent := by
  have P := physicalOne_routeTypingAt (extraTypes := extraTypes) (rail := rail) (stripShape := stripShape)
    (hrail := hrail) FD typing hx
  refine ⟨typed, P.1, P.2.2, fun s h => absurd ((P.2.1 s).symm.trans h) (by decide),
    fun s n hn h => ?_,
    fun s n hn c hc => tripleTypedAt_routeTypingAt FD typing (fixedAt.vnode s n hn c hc),
    fun s j h1 h2 c hc => tripleTypedAt_routeTypingAt FD typing (fixedAt.jn s j h1 h2 c hc),
    fun c hc => tripleTypedAt_routeTypingAt FD typing (fixedAt.edge c hc)⟩
  have hδ := ent.decMem s n
  have hmem : ent.dec s n ∈ extraLabels := by
    by_contra hx'
    have hold : ent.dec s n ∉ TableLabel.oldLabelList (Bank := TableBank DL DR) (St := St) (Cat := Cat) :=
      ((I.replayTable FD typing).decodersApart s _ hδ).1
    rw [routeTypingAt_listOne_of hold hx'] at h
    cases h
  rw [routeTypingAt_types_decoder FD typing hδ]
  exact ⟨hdec s n hn hmem, Or.inr hmem⟩

end EvenTableInputs

end SymPlGH.Record.Direct
