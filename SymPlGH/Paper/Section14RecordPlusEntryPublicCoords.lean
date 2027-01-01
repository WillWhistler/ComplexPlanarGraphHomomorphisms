module

public import SymPlGH.Paper.Section14RecordPlusEntryPublicCoordsBends
public import SymPlGH.Paper.Section14RecordPlusEntryPublicCoordsNames
public import SymPlGH.Paper.Section14RecordPlusEntryValuesAssembly
public import SymPlGH.Paper.Section14RecordPlusEntryExtraTurns
public import SymPlGH.Paper.Section14RecordPlusEntryTupleKindsFit

/-!
# The turn coordinates of `D⁺` along chains of letters (Section 14.10, Lemma 14.47; Lemmas 14.37, 14.47)

At a closed record of the run, the turn coordinates of the expansion `D⁺` are carried by the read bends on the
flattened nodes, by the read bends on the literal letters and by the tables. A leaf of its own (a bend on a literal
letter, a table) whose letter lies on a colour run carries no name: a colour wire carries no label (Lemma 14.47), and
no chain of letters reaches it from a reader of a text variable. Every other turn coordinate is reached from the
reader of the start of its label by a chain of letters whose transport follows the value of the coordinate
(`Record.publicCoord`): at a read bend on a flattened node through the names of the node along its ribbon (Lemma 14.47,
`Record.publicNamesAt`), at a leaf of its own through the chain from the start found by the search.

The values are those of the members and the decorations at the names (`Record.publicLeaf`): the value of a decoration
(`Record.decoValD`), the member of the occurrence of a flattened node at a bend (`Record.memberValD`), the value of the
chain from the start at a leaf of its own (`Record.startVal`). In the form of the hypothesis of `chains_of_coords`
(`Record.publicHcoord`): the start variable of the label of the datum of the coordinate, read at a reader of the sort
of the typed letter at the start.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {P : PlusData} {Cat : PlusCatalogue P} {wl : ℕ → Word} {K : RecordKit} {r : Record}

/-! ## The leaves of their own on a colour run -/

variable (Cat K r) in
/-- **A leaf of its own on a colour run**: a word node that is no read bend on a node of the flattened program (a bend
on a literal letter, a table) whose letter lies on a colour run of the expansion with markers. -/
def Record.ColourHead (e : ℕ × ℕ × CExpr P.R.signature) : Prop :=
  (∀ q, e.2.2 = .cup q ∨ e.2.2 = .cap q → isLitNode (Cat.plusProgram r.program) q.1 = true) ∧
    colAt Cat r.program (leavesFrom (Record.plusTagged Cat K r).2 0) (Record.extraTarget Cat K r e) = true

/-! ## The decorations of the decorated program with the leaves of their own -/

theorem Record.decos_plusP0R {h : ℕ} (hh : h ∈ (Record.plusP0R Cat wl K r).decos) :
    0 < h ∧ h < (Record.plusDecoProgram Cat wl K r).length := by
  obtain ⟨n, hn, hnh⟩ := List.mem_filterMap.mp hh
  unfold Record.plusP0R at hn
  rcases List.mem_append.mp hn with hn | hn
  · obtain ⟨X, hX, hgX⟩ := List.getElem_of_mem hn
    cases n with
    | deco h' a =>
        simp only [Option.some.injEq] at hnh
        subst hnh
        have hg : (Record.plusDecoProgram Cat wl K r)[X]? = some (.deco h' a) := by
          rw [List.getElem?_eq_getElem hX, hgX]
        obtain ⟨e1, -⟩ := plusDeco_deco wl Cat _ _ hg
        subst e1
        refine ⟨Nat.pos_of_ne_zero fun h0 => ?_, hX⟩
        subst h0
        have h0' : (Record.plusDecoProgram Cat wl K r)[0]? = some .empty := by
          simp [Record.plusDecoProgram, plusDeco, decoFlat]
        rw [hg] at h0'
        cases h0'
    | _ => simp at hnh
  · unfold wordExtras at hn
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hn
    simp at hnh

/-! ## The values at the names -/

variable {RT : RecordDatum P.L} {G : Type} [Group G]
  (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d)

variable (Cat wl K) in
/-- **The offset of the members** of the oracle: the length of the decorated program with the leaves of their own. -/
def Record.publicM (r : Record) : ℕ := (Record.plusP0R Cat wl K r).length

variable (Cat wl K) in
/-- **The bound of the base of leaves**: the members follow the decorations, one per word node. -/
def Record.publicN (r : Record) : ℕ := Record.publicM Cat wl K r + nWord (Record.plusD Cat K r)

variable (Cat K) in
/-- **The member of a word node at the names**: at a read bend on a node of the flattened program, the member of its
occurrence; at a leaf of its own, the value of the chain from the start found by the search. -/
def Record.publicMember (r : Record) (y : List (Fin d)) (e : ℕ × ℕ × CExpr P.R.signature) :
    RT.Perms ⋊[actHom hτ.act hτ.mul] G :=
  match e.2.2 with
  | .cup q => if isLitNode (Cat.plusProgram r.program) q.1 = true then
      Record.startVal Cat K TL hτ code r y (Record.extraSteps Cat K r e)
      else Record.memberValD Cat K TL hτ code r y q.1 ⟨e.2.1, 0, 0, q.2⟩
  | .cap q => if isLitNode (Cat.plusProgram r.program) q.1 = true then
      Record.startVal Cat K TL hτ code r y (Record.extraSteps Cat K r e)
      else Record.memberValD Cat K TL hτ code r y q.1 ⟨e.2.1, 0, 0, q.2⟩
  | _ => Record.startVal Cat K TL hτ code r y (Record.extraSteps Cat K r e)

variable (Cat wl K) in
/-- **The values of the leaves at the names** (the base of leaves of the oracle): `1` at `0`, the value of the
decoration at the address of a decoration, the member of the word node at the offset `M` past its own offset. -/
def Record.publicLeaf (r : Record) (y : List (Fin d)) (j : ℕ) : RT.Perms × G :=
  let g : RT.Perms ⋊[actHom hτ.act hτ.mul] G :=
    if j = 0 then 1
    else if j < Record.publicM Cat wl K r then
      Record.decoValD Cat K TL hτ code r y (Record.startValR Cat K TL hτ code r y) j
    else match (wordNodesFrom (Record.plusD Cat K r) 0 0)[j - Record.publicM Cat wl K r]? with
      | some e => Record.publicMember Cat K TL hτ code r y e
      | none => 1
  (g.left, g.right)

theorem Record.publicLeaf_zero (y : List (Fin d)) : Record.publicLeaf Cat wl K TL hτ code r y 0 = (1, 1) := by
  simp [Record.publicLeaf]

theorem Record.publicLeaf_deco (y : List (Fin d)) {h : ℕ} (hh : h ∈ (Record.plusP0R Cat wl K r).decos) :
    (⟨(Record.publicLeaf Cat wl K TL hτ code r y h).1, (Record.publicLeaf Cat wl K TL hτ code r y h).2⟩ :
      RT.Perms ⋊[actHom hτ.act hτ.mul] G) =
      Record.decoValD Cat K TL hτ code r y (Record.startValR Cat K TL hτ code r y) h := by
  obtain ⟨h0, hl⟩ := Record.decos_plusP0R hh
  have hM : h < Record.publicM Cat wl K r := by
    unfold Record.publicM Record.plusP0R; rw [List.length_append]; omega
  simp only [Record.publicLeaf, if_neg (Nat.pos_iff_ne_zero.mp h0), if_pos hM]

theorem Record.publicLeaf_member (y : List (Fin d)) {e : ℕ × ℕ × CExpr P.R.signature}
    (he : e ∈ wordNodesFrom (Record.plusD Cat K r) 0 0) :
    (⟨(Record.publicLeaf Cat wl K TL hτ code r y (e.1 + Record.publicM Cat wl K r)).1,
      (Record.publicLeaf Cat wl K TL hτ code r y (e.1 + Record.publicM Cat wl K r)).2⟩ :
      RT.Perms ⋊[actHom hτ.act hτ.mul] G) = Record.publicMember Cat K TL hτ code r y e := by
  have hM : 0 < Record.publicM Cat wl K r := by
    unfold Record.publicM Record.plusP0R Record.plusDecoProgram plusDeco decoFlat
    simp
  obtain ⟨hl, hg⟩ := getElem_wordNodesFrom (Record.plusD Cat K r) he
  have hget : (wordNodesFrom (Record.plusD Cat K r) 0 0)[e.1 + Record.publicM Cat wl K r -
      Record.publicM Cat wl K r]? = some e := by
    rw [Nat.add_sub_cancel, List.getElem?_eq_getElem hl, hg]
  simp only [Record.publicLeaf, if_neg (show e.1 + Record.publicM Cat wl K r ≠ 0 by omega),
    if_neg (show ¬ e.1 + Record.publicM Cat wl K r < Record.publicM Cat wl K r by omega), hget]

theorem Record.offset_lt_nWord {e : ℕ × ℕ × CExpr P.R.signature} (he : e ∈ wordNodesFrom (Record.plusD Cat K r) 0 0) :
    e.1 < nWord (Record.plusD Cat K r) := by
  have hm : e.1 ∈ (wordNodesFrom (Record.plusD Cat K r) 0 0).map Prod.fst := List.mem_map_of_mem he
  rw [offsets_wordNodesFrom] at hm
  simpa using (List.mem_range'_1.mp hm).2

/-! ## The bends and the tables at the expansion with markers -/

omit [Group G] in
theorem Record.bend_tagged (htr : Cat.TransColour) (hcov : r.Covered Cat K) {o : ℕ} {d : CExpr P.R.signature}
    {q : ℕ × Bool} (hq : d = .cup q ∨ d = .cap q) (hd : (o, d) ∈ leavesFrom (Record.plusD Cat K r) 0) :
    (o, d) ∈ leavesFrom (Record.plusTagged Cat K r).2 0 := by
  obtain ⟨c, hc, h | ⟨⟨i, j, o', a, -, -, hdd⟩, -⟩⟩ := leaf_tagged_of_plusD htr hcov hd
  · exact h.1 ▸ hc
  · rcases legD_shape (Cat := Cat) (K := K) (r := r) (i := i) (j := j) (o := o') (a := a) with h | h | h <;>
      rw [h] at hdd <;> rcases hq with rfl | rfl <;> cases hdd

/-! ## The turn coordinates along chains -/

variable [Fintype G] (tl : Letter → G → Letter)

/-- **A turn coordinate of `D⁺` off the colour runs is reached along a chain following its value** (Lemma
14.47, Lemmas 14.37 and 14.47): at a closed record of the run, a letter `x` carrying the turn coordinate `m` of
`D⁺` at a word node that is no leaf of its own on a colour run is reached, from the reader `x₀` of the start variable of
the label of the datum of `m`, by a chain of letters whose transport follows the value of the coordinate over the base
of leaves at the names (`Record.publicLeaf`). -/
theorem Record.publicCoord [hPR : RT.PrincipalReaders] (hinj : Cat.LettersApart) (htr : Cat.TransColour)
    (hl : Cat.WordsListed r.program) (hold : Cat.OldWords r.program) (hwt : r.WellTyped K) (hcov : r.Covered Cat K)
    (hroot : r.rootNode < r.exprs.length)
    (hwords : (nodeValue K r r.rootNode).src = [] ∧ (nodeValue K r r.rootNode).tgt = [])
    (hLW : Record.LeafWires Cat K r) (hLC : Record.LegWiresC Cat K r) (hR : Record.Ribbons Cat K r) {root : ℕ}
    (hc : r.IsClosed root) (hinv : PlusRunInvW Cat K r) (hflatT : Cat.FlatTops r.program)
    (hf : ∀ ws, Cat.flat ws = flatD wl ws) (ha : ∀ ws, Cat.flatAddr ws = flatAddrD wl ws)
    (htyp : LetTyped P.X (Record.tws Cat K r) (Record.plusD Cat K r))
    (hσ : ∀ x, TL.σ (P.X.letterOf (dualLetter x)) * TL.σ (P.X.letterOf x) = 1)
    (hdualL : ∀ (l : G) (x : Letter),
      TL.lo (TL.σ (P.X.letterOf x) * l) (P.X.letterOf (dualLetter x)) = RT.dual (TL.lo l (P.X.letterOf x)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)
    (hlc : ∀ ℓ, ℓ < Cat.n0 r.program → ∀ c o, (Record.tws Cat K r).getD ℓ .empty = .letter c o →
      Cat.isColour (c, o) = false)
    (hmate : ∀ x, TL.σ (P.X.letterOf (dualLetter x)) = (TL.σ (P.X.letterOf x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (TL.σ (P.X.letterOf x) * l) = dualLetter (tl x l))
    (hreaders₀ : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a)
    (letterCup : ∀ a : Letter, OExpr P.R.signature [] [P.X.letterOf a, P.X.letterOf (dualLetter a)])
    (hcap : ∀ q, nTurns P.X (Record.tws Cat K r) letterCup (.cap q) =
      (portWordAt (Record.tws Cat K r) q).length + (portWordAt (Record.tws Cat K r) q).length)
    (htab : ∀ off o l s t, (off, o, CExpr.table l s t) ∈ wordNodesFrom (Record.plusD Cat K r) 0 0 →
      nTurns P.X (Record.tws Cat K r) letterCup (.table l s t) = 1 ∧ portWordAt (Record.tws Cat K r) t ≠ [] ∧
        l = Cat.transLabel)
    (lifts : List (List G))
    (hfit : ∀ e ∈ wordNodesFrom (Record.plusD Cat K r) 0 0,
      (nodeData TL P.X.letterOf tl hreaders₀
        (renameMembers (· + Record.publicM Cat wl K r) (Record.plusTurnsR Cat wl K r)) lifts
        (Record.plusP0R Cat wl K r) e).length = nTurns P.X (Record.tws Cat K r) letterCup e.2.2)
    (y : List (Fin d)) {x : ℕ × ℕ} {m : ℕ}
    (hxm : (x, m) ∈ turnLetters P.X (Record.tws Cat K r) letterCup plusTabTurns (Record.plusD Cat K r) 0 0)
    (hnc : ∀ e ∈ wordNodesFrom (Record.plusD Cat K r) 0 0, ∀ i,
      LeafTurn (R₀ := P.R) (Record.tws Cat K r) plusTabTurns e.2.1 e.2.2 x i → ¬ Record.ColourHead Cat K r e) :
    ∃ (t : DecoLetter) (a'' : ℕ) (x₀ : ℕ × ℕ) (s : List (FlowStep × Bool)) (a a' : Fin RT.letters),
      (turnDataL TL P.X.letterOf tl hreaders₀
        (renameMembers (· + Record.publicM Cat wl K r) (Record.plusTurnsR Cat wl K r)) lifts
        (Record.plusP0R Cat wl K r) (Record.plusD Cat K r) 0)[m]? = some (.inl (a'', t)) ∧
      (x₀, t.2.1.1) ∈ varLetters (Record.plusD Cat K r) 0 0 ∧
      LetterChainOK (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) (Record.plusD Cat K r) x₀ s x ∧
      LeafEntry TL (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
        (Record.tws Cat K r) 1 (Record.plusD Cat K r) 0 x₀ a ∧
      Follows (chainTransport TL code act (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
          (Record.tws Cat K r) 1 (Record.plusD Cat K r) y s)
        (turnValue G τ (leafBase (Record.publicN Cat wl K r)) (Record.plusP0R Cat wl K r)
          (turnDataL TL P.X.letterOf tl hreaders₀
            (renameMembers (· + Record.publicM Cat wl K r) (Record.plusTurnsR Cat wl K r)) lifts
            (Record.plusP0R Cat wl K r) (Record.plusD Cat K r) 0)
          (Record.publicLeaf Cat wl K TL hτ code r y) m) a a' := by
  set M := Record.publicM Cat wl K r with hMdef
  set N := Record.publicN Cat wl K r with hNdef
  have hpass : ∀ {X : ℕ}, X < Cat.n0 r.program → ∀ {B B' : OccBlock},
      OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B →
      OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B' → ∀ {o : ℕ},
      CrossStep (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X o B B' →
      ∃ l s t, (o, CExpr.table l s t) ∈ leavesFrom (Record.plusTagged Cat K r).2 0 ∧
        ∀ p < Record.flen Cat K r X, ∃ j, j < (portWordAt (Record.tws Cat K r) t).length ∧
          plusPasses (Record.tws Cat K r) l s t j ∧
          blockLetter (Record.tws Cat K r) X B' p = (o, (portWordAt (Record.tws Cat K r) s).length + j) ∧
          blockLetter (Record.tws Cat K r) X B p =
            (o, tableCont (Record.tws Cat K r) s (portWordAt (Record.tws Cat K r) s).length j) :=
    fun hX _ _ hB hB' _ h => crossStep_passes Cat K htr r hcov hX hB hB' h
  have hspec : ∀ X C, X < Cat.n0 r.program → 0 < Record.flen Cat K r X → Record.chainOfF Cat K r X = some C →
      Record.ChainSpec Cat K r X C := fun X C hX hL => (Record.chainOfF_spec htr hcov hc hinv hflatT hX hL).1 C
  have hiff : ∀ X, X < Cat.n0 r.program → 0 < Record.flen Cat K r X →
      ((∃ B, OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B) ↔ (Record.chainOfF Cat K r X).isSome) :=
    fun X hX hL => (Record.chainOfF_spec htr hcov hc hinv hflatT hX hL).2
  have hbound : ∀ e ∈ wordNodesFrom (Record.plusD Cat K r) 0 0, ∀ x i,
      LeafTurn (R₀ := P.R) (Record.tws Cat K r) plusTabTurns e.2.1 e.2.2 x i →
        i < nTurns P.X (Record.tws Cat K r) letterCup e.2.2 := by
    intro e he x i h
    rcases h with ⟨q, h1, hi, -⟩ | ⟨q, h1, hi, -⟩ | ⟨l, s, t, p, h1, hp, -, rfl⟩
    · rw [h1, nTurns_cup]; rw [h1] at hi; simpa [runTgt, lettersAt] using hi
    · rw [h1, hcap]; rw [h1] at hi; simpa [runSrc, lettersAt] using hi
    · have hm : (e.1, e.2.1, CExpr.table l s t) ∈ wordNodesFrom (Record.plusD Cat K r) 0 0 := by
        rw [← h1]; exact he
      rw [h1, (htab _ _ _ _ _ hm).1]
      simp only [plusTabTurns, List.mem_singleton] at hp
      subst hp; exact Nat.zero_lt_one
  obtain ⟨-, -, e, he, i, hdi, hlt⟩ := turnDataL_at TL P.X.letterOf tl hreaders₀ P.X (Record.tws Cat K r) letterCup
    plusTabTurns (renameMembers (· + M) (Record.plusTurnsR Cat wl K r)) lifts (Record.plusP0R Cat wl K r)
    (Record.plusD Cat K r) 0 0 0 hfit hbound x m hxm
  rw [Nat.sub_zero] at hdi
  have hnce := hnc e he i hlt
  obtain ⟨off, o, ℓ⟩ := e
  have hmN : off + M ≤ N := by
    have := Record.offset_lt_nWord he; simp only at this; rw [hNdef]; unfold Record.publicN; omega
  have hleafM := Record.publicLeaf_member (wl := wl) TL hτ code y he
  simp only at hleafM
  have hmem := mem_leaves_of_wordNodes _ 0 0 _ he
  simp only at hmem
  by_cases hb : ∃ q, (ℓ = .cup q ∨ ℓ = .cap q) ∧ isLitNode (Cat.plusProgram r.program) q.1 = false
  · -- a read bend on a node of the flattened program
    obtain ⟨q, hq, hfl⟩ := hb
    have hd : (o, CExpr.cup q) ∈ leavesFrom (Record.plusD Cat K r) 0 ∨
        (o, CExpr.cap q) ∈ leavesFrom (Record.plusD Cat K r) 0 := by
      rcases hq with rfl | rfl
      · exact Or.inl hmem
      · exact Or.inr hmem
    have hne : portWordAt (Record.tws Cat K r) q ≠ [] := by
      intro h0
      rcases hlt with ⟨q', h1, hi, -⟩ | ⟨q', h1, hi, -⟩ | ⟨l, s, t, p, h1, -, -, -⟩
      · rcases hq with rfl | rfl <;> cases h1
        simp [runTgt, lettersAt, h0] at hi
      · rcases hq with rfl | rfl <;> cases h1
        simp [runSrc, lettersAt, h0] at hi
      · rcases hq with rfl | rfl <;> cases h1
    have hX := Record.bend_lt_n0 htr hcov hflatT.1 hd hfl hne
    have hL : 0 < Record.flen Cat K r q.1 := by
      unfold Record.flen
      have := congrArg List.length (show portWordAt (Record.tws Cat K r) q = _ from rfl)
      rw [length_portWordAt] at this
      rcases Nat.eq_zero_or_pos ((Record.tws Cat K r).word q.1).length with h0 | h0
      · exfalso; apply hne; rw [← List.length_eq_zero_iff, length_portWordAt]; exact h0
      · exact h0
    have hocc : OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 q.1 ⟨o, 0, 0, q.2⟩ := by
      have hT := Record.bend_tagged htr hcov hq hmem
      refine ⟨(o, ℓ), hT, rfl, (0, q), ?_, rfl, ?_⟩
      · rcases hq with rfl | rfl <;> simp [leafPorts]
      · unfold portOccs
        refine List.mem_map.mpr ⟨(0, false), ?_, ?_⟩
        · simp [subOcc]
        · cases q.2 <;> simp
    obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp ((hiff q.1 hX hL).mp ⟨_, hocc⟩)
    have hlet : Record.isLetterNode Cat K r q.1 = false := hfl
    have hN := Record.publicNamesAt TL hτ code hinj htr hl hold hwt hcov hroot hwords hLW hLC hR hc hinv hflatT hf ha
      htyp hσ hdualL hds hlc y q.1 hX hlet C hC
    have hleafM' : (⟨(Record.publicLeaf Cat wl K TL hτ code r y (off + M)).1,
        (Record.publicLeaf Cat wl K TL hτ code r y (off + M)).2⟩ : RT.Perms ⋊[actHom hτ.act hτ.mul] G) =
        Record.memberValD Cat K TL hτ code r y q.1 ⟨o, 0, 0, q.2⟩ := by
      rw [hleafM]
      rcases hq with rfl | rfl <;> simp [Record.publicMember, hfl]
    have hleafD : ∀ h ∈ (Record.plusP0R Cat wl K r).decos,
        (⟨(Record.publicLeaf Cat wl K TL hτ code r y h).1, (Record.publicLeaf Cat wl K TL hτ code r y h).2⟩ :
          RT.Perms ⋊[actHom hτ.act hτ.mul] G) =
          Record.decoValD Cat K TL hτ code r y (Record.startValR Cat K TL hτ code r y) h :=
      fun h hh => Record.publicLeaf_deco TL hτ code y hh
    have hdecoN : ∀ h ∈ (Record.plusP0R Cat wl K r).decos, h ≤ N ∧ h ≠ 0 := by
      intro h hh
      obtain ⟨h0, hl'⟩ := Record.decos_plusP0R hh
      refine ⟨?_, by omega⟩
      rw [hNdef]; unfold Record.publicN Record.publicM Record.plusP0R; rw [List.length_append]; omega
    have hb' : (ℓ = .cup q ∧ q.2 = q.2) ∨ (ℓ = .cap q ∧ (!q.2) = !q.2) := by
      rcases hq with h | h
      · exact Or.inl ⟨h, rfl⟩
      · exact Or.inr ⟨h, rfl⟩
    rcases hb' with hb'' | hb''
    · obtain ⟨t, x₀, s, a, a', h1, h2, h3, h4, h5⟩ := bendCoord_chain Cat wl K r (hf r.program) TL hτ code
        (plusPasses (Record.tws Cat K r)) tl plusTabTurns htr hcov htyp hpass hσ hdualL hds hspec hmate hdual hreaders₀
        y (Record.startValR Cat K TL hτ code r y) M
        (wordExtras (Cat.plusProgram r.program) (Record.wordExtraLab Cat K r) (Record.plusD Cat K r)) lifts N
        (Record.publicLeaf Cat wl K TL hτ code r y) (Record.publicLeaf_zero TL hτ code y) he (Or.inl hb'') hX hfl hC
        hN hlt hmN hleafM' hleafD hdecoN _ hdi
      exact ⟨t, _, x₀, s, a, a', h1, h2, h3, h4, h5⟩
    · obtain ⟨t, x₀, s, a, a', h1, h2, h3, h4, h5⟩ := bendCoord_chain Cat wl K r (hf r.program) TL hτ code
        (plusPasses (Record.tws Cat K r)) tl plusTabTurns htr hcov htyp hpass hσ hdualL hds hspec hmate hdual hreaders₀
        y (Record.startValR Cat K TL hτ code r y) M
        (wordExtras (Cat.plusProgram r.program) (Record.wordExtraLab Cat K r) (Record.plusD Cat K r)) lifts N
        (Record.publicLeaf Cat wl K TL hτ code r y) (Record.publicLeaf_zero TL hτ code y) he (Or.inr hb'') hX hfl hC
        hN hlt hmN hleafM' hleafD hdecoN _ hdi
      exact ⟨t, _, x₀, s, a, a', h1, h2, h3, h4, h5⟩
  · -- a leaf of its own
    have hone : ∀ q, ℓ = .cup q ∨ ℓ = .cap q → isLitNode (Cat.plusProgram r.program) q.1 = true := by
      intro q hq
      by_contra hne
      exact hb ⟨q, hq, by simpa using hne⟩
    have hcolT : colAt Cat r.program (leavesFrom (Record.plusTagged Cat K r).2 0)
        (Record.extraTarget Cat K r (off, o, ℓ)) = false := by
      cases h : colAt Cat r.program (leavesFrom (Record.plusTagged Cat K r).2 0)
          (Record.extraTarget Cat K r (off, o, ℓ))
      · rfl
      · exact absurd ⟨hone, h⟩ hnce
    have hn0 : 0 < Cat.n0 r.program := by
      unfold PlusCatalogue.n0; rw [hf]
      unfold flatD; simp [eraseDecorated, decoFlat]
    -- the run of the letter of the leaf has an auxiliary end
    have hrl : RunLetter (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2
        (Record.extraTarget Cat K r (off, o, ℓ)) := by
      rcases hlt with ⟨q, h1, -, -⟩ | ⟨q, h1, -, -⟩ | ⟨l, s, t, p, h1, -, -, -⟩
      · subst h1
        obtain ⟨c0, o0, hg⟩ : ∃ c0 o0, (Record.tws Cat K r).getD q.1 .empty = .letter c0 o0 := by
          have := hone q (Or.inl rfl)
          unfold isLitNode at this
          split at this
          · rename_i c0 o0 h; exact ⟨c0, o0, h⟩
          · cases this
        have hp1 : (portWordAt (Record.tws Cat K r) q).length = 1 := by
          rw [length_portWordAt]; exact word_letter_len _ hg
        refine ⟨(o, .cup q), Record.bend_tagged htr hcov (Or.inl rfl) hmem, rfl, Or.inr ?_⟩
        simp only [Record.extraTarget]
        have hp1' : (portWordAt (Record.plusTagged Cat K r).1 q).length = 1 := hp1
        simp [runTgt, lettersAt, hp1']
      · subst h1
        obtain ⟨c0, o0, hg⟩ : ∃ c0 o0, (Record.tws Cat K r).getD q.1 .empty = .letter c0 o0 := by
          have := hone q (Or.inr rfl)
          unfold isLitNode at this
          split at this
          · rename_i c0 o0 h; exact ⟨c0, o0, h⟩
          · cases this
        have hp1 : (portWordAt (Record.tws Cat K r) q).length = 1 := by
          rw [length_portWordAt]; exact word_letter_len _ hg
        refine ⟨(o, .cap q), Record.bend_tagged htr hcov (Or.inr rfl) hmem, rfl, Or.inl ?_⟩
        simp only [Record.extraTarget]
        have hp1' : (portWordAt (Record.plusTagged Cat K r).1 q).length = 1 := hp1
        simp [runSrc, lettersAt, hp1']
      · subst h1
        have hT := (table_plusD_tagged htr hcov hmem).1
        have ht := (htab _ _ _ _ _ he).2.1
        refine ⟨(o, .table l s t), hT, rfl, Or.inr ?_⟩
        simp only [Record.extraTarget]
        have ht' : portWordAt (Record.plusTagged Cat K r).1 t ≠ [] := ht
        have hpos : 0 < (portWordAt (Record.plusTagged Cat K r).1 t).length := List.length_pos_of_ne_nil ht'
        refine List.mem_map.mpr ⟨((o, (portWordAt (Record.plusTagged Cat K r).1 s).length + 0), false), ?_, rfl⟩
        exact List.mem_map.mpr ⟨0, List.mem_range.mpr hpos, rfl⟩
    obtain ⟨a₁, -, -, haE, -, hxa, -, -⟩ := (plusRunInvW_closed hc hinv).1.2.1 _ hrl
    have haux : ∃ a, Record.AuxEnd Cat K r a ∧ RunLinked (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2
        (Record.extraTarget Cat K r (off, o, ℓ)) a := by
      refine ⟨a₁, auxEnd_of_colAt htr hcov hinj haE ?_, hxa⟩
      rw [← Record.colAt_runLinked hinj htr hl hold hwt hcov hroot hwords hxa]
      exact hcolT
    have hJ : (∃ q, ((off, o, ℓ).2.2 = .cup q ∨ (off, o, ℓ).2.2 = .cap q) ∧
        isLitNode (Cat.plusProgram r.program) q.1 = true ∧ Cat.n0 r.program ≤ q.1) ∨
        ∃ l s t, (off, o, ℓ).2.2 = .table l s t := by
      rcases hlt with ⟨q, h1, -, -⟩ | ⟨q, h1, -, -⟩ | ⟨l, s, t, p, h1, -, -, -⟩
      · refine Or.inl ⟨q, Or.inl h1, hone q (Or.inl h1), ?_⟩
        exact Record.bendPort_n0_le htr hcov (hf r.program) (fun i => by rw [ha]) (Or.inl (by have h1' : ℓ = CExpr.cup q := h1; rw [h1'] at hmem; exact hmem))
          (hone q (Or.inl h1))
      · refine Or.inl ⟨q, Or.inr h1, hone q (Or.inr h1), ?_⟩
        exact Record.bendPort_n0_le htr hcov (hf r.program) (fun i => by rw [ha]) (Or.inr (by have h1' : ℓ = CExpr.cap q := h1; rw [h1'] at hmem; exact hmem))
          (hone q (Or.inr h1))
      · exact Or.inr ⟨l, s, t, h1⟩
    obtain ⟨x₁, hseed, -, -⟩ := Record.extraSteps_spec hinj htr hl hold hwt hcov hroot hwords hLW hLC hR hc hinv
      hflatT hf ha he hJ haux
    have hwalk : (Record.extraWalk Cat K r (off, o, ℓ)).isSome := by
      unfold Record.extraSeed at hseed
      cases hw : Record.extraWalk Cat K r (off, o, ℓ) with
      | none => rw [hw] at hseed; cases hseed
      | some _ => rfl
    have htrL : ∀ l s t, ℓ = .table l s t → l = Cat.transLabel := by
      intro l s t h1
      subst h1
      exact (htab _ _ _ _ _ he).2.2
    have hleafE : (⟨(Record.publicLeaf Cat wl K TL hτ code r y (off + M)).1,
        (Record.publicLeaf Cat wl K TL hτ code r y (off + M)).2⟩ : RT.Perms ⋊[actHom hτ.act hτ.mul] G) =
        Record.startVal Cat K TL hτ code r y (Record.extraSteps Cat K r (off, o, ℓ)) := by
      rw [hleafM]
      unfold Record.publicMember
      cases ℓ with
      | cup q => simp [hone q (Or.inl rfl)]
      | cap q => simp [hone q (Or.inr rfl)]
      | _ => rfl
    obtain ⟨t, x₀, s, a, a', h1, h2, h3, h4, h5⟩ := plusExtraTurn_chain Cat wl K r TL hτ code tl plusTabTurns htr hcov
      hn0 htyp hpass hσ hdualL hds hspec hmate hdual hreaders₀ y M lifts N (Record.publicLeaf Cat wl K TL hτ code r y)
      (Record.publicLeaf_zero TL hτ code y) (fun l s t p hp => by simpa [plusTabTurns] using hp) he htrL hone hwalk
      hmN hleafE hlt _ hdi
    exact ⟨t, _, x₀, s, a, a', h1, h2, h3, h4, h5⟩

/-- **The turn coordinates of `D⁺` off the colour runs in the form of `chains_of_coords`** (Lemma 14.47,
Lemmas 14.37 and 14.47): at a closed record of the run, for a tuple carrying at every reader variable a slot of its
reader and coordinates `ps` of the variables increasing, one per variable, a letter `x` carrying the turn coordinate
`m` at a word node that is no leaf of its own on a colour run is reached from a reader of the start variable of the
label of the datum of `m` (`svOf`), whose coordinate has the kind of a reader `xs` (`coordKind`), by a chain of letters
whose transport follows the value of the coordinate from a typed letter of the sort of `xs`. -/
theorem Record.publicHcoord [hPR : RT.PrincipalReaders] (hinj : Cat.LettersApart) (htr : Cat.TransColour)
    (hl : Cat.WordsListed r.program) (hold : Cat.OldWords r.program) (hwt : r.WellTyped K) (hcov : r.Covered Cat K)
    (hroot : r.rootNode < r.exprs.length)
    (hwords : (nodeValue K r r.rootNode).src = [] ∧ (nodeValue K r r.rootNode).tgt = [])
    (hLW : Record.LeafWires Cat K r) (hLC : Record.LegWiresC Cat K r) (hR : Record.Ribbons Cat K r) {root : ℕ}
    (hc : r.IsClosed root) (hinv : PlusRunInvW Cat K r) (hflatT : Cat.FlatTops r.program)
    (hf : ∀ ws, Cat.flat ws = flatD wl ws) (ha : ∀ ws, Cat.flatAddr ws = flatAddrD wl ws)
    (htyp : LetTyped P.X (Record.tws Cat K r) (Record.plusD Cat K r))
    (hσ : ∀ x, TL.σ (P.X.letterOf (dualLetter x)) * TL.σ (P.X.letterOf x) = 1)
    (hdualL : ∀ (l : G) (x : Letter),
      TL.lo (TL.σ (P.X.letterOf x) * l) (P.X.letterOf (dualLetter x)) = RT.dual (TL.lo l (P.X.letterOf x)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)
    (hlc : ∀ ℓ, ℓ < Cat.n0 r.program → ∀ c o, (Record.tws Cat K r).getD ℓ .empty = .letter c o →
      Cat.isColour (c, o) = false)
    (hmate : ∀ x, TL.σ (P.X.letterOf (dualLetter x)) = (TL.σ (P.X.letterOf x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (TL.σ (P.X.letterOf x) * l) = dualLetter (tl x l))
    (hreaders₀ : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a)
    (letterCup : ∀ a : Letter, OExpr P.R.signature [] [P.X.letterOf a, P.X.letterOf (dualLetter a)])
    (hcap : ∀ q, nTurns P.X (Record.tws Cat K r) letterCup (.cap q) =
      (portWordAt (Record.tws Cat K r) q).length + (portWordAt (Record.tws Cat K r) q).length)
    (htab : ∀ off o l s t, (off, o, CExpr.table l s t) ∈ wordNodesFrom (Record.plusD Cat K r) 0 0 →
      nTurns P.X (Record.tws Cat K r) letterCup (.table l s t) = 1 ∧ portWordAt (Record.tws Cat K r) t ≠ [] ∧
        l = Cat.transLabel)
    (lifts : List (List G))
    (hfit : ∀ e ∈ wordNodesFrom (Record.plusD Cat K r) 0 0,
      (nodeData TL P.X.letterOf tl hreaders₀
        (renameMembers (· + Record.publicM Cat wl K r) (Record.plusTurnsR Cat wl K r)) lifts
        (Record.plusP0R Cat wl K r) e).length = nTurns P.X (Record.tws Cat K r) letterCup e.2.2)
    (a₀ : Fin P.R.letters) (ps : List ℕ) (hps : ps.Pairwise (· < ·))
    (hlen : ps.length = (CExpr.varKinds (Record.plusD Cat K r)).length) (y : List (Fin d))
    (hy : ∀ (v : ℕ) (a' : Fin P.R.letters), (CExpr.varKinds (Record.plusD Cat K r))[v]? = some (some a') →
      ∃ yv : Fin d, y[v]? = some yv ∧ yv.val < P.R.readerCount a')
    {x : ℕ × ℕ} {m : ℕ}
    (hxm : (x, m) ∈ turnLetters P.X (Record.tws Cat K r) letterCup plusTabTurns (Record.plusD Cat K r) 0 0)
    (hnc : ∀ e ∈ wordNodesFrom (Record.plusD Cat K r) 0 0, ∀ i,
      LeafTurn (R₀ := P.R) (Record.tws Cat K r) plusTabTurns e.2.1 e.2.2 x i → ¬ Record.ColourHead Cat K r e) :
    ∃ (x₀ : ℕ × ℕ) (s : List (FlowStep × Bool)) (xs a a' : Fin RT.letters) (is : Fin (RT.readerCount xs)),
      (x₀, svOf (turnDataL TL P.X.letterOf tl hreaders₀
        (renameMembers (· + Record.publicM Cat wl K r) (Record.plusTurnsR Cat wl K r)) lifts
        (Record.plusP0R Cat wl K r) (Record.plusD Cat K r) 0) m) ∈ varLetters (Record.plusD Cat K r) 0 0 ∧
      LetterChainOK (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) (Record.plusD Cat K r) x₀ s x ∧
      (x, m) ∈ turnLetters P.X (Record.tws Cat K r) letterCup plusTabTurns (Record.plusD Cat K r) 0 0 ∧
      coordKind TL (outPC TL P.X (Record.tws Cat K r)) a₀ (Record.plusD Cat K r) ps
        (ps.getD (svOf (turnDataL TL P.X.letterOf tl hreaders₀
          (renameMembers (· + Record.publicM Cat wl K r) (Record.plusTurnsR Cat wl K r)) lifts
          (Record.plusP0R Cat wl K r) (Record.plusD Cat K r) 0) m) 0) = .reader xs ∧
      (y[svOf (turnDataL TL P.X.letterOf tl hreaders₀
          (renameMembers (· + Record.publicM Cat wl K r) (Record.plusTurnsR Cat wl K r)) lifts
          (Record.plusP0R Cat wl K r) (Record.plusD Cat K r) 0) m]?).map Fin.val = some is.val ∧
      RT.letterSort a = RT.letterSort xs ∧
      Follows (chainTransport TL code act (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
          (Record.tws Cat K r) 1 (Record.plusD Cat K r) y s)
        (turnValue G τ (leafBase (Record.publicN Cat wl K r)) (Record.plusP0R Cat wl K r)
          (turnDataL TL P.X.letterOf tl hreaders₀
            (renameMembers (· + Record.publicM Cat wl K r) (Record.plusTurnsR Cat wl K r)) lifts
            (Record.plusP0R Cat wl K r) (Record.plusD Cat K r) 0)
          (Record.publicLeaf Cat wl K TL hτ code r y) m) a a' := by
  obtain ⟨t, a'', x₀, s, a, a', h1, h2, h3, h4, h5⟩ := Record.publicCoord TL hτ code tl hinj htr hl hold hwt hcov hroot
    hwords hLW hLC hR hc hinv hflatT hf ha htyp hσ hdualL hds hlc hmate hdual hreaders₀ letterCup hcap htab lifts hfit
    y hxm hnc
  obtain ⟨hsv, xs, is, hk, hyv, hsa⟩ := startKinds_of TL (inPC TL P.X (Record.tws Cat K r))
    (outPC TL P.X (Record.tws Cat K r)) P.X (Record.tws Cat K r) hreaders₀ a₀ (Record.plusD Cat K r) ps hps hlen _ y hy
    m t a'' x₀ a h1 h2 h4
  exact ⟨x₀, s, xs, a, a', is, by rw [hsv]; exact h2, h3, hxm, hk, hyv, hsa, h5⟩

end SymPlGH.Paper.Section14Record
