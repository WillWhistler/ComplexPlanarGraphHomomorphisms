module

public import SymPlGH.Paper.Section14RecordPlusEntryValuesTurnData
public import SymPlGH.Paper.Section14RecordPlusEntryValuesOracle
public import SymPlGH.Even.Direct.Route.RouteLiveAssembly

/-!
# The turn slots of the read bends of `D⁺` (Section 14.10, Lemma 14.47; Lemma 14.37)

At a read cup or a read cap of `D⁺` on a flattened node `X` (no literal letter), the oracle names, at the turn
slot `i`, the letter of `X` at the place of `i` under the member of the word node. That letter is joined to the
reader of the start of its run by a chain of letters whose transport follows the member of the occurrence of `X` at
the bend times the values of the decorations of the letter (`bendTurn_chain`): Lemma 14.47 at the turn
coordinates of the bends.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

/-- **A letter of a decorated port word** carries the label and the decorations of the letter of the word of the
node at the place read in its orientation. -/
theorem decoWordAt_getD_snd (P : DecoProgram) (X : ℕ) (b : Bool) {i : ℕ} (hi : i < (P.word X).length) :
    ((decoWordAt P X b).getD i portDflt).2 =
      ((P.word X).getD (if b then i else (P.word X).length - 1 - i) portDflt).2 := by
  cases b
  · simp only [decoWordAt, Bool.false_eq_true, ↓reduceIte]
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_reverse,
      List.getD_eq_getElem _ _ (by omega)]
    rfl
  · rfl

/-- **A word node is a leaf.** -/
theorem mem_leavesFrom_of_wordNodes {n : ℕ} {S : CouponSignature n} :
    ∀ (c : CExpr S) {off o off' o' : ℕ} {e : CExpr S}, (off', o', e) ∈ wordNodesFrom c off o →
      (o', e) ∈ leavesFrom c o
  | .comp f g, off, o, _, _, _, h => by
      simp only [wordNodesFrom, List.mem_append] at h
      show _ ∈ leavesFrom f o ++ leavesFrom g (o + leafCount f)
      rcases h with h | h
      · exact List.mem_append_left _ (mem_leavesFrom_of_wordNodes f h)
      · exact List.mem_append_right _ (mem_leavesFrom_of_wordNodes g h)
  | .tensor f g, off, o, _, _, _, h => by
      simp only [wordNodesFrom, List.mem_append] at h
      show _ ∈ leavesFrom f o ++ leavesFrom g (o + leafCount f)
      rcases h with h | h
      · exact List.mem_append_left _ (mem_leavesFrom_of_wordNodes f h)
      · exact List.mem_append_right _ (mem_leavesFrom_of_wordNodes g h)
  | .table _ _ _, _, _, _, _, _, h => by
      simp only [wordNodesFrom, List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      simp [leavesFrom]
  | .identity _, _, _, _, _, _, h => by
      simp only [wordNodesFrom, List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      simp [leavesFrom]
  | .cup _, _, _, _, _, _, h => by
      simp only [wordNodesFrom, List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      simp [leavesFrom]
  | .cap _, _, _, _, _, _, h => by
      simp only [wordNodesFrom, List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      simp [leavesFrom]
  | .occ _, _, _, _, _, _, h => by simp [wordNodesFrom] at h
  | .read _, _, _, _, _, _, h => by simp [wordNodesFrom] at h
  | .select _, _, _, _, _, _, h => by simp [wordNodesFrom] at h

variable {P : PlusData} (Cat : PlusCatalogue P) (wl : ℕ → Word) (K : RecordKit) (r : Record)
  (hflat : Cat.flat r.program = flatD wl r.program)

include hflat in
theorem lt_length_plusDeco {X : ℕ} (hX : X < Cat.n0 r.program) : X < (Record.plusDecoProgram Cat wl K r).length := by
  have h := n0_eq_decoFlat Cat wl K r hflat
  unfold Record.plusDecoProgram plusDeco
  rw [List.length_append]
  omega

variable {RT : RecordDatum P.L} {G : Type} [Group G] [Fintype G]
  (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d) (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop) (tl : Letter → G → Letter)
  (letterCup : ∀ a : Letter, OExpr P.R.signature [] [P.X.letterOf a, P.X.letterOf (dualLetter a)])
  (tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ))

/-- **The oracle value of a read bend of `D⁺` on a node that is no literal letter**: the read word of the node of its
port, in the orientation of the bend, under the member of its offset. -/
theorem lookup_plusTurnsR_bend (M : ℕ) {off o : ℕ} {e : CExpr P.R.signature} {q : ℕ × Bool} {bb : Bool}
    (he : (off, o, e) ∈ wordNodesFrom (Record.plusD Cat K r) 0 0)
    (hb : (e = .cup q ∧ bb = q.2) ∨ (e = .cap q ∧ bb = !q.2)) (hfl : isLitNode (Cat.plusProgram r.program) q.1 = false) :
    (((renameMembers (· + M) (Record.plusTurnsR Cat wl K r)).lookup off).getD (.lit [])) =
      cupSegs [(q.1, bb, off + M)] := by
  unfold renameMembers
  rw [lookup_mapTable, Record.plusTurnsR, lookup_wordTurns _ _ _ _ he]
  have hseg : segNode (Cat.plusProgram r.program) (Record.plusDecoProgram Cat wl K r).length off q = q.1 := by
    unfold segNode
    simp [hfl]
  rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [Option.getD_some, wordTurnAt, hseg]
    rfl
  · simp only [Option.getD_some, wordTurnAt, hseg]
    rfl

/-- **The places of the letters of a bend**: at the turn slot `i` of a read cup or a read cap of `D⁺` on a port of
`n` letters, the letter `(o, j)` carrying it and the place of the letter of the node read by the oracle there agree
with the place `if b then n - 1 - j else j` of the letter `j` of the port. -/
theorem bend_places {n o i : ℕ} {e : CExpr P.R.signature} {q : ℕ × Bool} {bb : Bool} {x : ℕ × ℕ}
    (hb : (e = .cup q ∧ bb = q.2) ∨ (e = .cap q ∧ bb = !q.2))
    (hn : (portWordAt (Record.tws Cat K r) q).length = n)
    (hx : LeafTurn (R₀ := P.R) (Record.tws Cat K r) tabTurns o e x i) :
    i < n + n ∧ ∃ j, j < n ∧ x = (o, j) ∧
      (if (if i < n then !bb else bb) then (if i < n then i else i - n) else n - 1 - (if i < n then i else i - n)) =
        (if q.2 then n - 1 - j else j) := by
  rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases hx with ⟨q', hq, hi, rfl⟩ | ⟨q', hq, -, -⟩ | ⟨l, s, t, p, hq, -⟩
    · cases hq
      have hl : (runTgt (Record.tws Cat K r) (.cup (S := P.R.signature) q) o).length = n + n := by
        simp [runTgt, lettersAt, hn]
      rw [hl] at hi
      refine ⟨hi, ?_⟩
      have hg : runTgt (Record.tws Cat K r) (.cup (S := P.R.signature) q) o =
          lettersAt o n false ++ (lettersAt o n true).reverse := by simp [runTgt, hn]
      rw [hg, getD_cupTgt o n hi]
      by_cases h : i < n
      · refine ⟨i, h, by simp [h], ?_⟩
        cases q.2 <;> simp [h]
      · refine ⟨n + n - 1 - i, by omega, by simp [h], ?_⟩
        cases q.2 <;> simp [h] <;> omega
    · cases hq
    · cases hq
  · rcases hx with ⟨q', hq, -, -⟩ | ⟨q', hq, hi, rfl⟩ | ⟨l, s, t, p, hq, -⟩
    · cases hq
    · cases hq
      have hl : (runSrc (Record.tws Cat K r) (.cap (S := P.R.signature) q) o).length = n + n := by
        simp [runSrc, lettersAt, hn]
      rw [hl] at hi
      refine ⟨hi, ?_⟩
      have hg : runSrc (Record.tws Cat K r) (.cap (S := P.R.signature) q) o =
          (lettersAt o n true).reverse ++ lettersAt o n false := by simp [runSrc, hn]
      rw [hg, getD_capSrc o n hi]
      by_cases h : i < n
      · refine ⟨n - 1 - i, by omega, by simp [h], ?_⟩
        cases q.2 <;> simp [h] <;> omega
      · refine ⟨i - n, by omega, by simp [h], ?_⟩
        cases q.2 <;> simp [h] <;> omega
    · cases hq

include hflat in
/-- **Lemma 14.47 at the turn slots of a read bend of `D⁺`** on a flattened node `X` (no literal letter),
whose letters have their names at its reference occurrence: the oracle names, at the turn slot `i` of the bend, the
member of its offset with a typed letter whose label starts at a reader of the expansion and whose letter carrying the
turn slot is joined to that reader by a chain of letters whose transport follows the member of the occurrence of `X`
at the bend times the values of the decorations of the typed letter. -/
theorem bendTurn_chain [RT.PrincipalReaders] (htr : Cat.TransColour) (hcov : r.Covered Cat K)
    (htyp : LetTyped P.X (Record.tws Cat K r) (Record.plusD Cat K r))
    (hpass : ∀ {X : ℕ}, X < Cat.n0 r.program → ∀ {B B' : OccBlock},
      OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B →
      OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B' → ∀ {o : ℕ},
      CrossStep (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X o B B' →
      ∃ l s t, (o, CExpr.table l s t) ∈ leavesFrom (Record.plusTagged Cat K r).2 0 ∧
        ∀ p < Record.flen Cat K r X, ∃ j, j < (portWordAt (Record.tws Cat K r) t).length ∧ passes l s t j ∧
          blockLetter (Record.tws Cat K r) X B' p = (o, (portWordAt (Record.tws Cat K r) s).length + j) ∧
          blockLetter (Record.tws Cat K r) X B p =
            (o, tableCont (Record.tws Cat K r) s (portWordAt (Record.tws Cat K r) s).length j))
    (hσ : ∀ x, TL.σ (P.X.letterOf (dualLetter x)) * TL.σ (P.X.letterOf x) = 1)
    (hdualL : ∀ (l : G) (x : Letter),
      TL.lo (TL.σ (P.X.letterOf x) * l) (P.X.letterOf (dualLetter x)) = RT.dual (TL.lo l (P.X.letterOf x)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)
    (hspec : ∀ X C, X < Cat.n0 r.program → 0 < Record.flen Cat K r X → Record.chainOfF Cat K r X = some C →
      Record.ChainSpec Cat K r X C)
    (hmate : ∀ x, TL.σ (P.X.letterOf (dualLetter x)) = (TL.σ (P.X.letterOf x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (TL.σ (P.X.letterOf x) * l) = dualLetter (tl x l))
    (hreaders₀ : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a)
    (y : List (Fin d)) (startVal : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] G) (M : ℕ) (Pe : DecoProgram)
    (lifts : List (List G)) {off o : ℕ} {e : CExpr P.R.signature} {q : ℕ × Bool} {bb : Bool}
    (he : (off, o, e) ∈ wordNodesFrom (Record.plusD Cat K r) 0 0)
    (hb : (e = .cup q ∧ bb = q.2) ∨ (e = .cap q ∧ bb = !q.2)) (hX : q.1 < Cat.n0 r.program)
    (hfl : isLitNode (Cat.plusProgram r.program) q.1 = false) {C : Chain} (hC : Record.chainOfF Cat K r q.1 = some C)
    (hN : NamesAt Cat wl K r TL hτ code passes y startVal q.1) {i : ℕ} {x : ℕ × ℕ}
    (hx : LeafTurn (R₀ := P.R) (Record.tws Cat K r) tabTurns o e x i) :
    ∃ t, (nodeData TL P.X.letterOf tl hreaders₀ (renameMembers (· + M) (Record.plusTurnsR Cat wl K r)) lifts
        (Record.plusDecoProgram Cat wl K r ++ Pe) (off, o, e))[i]? = some (.inl (off + M, t)) ∧
      ∃ x₀, (x₀, t.2.1.1) ∈ varLetters (Record.plusD Cat K r) 0 0 ∧
        PairChainOK TL code act (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r))
          P.X (Record.tws Cat K r) passes 1 (Record.plusD Cat K r) y x₀ x
          (listHom hτ.act hτ.mul (Record.memberValD Cat K TL hτ code r y q.1 ⟨o, 0, 0, q.2⟩ *
            Record.decoProd Cat K r TL hτ code y startVal
              (t.2.2.map (decoOfAddr G (Record.plusDecoProgram Cat wl K r ++ Pe))))) := by
  set Pd := Record.plusDecoProgram Cat wl K r with hPd
  set n := Record.flen Cat K r q.1 with hn
  have hXl := lt_length_plusDeco Cat wl K r hflat hX
  have hword : (Pd ++ Pe).word q.1 = Pd.word q.1 := DecoProgram.word_append Pd Pe hXl
  have hwl : (Pd.word q.1).length = n := length_word_plusDeco Cat wl K r hflat q.1
  have hlenP : (Pd ++ Pe).len q.1 = n := by
    show ((Pd ++ Pe).word q.1).length = n
    rw [hword, hwl]
  have hpw : (portWordAt (Record.tws Cat K r) q).length = n := by
    unfold portWordAt
    split
    · exact length_dualWord _
    · rfl
  obtain ⟨hi, j, hj, rfl, hpl⟩ := bend_places Cat K r tabTurns hb hpw hx
  have hnode : nodeData TL P.X.letterOf tl hreaders₀ (renameMembers (· + M) (Record.plusTurnsR Cat wl K r)) lifts
      (Pd ++ Pe) (off, o, e) = selDataL TL P.X.letterOf tl hreaders₀ (Pd ++ Pe) (cupSegs [(q.1, bb, off + M)])
        (lifts.getD off []) := by
    unfold nodeData
    rw [lookup_plusTurnsR_bend Cat wl K r M he hb hfl]
  obtain ⟨t, ht, hlab, hdec⟩ := selDataL_cupSegs TL P.X.letterOf tl hreaders₀ hmate hdual (Pd ++ Pe) q.1 (off + M)
    bb (lifts.getD off []) (i := i) (by rw [hlenP]; exact hi)
  rw [hlenP] at hlab hdec
  rw [decoWordAt_append_of_lt Pd Pe hXl] at hlab hdec
  have hi' : (if i < n then i else i - n) < (Pd.word q.1).length := by rw [hwl]; split <;> omega
  have hsnd := decoWordAt_getD_snd Pd q.1 (if i < n then !bb else bb) hi'
  rw [hwl, hpl] at hsnd
  have hlab' : t.2.1 = ((Pd.word q.1).getD (if q.2 then n - 1 - j else j) portDflt).2.1 := by
    rw [hlab, hsnd]
  have hdec' : t.2.2.map (decoOfAddr G (Pd ++ Pe)) =
      ((Pd.word q.1).getD (if q.2 then n - 1 - j else j) portDflt).2.2 := by
    rw [hdec, hsnd]
  obtain ⟨x₀, hv, hch⟩ := namesAt_bend Cat wl K r TL hτ code passes htr hcov htyp hpass hσ hdualL hds hspec y
    startVal (Or.imp (fun h => h.1) (fun h => h.1) hb) (by
      rcases hb with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact (mem_leavesFrom_of_wordNodes _ he)) hX hC hN j hj
  refine ⟨t, by rw [hnode]; exact ht, x₀, ?_, ?_⟩
  · rw [hlab']
    exact hv
  · rw [hdec']
    exact hch

end SymPlGH.Paper.Section14Record
