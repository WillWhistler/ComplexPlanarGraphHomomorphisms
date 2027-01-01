module

public import SymPlGH.Paper.Section14RecordPlusEntryValuesAssembly
public import SymPlGH.Paper.Section14RecordPlusEntrySiteHoles
public import SymPlGH.Paper.Section14RecordPlusDatumCatalogue
public import SymPlGH.Paper.Section14RecordPlusEntryFlowTables

/-!
# One datum per turn slot at every word node of `D⁺` (Section 14.10, Lemma 14.47; Lemma 14.37)

At every word node of the expansion `D⁺` the oracle table of its walk (`Record.plusTurnsR`, its members renamed) gives
one datum per turn slot of the node (`plusTurns_fit`): a table entry has one turn slot and one letter of a leaf of its
own; an identity has none; a cup and a cap have two turn slots per letter of their port and read the port and its
dual. The table entries are those of the label of the transports with one read slot, the caps are read caps of two
read slots per letter, and the walk reads the decorated program with the leaves of their own (`Record.plusP0R`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Generic

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (hreaders₀ : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)

/-- The number of data of a selection: the length of an explicit word, the length of the node of a reference. -/
def selLen (P : DecoProgram) : DecoSel R₀ ℕ → ℕ
  | .lit s => s.length
  | .ref j _ _ => P.len j
  | .cat x y => selLen P x + selLen P y
  | .dupRef _ _ _ _ => 0

theorem length_selDataL_map (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) (P : DecoProgram) (f : ℕ → ℕ) :
    ∀ (σ : DecoSel R₀ ℕ) (ls : List H), (selDataL T lo tl hreaders₀ P (σ.map f) ls).length = selLen P σ
  | .lit s, ls => by simp [DecoSel.map, selDataL, selLen, LiftedLetters.length_selWordL]
  | .ref j m b, ls => length_selDataL_ref T lo tl hreaders₀ hmate hdual P j (f m) b ls
  | .cat x y, ls => by
      simp only [DecoSel.map, selDataL, List.length_append, selLen]
      rw [length_selDataL_map hmate hdual P f x, length_selDataL_map hmate hdual P f y]
  | .dupRef _ _ _ _, _ => rfl

end Generic

theorem lookup_map_snd_het {α β : Type} (g : α → β) : ∀ (l : List (ℕ × α)) (k : ℕ),
    (l.map fun t => (t.1, g t.2)).lookup k = (l.lookup k).map g
  | [], _ => rfl
  | (a, x) :: l, k => by
      by_cases h : k = a
      · subst h; simp [List.lookup]
      · have hb : (k == a) = false := by simpa using h
        simp only [List.map_cons, List.lookup, hb]
        exact lookup_map_snd_het g l k

theorem lookup_renameMembers {L : ExactFieldPresentation} {R₀ : RecordDatum L} (f : ℕ → ℕ)
    (turns : List (ℕ × DecoSel R₀ ℕ)) (k : ℕ) :
    (renameMembers f turns).lookup k = (turns.lookup k).map (DecoSel.map f) :=
  lookup_map_snd_het (DecoSel.map f) turns k

theorem expands_of_mem_wordNodes {n : ℕ} {S : CouponSignature n} (X : CompressedExpansion S) (ws : WordProgram) :
    ∀ (c : CExpr S) (off o : ℕ), (CExpr.expandVars X ws c).isSome →
      ∀ e ∈ wordNodesFrom c off o, (CExpr.expandVars X ws e.2.2).isSome
  | .comp f g, off, o, h, e, he => by
      obtain ⟨hf, hg⟩ := expandVars_comp_isSome X ws h
      rcases List.mem_append.mp he with he | he
      · exact expands_of_mem_wordNodes X ws f _ _ hf e he
      · exact expands_of_mem_wordNodes X ws g _ _ hg e he
  | .tensor f g, off, o, h, e, he => by
      obtain ⟨hf, hg⟩ := expandVars_tensor_isSome X ws h
      rcases List.mem_append.mp he with he | he
      · exact expands_of_mem_wordNodes X ws f _ _ hf e he
      · exact expands_of_mem_wordNodes X ws g _ _ hg e he
  | .table _ _ _, _, _, h, e, he => by simp only [wordNodesFrom, List.mem_singleton] at he; subst he; exact h
  | .identity _, _, _, h, e, he => by simp only [wordNodesFrom, List.mem_singleton] at he; subst he; exact h
  | .cup _, _, _, h, e, he => by simp only [wordNodesFrom, List.mem_singleton] at he; subst he; exact h
  | .cap _, _, _, h, e, he => by simp only [wordNodesFrom, List.mem_singleton] at he; subst he; exact h
  | .occ _, _, _, _, e, he => by simp [wordNodesFrom] at he
  | .read _, _, _, _, e, he => by simp [wordNodesFrom] at he
  | .select _, _, _, _, e, he => by simp [wordNodesFrom] at he

section Plus

variable {P : PlusData} (Cat : PlusCatalogue P) (wl : ℕ → Word) (K : RecordKit) (r : Record)
  (hflat : Cat.flat r.program = flatD wl r.program)
  {RT : RecordDatum P.L} {G : Type} [Group G] [Fintype G]
  (TL : LiftedLetters RT P.R.letters G) (tl : Letter → G → Letter)

include hflat in
/-- The data of a node of the program of `D⁺` read by the walk are as many as its letters. -/
theorem len_plusP0R_of_lt {q : ℕ} (hq : q < (Cat.plusProgram r.program).length) :
    (Record.plusP0R Cat wl K r).len q = ((Cat.plusProgram r.program).word q).length := by
  have hE := eraseDecorated_recordPlusDeco Cat wl K r hflat
  have hl : q < (Record.plusDecoProgram Cat wl K r).length := by
    have := congrArg List.length hE
    simp only [eraseDecorated, List.length_mapIdx] at this
    omega
  show ((Record.plusP0R Cat wl K r).word q).length = _
  unfold Record.plusP0R
  rw [DecoProgram.word_append _ _ hl, ← hE, ← word_eraseDecorated, List.length_map]

include hflat in
/-- **One datum per turn slot at every word node of `D⁺`** (`hfit` of `plusOracle_eq_flow`). -/
theorem plusTurns_fit (hmate : ∀ x, TL.σ (P.X.letterOf (dualLetter x)) = (TL.σ (P.X.letterOf x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (TL.σ (P.X.letterOf x) * l) = dualLetter (tl x l))
    (hreaders₀ : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a) (M : ℕ) (lifts : List (List G))
    (letterCup : ∀ a : Letter, OExpr P.R.signature [] [P.X.letterOf a, P.X.letterOf (dualLetter a)])
    (htab : ∀ l s t e, P.X.table l (portWordAt (Record.tws Cat K r) s) (portWordAt (Record.tws Cat K r) t) = some e →
      l = Cat.transLabel ∧ (readSlots e).length = 1)
    (hcap : ∀ w e, P.X.cap w = some e → (readSlots e).length = w.length + w.length)
    (hwt : r.WellTyped K) (hcov : r.Covered Cat K)
    (hE : (CExpr.expandVars P.X (Record.tws Cat K r) (Record.plusD Cat K r)).isSome) :
    ∀ e ∈ wordNodesFrom (Record.plusD Cat K r) 0 0,
      (nodeData TL P.X.letterOf tl hreaders₀ (renameMembers (· + M) (Record.plusTurnsR Cat wl K r)) lifts
        (Record.plusP0R Cat wl K r) e).length = nTurns P.X (Record.tws Cat K r) letterCup e.2.2 := by
  intro e he
  have hports := portsBelow_of_mem_wordNodes _ _ 0 0
    (Record.plusWith_portsBelow Cat (Record.runStarts Cat K r) K r hwt hcov) e he
  have hEe := expands_of_mem_wordNodes P.X _ _ 0 0 hE e he
  unfold nodeData
  rw [lookup_renameMembers, Record.plusTurnsR, lookup_wordTurns _ _ _ _ he, Option.map_some, Option.getD_some,
    length_selDataL_map TL P.X.letterOf tl hreaders₀ hmate hdual]
  have hseg : ∀ q : ℕ × Bool, q.1 < (Cat.plusProgram r.program).length →
      (Record.plusP0R Cat wl K r).len (segNode (Cat.plusProgram r.program)
        (Record.plusDecoProgram Cat wl K r).length e.1 q) = ((Cat.plusProgram r.program).word q.1).length := by
    intro q hq
    unfold segNode
    split_ifs with h1
    · rw [h1.2]
      show ((Record.plusP0R Cat wl K r).word _).length = 1
      rw [word_plusExtra Cat wl K r he]
      rfl
    · exact len_plusP0R_of_lt Cat wl K r hflat hq
  rcases isWord_of_mem_wordNodes _ 0 0 e he with ⟨l, s, t, hJ⟩ | ⟨q, hJ⟩ | ⟨q, hJ⟩ | ⟨q, hJ⟩ <;> rw [hJ] at hEe hports ⊢
  · simp only [CExpr.expandVars, Option.isSome_map] at hEe
    obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp hEe
    obtain ⟨hl, h1⟩ := htab _ _ _ e' he'
    subst hl
    simp only [wordTurnAt, ↓reduceIte, selLen]
    rw [show (Record.plusP0R Cat wl K r).len ((Record.plusDecoProgram Cat wl K r).length + e.1) = 1 by
      show ((Record.plusP0R Cat wl K r).word _).length = 1
      rw [word_plusExtra Cat wl K r he]
      rfl]
    simp only [nTurns, wordCoords, turnCoords]
    rw [he']
    exact h1.symm
  · simp [wordTurnAt, selLen, nTurns_identity]
  · simp only [wordTurnAt, cupSegs, DecoSel.catAll, List.map_cons, List.map_nil, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.cons_append, selLen, List.length_nil, Nat.add_zero]
    rw [hseg q hports, nTurns_cup]
    unfold portWordAt
    split_ifs <;> (try simp [SymPlGH.Record.Direct.length_dualWord]) <;> rfl
  · simp only [CExpr.expandVars, Option.isSome_map] at hEe
    obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp hEe
    simp only [wordTurnAt, cupSegs, DecoSel.catAll, List.map_cons, List.map_nil, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.cons_append, selLen, List.length_nil, Nat.add_zero]
    rw [hseg q hports]
    simp only [nTurns, wordCoords, turnCoords]
    rw [he', hcap _ e' he']
    unfold portWordAt
    split_ifs <;> (try simp [SymPlGH.Record.Direct.length_dualWord]) <;> rfl

end Plus

section Kit

open SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Paper.Section14RecordKit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B) (K : RecordKit) (r : Record)
  {RT : RecordDatum (plusDataKit X B V).L} {G : Type} [Group G] [Fintype G]
  (TL : LiftedLetters RT (plusDataKit X B V).R.letters G) (tl : Letter → G → Letter)

/-- **One datum per turn slot at every word node of `D⁺` at the kit** (`hfit` of `plusOracle_eq_flow`). -/
theorem plusTurns_fit_kit
    (hmate : ∀ x, TL.σ ((plusDataKit X B V).X.letterOf (dualLetter x)) =
      (TL.σ ((plusDataKit X B V).X.letterOf x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (TL.σ ((plusDataKit X B V).X.letterOf x) * l) = dualLetter (tl x l))
    (hreaders₀ : ∀ l a, RT.readerCount (TL.lo l a) = (plusDataKit X B V).R.readerCount a) (M : ℕ)
    (lifts : List (List G))
    (letterCup : ∀ a : Letter, OExpr (plusDataKit X B V).R.signature []
      [(plusDataKit X B V).X.letterOf a, (plusDataKit X B V).X.letterOf (dualLetter a)])
    (hwt : r.WellTyped K) (hcov : r.Covered (plusCatalogue X B V) K)
    (hE : (CExpr.expandVars (plusDataKit X B V).X (Record.tws (plusCatalogue X B V) K r)
      (Record.plusD (plusCatalogue X B V) K r)).isSome) :
    ∀ e ∈ wordNodesFrom (Record.plusD (plusCatalogue X B V) K r) 0 0,
      (nodeData TL (plusDataKit X B V).X.letterOf tl hreaders₀
        (renameMembers (· + M) (Record.plusTurnsR (plusCatalogue X B V) B.wl K r)) lifts
        (Record.plusP0R (plusCatalogue X B V) B.wl K r) e).length =
        nTurns (plusDataKit X B V).X (Record.tws (plusCatalogue X B V) K r) letterCup e.2.2 := by
  refine plusTurns_fit (plusCatalogue X B V) B.wl K r rfl TL tl hmate hdual hreaders₀ M lifts letterCup
    (fun l s t e he => ⟨(plusTableT_cases X (routeTyping X) (kitExtra X B V) he).1, ?_⟩)
    (fun w e he => ?_) hwt hcov hE
  · have h := plus_nTurns_table X (routeTyping X) (kitExtra X B V) _ letterCup he
    simp only [nTurns, wordCoords, turnCoords] at h
    have he2 : (plusX X (routeTyping X) (kitExtra X B V)).table l
        (portWordAt (Record.tws (plusCatalogue X B V) K r) s) (portWordAt (Record.tws (plusCatalogue X B V) K r) t) =
        some e := he
    rw [he2] at h
    exact h
  · have he' := Option.some.inj he
    subst he'
    exact readSlots_wordCapAt_length _ _ _ w (by cases w <;> simp [railWord])

end Kit

end SymPlGH.Paper.Section14Record
