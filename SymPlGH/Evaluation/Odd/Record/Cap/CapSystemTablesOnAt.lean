module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapPrinterCorrectAt
public import SymPlGH.Evaluation.Odd.Record.JoinTreePrintAtoms

@[expose] public section

attribute [local simp] Function.swap

/-!
# The tables of the cap system at the members of a family

Lemmas 15.17 and 15.24.

For a family of members of the phase calculation over an abstract action with its opened action, whose pieces read at
a member are read at the members reached from it, and a member `i₀` reading every piece, the printer of the cap system
(`PhaseWire.capPrinterAt`), with the caps of the folds of the compressed cup tree and of the labels for the class maps
of the colours and of the empty word, proves `CapSystemTables` at `i₀` (`PhaseWire.capSystemTables_of_family`); where
every member reads every piece the liveness hypotheses hold (`PhaseWire.capSystemTables_of_family_read`), in
particular at every atom of the whole lifts (`PhaseWire.capSystemTables_atomFamily`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseWire

open VerShared (word_nestU_of_treeRep)
open VerShared (opCoords classAverageOp)
open RecordDatum.WholeLifts (AtomsBelow ClosedBelow AtomTransport atomFamily phaseAction phaseWire phaseAction_laws
  atomFamily_laws phaseWire_laws phaseWire_cutLaws_cut)

variable {V : VerShared R laws} {A : PhaseAction V}

/-- **The tables of the cap system at a member of a family** (Lemma 15.24): for a family of members over an abstract
action with its opened action, whose pieces read at a member are read at the members reached from it, and a member
`i₀` reading every piece, `CapSystemTables` holds at `i₀` for the tree format with the compressed cup tree. -/
theorem capSystemTables_of_family (Wa : PhaseWire A) (F : PhaseFamily A) {M : ℕ} (eι : F.ι ≃ Fin M) (i₀ : F.ι)
    (hA : A.Laws) (hF : F.Laws) (hW : Wa.Laws) (hC : Wa.CutLaws F) (hAL : ∀ i, (F.F i).ActionLaws)
    (hlive : F.LivePropagates) (hlive₀ : ∀ p, (F.F i₀).Live p) (P : PhaseRecipe R laws) {dc : ℕ}
    (pc : R.Perms → Fin dc) (hpc : Function.Injective pc)
    (Rl : (F.F i₀).Realizes P (R.recordTreeEncodingV laws P pc hpc R.slotAct)) :
    PhaseComp.CapSystemTables Rl := by
  classical
  have hdmax : ∀ a, R.letterDim a ≤ ∑ b, R.letterDim b := fun a =>
    Finset.single_le_sum (f := R.letterDim) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  have hd : ∀ a, V.spin a ≤ ∑ b, V.spin b := fun a =>
    Finset.single_le_sum (f := V.spin) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  obtain ⟨K₁, hK₁⟩ := exists_boundedFold_jvU Wa F eι [1] hA hF hW hC hAL hlive hd V.Colour
    (cg := ∑ c : V.Colour, V.colourCode c) hdmax
  obtain ⟨K₂, hK₂⟩ := exists_boundedFold_jvU Wa F eι [1] hA hF hW hC hAL hlive hd Unit (cg := 0) hdmax
  obtain ⟨K₃, hK₃⟩ := exists_boundedFold_jvOfTrack Wa F eι [1] hA hF hW hC hAL hlive hd V.Colour
    (cg := ∑ c : V.Colour, V.colourCode c) 1 hdmax
  obtain ⟨K₄, hK₄⟩ := exists_boundedFold_jvOfTrack Wa F eι [1] hA hF hW hC hAL hlive hd Unit (cg := 0) 1 hdmax
  refine ⟨Wa.capPrinterAt F eι P pc hpc Rl.selAt i₀ (2 * (K₁ + K₂ + K₃ + K₄) + 2) (K₁ + K₂ + K₃ + K₄ + 1),
    fun x _ hx hdx ht sx sy D hD labs => ?_⟩
  obtain ⟨TA, hTA⟩ := Option.isSome_iff_exists.mp ht.1
  obtain ⟨B, hTB⟩ := Option.isSome_iff_exists.mp ht.2
  have hpcs := R.rawPieces_raw laws P pc hpc x hx ht Rl.selAt
  rw [← Rl.pieceWord_sel x hdx] at hpcs
  have hrepB : R.TreeRep laws (R.adj (R.termX laws x.caps x.capLabels)) (some B) := by
    have h := R.cupTreeOf_rep laws x.isCaps x.capLabels
    rw [hTB] at h
    exact R.cupRep_treeRep laws _ _ h
  obtain ⟨V', hV', -⟩ := R.rep_vPrimeTree laws (treeVertices R.slotAct x.tree x.treeLabels) 0
    (List.finRange x.word.length) B _ hrepB
  have hword := word_nestU_of_treeRep (V := V) _ hV' (Rl.pieceWord x) (Rl.pieceWord_base x hdx)
  by_cases hn : (Rl.pieceWord x).length = 0
  · have hU1 : (Rl.pieceWord x).length ≤ 1 := by omega
    have hD' : D.ω = opCoords _ (V.classAverageOp _ fun _ => ()) := by
      rw [hD, VerShared.classAverageOp_of_length_le_one hU1,
        VerShared.classAverageOp_of_length_le_one hU1]
    exact capPrinterAt_correct P pc hpc Rl.selAt hA hF hW hC hAL hlive i₀ hlive₀ (Cl := Unit)
      (dmax := ∑ b, R.letterDim b) (cg := 0)
      (by
        intro gc G code hcode letterOf hgc hgcb i d T ts ps hl hps hlet hsome hlw hdk
        exact hK₂ _ _ (by omega) (by omega) gc G code hcode letterOf hgc hgcb i d T ts ps hl hps hlet hsome hlw hdk)
      (by
        intro gc G code hcode letterOf hgc hgcb i t S hsm hc hlet hsome hlw
        exact hK₄ _ _ (by omega) (by omega) gc G code hcode letterOf hgc hgcb i S hsm hc hlet hsome hlw)
      x hx TA hTA B hTB (Rl.pieceWord x) (Rl.pieceWord_base x hdx) hpcs (Rl.pieceWord x) hword
      (Rl.pieceWord_base x hdx) Rl.selAt_slot (Rl.pieceWord_sel x hdx)
      sx sy (fun _ => ()) (fun _ => 0) (fun a b _ => Subsingleton.elim a b)
      (fun _ => none) (fun _ => le_rfl) (fun q hq => absurd hq (by omega)) (fun k hk => absurd hk (by omega)) D hD'
      labs
  · have hpos : 0 < (Rl.pieceWord x).length := Nat.pos_of_ne_zero hn
    let G : ℕ → V.Colour := fun k =>
      if h : k < (Rl.pieceWord x).length then V.colourOf _ sx sy ⟨k, h⟩ else V.colourOf _ sx sy ⟨0, hpos⟩
    have hG : ∀ (k : ℕ) (hk : k < (Rl.pieceWord x).length), G k = V.colourOf _ sx sy ⟨k, hk⟩ :=
      fun k hk => by simp [G, hk]
    have hD' : D.ω = opCoords _ (V.classAverageOp _ fun q => G q.val) := by
      rw [hD]
      congr 2
      funext q
      exact (hG q.val q.isLt).symm
    exact capPrinterAt_correct P pc hpc Rl.selAt hA hF hW hC hAL hlive i₀ hlive₀ (Cl := V.Colour)
      (dmax := ∑ b, R.letterDim b) (cg := ∑ c : V.Colour, V.colourCode c)
      (by
        intro gc G code hcode letterOf hgc hgcb i d T ts ps hl hps hlet hsome hlw hdk
        exact hK₁ _ _ (by omega) (by omega) gc G code hcode letterOf hgc hgcb i d T ts ps hl hps hlet hsome hlw hdk)
      (by
        intro gc G code hcode letterOf hgc hgcb i t S hsm hc hlet hsome hlw
        exact hK₃ _ _ (by omega) (by omega) gc G code hcode letterOf hgc hgcb i S hsm hc hlet hsome hlw)
      x hx TA hTA B hTB (Rl.pieceWord x) (Rl.pieceWord_base x hdx) hpcs (Rl.pieceWord x) hword
      (Rl.pieceWord_base x hdx) Rl.selAt_slot (Rl.pieceWord_sel x hdx)
      sx sy G V.colourCode V.colourCode_injective (fun c => some (V.colourLetter c))
      (fun k => Finset.single_le_sum (f := V.colourCode) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
      (fun q hq => by rw [hG q hq]; rfl) (fun k hk => by rw [hG k hk]) D hD' labs

/-- **The tables of the cap system at a member of a family whose members read every piece.** -/
theorem capSystemTables_of_family_read (Wa : PhaseWire A) (F : PhaseFamily A) {M : ℕ} (eι : F.ι ≃ Fin M)
    (i₀ : F.ι) (hA : A.Laws) (hF : F.Laws) (hW : Wa.Laws) (hC : Wa.CutLaws F) (hAL : ∀ i, (F.F i).ActionLaws)
    (hread : ∀ i p, (F.F i).Live p) (P : PhaseRecipe R laws) {dc : ℕ} (pc : R.Perms → Fin dc)
    (hpc : Function.Injective pc) (Rl : (F.F i₀).Realizes P (R.recordTreeEncodingV laws P pc hpc R.slotAct)) :
    PhaseComp.CapSystemTables Rl :=
  capSystemTables_of_family Wa F eι i₀ hA hF hW hC hAL (fun _ _ j _ p _ => hread j p) (hread i₀) P pc hpc Rl

/-- **The tables of the cap system at an atom of the whole lifts** (Lemma 15.24): the
charts being those of the readers cut by the corner `c₀`, a central self-adjoint idempotent passing the readers,
the atoms below `c₀` read every piece, and the opened action of the whole lifts satisfies its laws and the cut law over
the family of the atoms, given the action laws at the atoms (`RecordDatum.WholeLifts.atomMember_actionLaws`). -/
theorem capSystemTables_atomFamily {W : R.WholeLifts laws} {rd₀ : R.PieceReaders V.base} {Ch : W.LocalCharts rd₀}
    {c₀ : R.Reg → L.K} (hW : W.Laws) (hsplit : W.Split) (hclose : ClosedBelow W rd₀ c₀)
    (ρ : ∀ i : AtomsBelow W c₀, W.AtomReading Ch.ty V.spin V.parity i.1) (hρ : ∀ i, (ρ i).Laws) (hC : Ch.Laws)
    (hrd : ∀ a, rd₀ a = ocut R c₀ (V.reader a)) (hR : W.ReaderLaws rd₀) (hrb : ∀ a, R.OBimod laws (V.reader a))
    (hri : ∀ a, ocomp laws (V.reader a) (V.reader a) = V.reader a) (hra : ∀ a, oadj laws (V.reader a) = V.reader a)
    (snake : R.Snake) (hc₀ : R.IsCentral c₀) (hc₀i : R.prod c₀ c₀ = c₀) (hc₀s : R.star c₀ = c₀)
    (hpass : ∀ a, ocut R c₀ (V.reader a) = rcut laws c₀ (V.reader a))
    (hreach : ∀ (a : Fin V.pieces) (e : W.Atom), ocut R e.1 (rd₀ a) ≠ 0 → W.reach rd₀ a e ≠ none)
    (hT : AtomTransport V Ch)
    (hAL : ∀ i, ((atomFamily V Ch c₀ hW hsplit hclose ρ hρ).F i).ActionLaws) {M : ℕ}
    (eι : AtomsBelow W c₀ ≃ Fin M) (i₀ : AtomsBelow W c₀) (P : PhaseRecipe R laws) {dc : ℕ}
    (pc : R.Perms → Fin dc) (hpc : Function.Injective pc)
    (Rl : ((atomFamily V Ch c₀ hW hsplit hclose ρ hρ).F i₀).Realizes P
      (R.recordTreeEncodingV laws P pc hpc R.slotAct)) :
    PhaseComp.CapSystemTables Rl :=
  capSystemTables_of_family_read (phaseWire V Ch c₀) (atomFamily V Ch c₀ hW hsplit hclose ρ hρ) eι
    i₀ (phaseAction_laws hW hC hrd hrb hri snake hc₀ hc₀i hc₀s hpass)
    (atomFamily_laws hW hsplit hclose ρ hρ hC hrd hR hrb hri hra snake hc₀ hc₀i hc₀s hpass hreach hT)
    (phaseWire_laws hW hC) (phaseWire_cutLaws_cut hW hsplit hclose ρ hρ hC hrd hR hrb hri hra snake hc₀ hc₀i hc₀s)
    hAL (fun _ _ => trivial) P pc hpc Rl

end PhaseWire

end SymPlGH.Evaluation.Odd.Record
