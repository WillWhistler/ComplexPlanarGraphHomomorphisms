module

public import SymPlGH.Even.Direct.TransportActual
public import SymPlGH.Even.Direct.Table.TableStrandLaws

/-!
# The letter transports of the replay table are compressions of placed gadgets

See Section 14. For every letter
`y` of the replay table of an even datum (in either orientation) and every current `M` of the bank of the shore `s`,
the letter transport `β_(y,M) : y ⊗ M → N ⊗ y`, `N = shoreTr s y M`, is a nonzero multiple of the compression, by
the coordinates of the letters, of a marked gadget on the physical words of `[y, M]` and `[N, y]`: the placed cable
of the charged old word of the passage of the strand `A_s` through the packet of `y` (its mate for the dual letter)
(`shore_transportActual`). In the form of the route catalogue, the entries of the letter transports of the table
on the bank currents (`letterTransportEntry`, `letterTransportEntry_actual`).

* `shore_transportActual`, `letterTransportEntry`, `letterTransportEntry_actual`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
open scoped BigOperators Matrix

/-- The reverse of a list of a function is the list of the reversed function. -/
theorem list_ofFn_reverse {α : Type} {n : ℕ} (f : Fin n → α) : (List.ofFn f).reverse = List.ofFn (f ∘ Fin.rev) := by
  apply List.ext_get (by simp)
  intro i h₁ h₂
  simp only [List.get_eq_getElem, List.getElem_reverse, List.getElem_ofFn, List.length_ofFn, Function.comp_apply]
  congr 1
  ext
  simp only [Fin.val_rev]
  simp at h₂
  omega

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

private theorem mate_operator_eq {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
    {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    {side : Bool} {colour : I ↪ Fin l ⊕ Fin r} {u : Fin n → Bool} {p : Fin n → R.PortCurrent}
    {A : NativePacketCut R embed u p X} (W : NativePacketPassage A side colour) :
    W.mate.operator = checkerboardMatePassage W.operator := rfl

private theorem passageBlock_checkerboardMate {X C : Type} (P : Matrix (X × C) (C × X) ℂ) (j i : C) (a b : X) :
    passageBlock (checkerboardMatePassage P) j i a b = passageBlock P i j b a := rfl

/-- The flipped pass entry read through the embedding is the numbered passage block. -/
theorem pass_true_read (s : Bool) (k : EntranceTableKey D period phasePeriod DL DR)
    (j i : Fin q) (a b : Fin (E.letter k).dim) :
    E.K.complexEmbedding (E.pass s (tableLetterIndex D DL DR k, true) j.val i.val a.val b.val) =
      passageBlock (E.numberedPassage s k).mate.operator j i a b := by
  have e : E.pass s (tableLetterIndex D DL DR k, true) j.val i.val a.val b.val =
      E.pass s (tableLetterIndex D DL DR k, false) i.val j.val b.val a.val := by
    rw [E.pass_index s k true, E.pass_index s k false]
    simp [orientedPass]
  rw [e, E.numberedPassage_read, mate_operator_eq, passageBlock_checkerboardMate]

/-- **The letter transports of the table are compressions of placed gadgets** (Section 14). -/
theorem shore_transportActual (s : Bool) (y : Letter) (hy : y.1 ∈ E.oldLetters) (M : TableBank DL DR s) :
    ∃ (G : MarkedRectangularOperator D.residuePalette
        (wordFine E.fine [y, (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M, false)]).get
        (wordFine E.fine [(E.shoreTr s y (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M), false),
          y]).get
        (currentAt D.residuePalette (wordCurrent D.residuePalette E.current
          [y, (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M, false)]))
        (currentAt D.residuePalette (wordCurrent D.residuePalette E.current
          [(E.shoreTr s y (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M), false), y])))
      (c : E.K.K), c ≠ 0 ∧ ∀ n j b a,
        n < E.dim (E.shoreTr s y (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M)) →
        j < E.dim y.1 → b < E.dim y.1 →
        a < E.dim (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M) →
        E.shoreBeta s y (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M) n j b a =
          c * compress E.ι E.fine E.embed
            [y, (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M, false)]
            [(E.shoreTr s y (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M), false), y]
            G.table [n, j] [b, a] := by
  obtain ⟨k, hk⟩ := (E.mem_oldLetters y.1).mp hy
  obtain ⟨x, o⟩ := y
  simp only at hk
  subst hk
  unfold shoreBeta
  rw [E.shoreTr_bankLetter, E.strandCoord_bankLetter, E.strandCoord_bankLetter]
  generalize (E.letterRange s (strandKey (C := C) (tableLetterIndex D DL DR k, o)) o M).choose = N
  simp only
  rw [E.dim_index k]
  have Mread : ∀ (Q : TableBank DL DR s) (a : Fin (E.dim (bankLetter (period := period) (phasePeriod := phasePeriod)
      DL DR s Q))) (u v : Fin q), E.K.complexEmbedding (E.tableBankCoord s Q a.val u.val v.val) =
      (fun w (a : Fin (E.dim (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s Q))) =>
        E.K.complexEmbedding (E.embed (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s Q) a.val
          (List.ofFn w))) (physicalChannelNumbering (bankShoreColour q s) (u, v)) a := by
    intro Q a u v
    rw [E.tableBankCoord_fin]
  have hfyT : ∀ k : EntranceTableKey D period phasePeriod DL DR, orFine E.fine (tableLetterIndex D DL DR k, true) =
      List.ofFn ((entranceTableSegment D DL DR C k).word ∘ Fin.rev) := fun k => by
    simp only [orFine, ite_true]
    rw [E.fine_key k, list_ofFn_reverse]
  have hcyT : ∀ k : EntranceTableKey D period phasePeriod DL DR,
      orCurrent D.residuePalette E.current (tableLetterIndex D DL DR k, true) =
        List.ofFn (fun j => -(entranceTableSegment D DL DR C k).currents j.rev) := fun k => by
    simp only [orCurrent, ite_true]
    rw [E.current_key k, List.map_ofFn, list_ofFn_reverse]
    rfl
  have EyT : ∀ (k : EntranceTableKey D period phasePeriod DL DR) (j : Fin (E.letter k).dim)
      (w : Fin (entranceTableSegment D DL DR C k).arity → Fin q ⊕ Fin q),
      E.K.complexEmbedding (orEmbed E.embed (tableLetterIndex D DL DR k, true) j.val (List.ofFn w)) =
        MarkedRectangularOperator.reverseDualProbeChart (E.numberedChart k) w j := fun k j w => by
    simp only [orEmbed, ite_true]
    rw [E.star_emb, list_ofFn_reverse, E.embed_read k j]
    rfl
  cases s <;> cases o
  · exact transportActual_of_packetPassage E.K.complexEmbedding E.K.complexEmbedding_injective E.star_emb E.ι E.ι_emb
      E.fine E.embed E.current (E.numberedPassage false k) DL.control (tableLetterIndex D DL DR k, false)
      (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR false M)
      (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR false N) (E.fine_key k) (E.current_key k)
      (E.fine_key _) (E.fine_key _) (E.current_key _) (E.current_key _) _ _ (fun j w => E.embed_read k j w)
      (fun _ _ => rfl) (fun _ _ => rfl) _ (E.numberedPassage_read false k) _ _ (Mread M) (Mread N)
  · exact transportActual_of_packetPassage E.K.complexEmbedding E.K.complexEmbedding_injective E.star_emb E.ι E.ι_emb
      E.fine E.embed E.current (E.numberedPassage false k).mate DL.control (tableLetterIndex D DL DR k, true)
      (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR false M)
      (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR false N) (hfyT k) (hcyT k)
      (E.fine_key _) (E.fine_key _) (E.current_key _) (E.current_key _) _ _ (EyT k)
      (fun _ _ => rfl) (fun _ _ => rfl) _ (E.pass_true_read false k) _ _ (Mread M) (Mread N)
  · exact transportActual_of_packetPassage E.K.complexEmbedding E.K.complexEmbedding_injective E.star_emb E.ι E.ι_emb
      E.fine E.embed E.current (E.numberedPassage true k) DR.control (tableLetterIndex D DL DR k, false)
      (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR true M)
      (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR true N) (E.fine_key k) (E.current_key k)
      (E.fine_key _) (E.fine_key _) (E.current_key _) (E.current_key _) _ _ (fun j w => E.embed_read k j w)
      (fun _ _ => rfl) (fun _ _ => rfl) _ (E.numberedPassage_read true k) _ _ (Mread M) (Mread N)
  · exact transportActual_of_packetPassage E.K.complexEmbedding E.K.complexEmbedding_injective E.star_emb E.ι E.ι_emb
      E.fine E.embed E.current (E.numberedPassage true k).mate DR.control (tableLetterIndex D DL DR k, true)
      (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR true M)
      (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR true N) (hfyT k) (hcyT k)
      (E.fine_key _) (E.fine_key _) (E.current_key _) (E.current_key _) _ _ (EyT k)
      (fun _ _ => rfl) (fun _ _ => rfl) _ (E.pass_true_read true k) _ _ (Mread M) (Mread N)

/-- **The entries of the letter transports of the table** (for Lemma 14.13): at the output `[n, j]`
(the transported current,
then the letter) and the input `[b, a]` (the letter, then the current) the letter transport `β(n, j; b, a)`. -/
def letterTransportEntry (y : Letter) (M : ℕ) : List ℕ → List ℕ → E.K.K
  | [n, j], [b, a] => E.letterBeta y M n j b a
  | _, _ => 0

/-- **The letter transports of the bank currents are compressions of placed gadgets** (Section 14), in
the form of the coupons of the route catalogue. -/
theorem letterTransportEntry_actual (s : Bool) (y : Letter) (hy : y.1 ∈ E.oldLetters) (M : ℕ)
    (hM : M ∈ strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s) :
    ∃ (G : MarkedRectangularOperator D.residuePalette (wordFine E.fine [y, (M, false)]).get
        (wordFine E.fine [(E.letterTr y M, false), y]).get
        (currentAt D.residuePalette (wordCurrent D.residuePalette E.current [y, (M, false)]))
        (currentAt D.residuePalette (wordCurrent D.residuePalette E.current [(E.letterTr y M, false), y])))
      (c : E.K.K), c ≠ 0 ∧ ∀ o i, Valid E.dim [(E.letterTr y M, false), y] o → Valid E.dim [y, (M, false)] i →
        E.letterTransportEntry y M o i =
          c * compress E.ι E.fine E.embed [y, (M, false)] [(E.letterTr y M, false), y] G.table o i := by
  have eB := E.letterBeta_of_mem s y M hM
  rw [E.letterTr_of_mem s y M hM]
  obtain ⟨M₀, rfl⟩ := hM
  obtain ⟨G, c, hc, hG⟩ := E.shore_transportActual s y hy M₀
  refine ⟨G, c, hc, fun o i vo vi => ?_⟩
  obtain ⟨n, j, rfl, hn, hj⟩ : ∃ n j, o = [n, j] ∧
      n < E.dim (E.shoreTr s y (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M₀)) ∧
        j < E.dim y.1 := by
    rcases vo with _ | ⟨hn, vo⟩
    rcases vo with _ | ⟨hj, vo⟩
    cases vo
    exact ⟨_, _, rfl, hn, hj⟩
  obtain ⟨b, a, rfl, hb, ha⟩ : ∃ b a, i = [b, a] ∧ b < E.dim y.1 ∧
      a < E.dim (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M₀) := by
    rcases vi with _ | ⟨hb, vi⟩
    rcases vi with _ | ⟨ha, vi⟩
    cases vi
    exact ⟨_, _, rfl, hb, ha⟩
  change E.letterBeta y _ n j b a = _
  rw [eB]
  exact hG n j b a hn hj hb ha

end EvenTableLetters

end SymPlGH.Record.Direct
