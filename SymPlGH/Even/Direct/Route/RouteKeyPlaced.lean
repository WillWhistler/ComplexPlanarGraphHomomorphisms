module

public import SymPlGH.Even.Direct.Route.RoutePasses
public import SymPlGH.Even.Direct.Route.RoutePlacedLetters

/-!
# The names of the route placed as their physical words

Theorem 14.1 (a letter is a supported carrier on its physical word),
Theorem 14.1 (a physical strand on one port of its shore), Lemma 13.23 (Section 13).

The placement of the name of a key (`keyPlacement`: the packet of the key on the local palette with extended
coefficients, moved to the coordinates of its letter) is placed as the physical word of the letter of the key, with
its loosened currents and its coordinates read in `ℂ` (`keyPlacement_placedAs`): the packet has the word and the
currents of the letter, and its chart moved to the coordinates is the coordinate isometry `J` of the letter, since `J`
has the range of the chart of the packet (`placedAs_conj_change`). A strand on one port of its shore, moved to the
coordinates of its letter, is placed as the one port of the shore with the colour coordinates
(`railPin_conj_placedAs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.TwoSorted.MarkedRectangularOperator
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Matrix

/-! ## A placement moved to orthonormal coordinates of the range of its chart -/

section Generic

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

/-- **A chart followed by the change to orthonormal coordinates of its range** is those coordinates. -/
theorem chart_mul_change {Z I S F : Type} [Fintype Z] [Fintype I] [Fintype S] [DecidableEq S] (Pc : Matrix Z I ℂ)
    (J : Matrix Z S ℂ) (σ : F ≃ S) (hrange : J * Jᴴ = Pc * Pcᴴ) (hiso : Jᴴ * J = 1) :
    Pc * ((Jᴴ * Pc).submatrix σ id)ᴴ = J.submatrix id σ := by
  rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have e : Pc * (Pcᴴ * J).submatrix id σ = (Pc * Pcᴴ * J).submatrix id σ := by
    rw [Matrix.mul_assoc]
    rfl
  rw [e, ← hrange, Matrix.mul_assoc, hiso, Matrix.mul_one]

/-- **A placement moved to orthonormal coordinates of the range of its chart is placed as a physical word** when
it has the ports and currents of the word and the coordinates read the colourings. -/
theorem placedAs_conj_change {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S] {d : ℕ}
    (Pl : PortPlacement R I) (Pc : Matrix (Fin Pl.n → Fin q ⊕ Fin q) I ℂ) (J : Matrix (Fin Pl.n → Fin q ⊕ Fin q) S ℂ)
    (σ : Fin d ≃ S) (hP : Pl.chart = Pc) (hrange : J * Jᴴ = Pc * Pcᴴ) (hiso : Jᴴ * J = 1)
    (iso : ((Jᴴ * Pc).submatrix σ id)ᴴ * (Jᴴ * Pc).submatrix σ id = 1)
    (coiso : (Jᴴ * Pc).submatrix σ id * ((Jᴴ * Pc).submatrix σ id)ᴴ = 1)
    {f : List Bool} {cur : List R.PortCurrent} {emb : ℕ → List (Fin q ⊕ Fin q) → ℂ}
    (hn : Pl.n = f.length) (hcl : cur.length = f.length) (hs : ∀ j, Pl.shore j = f.getD j.val false)
    (hc : ∀ j, Pl.current j = cur.getD j.val 0) (he : ∀ z i, J z (σ i) = emb i.val (List.ofFn z)) :
    (Pl.conj ((Jᴴ * Pc).submatrix σ id) iso coiso).PlacedAs f cur emb where
  length := hn
  currLength := hcl
  shore := hs
  curr := hc
  chart z i := by
    rw [PortPlacement.conj_chart, hP, chart_mul_change Pc J σ hrange hiso]
    exact he z i

end Generic

/-! ## The placements of the names of the keys -/

section Keys

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (E : EvenTableLetters D DL DR C)

/-- **The coordinate isometry of a letter reads its coordinates** at the numbering of the coordinates of the letter. -/
theorem j_letterCoord (k : EntranceTableKey D period phasePeriod DL DR)
    (z : Fin (entranceTableSegment D DL DR C k).arity → Fin q ⊕ Fin q) (i : Fin (E.dim (tableLetterIndex D DL DR k))) :
    E.J k z (letterCoordEquiv E k i) =
      E.K.complexEmbedding (E.embed (tableLetterIndex D DL DR k) i.val (List.ofFn z)) := by
  have hi : i.val < (E.letter k).dim := (E.dim_index k) ▸ i.isLt
  have hz : (List.ofFn z).length = (E.letter k).fine.length := by
    rw [E.fine_letter k, List.length_ofFn, List.length_ofFn]
    rfl
  have e := sideEmbed_agree E.ι (defaultKey D DL DR C) E.Ls (tableLetterIndex_injective D DL DR) (E.letter k) k
    (E.dim_letter k)
    (E.fine_letter k) (E.embed_letter k) i.val (List.ofFn z) hi hz
  change E.J k z ((E.eX k).symm (finCongr (E.dim_index k) i)) = _
  rw [← E.read k (finCongr (E.dim_index k) i) z]
  exact congrArg E.K.complexEmbedding e.symm

/-- The fine word of a key letter at an index is the segment word there. -/
theorem fine_key_getD (k : EntranceTableKey D period phasePeriod DL DR)
    (j : Fin (entranceTableSegment D DL DR C k).arity) :
    (E.fine (tableLetterIndex D DL DR k)).getD j.val false = (entranceTableSegment D DL DR C k).word j := by
  rw [E.fine_key k, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

/-- The loosened current of a key letter at an index is the segment current there. -/
theorem current_key_getD {Ex : ExactFieldPresentation} (per : ℕ) (lift : D.presentation.field.K →+* Ex.K)
    (k : EntranceTableKey D period phasePeriod DL DR) (j : Fin (entranceTableSegment D DL DR C k).arity) :
    (((E.current (tableLetterIndex D DL DR k)).map (D.residuePalette.loosenCurrent per)).getD j.val 0 :
        (localExt D.residuePalette per lift).PortCurrent) =
      D.residuePalette.loosenCurrent per ((entranceTableSegment D DL DR C k).currents j) := by
  rw [E.current_key k, List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_ofFn]

/-- The fine word of a key letter has the arity of its segment. -/
theorem fine_key_length (k : EntranceTableKey D period phasePeriod DL DR) :
    (E.fine (tableLetterIndex D DL DR k)).length = (entranceTableSegment D DL DR C k).arity := by
  rw [E.fine_key k, List.length_ofFn]

/-- The loosened currents of a key letter have the arity of its segment. -/
theorem current_key_length {Ex : ExactFieldPresentation} (per : ℕ) (lift : D.presentation.field.K →+* Ex.K)
    (k : EntranceTableKey D period phasePeriod DL DR) :
    (((E.current (tableLetterIndex D DL DR k)).map (D.residuePalette.loosenCurrent per) :
        List (localExt D.residuePalette per lift).PortCurrent)).length =
      (E.fine (tableLetterIndex D DL DR k)).length := by
  rw [List.length_map, E.current_key k, E.fine_key k, List.length_ofFn, List.length_ofFn]

variable {E} {Ex : ExactFieldPresentation} (per : ℕ) (lift : D.presentation.field.K →+* Ex.K)
  (keepLift : ∀ z, Ex.complexEmbedding (lift z) = D.presentation.field.complexEmbedding z)

/-- A zero current read loosened is zero. -/
theorem current_key_getD_zero (k : EntranceTableKey D period phasePeriod DL DR)
    (hk : (entranceTableSegment D DL DR C k).currents = 0) (j : Fin (entranceTableSegment D DL DR C k).arity) :
    (0 : (localExt D.residuePalette per lift).PortCurrent) =
      ((E.current (tableLetterIndex D DL DR k)).map (D.residuePalette.loosenCurrent per)).getD j.val 0 := by
  rw [current_key_getD E per lift k j, hk]
  exact (D.residuePalette.loosenCurrent_zero per).symm

variable [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

variable (E) in
/-- **The placement of the name of a key is placed as the physical word of its letter** (Theorem 14.1 and Lemma 13.23):
the packet of the key has the word and the currents of the letter, and its chart moved to the coordinates of the letter
is the coordinate isometry of the letter. -/
theorem keyPlacement_placedAs (k : EntranceTableKey D period phasePeriod DL DR) :
    (keyPlacement D DL DR C per lift keepLift E k).PlacedAs (E.fine (tableLetterIndex D DL DR k))
      ((E.current (tableLetterIndex D DL DR k)).map (D.residuePalette.loosenCurrent per))
      (fun a c => E.K.complexEmbedding (E.embed (tableLetterIndex D DL DR k) a c)) := by
  rcases k with ((tag | x | y) | ⟨_ | _, a, b⟩ | (⟨x, u⟩ | ⟨y, u⟩))
  · have key := placedAs_conj_change (packetLocalPlacement per lift keepLift (C.packetAt DL.control tag).val.cut)
      (entranceTableSegment D DL DR C (.inl (.inl tag))).packet.cut.chart
      (E.J (.inl (.inl tag))) (letterCoordEquiv E (.inl (.inl tag))) rfl
      (E.range (.inl (.inl tag))) (E.iso (.inl (.inl tag)))
      (letterChange_iso E _) (letterChange_coiso E _)
      (emb := fun n w => E.K.complexEmbedding (E.embed (tableLetterIndex D DL DR (.inl (.inl tag))) n w))
      (fine_key_length E (.inl (.inl tag))).symm
      (current_key_length E per lift (.inl (.inl tag)))
      (fun j => (fine_key_getD E (.inl (.inl tag)) j).symm)
      (fun j => (current_key_getD E per lift (.inl (.inl tag)) j).symm)
      (j_letterCoord E (.inl (.inl tag)))
    exact key
  · have key := placedAs_conj_change (bankCurrentLocalPlacement D DL per lift keepLift x)
      (entranceTableSegment D DL DR C (.inl (.inr (.inl x)))).packet.cut.chart
      (E.J (.inl (.inr (.inl x)))) (letterCoordEquiv E (.inl (.inr (.inl x))))
      (DL.labelPacketCut_chart x).symm
      (E.range (.inl (.inr (.inl x)))) (E.iso (.inl (.inr (.inl x))))
      (letterChange_iso E _) (letterChange_coiso E _)
      (emb := fun n w => E.K.complexEmbedding (E.embed (tableLetterIndex D DL DR (.inl (.inr (.inl x)))) n w))
      (fine_key_length E (.inl (.inr (.inl x)))).symm
      (current_key_length E per lift (.inl (.inr (.inl x))))
      (fun j => (fine_key_getD E (.inl (.inr (.inl x))) j).symm)
      (current_key_getD_zero per lift (.inl (.inr (.inl x))) rfl)
      (j_letterCoord E (.inl (.inr (.inl x))))
    exact key
  · have key := placedAs_conj_change (bankCurrentLocalPlacement D DR per lift keepLift y)
      (entranceTableSegment D DL DR C (.inl (.inr (.inr y)))).packet.cut.chart
      (E.J (.inl (.inr (.inr y)))) (letterCoordEquiv E (.inl (.inr (.inr y))))
      (DR.labelPacketCut_chart y).symm
      (E.range (.inl (.inr (.inr y)))) (E.iso (.inl (.inr (.inr y))))
      (letterChange_iso E _) (letterChange_coiso E _)
      (emb := fun n w => E.K.complexEmbedding (E.embed (tableLetterIndex D DL DR (.inl (.inr (.inr y)))) n w))
      (fine_key_length E (.inl (.inr (.inr y)))).symm
      (current_key_length E per lift (.inl (.inr (.inr y))))
      (fun j => (fine_key_getD E (.inl (.inr (.inr y))) j).symm)
      (current_key_getD_zero per lift (.inl (.inr (.inr y))) rfl)
      (j_letterCoord E (.inl (.inr (.inr y))))
    exact key
  · have key := placedAs_conj_change (bankCurrentLocalPlacement D DL per lift keepLift DL.identityBankLabel)
      (entranceTableSegment D DL DR C (.inr (.inl (false, a, b)))).packet.cut.chart
      (E.J (.inr (.inl (false, a, b)))) (letterCoordEquiv E (.inr (.inl (false, a, b))))
      (DL.labelPacketCut_chart DL.identityBankLabel).symm
      (E.range (.inr (.inl (false, a, b)))) (E.iso (.inr (.inl (false, a, b))))
      (letterChange_iso E _) (letterChange_coiso E _)
      (emb := fun n w => E.K.complexEmbedding (E.embed (tableLetterIndex D DL DR (.inr (.inl (false, a, b)))) n w))
      (fine_key_length E (.inr (.inl (false, a, b)))).symm
      (current_key_length E per lift (.inr (.inl (false, a, b))))
      (fun j => (fine_key_getD E (.inr (.inl (false, a, b))) j).symm)
      (current_key_getD_zero per lift (.inr (.inl (false, a, b))) rfl)
      (j_letterCoord E (.inr (.inl (false, a, b))))
    exact key
  · have hcut : (entranceTableSegment D DL DR C (.inr (.inl (true, a, b)))).packet.cut = DR.rightIdentityCut :=
      DR.rightIdentitySourcePath_cut DL.control (C.source DL.control) a b
    have key := placedAs_conj_change (bankCurrentLocalPlacement D DR per lift keepLift DR.identityBankLabel)
      (entranceTableSegment D DL DR C (.inr (.inl (true, a, b)))).packet.cut.chart
      (E.J (.inr (.inl (true, a, b)))) (letterCoordEquiv E (.inr (.inl (true, a, b))))
      (congrArg NativePacketCut.chart hcut).symm
      (E.range (.inr (.inl (true, a, b)))) (E.iso (.inr (.inl (true, a, b))))
      (letterChange_iso E _) (letterChange_coiso E _)
      (emb := fun n w => E.K.complexEmbedding (E.embed (tableLetterIndex D DL DR (.inr (.inl (true, a, b)))) n w))
      (fine_key_length E (.inr (.inl (true, a, b)))).symm
      (current_key_length E per lift (.inr (.inl (true, a, b))))
      (fun j => (fine_key_getD E (.inr (.inl (true, a, b))) j).symm)
      (current_key_getD_zero per lift (.inr (.inl (true, a, b))) rfl)
      (j_letterCoord E (.inr (.inl (true, a, b))))
    exact key
  · have key := placedAs_conj_change (bankCurrentLocalPlacement D DL per lift keepLift x)
      (entranceTableSegment D DL DR C (.inr (.inr (.inl (x, u))))).packet.cut.chart
      (E.J (.inr (.inr (.inl (x, u))))) (letterCoordEquiv E (.inr (.inr (.inl (x, u)))))
      (DL.labelPacketCut_chart x).symm
      (E.range (.inr (.inr (.inl (x, u))))) (E.iso (.inr (.inr (.inl (x, u)))))
      (letterChange_iso E _) (letterChange_coiso E _)
      (emb := fun n w => E.K.complexEmbedding (E.embed (tableLetterIndex D DL DR (.inr (.inr (.inl (x, u))))) n w))
      (fine_key_length E (.inr (.inr (.inl (x, u))))).symm
      (current_key_length E per lift (.inr (.inr (.inl (x, u)))))
      (fun j => (fine_key_getD E (.inr (.inr (.inl (x, u)))) j).symm)
      (current_key_getD_zero per lift (.inr (.inr (.inl (x, u)))) rfl)
      (j_letterCoord E (.inr (.inr (.inl (x, u)))))
    exact key
  · have key := placedAs_conj_change (bankCurrentLocalPlacement D DR per lift keepLift y)
      (entranceTableSegment D DL DR C (.inr (.inr (.inr (y, u))))).packet.cut.chart
      (E.J (.inr (.inr (.inr (y, u))))) (letterCoordEquiv E (.inr (.inr (.inr (y, u)))))
      (DR.labelPacketCut_chart y).symm
      (E.range (.inr (.inr (.inr (y, u))))) (E.iso (.inr (.inr (.inr (y, u)))))
      (letterChange_iso E _) (letterChange_coiso E _)
      (emb := fun n w => E.K.complexEmbedding (E.embed (tableLetterIndex D DL DR (.inr (.inr (.inr (y, u))))) n w))
      (fine_key_length E (.inr (.inr (.inr (y, u))))).symm
      (current_key_length E per lift (.inr (.inr (.inr (y, u)))))
      (fun j => (fine_key_getD E (.inr (.inr (.inr (y, u)))) j).symm)
      (current_key_getD_zero per lift (.inr (.inr (.inr (y, u)))) rfl)
      (j_letterCoord E (.inr (.inr (.inr (y, u)))))
    exact key

end Keys

/-! ## The strands placed on one port of their shores -/

section Rail

variable {q : ℕ} [Nonempty (Fin q)] {P₀ : Presentation q q} {R₀ : ResiduePalette P₀} (D : FramedProductData P₀ R₀)
  {side : Bool} {colour : Fin q ↪ (Fin q ⊕ Fin q)}
  (control : CheckerboardEncoderControl D.residuePalette side colour D.presentation.field.complexEmbedding)
  {Ex : ExactFieldPresentation} (per : ℕ) (lift : D.presentation.field.K →+* Ex.K)
  (keepLift : ∀ z, Ex.complexEmbedding (lift z) = D.presentation.field.complexEmbedding z)

/-- **A strand on one port of its shore, moved to the coordinates of its letter, is placed as the one port of the
shore** (Theorem 14.1): its chart reads the colour `j` of the shore at the coordinate `j`. -/
theorem railPin_conj_placedAs (hcol : ∀ i, colour i = strandColour side i) {n : ℕ} (h : n = q) :
    ((railPinLocalPlacement D control per lift keepLift).conj (physicalChange h) (physicalChange_iso h)
      (physicalChange_coiso h)).PlacedAs [side] [0] (railEmbed side) where
  length := rfl
  currLength := rfl
  shore j := match j with | ⟨0, _⟩ => rfl
  curr j := match j with | ⟨0, _⟩ => rfl
  chart := fun (w : Fin 1 → Fin q ⊕ Fin q) i => by
    have hpc : ∀ j : Fin q, (physicalChange h)ᴴ j i = if finCongr h i = j then 1 else 0 := by
      intro j
      simp [physicalChange, Matrix.one_apply]
    change ∑ j : Fin q, physicalPinChart (singleHostNumbering colour) w j * (physicalChange h)ᴴ j i =
      railEmbed side i.val (List.ofFn w)
    simp only [hpc, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hw1 : List.ofFn w = [w 0] := by simp
    rw [hw1]
    unfold railEmbed
    simp only [physicalPinChart, Matrix.of_apply]
    split_ifs with h1 h2 h2
    · rfl
    · refine absurd ⟨(finCongr h i).isLt, ?_⟩ h2
      rw [h1]
      simp only [singleHostNumbering, Function.Embedding.coeFn_mk, hcol]
      rfl
    · exfalso
      obtain ⟨_, he⟩ := h2
      apply h1
      funext t
      have ht : t = 0 := Subsingleton.elim t 0
      subst ht
      rw [List.singleton_inj.mp he]
      simp only [singleHostNumbering, Function.Embedding.coeFn_mk, hcol]
      rfl
    · rfl

end Rail

end SymPlGH.Record.Direct
