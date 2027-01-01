module

public import SymPlGH.Problem.ChargedSameShoreInsertion
public import SymPlGH.Problem.WeightedPinnedEdgeInsertion
public import SymPlGH.Problem.NamedMarkedStripValue

/-!
# Exact ordered tensors of the attached section

The old graph's vertices all read a left colour. The independently
evaluated private mark words yield the exact binary at every edge.
The old terminal colours stay in their original ordered addresses.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ResidueBoundaryGadget

open SymPlGH PlanarHom PlanarHom.MultiGraph PlanarHom.TwoTerminal
open SymPlGH.TwoSorted.TwinPhaseCompletionData (nativeColourTag_finSumFinEquiv)
open scoped Classical BigOperators Matrix

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  (H : ResidueBoundaryGadget R (fun _ : Fin 2 => false))

private theorem stripLeftRows_empty (bare : H.UnmarkedTerminals) (i : Fin 2) :
    H.stripLeftRows (binaryStripPorts _ i) = [] := by
  have portLeft := H.typed i
  have atPort : H.stripVertex (binaryStripPorts _ i) = H.ports i := H.stripVertex_port i
  unfold stripLeftRows
  rw [atPort]
  rcases site : H.ports i with v | v
  · exact bare.1 v ⟨i,site⟩
  · exact (Bool.false_ne_true (by rw [site] at portLeft; exact portLeft.symm)).elim

private def leftNumberedColour : Fin l ↪ Fin (l+r) :=
  Function.Embedding.inl.trans (finSumFinEquiv : Fin l ⊕ Fin r ≃ Fin (l+r)).toEmbedding

private theorem tensor_eq_private_stripValue (bare : H.UnmarkedTerminals) (a b : Fin l) :
    H.tensor ![Sum.inl a,Sum.inl b] =
      weightedBinaryInteraction H.stripGraph (fun v => H.namedStripWeight (.inr v))
        (Matrix.of (symmetricBlock P.block)) (leftNumberedColour a) (leftNumberedColour b) := by
  have one (i : Fin 2) (c : Fin l) :
      H.namedStripWeight (binaryStripPorts _ i) (leftNumberedColour c) = 1 := by
    change FieldedOccurrenceChart.markedAddressWeight H.stripSide H.stripLeftRows H.stripRightRows
      (binaryStripPorts _ i) (leftNumberedColour c) = 1
    unfold FieldedOccurrenceChart.markedAddressWeight
    rw [H.stripSide_port,H.stripLeftRows_empty bare i]
    change sideSupportedWeight false
      (Sum.elim (gradedProductTable P.leftFields [])
        (gradedProductTable P.rightFields (H.stripRightRows (binaryStripPorts _ i))) ∘ finSumFinEquiv.symm)
        (finSumFinEquiv (.inl c)) = 1
    have tag := nativeColourTag_finSumFinEquiv (l := l) (r := r) (.inl c)
    have source : TwinPhaseCompletionData.nativeColourTag (finSumFinEquiv (.inl c : Fin l ⊕ Fin r)) =
        boolShoreTag false := tag
    simp only [sideSupportedWeight,source,ite_true,Function.comp_apply,Equiv.symm_apply_apply,
      Sum.elim_inl,gradedProductTable,List.map_nil,List.prod_nil]
    rfl
  have exactRead := H.tensor_namedStrip ![Sum.inl a,Sum.inl b]
  change H.tensor ![Sum.inl a,Sum.inl b] =
    (H.namedStripWeight (binaryStripPorts _ 0) (leftNumberedColour a) *
      H.namedStripWeight (binaryStripPorts _ 1) (leftNumberedColour b)) *
    weightedBinaryInteraction H.stripGraph (fun v => H.namedStripWeight (.inr v))
      (Matrix.of (symmetricBlock P.block)) (leftNumberedColour a) (leftNumberedColour b) at exactRead
  simpa only [one,one_mul] using exactRead

variable {V E : Type} [Fintype V] [Fintype E] (G : MultiGraph V E)
  {ports : Fin n ↪ V} (D : OrderedPortDrawing G ports)
  (side : V → Bool) (srcSide : ∀ e, side (G.src e) = false) (dstSide : ∀ e, side (G.dst e) = true)
  (balanced : ∀ v ∉ Set.range ports, R.leftOrder ∣ G.degree v)

set_option backward.isDefEq.respectTransparency false in
/-- Weighted insertion at the original sites has exactly the
source graph tensor with the literal marked binary on each edge. -/
theorem insertChargedStrips_tensor (bare : H.UnmarkedTerminals) (pins : Fin n → Fin l) :
    (H.insertChargedStrips G D side srcSide dstSide balanced).tensor (Sum.inl ∘ pins) =
      weightedPinnedGraphValue G (fun a b => H.tensor ![Sum.inl a,Sum.inl b])
        (fun _ _ => 1) ports pins := by
  let B := H.insertChargedStrips G D side srcSide dstSide balanced
  let chart := H.insertedFieldedChart G D side srcSide dstSide balanced
  have read := (chart.weightedRead_eq_tensor B (Sum.inl ∘ pins)).symm
  unfold FieldedOccurrenceChart.weightedRead at read
  have kept : chart.incidence.vertex ∘ B.ports = Sum.inl ∘ ports := by
    funext i
    exact H.insertedFieldedChart_ports G D side srcSide dstSide balanced i
  rw [kept] at read
  let oldWeight (_ : V) : Fin (l+r) → P.field.K :=
    FieldedOccurrenceChart.markedAddressWeight (P := P) (fun _ : Unit => false) (fun _ => []) (fun _ => []) ()
  let privateWeight (w : H.StripPrivate) := H.namedStripWeight (.inr w)
  let M := Matrix.of (symmetricBlock P.block)
  let T := weightedBinaryInteraction H.stripGraph privateWeight M
  let pin (i : Fin n) : Fin (l+r) := leftNumberedColour (pins i)
  have expanded : FieldedOccurrenceChart.markedAddressWeight (H.insertedSide G)
      (H.insertedLeftRows G) (H.insertedRightRows G) =
        Sum.elim oldWeight (privateWeight ∘ Sigma.snd) := by
    funext v
    rcases v with v | ⟨e,w⟩ <;> rfl
  rw [expanded] at read
  change B.tensor (Sum.inl ∘ pins) = weightedPinnedGraphValue
    (G.insertFamily (fun _ => H.stripGraph)) M
      (Sum.elim oldWeight (privateWeight ∘ Sigma.snd)) (Sum.inl ∘ ports) pin at read
  rw [weightedPinnedGraphValue_insertFixed] at read
  rw [read]
  unfold weightedPinnedGraphValue
  let mark (a : V → Fin (l+r)) := ∏ v, oldWeight v (a v)
  let allLeft (a : V → Fin (l+r)) : Prop := ∀ v, ∃ x : Fin l, leftNumberedColour x = a v
  let term (a : V → Fin (l+r)) :=
    ((∏ i, @ite P.field.K (a (ports i) = pin i) (Classical.propDecidable _) 1 0) * mark a) *
      ∏ e, T (a (G.src e)) (a (G.dst e))
  change (∑ a, term a) = _
  have sourceLive (v : V) (a : Fin l) : oldWeight v (leftNumberedColour a) = 1 := by
    unfold oldWeight FieldedOccurrenceChart.markedAddressWeight
    have source : TwinPhaseCompletionData.nativeColourTag (leftNumberedColour a) = boolShoreTag false :=
      nativeColourTag_finSumFinEquiv (l := l) (r := r) (.inl a)
    simp only [sideSupportedWeight,source,ite_true,Function.comp_apply]
    change (Sum.elim _ _) (finSumFinEquiv.symm (finSumFinEquiv (.inl a))) = 1
    rw [Equiv.symm_apply_apply]
    rfl
  have sourceDead (v : V) (b : Fin r) : oldWeight v (finSumFinEquiv (.inr b)) = 0 := by
    have wrong : ¬ TwinPhaseCompletionData.nativeColourTag
        (finSumFinEquiv (Sum.inr b : Fin l ⊕ Fin r)) = boolShoreTag false := by
      rw [nativeColourTag_finSumFinEquiv]
      exact Fin.zero_ne_one.symm
    exact ite_eq_right wrong
  have valid : (∑ a with allLeft a, term a) = ∑ a, term a := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a _
    by_cases live : allLeft a
    · rw [ite_eq_left live]
    · rw [ite_eq_right live]
      obtain ⟨v,bad⟩ := not_forall.mp live
      obtain ⟨c,hc⟩ := finSumFinEquiv.surjective (a v)
      rcases c with c | b
      · exact (bad ⟨c,hc⟩).elim
      · unfold term mark
        rw [Finset.prod_eq_zero (Finset.mem_univ v) (hc ▸ sourceDead v b),mul_zero,zero_mul]
  rw [← valid]
  symm
  refine Finset.sum_bij (fun a _ => leftNumberedColour ∘ a) (fun a _ =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun v => ⟨a v,rfl⟩⟩) ?_ ?_ ?_
  · intro a _ b _ eq
    funext v
    exact leftNumberedColour.injective (congrFun eq v)
  · intro a mem
    obtain ⟨_,tags⟩ := Finset.mem_filter.mp mem
    choose picked exactPicked using tags
    exact ⟨picked,Finset.mem_univ _,funext exactPicked⟩
  · intro a _
    have atPin (i : Fin n) : (leftNumberedColour (a (ports i)) = pin i) ↔ a (ports i) = pins i :=
      leftNumberedColour.injective.eq_iff
    change ((∏ i, @ite P.field.K (a (ports i) = pins i) (Classical.propDecidable _) 1 0) * (∏ _ : V, 1)) *
      (∏ e, H.tensor ![.inl (a (G.src e)),.inl (a (G.dst e))]) = term (leftNumberedColour ∘ a)
    simp only [term,mark,Function.comp_apply,atPin,sourceLive,Finset.prod_const_one,mul_one]
    apply congrArg₂ (· * ·)
    · apply Finset.prod_congr rfl
      intro i _
      by_cases fixed : a (ports i) = pins i
      · simp only [ite_eq_left fixed]
      · simp only [ite_eq_right fixed]
    · apply Finset.prod_congr rfl
      intro e _
      exact H.tensor_eq_private_stripValue bare _ _

end SymPlGH.TwoSorted.ResidueBoundaryGadget
