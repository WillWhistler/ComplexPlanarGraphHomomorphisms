module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafMergedCloses
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafMergedLegs

/-!
# The value of the merged face after the shaded doubled leaf, from a face form of the cleaning (proof of Lemma 14.23)

Away from the final digon, when the merged face `L` of the stripped state after the move reads the legs of the merged
reading before the normal forms, and its value `G` there is the content of `W` through the pipeline at every labelling
valid on that reading, the legs after the cleaning are those left by the closings of the removed crossings of the hub,
and the value after the cleaning is the content of the closings at every labelling valid on them
(`SlAt.merged_value_core`): the cleaning sums over the ghost strips, which are the sides of the removed crossings with
their cups, the closings sum over the same sides against the same cups (`slStubVal_value`, `close_transfer`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

/-- **The names of the closed sides are legs of the reading**, when the closings fit it. -/
theorem closeNames_mem_of_closeOK (ws : WordProgram) (nm : Naming) (ltr : ℕ → Letter) :
    ∀ (l : List (ℕ × ℕ × Bool)) (its : List RItem), CloseOK ws nm ltr l its →
      ∀ m ∈ closeNames ws nm l, m ∈ readingLegs ws nm its
  | [], _, _, m, hm => by simp [closeNames] at hm
  | x :: rest, its, ⟨P, S, hL, _, hL', _, hrest⟩, m, hm => by
    rw [hL]
    simp only [closeNames, List.mem_append] at hm
    rcases hm with hm | hm
    · have := closeNames_mem_of_closeOK ws nm ltr rest _ hrest m hm
      rw [hL'] at this
      simp only [List.mem_append] at this ⊢
      tauto
    · simp only [List.mem_append] at hm ⊢
      tauto

namespace SlAt

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {d : ℕ} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {ds : List D} {c y : D} {k : SLCase D}

/-- **The value of the merged face after the shaded doubled leaf, from a face form of the cleaning** (proof of Lemma
14.23): when the face `L₀` of the stripped state reads the legs of the merged reading before the normal forms, the
ghost strips of the cleaning on it are the sides of the removed crossings of the hub with their cups, and its value
`G` before the cleaning is the content of `W` through the pipeline at every labelling valid on that reading, the legs
after the cleaning are those left by the closings, and the value `V'` after the cleaning is the content of the
closings at every labelling valid on them. -/
theorem merged_value_core (laws : KitLaws Kt letters decs) (hcp : ClosedPlane Kt letters decs PM)
    (hK : K.DetachedLocal) (PL : PassLaws Kt letters) (ops : KitFormOps K Kt letters (kbank K) (kgen K))
    (M : MapClosure K.A.dim letters (kgen K)) (hbl : ∀ σ b, kbank K σ b → (K.wire b).1 ∈ letters)
    {test : Bool × RTree × WordProgram → Option ℕ} {scale : ℕ → ℕ}
    (hBF : DetachedBoxForm K Kt letters decs test scale)
    (h : SlAt Kt K letters decs PM r d nm e st ds c y k) (hf : r.graph.slFinal d = false) {N : ℕ}
    (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N)
    (hU : UInv Kt letters decs PM (k.next Kt).strip)
    {L₀ : List k.Dart} {G V' : (ℕ → ℕ) → ℂ} (hFF : FaceFormV Kt (k.next Kt).strip (k.final Kt) L₀ G V')
    (ltr : ℕ → Letter) (hrg : (k.next Kt).strip.frame.ldim Kt = fun m => K.A.dim (ltr m).1)
    (hok : CloseOK (r.slProgram d) (slNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) ltr (r.slStubsH d)
      (r.slReading₀ d))
    (hblk : ∀ i (hi : i < (r.slStubsH d).length),
      CloseBlock (r.slStubsH d)[i] (((r.slStubsH d).take i).map Prod.fst) (r.slReading₀ d))
    (hmem : itemLegs ((k.next Kt).strip.deco.reading L₀) =
      readingLegs (r.slProgram d) (slNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) (r.slReading₀ d))
    (hnd₀ : (readingLegs (r.slProgram d) (slNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)
      (r.slReading₀ d)).Nodup)
    (hdims : (rfVal K (r.slRf₄ ops scale d N)).tgt.map (fun a => K.A.dim a.1) =
      legDims K.A.dim ltr (readingLegs (r.slProgram d) (slNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)
        (r.slReading₀ d)))
    (hghost : ∀ ps : List (List ℕ × List ℕ), (∀ p ∈ ps, (k.next Kt).strip.HasStrip p) → (pairSides ps).Nodup →
      (∀ n ∈ pairSides ps, n ∈ itemLegs ((k.next Kt).strip.deco.reading L₀) ∧ n ∉ (k.final Kt).legs) →
      (k.final Kt).deco.reading L₀ = ((k.next Kt).strip.deco.reading L₀).filter (ghostKeep (pairSides ps)) →
      (∀ n ∈ closeNames (r.slProgram d) (slNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) (r.slStubsH d),
        n ∈ itemLegs ((k.next Kt).strip.deco.reading L₀)) →
      (closeNames (r.slProgram d) (slNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) (r.slStubsH d)).Perm
          (pairSides ps) ∧
        (atomsOf (closePairs (r.slProgram d) (slNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)
          (r.slStubsH d))).Perm (atomsOf ps))
    (hF : ∀ ℓ' : ℕ → ℕ, (∀ n ∈ readingLegs (r.slProgram d) (slNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)
        (r.slReading₀ d), ℓ' n < K.A.dim (ltr n).1) →
      (rfVal K (r.slRf₄ ops scale d N)).f ((readingLegs (r.slProgram d)
        (slNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) (r.slReading₀ d)).map ℓ') [] = G ℓ') :
    itemLegs ((k.final Kt).deco.reading L₀) = (itemLegs ((k.next Kt).strip.deco.reading L₀)).filter (fun n =>
        decide (n ∉ closeNames (r.slProgram d) (slNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)
          (r.slStubsH d))) ∧
      readingLegs (r.slProgram d) (slNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) (r.slCl ops scale d N).2.2 =
        (readingLegs (r.slProgram d) (slNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) (r.slReading₀ d)).filter
          (fun n => decide (n ∉ closeNames (r.slProgram d) (slNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)
            (r.slStubsH d))) ∧
      ∀ ℓ : ℕ → ℕ, (∀ n ∈ readingLegs (r.slProgram d) (slNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)
          (r.slCl ops scale d N).2.2, ℓ n < K.A.dim (ltr n).1) →
        V' ℓ = (nodeValue K (r.slCl ops scale d N).1 (r.slCl ops scale d N).2.1.node).f
          ((readingLegs (r.slProgram d) (slNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)
            (r.slCl ops scale d N).2.2).map ℓ) [] := by
  set nm' := slNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy with hnm'
  set ws := r.slProgram d with hws
  set CN := closeNames ws nm' (r.slStubsH d) with hCN
  obtain ⟨ps, hps, hpnd, hside, hrd, hval⟩ := hFF
  obtain ⟨hclv, hclr, -⟩ := h.cl_value laws hK PL ops M hbl hBF hf hN hcp
  have hcvM := closeNames_mem_of_closeOK ws nm' ltr _ _ hok
  obtain ⟨hsides, hatoms⟩ := hghost ps hps hpnd hside hrd (fun n hn => by rw [hmem]; exact hcvM n hn)
  have hfin : itemLegs ((k.final Kt).deco.reading L₀) =
      (itemLegs ((k.next Kt).strip.deco.reading L₀)).filter (fun n => decide (n ∉ CN)) := by
    rw [hrd, itemLegs_filter_ghostKeep]
    exact List.filter_congr fun n _ => by
      have := hsides.mem_iff (a := n)
      by_cases h' : n ∈ pairSides ps
      · simp only [h', decide_true, Bool.not_true]; rw [eq_comm, decide_eq_false_iff_not, not_not]; exact this.mpr h'
      · simp only [h', decide_false, Bool.not_false]; rw [eq_comm, decide_eq_true_eq]; exact fun h'' => h' (this.mp h'')
  have hclL : readingLegs ws nm' (r.slCl ops scale d N).2.2 =
      (readingLegs ws nm' (r.slReading₀ d)).filter (fun n => decide (n ∉ CN)) := by
    rw [hclr]; exact filter_legs_of_blocks ws nm' _ _ hblk hnd₀ _ (fun _ hit => hit)
  refine ⟨hfin, hclL, fun ℓ hℓ => ?_⟩
  rw [hval ℓ, hclv, hclr, slStubVal_value K.A.dim ws nm' ltr r.slItemFlag (Record.slItemFlag_node r) _ _ _ hnd₀
    hdims hok ℓ, hrg]
  refine (close_transfer _ ws nm' _ hsides (hsides.nodup_iff.mpr hpnd) hatoms
    (fun p hp' => hasStrip_lengths hU (hps p hp')) _ _ ℓ fun ℓ' hvis => hF ℓ' fun n hn => ?_).symm
  by_cases hn' : n ∈ pairSides ps
  · exact hvis.1 n hn'
  · rw [hvis.2 n hn']
    refine hℓ n ?_
    rw [hclL, List.mem_filter]
    exact ⟨hn, by simpa [← hsides.mem_iff] using hn'⟩

end SlAt

end SymPlGH.Paper.Section14Record
