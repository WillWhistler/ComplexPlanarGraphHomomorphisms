module

public import SymPlGH.Paper.Section14PlusCapForm
public import SymPlGH.Paper.Section14PlusCapPruned

/-! Cap contraction and the complete pruned-front statement at the constructed record. -/

@[expose] public section

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Section14Composite
open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {W A : Type} (K : Kinds W A)

/-- Moving the terminal cap left of the remaining holes of the body changes the
initial leg of the arrangement to the cap tensored with the remaining identity. -/
theorem cappedLocalDisc_equiv (p : List W) (t : Term W A) (a : W) (w : List W) (r : Body W A) (pp : A)
    (hp : K.src pp = [a, K.dual a]) (hr : Body.Valid K r) :
    Term.Equiv K ((cappedLocalDisc K p t a w r pp).term K)
      (.comp t (.tensor (.tensor (.atom pp) (.ident w)) (r.term K))) := by
  rw [cappedLocalDisc_term]
  have et := (Body.term_typed K r hr).2.2
  let f : Term W A := .tensor (.atom pp) (.ident w)
  have ef : f.src K = a :: K.dual a :: w := by simp [f, Term.src, hp]
  refine .trans (.comp_assoc _ _ _) (.comp_right _ ?_)
  have hi : Term.Equiv K
      (.tensor (.ident []) (.tensor (.atom pp) (.ident (w ++ r.front K))))
      (.tensor f (.ident ((r.term K).tgt K))) := by
    rw [et]
    exact .trans (.unit_tensor _) (.trans (.tensor_right _ (.ident_append _ _)) (.symm (.tensor_assoc _ _ _)))
  refine .trans (.comp_right _ hi) (.trans (.interchange _ _ _ _ ?_ rfl) (.tensor ?_ (.comp_id _)))
  · exact ef.symm
  · rw [← ef]
    exact .id_comp _

/-- Characterization at the individual node with the induced validity and path conditions. -/
theorem cappedLocalDisc_at {Q : W → Prop} [DecidablePred Q] {Δ : Disc W A}
    (hs : Δ.SafePairs K Q) (hv : Δ.Valid K) (hm : readCapLeaf Q Δ = true) :
    ∃ p t a w r pp, ¬ Q a ∧ Δ = cappedLocalDisc K p t a w r pp ∧
      r.Valid K ∧ r.SafePairs K Q ∧ K.src pp = [a, K.dual a] ∧ K.tgt pp = [] ∧
      Term.Equiv K (Δ.term K) (.comp t (.tensor (.tensor (.atom pp) (.ident w)) (r.term K))) ∧
      discPrunedFamily (readCapLeaf Q) Δ = (Δ, []) ::
        (bodyPrunedFamily (readCapLeaf Q) r).map fun e =>
          (e.1, Step.compL :: Step.compR :: Step.tens_r :: e.2) := by
  obtain ⟨d, L, Y, R, pp, rfl, _⟩ := shape_of_readCapLeaf K Q hs hm
  obtain ⟨p, t, a, w, r, ha, he, hr, hs', hp, ht⟩ :=
    cappedLocalDisc_of_pair K Q hs hv fun hy => (readCapLeaf_pairing Q).mpr hy hm
  refine ⟨p, t, a, w, r, pp, ha, he, hr, hs', hp, ht, ?_, ?_⟩
  · rw [he]
    exact cappedLocalDisc_equiv K p t a w r pp hp hr
  · rw [he] at hm ⊢
    exact cappedLocalDisc_family K _ _ _ _ _ _ _ hm

variable {P : PlusData} (Cat : PlusCatalogue P) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  {kit : RecordKit} {r : Record} {i : ℕ} {Ω : Type} {Δ : Disc Letter (Piece P)}
  {stations : Disc Letter (Piece P) → List Step → List Ω}

/-- Every listed disc has only old letters in its front. This covers the residual
body of a marked pairing, at the actual node of the record. -/
theorem partsAt_plusDiscList_old (hw : Cat.WiresOld) (ht : r.WellTyped kit)
    (hi : i < r.exprs.length) (hΔ : (Record.partsAt Cat leg kit r i).disc = some Δ)
    (hv : Δ.Valid (plusKinds Cat r.program))
    (hf : ∀ a ∈ Δ.front (plusKinds Cat r.program), a.1 ∈ Cat.oldNames)
    {e : Disc Letter (Piece P) × List Step × Ω}
    (he : e ∈ plusDiscList Δ (readCapLeaf (fun a : Letter => a.1 ∈ Cat.oldNames)) stations) :
    (∀ a ∈ e.1.front (plusKinds Cat r.program), a.1 ∈ Cat.oldNames) ∧
    e.1.Valid (plusKinds Cat r.program) ∧
    e.1.SafePairs (plusKinds Cat r.program) (fun a => a.1 ∈ Cat.oldNames) := by
  have hs := (Section14Composite.Record.partsAt_safePairs Cat leg hw ht i hi).1 Δ hΔ
  obtain ⟨δ, p, ω⟩ := e
  have hm := mem_family_of_mem_plusDiscList he
  exact ⟨front_of_mem_readCapPlus _ _ (fun _ h => h) hv hs hf he,
    (Disc.family_sub _ _ hv _ hm).2, safePairs_of_mem_family _ _ _ hs _ hm⟩

end SymPlGH.Paper.Section14Record
