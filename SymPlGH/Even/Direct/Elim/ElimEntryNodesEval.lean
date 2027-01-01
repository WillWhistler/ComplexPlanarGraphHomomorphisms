module

public import SymPlGH.Even.Direct.Elim.ElimEntryNodes

/-!
# Entries read at runs of equal value

Lemma 14.37, on the nodes of the elimination of Lemmas 14.34 and 14.37.

Whether an entry is read at a run depends on the members of the runs only through their values at the leaves of the
occurrences and the frames (`entryAtRun_congr_ports`). So the entries of the reads of a node, written over members of
the runs of the same value as those of the node, are read at its runs, and a node whose carried positions are written
so has its entries at their sorts (`entSortsL_owner_of_eval`, `entSortsL_coupon_of_eval`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

section Eval

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {st : ℕ × ℕ → H × Fin R₀.letters} {tw : ℕ → H} {P : DecoProgram} {segs : ℕ → List (ℕ × Bool)} {addr : ℕ → ℕ}

/-- **An entry read at a run of a state is read at the run of a state of the same expression whose runs have the same
lengths and values.** -/
theorem entryAtRun_congr_ports {ν : ℕ → H} {ρ : H} {row : List (ℕ × Bool)} {x x' : NodeW R₀}
    (h1 : x'.1 = x.1) (hlen : ∀ k, (x'.2.1.getD k []).length = (x.2.1.getD k []).length)
    (heval : ∀ k i, RunIdx row x k i → ((x'.2.1.getD k []).getD i .one).eval (leafTwAt T X ws x.1 ρ) ν =
      ((x.2.1.getD k []).getD i .one).eval (leafTwAt T X ws x.1 ρ) ν)
    {e : AccTerm × (ℕ × ℕ × Bool) × ℕ} (he : EntryAtRun T X ws P segs addr ν ρ (row, x') e) :
    EntryAtRun T X ws P segs addr ν ρ (row, x) e := by
  obtain ⟨k, i, ⟨hk, hi⟩, hm, hs, hl⟩ := he
  have hidx : RunIdx row x k i := ⟨hk, by rw [← hlen]; exact hi⟩
  refine ⟨k, i, hidx, ?_, hs, ?_⟩
  · have hm' := hm
    simp only [h1] at hm'
    rw [hm', heval k i hidx]
  · simpa only [h1] using hl

variable (hsortR : ∀ (l₁ l₂ : H) (a b : Fin R₀.letters) (v : H), RT.letterSort (T.lo l₁ a) = RT.letterSort (T.lo l₂ b) →
    RT.letterSort (T.lo (l₁ * v) a) = RT.letterSort (T.lo (l₂ * v) b))
  (hone : ∀ (j : ℕ) (b : Bool) (u : H) (t' : DecoLetter), decoWordAt P j b = [t'] →
    TypesPort T X.letterOf st tw P (j, b) u →
      RT.letterSort (T.lo ((st t'.2.1).1 * u⁻¹) (st t'.2.1).2) = RT.letterSort (T.lo 1 (X.letterOf t'.1)))

include hsortR hone in
/-- **An owner node has its entries at their sorts** (as `entSortsL_owner`), its reads written over members `mss`
whose runs, read through `f`, have the lengths and the values of the runs of the node. -/
theorem entSortsL_owner_of_eval (segsAt : ℕ → List (ℕ × Bool × Bool × ℕ))
    (hseg : ∀ q, segsLetters X.letterOf P (portSegsW segs q) = portWordLetters X ws addr q)
    (hsegs : ∀ q, portSegsW segs q = segPairs (portSegsAt segsAt addr q))
    (letter : ℕ × Bool → Fin R₀.letters) (endOf : ℕ → Bool) (e0 : ℕ) (empty : ws.word e0 = [])
    {row : List (ℕ × Bool)} (hnd : row.Nodup) {mss : List (List AccTerm)}
    (hlens : List.Forall₂ (fun q ms => ms.length = (portSegsAt segsAt addr q).length) row mss)
    (pieces : List (StrandStart × (ℕ × ℕ × ℕ)))
    (hcut : ∀ st ∈ pieces, readPort endOf st ∈ row → ReadCut X ws addr letter endOf st)
    (c₀ : CExpr R₀.signature) (E : List (AccTerm × (ℕ × ℕ × Bool) × ℕ)) (f : AccTerm → AccTerm)
    {ν ν' : ℕ → H} {ρ : H} {x : NodeW R₀}
    (hx1 : x.1 = withReads letter endOf e0 addr row pieces c₀)
    (hlenE : ∀ k, ((mss.map (List.map f)).getD k []).length = (x.2.1.getD k []).length)
    (hevE : ∀ k i, RunIdx row x k i → (((mss.map (List.map f)).getD k []).getD i .one).eval (leafTwAt T X ws x.1 ρ) ν =
      ((x.2.1.getD k []).getD i .one).eval (leafTwAt T X ws x.1 ρ) ν)
    (hx4 : x.2.2.2 = (E ++ readsCarried P (portSegsAt segsAt addr) ws letter endOf e0 addr row mss pieces c₀).map
      fun e => (f e.1, e.2))
    (hf : ∀ m, (f m).eval (leafTwAt T X ws x.1 ρ) ν = m.eval (leafTwAt T X ws x.1 ρ) ν')
    (hE : ∀ e ∈ E, EntSortAt T X ws st P ν' x.1 ρ e)
    (hT : PortsTypedL T X ws st tw P segs addr ν ρ (row, x))
    (hv : ∀ e ∈ x.2.2.2, e.2.2 < nVars x.1 ∧ e.1.VarsBelow (nVars x.1)) :
    EntSortsL T X ws st P ν ρ (row, x) := by
  refine ⟨hv, fun e he => ?_⟩
  change e ∈ x.2.2.2 at he
  rw [hx4, List.mem_map] at he
  obtain ⟨e₀, he₀, rfl⟩ := he
  rcases List.mem_append.mp he₀ with h | h
  · exact entSortAt_congr_eval (e' := e₀) rfl (hf e₀.1) (hE e₀ h)
  · refine entSortAt_of_atRun hsortR hone hT (entryAtRun_congr_ports (x := x) (x' := (x.1, mss.map (List.map f), x.2.2))
      rfl hlenE hevE ?_)
    exact entryAtRun_reads segsAt hseg hsegs letter endOf e0 empty hnd hlens f ν ρ pieces c₀ hcut
      (x.1, mss.map (List.map f), x.2.2) hx1 rfl e₀ h

include hsortR hone in
/-- **A coupon node has its entries at their sorts** (as `entSortsL_coupon`), its output layer and its reads written
over members `mss` whose runs, read through `f`, have the lengths and the values of the runs of the node. -/
theorem entSortsL_coupon_of_eval (segsAt : ℕ → List (ℕ × Bool × Bool × ℕ))
    (hseg : ∀ q, segsLetters X.letterOf P (portSegsW segs q) = portWordLetters X ws addr q)
    (hsegs : ∀ q, portSegsW segs q = segPairs (portSegsAt segsAt addr q))
    (letter : ℕ × Bool → Fin R₀.letters) (endOf : ℕ → Bool) (e0 : ℕ) (empty : ws.word e0 = [])
    {row : List (ℕ × Bool)} (hnd : row.Nodup) {mss : List (List AccTerm)}
    (hlens : List.Forall₂ (fun q ms => ms.length = (portSegsAt segsAt addr q).length) row mss)
    (pieces : List (StrandStart × (ℕ × ℕ × ℕ)))
    (hcut : ∀ st ∈ pieces, readPort endOf st ∈ row → ReadCut X ws addr letter endOf st)
    (k₀ : Fin R₀.signature.coupons) (hin : R₀.signature.input k₀ = [])
    (hout : R₀.signature.output k₀ = rowWordLetters X ws addr row) (f : AccTerm → AccTerm)
    {ν : ℕ → H} {ρ : H} {x : NodeW R₀}
    (hx1 : x.1 = withReads letter endOf e0 addr row pieces (occExpr k₀))
    (hlenE : ∀ k, ((mss.map (List.map f)).getD k []).length = (x.2.1.getD k []).length)
    (hevE : ∀ k i, RunIdx row x k i → (((mss.map (List.map f)).getD k []).getD i .one).eval (leafTwAt T X ws x.1 ρ) ν =
      ((x.2.1.getD k []).getD i .one).eval (leafTwAt T X ws x.1 ρ) ν)
    (hx4 : x.2.2.2 = (carriedAt P 1 (row.flatMap (portSegsAt segsAt addr)) mss.flatten ++
      readsCarried P (portSegsAt segsAt addr) ws letter endOf e0 addr row mss pieces (occExpr k₀)).map
        fun e => (f e.1, e.2))
    (hT : PortsTypedL T X ws st tw P segs addr ν ρ (row, x))
    (hv : ∀ e ∈ x.2.2.2, e.2.2 < nVars x.1 ∧ e.1.VarsBelow (nVars x.1)) :
    EntSortsL T X ws st P ν ρ (row, x) := by
  refine ⟨hv, fun e he => ?_⟩
  change e ∈ x.2.2.2 at he
  rw [hx4, List.mem_map] at he
  obtain ⟨e₀, he₀, rfl⟩ := he
  refine entSortAt_of_atRun hsortR hone hT (entryAtRun_congr_ports (x := x) (x' := (x.1, mss.map (List.map f), x.2.2))
    rfl hlenE hevE ?_)
  rcases List.mem_append.mp he₀ with h | h
  · exact entryAtRun_coupon segsAt hseg hsegs letter endOf e0 pieces k₀ hin hout hlens f
      (x := (x.1, mss.map (List.map f), x.2.2)) hx1 rfl ν ρ e₀ h
  · exact entryAtRun_reads segsAt hseg hsegs letter endOf e0 empty hnd hlens f ν ρ pieces _ hcut
      (x.1, mss.map (List.map f), x.2.2) hx1 rfl e₀ h

end Eval

end SymPlGH.Record.Direct
