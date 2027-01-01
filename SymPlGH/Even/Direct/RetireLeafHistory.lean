module

public import SymPlGH.Even.Direct.RetireKeeps
public import SymPlGH.Even.Direct.Leaf.LeafWriters

/-!
# The history of the leaves through the retirement

Lemmas 14.22, 14.23 and 14.34. Deleting a bare COPY node changes
no ribbon and no word, so it keeps the history of the leaves (`ReplayTable.deleteBare_leafHistory`); so does the
retirement of a root tree (`ReplayTable.retireState_leafHistory`), and with them the whole retirement of a state with
its detached roots (`ReplayTable.retireAll_leafHistory`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **Deleting a bare COPY node keeps the history of the leaves** (Lemma 14.22: a bare zero-leg root). -/
theorem ReplayTable.deleteBare_leafHistory {oldLetters : List ℕ} (s : MacroState) (h : s.LeafHistory oldLetters) :
    (T.deleteBareState s).LeafHistory oldLetters :=
  h.withSubdrawing _ ⟨[], (List.append_nil _).symm⟩ fun _ he _ => ⟨he, rfl⟩

variable {T} [DecidableEq K]

/-- **The retirement keeps the history of the leaves** (for Lemma 14.13): every step deletes a bare COPY
node or retires a root tree of a written state. -/
theorem ReplayTable.retireAll_leafHistory {X : T.FoldedExtraction} (ι : K →+* ℂ) (hι : ∀ a, ι (star a) = star (ι a))
    (I : ∀ b, T.IslandCompletion X b) (cand : ∀ b, T.IslandCandidates X b (I b)) (cubes : T.OldWordCubes)
    (apart : ∀ l ∈ T.decoders true, l ∉ T.decoders false) {entrance : MacroState} {M : LiveMap} (col : M.Coloured)
    {s : MacroState} (h : StateWithDetached T entrance M s) (hL : s.LeafHistory T.oldLetters) :
    (T.retireAll X I s).LeafHistory T.oldLetters := by
  obtain ⟨hostIn,legs,detached,physical,old,shape⟩ := h
  refine ReplayTable.retireRun_induction ι hι I cand cubes apart col
    (fun a b => a.LeafHistory T.oldLetters → b.LeafHistory T.oldLetters) (fun _ h => h)
    (fun _ _ _ h₁ h₂ h => h₂ (h₁ h)) (fun s _ _ _ _ _ h => T.deleteBare_leafHistory s h)
    (fun s _ _ _ t ω ℓ shape' _ _ _ _ _ h =>
      retireState_leafHistory T T.islandLabel s shape'.wellFormed t _ _ ω ℓ h)
    s.1.2.2.length detached s physical old shape.detached_length_le shape hL

end SymPlGH.Record.Direct
