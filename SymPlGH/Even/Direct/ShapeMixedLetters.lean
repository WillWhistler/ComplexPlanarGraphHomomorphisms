module

public import SymPlGH.Even.Direct.Degree.DegreeTwoWritten
public import SymPlGH.Even.Direct.Leaf.LeafMatrix

/-!
# The letters of the ribbons of a state

See Section 14. In a state that writes a coloured live map without detached
material and without host passage nodes, every ribbon carries old letters only or is a one-letter ribbon of a physical letter
(`Shape.mixedLetters`): the old nodes touch ribbons of old letters; a corner touches its leg (the strand letter of its
shore) and two host ribbons (the host letter); a COPY node touches the roots of the stems (strand letters); a strip
touches two legs of its chain (strand letters) and two `Y` ribbons (old words); a fringe leaf touches its input (an
old word), its legs and `Y` ribbons, and host ribbons. So a history that replays the ribbons of old letters
accounts for every ribbon that is not a one-letter physical ribbon.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- The host ribbon read by a fringe leaf on a host path is the start of the path or the host ribbon written by a
fringe leaf of the path. -/
theorem hostPath_hostIn_out : ∀ (fs : List FringeLeaf) (a c : ℕ), HostPath a fs c →
    ∀ f ∈ fs, f.hostIn = a ∨ ∃ g ∈ fs, f.hostIn = g.hostOut
  | [], _, _, _, _, hf => absurd hf List.not_mem_nil
  | f :: fs, a, c, path, f', hf' => by
      obtain ⟨hin,path'⟩ := path
      rcases List.mem_cons.mp hf' with rfl | hf'
      · exact Or.inl hin
      · rcases hostPath_hostIn_out fs f.hostOut c path' f' hf' with h | ⟨g,hg,h⟩
        · exact Or.inr ⟨f,List.mem_cons_self,h⟩
        · exact Or.inr ⟨g,List.mem_cons_of_mem _ hg,h⟩

variable {K : Type} [Field K] [StarRing K]

end SymPlGH.Record.Direct
