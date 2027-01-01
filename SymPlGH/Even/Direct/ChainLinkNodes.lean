module

public import SymPlGH.Even.Direct.Degree.DegreeTwo

/-!
# The strips of a chain

Lemma 14.7 and Theorem 14.10 (clearing a stem puts a strip on each link of the
chain). The strips of a chain (`linkNodes`) are the strips on the two `Y` ribbons of its links between legs of the
chain (`mem_linkNodes`), and every link carries one (`linkNodes_of_link`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.ReplayTable

/-- **The strips of a chain**: every strip reads the two `Y` ribbons of a link, between two legs of the chain. -/
theorem mem_linkNodes (label : ℕ) : ∀ (prev : ℕ) (links : List StripLink), ∀ v ∈ linkNodes label prev links,
    ∃ l ∈ links, ∃ legIn legOut, legIn ∈ linkLegs prev links ∧ legOut ∈ linkLegs prev links ∧
      v = stripNode label legIn l.1 l.2.1 legOut
  | _, [], _, hv => absurd hv List.not_mem_nil
  | prev, (y₁, y₂, next, fr) :: rest, v, hv => by
      have hp : prev ∈ linkLegs prev ((y₁, y₂, next, fr) :: rest) := List.mem_cons_self
      have hnx : next ∈ linkLegs prev ((y₁, y₂, next, fr) :: rest) :=
        List.mem_cons_of_mem _ (head_mem_linkLegs next rest)
      simp only [linkNodes, List.mem_cons] at hv
      rcases hv with rfl | hv
      · cases fr
        · exact ⟨(y₁, y₂, next, false), List.mem_cons_self, next, prev, hnx, hp, by simp⟩
        · exact ⟨(y₁, y₂, next, true), List.mem_cons_self, prev, next, hp, hnx, by simp⟩
      · obtain ⟨l, hl, a, b, ha, hb, rfl⟩ := mem_linkNodes label next rest v hv
        exact ⟨l, List.mem_cons_of_mem _ hl, a, b, List.mem_cons_of_mem _ ha, List.mem_cons_of_mem _ hb, rfl⟩

/-- **The strip of every link is a strip of the chain**, reading the two `Y` ribbons of the link. -/
theorem linkNodes_of_link (label : ℕ) : ∀ (prev : ℕ) (links : List StripLink), ∀ l ∈ links,
    ∃ legIn legOut, stripNode label legIn l.1 l.2.1 legOut ∈ linkNodes label prev links
  | _, [], _, hl => absurd hl List.not_mem_nil
  | prev, (y₁, y₂, next, fr) :: rest, l, hl => by
      rcases List.mem_cons.mp hl with rfl | hl
      · cases fr
        · exact ⟨next, prev, by simp [linkNodes]⟩
        · exact ⟨prev, next, by simp [linkNodes]⟩
      · obtain ⟨a, b, h⟩ := linkNodes_of_link label next rest l hl
        exact ⟨a, b, by simp only [linkNodes]; exact List.mem_cons_of_mem _ h⟩

end SymPlGH.Record.Direct
