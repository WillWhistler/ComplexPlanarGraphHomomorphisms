module

public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76OneUnaryFoldRotation

/-!
# Last and previous occurrences of a repeated unary attachment site

These list decompositions supply exactly the absence hypotheses used by
the four numeric marker-fold successor lemmas. They also identify the
maximal matching site index seen in each expanded left-row block.
-/

@[expose] public section

namespace SymPlGH.Bridge

/-- Every present site has a final occurrence, with no copy in the
remaining suffix. -/
theorem caiFuSite_exists_lastOccurrence
    {edgeCount : ℕ} (sites : List (Fin edgeCount))
    (edge : Fin edgeCount) (hmem : edge ∈ sites) :
    ∃ earlier later : List (Fin edgeCount),
      sites = earlier ++ edge :: later ∧ edge ∉ later := by
  induction sites with
  | nil => simp at hmem
  | cons head tail ih =>
      by_cases htail : edge ∈ tail
      · obtain ⟨earlier, later, hsplit, habsent⟩ :=
          ih htail
        refine ⟨head :: earlier, later, ?_, habsent⟩
        simp [hsplit]
      · have hhead : head = edge := by
          simp only [List.mem_cons, htail, or_false] at hmem
          exact hmem.symm
        refine ⟨[], tail, ?_, htail⟩
        simp [hhead]

/-- The final occurrence is selected at the prefix length. -/
theorem caiFuSite_lastOccurrence_index
    {edgeCount : ℕ}
    (earlier later : List (Fin edgeCount))
    (edge : Fin edgeCount) :
    (earlier ++ edge :: later)[earlier.length]? = some edge := by
  simp

/-- No matching site appears after a final occurrence. -/
theorem caiFuSite_lastOccurrence_maximal
    {edgeCount : ℕ}
    (earlier later : List (Fin edgeCount))
    (edge : Fin edgeCount) (hlater : edge ∉ later)
    (index : ℕ)
    (hgreater : earlier.length < index)
    (hbound : index < (earlier ++ edge :: later).length) :
    (earlier ++ edge :: later)[index] ≠ edge := by
  have htail : index - (earlier.length + 1) < later.length := by
    simp only [List.length_append, List.length_cons] at hbound
    omega
  have hreadOpt :
      (earlier ++ edge :: later)[index]? =
        later[index - (earlier.length + 1)]? := by
    have hskip : earlier.length + 1 ≤ index := by omega
    rw [List.getElem?_append_right (by omega)]
    have hoffset : index - earlier.length =
        (index - (earlier.length + 1)) + 1 := by omega
    rw [hoffset]
    simp only [List.getElem?_cons_succ]
  have hread :
      (earlier ++ edge :: later)[index] =
        later[index - (earlier.length + 1)] := by
    simpa only [List.getElem?_eq_getElem hbound,
      List.getElem?_eq_getElem htail, Option.some.injEq]
      using hreadOpt
  rw [hread]
  intro heq
  exact hlater (heq ▸ List.getElem_mem htail)

/-- Absence in a whole request list rules out every indexed match. -/
theorem caiFuSite_absent_at_index
    {edgeCount : ℕ} (sites : List (Fin edgeCount))
    (edge : Fin edgeCount) (habsent : edge ∉ sites)
    (index : Fin sites.length) :
    sites[index.val] ≠ edge := by
  intro heq
  exact habsent (heq ▸ List.getElem_mem index.isLt)

/-- If the selected occurrence is the first, there is no matching
index before its prefix boundary in the full request list. -/
theorem caiFuSite_first_minimal
    {edgeCount : ℕ}
    (earlier later : List (Fin edgeCount))
    (edge : Fin edgeCount) (hfirst : edge ∉ earlier)
    (index : Fin (earlier ++ edge :: later).length)
    (hsmaller : index.val < earlier.length) :
    (earlier ++ edge :: later)[index.val] ≠ edge := by
  have hread : (earlier ++ edge :: later)[index.val] =
      earlier[index.val] := by
    have hopt : (earlier ++ edge :: later)[index.val]? =
        earlier[index.val]? :=
      List.getElem?_append_left hsmaller
    simpa only [List.getElem?_eq_getElem index.isLt,
      List.getElem?_eq_getElem hsmaller, Option.some.injEq]
      using hopt
  rw [hread]
  intro heq
  exact hfirst (heq ▸ List.getElem_mem hsmaller)

/-- If `between` has no matching site, the final earlier occurrence
and the selected new leaf are adjacent among matching indices. -/
theorem caiFuSite_previous_gap
    {edgeCount : ℕ}
    (before between later : List (Fin edgeCount))
    (edge : Fin edgeCount) (hbetween : edge ∉ between)
    (index : Fin
      (((before ++ edge :: between) ++ edge :: later).length))
    (hprevious : before.length < index.val)
    (hcurrent : index.val <
      (before ++ edge :: between).length) :
    ((before ++ edge :: between) ++ edge :: later)[index.val] ≠
      edge := by
  have hread :
      ((before ++ edge :: between) ++ edge :: later)[index.val] =
        (before ++ edge :: between)[index.val] := by
    have hopt :
        ((before ++ edge :: between) ++ edge :: later)[index.val]? =
          (before ++ edge :: between)[index.val]? :=
      List.getElem?_append_left hcurrent
    simpa only [List.getElem?_eq_getElem index.isLt,
      List.getElem?_eq_getElem hcurrent, Option.some.injEq]
      using hopt
  rw [hread]
  exact caiFuSite_lastOccurrence_maximal
    before between edge hbetween index.val hprevious hcurrent

/-- A site is either absent or has a final occurrence. This is the
case split for an old left dart in the numeric fold. -/
theorem caiFuSite_old_absent_or_last
    {edgeCount : ℕ} (sites : List (Fin edgeCount))
    (edge : Fin edgeCount) :
    edge ∉ sites ∨
      ∃ earlier later : List (Fin edgeCount),
        sites = earlier ++ edge :: later ∧ edge ∉ later := by
  by_cases hmem : edge ∈ sites
  · exact Or.inr (caiFuSite_exists_lastOccurrence
      sites edge hmem)
  · exact Or.inl hmem

/-- Every indexed site splits the request list into the prefix,
selected request, and suffix, with an exact index equal to the prefix
length. -/
theorem caiFuSite_split_at_index
    {edgeCount : ℕ} (sites : List (Fin edgeCount))
    (index : Fin sites.length) :
    ∃ earlier later : List (Fin edgeCount),
      sites = earlier ++ sites[index.val] :: later ∧
      earlier.length = index.val := by
  refine ⟨sites.take index.val,
    sites.drop (index.val + 1), ?_, by simp⟩
  calc
    sites = sites.take index.val ++ sites.drop index.val :=
      (List.take_append_drop index.val sites).symm
    _ = sites.take index.val ++
          sites[index.val] :: sites.drop (index.val + 1) := by
      rw [List.drop_eq_getElem_cons index.isLt]

/-- A new leaf is either the first at its site, or there is a last
earlier leaf at the same site. The returned list equations match the
numeric fold's first and previous-leaf lemmas verbatim. -/
theorem caiFuSite_new_first_or_previous
    {edgeCount : ℕ} (sites : List (Fin edgeCount))
    (index : Fin sites.length) :
    (∃ earlier later : List (Fin edgeCount),
      sites = earlier ++ sites[index.val] :: later ∧
      earlier.length = index.val ∧
      sites[index.val] ∉ earlier) ∨
    (∃ before between later : List (Fin edgeCount),
      sites = ((before ++ sites[index.val] :: between) ++
        sites[index.val] :: later) ∧
      (before ++ sites[index.val] :: between).length =
        index.val ∧
      sites[index.val] ∉ between) := by
  obtain ⟨earlier, later, hsplit, hlength⟩ :=
    caiFuSite_split_at_index sites index
  by_cases hfirst : sites[index.val] ∈ earlier
  · obtain ⟨before, between, hearlier, hbetween⟩ :=
      caiFuSite_exists_lastOccurrence earlier
        sites[index.val] hfirst
    refine Or.inr ⟨before, between, later, ?_, ?_, hbetween⟩
    · rw [hearlier] at hsplit
      exact hsplit
    · rw [← hearlier]
      exact hlength
  · exact Or.inl ⟨earlier, later, hsplit, hlength,
      hfirst⟩

end SymPlGH.Bridge
