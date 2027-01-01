module

public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76OneUnaryLeafLeftIncidence

/-!
# Cyclic left-row successors for repeated fourth-root unary leaves

The physical left row places the leaves at each old edge in reverse
request order. This file identifies the immediate cyclic successor of
old edges and of individual leaves in that exact row.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.CSP

/-- The expanded prefix before one old row port. -/
def caiFuPowerPrefix
    (base : RawCode) (sites : List (Fin base.edgeCount))
    (row : Row base.edgeCount) (port : Fin row.ports.length) :
    List (Fin (base.edgeCount + sites.length)) :=
  (row.ports.take port.val).flatMap fun old =>
    caiFuCor76PowerOldEdge base sites.length old ::
      caiFuCor76PowerLeavesAt base sites old

/-- The expanded suffix after one old row port. -/
private def caiFuPowerSuffix
    (base : RawCode) (sites : List (Fin base.edgeCount))
    (row : Row base.edgeCount) (port : Fin row.ports.length) :
    List (Fin (base.edgeCount + sites.length)) :=
  (row.ports.drop (port.val + 1)).flatMap fun old =>
    caiFuCor76PowerOldEdge base sites.length old ::
      caiFuCor76PowerLeavesAt base sites old

/-- The expanded row splits at any original port into its preceding
blocks, that old edge and its leaves, and its following blocks. -/
private theorem caiFuPowerLeftRow_split
    (base : RawCode) (sites : List (Fin base.edgeCount))
    (row : Row base.edgeCount) (port : Fin row.ports.length) :
    (caiFuCor76PowerLeafLeftRow base sites row).ports =
      caiFuPowerPrefix base sites row port ++
      (caiFuCor76PowerOldEdge base sites.length
        (row.ports.get port) ::
        caiFuCor76PowerLeavesAt base sites (row.ports.get port)) ++
      caiFuPowerSuffix base sites row port := by
  have hsplit : row.ports =
      row.ports.take port.val ++
        row.ports.get port :: row.ports.drop (port.val + 1) := by
    calc
      row.ports = row.ports.take port.val ++
          row.ports.drop port.val :=
        (List.take_append_drop port.val row.ports).symm
      _ = row.ports.take port.val ++
          row.ports.get port ::
            row.ports.drop (port.val + 1) := by
        rw [List.drop_eq_getElem_cons port.isLt]
        rfl
  change row.ports.flatMap (fun old =>
      caiFuCor76PowerOldEdge base sites.length old ::
        caiFuCor76PowerLeavesAt base sites old) = _
  conv_lhs => rw [hsplit]
  simp only [List.flatMap_append, List.flatMap_cons]
  simp only [caiFuPowerPrefix, caiFuPowerSuffix,
    List.append_assoc]

/-- The last entry of a source port's expanded block is a valid port
of the full expanded row. -/
theorem caiFuPowerLeftRow_after_bound
    (base : RawCode) (sites : List (Fin base.edgeCount))
    (row : Row base.edgeCount) (port : Fin row.ports.length) :
    (caiFuPowerPrefix base sites row port).length +
      (caiFuCor76PowerLeavesAt base sites
        (row.ports.get port)).length <
      (caiFuCor76PowerLeafLeftRow base sites row).ports.length := by
  have hlen :
      (caiFuCor76PowerLeafLeftRow base sites row).ports.length =
        (caiFuPowerPrefix base sites row port).length + 1 +
        (caiFuCor76PowerLeavesAt base sites
          (row.ports.get port)).length +
        (caiFuPowerSuffix base sites row port).length := by
    rw [caiFuPowerLeftRow_split base sites row port]
    simp only [List.length_append, List.length_cons]
    omega
  omega

/-- Once the final leaf at an old edge is passed, the next port is
the next old edge in the original cyclic row, including wraparound. -/
theorem caiFuPowerLeftRow_next_after
    (base : RawCode) (sites : List (Fin base.edgeCount))
    (row : Row base.edgeCount) (port : Fin row.ports.length) :
    (caiFuCor76PowerLeafLeftRow base sites row).nextPort
        ⟨(caiFuPowerPrefix base sites row port).length +
          (caiFuCor76PowerLeavesAt base sites
            (row.ports.get port)).length,
          caiFuPowerLeftRow_after_bound base sites row port⟩ =
      caiFuCor76PowerOldEdge base sites.length
        (row.nextPort port) := by
  let pre := caiFuPowerPrefix base sites row port
  let leaves := caiFuCor76PowerLeavesAt base sites
    (row.ports.get port)
  let post := caiFuPowerSuffix base sites row port
  let expanded := caiFuCor76PowerLeafLeftRow base sites row
  have hsplit : expanded.ports =
      pre ++ (caiFuCor76PowerOldEdge base sites.length
        (row.ports.get port) :: leaves) ++ post :=
    caiFuPowerLeftRow_split base sites row port
  have hlen : expanded.ports.length =
      pre.length + 1 + leaves.length + post.length := by
    rw [hsplit]
    simp only [List.length_append, List.length_cons]
    omega
  by_cases hnext : port.val + 1 < row.ports.length
  · have hpost : post =
        caiFuCor76PowerOldEdge base sites.length
          (row.nextPort port) ::
          (caiFuCor76PowerLeavesAt base sites
            (row.nextPort port) ++
            ((row.ports.drop (port.val + 2)).flatMap fun old =>
              caiFuCor76PowerOldEdge base sites.length old ::
                caiFuCor76PowerLeavesAt base sites old)) := by
      have hnextPort : row.nextPort port =
          row.ports[port.val + 1] := by
        simp [Row.nextPort, Nat.mod_eq_of_lt hnext]
      have hdrop : row.ports.drop (port.val + 1) =
          row.ports[port.val + 1] ::
            row.ports.drop (port.val + 2) :=
        List.drop_eq_getElem_cons hnext
      change (row.ports.drop (port.val + 1)).flatMap
          (fun old =>
            caiFuCor76PowerOldEdge base sites.length old ::
              caiFuCor76PowerLeavesAt base sites old) = _
      rw [hdrop, hnextPort]
      rfl
    have hpostNonempty : 0 < post.length := by
      rw [hpost]
      simp
    have hread : expanded.ports[pre.length + 1 + leaves.length]? =
        some (caiFuCor76PowerOldEdge base sites.length
          (row.nextPort port)) := by
      rw [hsplit, List.getElem?_append_right (by
        simp only [List.length_append, List.length_cons]
        omega)]
      have hdiff : pre.length + 1 + leaves.length -
          (pre ++ caiFuCor76PowerOldEdge base sites.length
            (row.ports.get port) :: leaves).length = 0 := by
        simp only [List.length_append, List.length_cons]
        omega
      simp only [hdiff, hpost, List.getElem?_cons_zero]
    have hread' : expanded.ports[pre.length + 1 + leaves.length] =
        caiFuCor76PowerOldEdge base sites.length
          (row.nextPort port) := by
      have hlt : pre.length + 1 + leaves.length <
          expanded.ports.length := by omega
      simpa only [List.getElem?_eq_getElem hlt,
        Option.some.injEq] using hread
    have hmod : (pre.length + leaves.length + 1) %
        expanded.ports.length = pre.length + 1 + leaves.length := by
      rw [Nat.mod_eq_of_lt (show
        pre.length + leaves.length + 1 <
          expanded.ports.length by omega)]
      omega
    change expanded.ports[
      (pre.length + leaves.length + 1) % expanded.ports.length] = _
    simpa only [hmod] using hread'
  · have hlast : port.val + 1 = row.ports.length := by
      have hlt := port.isLt
      omega
    have hpost : post = [] := by
      simp [post, caiFuPowerSuffix,
        List.drop_eq_nil_of_le, hlast]
    have hsource : row.nextPort port =
        row.ports[0]'(Nat.zero_lt_of_lt port.isLt) := by
      simp [Row.nextPort, hlast]
    have hhead : expanded.ports[0]? =
        some (caiFuCor76PowerOldEdge base sites.length
          (row.nextPort port)) := by
      have hzero : 0 < row.ports.length :=
        Nat.zero_lt_of_lt port.isLt
      have hrow : row.ports =
          row.ports[0] :: row.ports.drop 1 := by
        simpa using (List.drop_eq_getElem_cons hzero)
      change (row.ports.flatMap fun old =>
        caiFuCor76PowerOldEdge base sites.length old ::
          caiFuCor76PowerLeavesAt base sites old)[0]? = _
      conv_lhs => rw [hrow]
      simp only [List.flatMap_cons, List.cons_append,
        List.getElem?_cons_zero]
      rw [hsource]
    have hpositive : 0 < expanded.ports.length := by omega
    have hhead' : expanded.ports[0]'hpositive =
        caiFuCor76PowerOldEdge base sites.length
          (row.nextPort port) := by
      simpa only [List.getElem?_eq_getElem hpositive,
        Option.some.injEq] using hhead
    have hmod : (pre.length + leaves.length + 1) %
        expanded.ports.length = 0 := by
      have htotal : pre.length + leaves.length + 1 =
          expanded.ports.length := by
        simp only [hpost, List.length_nil, Nat.add_zero] at hlen
        omega
      rw [htotal]
      exact Nat.mod_self _
    change expanded.ports[
      (pre.length + leaves.length + 1) % expanded.ports.length] = _
    simpa only [hmod] using hhead'

/-- Site indices selected at one old edge, in the same descending
order used by the actual left-row writer. -/
private def caiFuPowerMatchingIndices
    (base : RawCode) (sites : List (Fin base.edgeCount))
    (edge : Fin base.edgeCount) : List (Fin sites.length) :=
  (List.finRange sites.length).reverse.filter fun index =>
    sites[index.val] == edge

private theorem caiFuPowerMatchingIndices_pairwise
    (base : RawCode) (sites : List (Fin base.edgeCount))
    (edge : Fin base.edgeCount) :
    (caiFuPowerMatchingIndices base sites edge).Pairwise
      (fun first second => second < first) := by
  have hbase :
      (List.finRange sites.length).reverse.Pairwise
        (fun first second : Fin sites.length => second < first) :=
    (List.pairwise_lt_finRange sites.length).reverse
  exact hbase.filter _

private theorem caiFuPowerMatchingIndices_mem_iff
    (base : RawCode) (sites : List (Fin base.edgeCount))
    (edge : Fin base.edgeCount) (index : Fin sites.length) :
    index ∈ caiFuPowerMatchingIndices base sites edge ↔
      sites[index.val] = edge := by
  simp [caiFuPowerMatchingIndices, List.mem_filter,
    List.mem_reverse, List.mem_finRange]

/-- A greatest member of a strictly descending list is its head. -/
private theorem caiFuDescending_head_of_max
    {n : ℕ} (indices : List (Fin n))
    (hdescending : indices.Pairwise
      (fun first second => second < first))
    (index : Fin n) (hmem : index ∈ indices)
    (hmax : ∀ other ∈ indices,
      index < other → False) :
    ∃ later, indices = index :: later := by
  cases indices with
  | nil => simp at hmem
  | cons first rest =>
      by_cases hfirst : first = index
      · subst first
        exact ⟨rest, rfl⟩
      · have htail : index ∈ rest :=
          (List.mem_cons.mp hmem).resolve_left
            (fun h => hfirst h.symm)
        have hlt : index < first :=
          (List.pairwise_cons.mp hdescending).1 index htail
        exact False.elim (hmax first (by simp) hlt)

/-- A least member of a strictly descending list is its final
entry. -/
private theorem caiFuDescending_last_of_min
    {n : ℕ} (indices : List (Fin n))
    (hdescending : indices.Pairwise
      (fun first second => second < first))
    (index : Fin n) (hmem : index ∈ indices)
    (hmin : ∀ other ∈ indices,
      other < index → False) :
    ∃ earlier, indices = earlier ++ [index] := by
  induction indices with
  | nil => simp at hmem
  | cons first rest ih =>
      rcases List.mem_cons.mp hmem with hfirst | htail
      · subst first
        have hrest : rest = [] := by
          cases rest with
          | nil => rfl
          | cons next tail =>
              have hlt : next < index :=
                (List.pairwise_cons.mp hdescending).1
                  next (by simp)
              exact False.elim
                (hmin next (by simp) hlt)
        subst rest
        exact ⟨[], rfl⟩
      · obtain ⟨earlier, heq⟩ := ih
          (List.pairwise_cons.mp hdescending).2
          htail (fun other hother hlt =>
            hmin other (by simp [hother]) hlt)
        exact ⟨first :: earlier, by simp [heq]⟩

/-- Two selected indices are adjacent in descending order when no
selected index lies strictly between them. -/
private theorem caiFuDescending_adjacent_of_gap
    {n : ℕ} (indices : List (Fin n))
    (hdescending : indices.Pairwise
      (fun first second => second < first))
    (current previous : Fin n)
    (hcurrent : current ∈ indices)
    (hprevious : previous ∈ indices)
    (hprevious_lt : previous < current)
    (hgap : ∀ other ∈ indices,
      previous < other → other < current → False) :
    ∃ before after,
      indices = before ++ current :: previous :: after := by
  induction indices with
  | nil => simp at hcurrent
  | cons first rest ih =>
      by_cases hfirst : first = current
      · subst first
        have hpreviousTail : previous ∈ rest := by
          rcases List.mem_cons.mp hprevious with h | h
          · exact False.elim
              ((ne_of_lt hprevious_lt) h)
          · exact h
        cases rest with
        | nil => simp at hpreviousTail
        | cons next tail =>
            by_cases hnext : next = previous
            · subst next
              exact ⟨[], tail, rfl⟩
            · have hpreviousLater : previous ∈ tail :=
                (List.mem_cons.mp hpreviousTail).resolve_left
                  (fun h => hnext h.symm)
              have hltPrevious : previous < next :=
                (List.pairwise_cons.mp
                  (List.pairwise_cons.mp hdescending).2).1
                  previous hpreviousLater
              have hltCurrent : next < current :=
                (List.pairwise_cons.mp hdescending).1
                  next (by simp)
              exact False.elim
                (hgap next (by simp) hltPrevious hltCurrent)
      · have hcurrentTail : current ∈ rest :=
          (List.mem_cons.mp hcurrent).resolve_left
            (fun h => hfirst h.symm)
        have hpreviousTail : previous ∈ rest := by
          rcases List.mem_cons.mp hprevious with h | h
          · have hfirst_lt : current < first :=
                (List.pairwise_cons.mp hdescending).1
                  current hcurrentTail
            exact False.elim
              ((not_lt_of_ge (le_of_lt hprevious_lt))
                (by simpa [h] using hfirst_lt))
          · exact h
        obtain ⟨before, after, heq⟩ := ih
          (List.pairwise_cons.mp hdescending).2
          hcurrentTail hpreviousTail
          (fun other hother hgt hlt =>
            hgap other (by simp [hother]) hgt hlt)
        exact ⟨first :: before, after, by simp [heq]⟩

private theorem caiFuPowerLeavesAt_eq_map_matches
    (base : RawCode) (sites : List (Fin base.edgeCount))
    (edge : Fin base.edgeCount) :
    caiFuCor76PowerLeavesAt base sites edge =
      (caiFuPowerMatchingIndices base sites edge).map
        (caiFuCor76PowerNewEdge base sites.length) :=
  rfl

/-- If a site is absent, its old edge has no appended leaves. -/
theorem caiFuPowerLeavesAt_nil_of_absent
    (base : RawCode) (sites : List (Fin base.edgeCount))
    (edge : Fin base.edgeCount)
    (habsent : ∀ index : Fin sites.length,
      sites[index.val] ≠ edge) :
    caiFuCor76PowerLeavesAt base sites edge = [] := by
  have hnil : caiFuPowerMatchingIndices base sites edge = [] := by
    cases hmatches : caiFuPowerMatchingIndices base sites edge with
    | nil => rfl
    | cons head tail =>
        have hmem : head ∈
            caiFuPowerMatchingIndices base sites edge := by
          rw [hmatches]
          simp
        exact False.elim
          (habsent head
            ((caiFuPowerMatchingIndices_mem_iff
              base sites edge head).mp hmem))
  rw [caiFuPowerLeavesAt_eq_map_matches, hnil]
  rfl

/-- The greatest matching site index is the first appended leaf
after its old edge. -/
theorem caiFuPowerLeavesAt_head_of_last
    (base : RawCode) (sites : List (Fin base.edgeCount))
    (edge : Fin base.edgeCount)
    (last : Fin sites.length)
    (hsite : sites[last.val] = edge)
    (hlast : ∀ later : Fin sites.length,
      last < later → sites[later.val] ≠ edge) :
    ∃ rest, caiFuCor76PowerLeavesAt base sites edge =
      caiFuCor76PowerNewEdge base sites.length last :: rest := by
  have hmem : last ∈
      caiFuPowerMatchingIndices base sites edge :=
    (caiFuPowerMatchingIndices_mem_iff
      base sites edge last).mpr hsite
  obtain ⟨later, hmatches⟩ :=
    caiFuDescending_head_of_max
      (caiFuPowerMatchingIndices base sites edge)
      (caiFuPowerMatchingIndices_pairwise base sites edge)
      last hmem (by
        intro other hother hlt
        exact hlast other hlt
          ((caiFuPowerMatchingIndices_mem_iff
            base sites edge other).mp hother))
  refine ⟨later.map
    (caiFuCor76PowerNewEdge base sites.length), ?_⟩
  rw [caiFuPowerLeavesAt_eq_map_matches, hmatches]
  rfl

/-- The earliest matching site index is the final leaf before the
next old edge in the cyclic row. -/
theorem caiFuPowerLeavesAt_last_of_first
    (base : RawCode) (sites : List (Fin base.edgeCount))
    (edge : Fin base.edgeCount)
    (first : Fin sites.length)
    (hsite : sites[first.val] = edge)
    (hfirst : ∀ earlier : Fin sites.length,
      earlier < first → sites[earlier.val] ≠ edge) :
    ∃ before, caiFuCor76PowerLeavesAt base sites edge =
      before ++ [caiFuCor76PowerNewEdge base sites.length first] := by
  have hmem : first ∈
      caiFuPowerMatchingIndices base sites edge :=
    (caiFuPowerMatchingIndices_mem_iff
      base sites edge first).mpr hsite
  obtain ⟨before, hmatches⟩ :=
    caiFuDescending_last_of_min
      (caiFuPowerMatchingIndices base sites edge)
      (caiFuPowerMatchingIndices_pairwise base sites edge)
      first hmem (by
        intro other hother hlt
        exact hfirst other hlt
          ((caiFuPowerMatchingIndices_mem_iff
            base sites edge other).mp hother))
  refine ⟨before.map
    (caiFuCor76PowerNewEdge base sites.length), ?_⟩
  rw [caiFuPowerLeavesAt_eq_map_matches, hmatches]
  simp

/-- The greatest earlier matching index immediately follows the
current leaf in the physical row. -/
theorem caiFuPowerLeavesAt_adjacent_of_previous
    (base : RawCode) (sites : List (Fin base.edgeCount))
    (edge : Fin base.edgeCount)
    (current previous : Fin sites.length)
    (hcurrent : sites[current.val] = edge)
    (hprevious : sites[previous.val] = edge)
    (hprevious_lt : previous < current)
    (hgap : ∀ between : Fin sites.length,
      previous < between → between < current →
        sites[between.val] ≠ edge) :
    ∃ before after,
      caiFuCor76PowerLeavesAt base sites edge =
        before ++
          caiFuCor76PowerNewEdge base sites.length current ::
          caiFuCor76PowerNewEdge base sites.length previous ::
          after := by
  have hmemCurrent : current ∈
      caiFuPowerMatchingIndices base sites edge :=
    (caiFuPowerMatchingIndices_mem_iff
      base sites edge current).mpr hcurrent
  have hmemPrevious : previous ∈
      caiFuPowerMatchingIndices base sites edge :=
    (caiFuPowerMatchingIndices_mem_iff
      base sites edge previous).mpr hprevious
  obtain ⟨before, after, hmatches⟩ :=
    caiFuDescending_adjacent_of_gap
      (caiFuPowerMatchingIndices base sites edge)
      (caiFuPowerMatchingIndices_pairwise base sites edge)
      current previous hmemCurrent hmemPrevious
      hprevious_lt (by
        intro other hother hgt hlt
        exact hgap other hgt hlt
          ((caiFuPowerMatchingIndices_mem_iff
            base sites edge other).mp hother))
  refine ⟨before.map
      (caiFuCor76PowerNewEdge base sites.length),
    after.map (caiFuCor76PowerNewEdge base sites.length), ?_⟩
  rw [caiFuPowerLeavesAt_eq_map_matches, hmatches]
  simp

/-- Consecutive entries in a printed row have exactly their printed
cyclic successor, even if the row later wraps. -/
private theorem caiFuRow_consecutive_port
    {edgeCount : ℕ} (row : Row edgeCount)
    (before after : List (Fin edgeCount))
    (current following : Fin edgeCount)
    (hports : row.ports =
      before ++ current :: following :: after) :
    ∃ port : Fin row.ports.length,
      row.ports.get port = current ∧
      row.nextPort port = following := by
  have hcurrentBound : before.length < row.ports.length := by
    rw [hports]
    simp only [List.length_append, List.length_cons]
    omega
  let port : Fin row.ports.length :=
    ⟨before.length, hcurrentBound⟩
  have hfollowingBound : before.length + 1 <
      row.ports.length := by
    rw [hports]
    simp only [List.length_append, List.length_cons]
    omega
  have hcurrentRead : row.ports[before.length]? = some current := by
    conv_lhs => rw [hports]
    rw [List.getElem?_append_right (by rfl)]
    simp
  have hfollowingRead : row.ports[before.length + 1]? =
      some following := by
    conv_lhs => rw [hports]
    rw [List.getElem?_append_right (by omega)]
    have hdiff : before.length + 1 - before.length = 1 := by
      omega
    simp [hdiff]
  refine ⟨port, ?_, ?_⟩
  · simpa only [port, List.get_eq_getElem,
      List.getElem?_eq_getElem hcurrentBound,
      Option.some.injEq] using hcurrentRead
  · have hvalue : row.ports[before.length + 1] =
        following := by
      simpa only [List.getElem?_eq_getElem hfollowingBound,
        Option.some.injEq] using hfollowingRead
    simpa [Row.nextPort, port,
      Nat.mod_eq_of_lt hfollowingBound,
      List.get_eq_getElem] using hvalue

/-- Read the entry immediately after a finite prefix in a row. -/
private theorem caiFuRow_get_at_cons
    {edgeCount : ℕ} (row : Row edgeCount)
    (before after : List (Fin edgeCount))
    (current : Fin edgeCount)
    (hports : row.ports = before ++ current :: after) :
    row.ports.get ⟨before.length, by
      rw [hports]
      simp⟩ = current := by
  have hbound : before.length < row.ports.length := by
    rw [hports]
    simp
  have hread : row.ports[before.length]? = some current := by
    conv_lhs => rw [hports]
    rw [List.getElem?_append_right (by rfl)]
    simp
  simpa only [List.get_eq_getElem,
    List.getElem?_eq_getElem hbound,
    Option.some.injEq] using hread

/-- The old port occurs exactly at the start of its expanded block. -/
theorem caiFuPowerLeftRow_get_old
    (base : RawCode) (sites : List (Fin base.edgeCount))
    (row : Row base.edgeCount) (port : Fin row.ports.length) :
    (caiFuCor76PowerLeafLeftRow base sites row).ports.get
        ⟨(caiFuPowerPrefix base sites row port).length, by
          have h := caiFuPowerLeftRow_after_bound
            base sites row port
          omega⟩ =
      caiFuCor76PowerOldEdge base sites.length
        (row.ports.get port) := by
  let pre := caiFuPowerPrefix base sites row port
  let expanded := caiFuCor76PowerLeafLeftRow base sites row
  let current := caiFuCor76PowerOldEdge base sites.length
    (row.ports.get port)
  let leaves := caiFuCor76PowerLeavesAt base sites
    (row.ports.get port)
  let post := caiFuPowerSuffix base sites row port
  have hports : expanded.ports =
      pre ++ current :: (leaves ++ post) := by
    rw [caiFuPowerLeftRow_split base sites row port]
    simp [pre, current, leaves, post, List.append_assoc]
  exact caiFuRow_get_at_cons expanded pre
    (leaves ++ post) current hports

/-- The last printed leaf of a source port is at the end of its
expanded block. -/
private theorem caiFuPowerLeftRow_get_last_leaf
    (base : RawCode) (sites : List (Fin base.edgeCount))
    (row : Row base.edgeCount) (port : Fin row.ports.length)
    (index : Fin sites.length)
    (before : List (Fin (base.edgeCount + sites.length)))
    (hleaves : caiFuCor76PowerLeavesAt base sites
      (row.ports.get port) =
        before ++ [caiFuCor76PowerNewEdge base sites.length index]) :
    (caiFuCor76PowerLeafLeftRow base sites row).ports.get
        ⟨(caiFuPowerPrefix base sites row port).length +
          (caiFuCor76PowerLeavesAt base sites
            (row.ports.get port)).length,
          caiFuPowerLeftRow_after_bound base sites row port⟩ =
      caiFuCor76PowerNewEdge base sites.length index := by
  let pre := caiFuPowerPrefix base sites row port
  let expanded := caiFuCor76PowerLeafLeftRow base sites row
  let current := caiFuCor76PowerNewEdge base sites.length index
  let old := caiFuCor76PowerOldEdge base sites.length
    (row.ports.get port)
  let post := caiFuPowerSuffix base sites row port
  have hports : expanded.ports =
      (pre ++ old :: before) ++ current :: post := by
    rw [caiFuPowerLeftRow_split base sites row port, hleaves]
    simp [pre, current, old, post, List.append_assoc]
  have hget := caiFuRow_get_at_cons expanded
    (pre ++ old :: before) post current hports
  have hlength : (pre ++ old :: before).length =
      pre.length +
        (caiFuCor76PowerLeavesAt base sites
          (row.ports.get port)).length := by
    rw [hleaves]
    simp only [List.length_append, List.length_cons,
      List.length_nil]
  simpa only [pre, expanded, current, hlength] using hget

end SymPlGH.Bridge

namespace SymPlGH.Bridge

open SymPlGH.Statement

/-- The earliest request for this site is the final leaf before the
next old source edge, even at the cyclic wrap. -/
theorem caiFuPowerLeftRow_new_first
    (base : RawCode) (sites : List (Fin base.edgeCount))
    (row : Row base.edgeCount) (sourcePort : Fin row.ports.length)
    (first : Fin sites.length)
    (hsite : sites[first.val] = row.ports.get sourcePort)
    (hfirst : ∀ earlier : Fin sites.length,
      earlier < first →
        sites[earlier.val] ≠ row.ports.get sourcePort) :
    ∃ targetPort : Fin
        (caiFuCor76PowerLeafLeftRow base sites row).ports.length,
      (caiFuCor76PowerLeafLeftRow base sites row).ports.get
          targetPort =
        caiFuCor76PowerNewEdge base sites.length first ∧
      (caiFuCor76PowerLeafLeftRow base sites row).nextPort
          targetPort =
        caiFuCor76PowerOldEdge base sites.length
          (row.nextPort sourcePort) := by
  obtain ⟨before, hleaves⟩ :=
    caiFuPowerLeavesAt_last_of_first base sites
      (row.ports.get sourcePort) first hsite hfirst
  let targetPort : Fin
      (caiFuCor76PowerLeafLeftRow base sites row).ports.length :=
    ⟨(caiFuPowerPrefix base sites row sourcePort).length +
      (caiFuCor76PowerLeavesAt base sites
        (row.ports.get sourcePort)).length,
      caiFuPowerLeftRow_after_bound
        base sites row sourcePort⟩
  refine ⟨targetPort, ?_, ?_⟩
  · exact caiFuPowerLeftRow_get_last_leaf
      base sites row sourcePort first before hleaves
  · exact caiFuPowerLeftRow_next_after
      base sites row sourcePort

/-- The greatest earlier matching request is the immediate cyclic
successor of the current new leaf. -/
theorem caiFuPowerLeftRow_new_previous
    (base : RawCode) (sites : List (Fin base.edgeCount))
    (row : Row base.edgeCount) (sourcePort : Fin row.ports.length)
    (current previous : Fin sites.length)
    (hcurrent : sites[current.val] = row.ports.get sourcePort)
    (hprevious : sites[previous.val] = row.ports.get sourcePort)
    (hprevious_lt : previous < current)
    (hgap : ∀ between : Fin sites.length,
      previous < between → between < current →
        sites[between.val] ≠ row.ports.get sourcePort) :
    ∃ targetPort : Fin
        (caiFuCor76PowerLeafLeftRow base sites row).ports.length,
      (caiFuCor76PowerLeafLeftRow base sites row).ports.get
          targetPort =
        caiFuCor76PowerNewEdge base sites.length current ∧
      (caiFuCor76PowerLeafLeftRow base sites row).nextPort
          targetPort =
        caiFuCor76PowerNewEdge base sites.length previous := by
  obtain ⟨before, after, hleaves⟩ :=
    caiFuPowerLeavesAt_adjacent_of_previous base sites
      (row.ports.get sourcePort) current previous
      hcurrent hprevious hprevious_lt hgap
  let expanded := caiFuCor76PowerLeafLeftRow base sites row
  let pre := caiFuPowerPrefix base sites row sourcePort
  let post := caiFuPowerSuffix base sites row sourcePort
  let old := caiFuCor76PowerOldEdge base sites.length
    (row.ports.get sourcePort)
  let leaf := caiFuCor76PowerNewEdge base sites.length current
  let nextLeaf := caiFuCor76PowerNewEdge base sites.length previous
  have hports : expanded.ports =
      (pre ++ old :: before) ++
        leaf :: nextLeaf :: (after ++ post) := by
    rw [caiFuPowerLeftRow_split base sites row sourcePort,
      hleaves]
    simp [pre, post, old, leaf, nextLeaf,
      List.append_assoc]
  exact caiFuRow_consecutive_port expanded
    (pre ++ old :: before) (after ++ post)
    leaf nextLeaf hports

end SymPlGH.Bridge

namespace SymPlGH.Bridge

open SymPlGH.Statement

/-- With no requested leaf at this site, its old left port rotates
directly to the next old source port. The witness is an actual port
index in the printed target row. -/
theorem caiFuPowerLeftRow_old_absent
    (base : RawCode) (sites : List (Fin base.edgeCount))
    (row : Row base.edgeCount) (sourcePort : Fin row.ports.length)
    (habsent : ∀ index : Fin sites.length,
      sites[index.val] ≠ row.ports.get sourcePort) :
    ∃ targetPort : Fin
        (caiFuCor76PowerLeafLeftRow base sites row).ports.length,
      (caiFuCor76PowerLeafLeftRow base sites row).ports.get
          targetPort =
        caiFuCor76PowerOldEdge base sites.length
          (row.ports.get sourcePort) ∧
      (caiFuCor76PowerLeafLeftRow base sites row).nextPort
          targetPort =
        caiFuCor76PowerOldEdge base sites.length
          (row.nextPort sourcePort) := by
  have hnil := caiFuPowerLeavesAt_nil_of_absent
    base sites (row.ports.get sourcePort) habsent
  let targetPort : Fin
      (caiFuCor76PowerLeafLeftRow base sites row).ports.length :=
    ⟨(caiFuPowerPrefix base sites row sourcePort).length,
      by have h := caiFuPowerLeftRow_after_bound
           base sites row sourcePort
         rw [hnil] at h
         simpa using h⟩
  refine ⟨targetPort, ?_, ?_⟩
  · exact caiFuPowerLeftRow_get_old base sites row sourcePort
  · have hnext := caiFuPowerLeftRow_next_after
      base sites row sourcePort
    have hportEq :
        (⟨(caiFuPowerPrefix base sites row sourcePort).length +
          (caiFuCor76PowerLeavesAt base sites
            (row.ports.get sourcePort)).length,
          caiFuPowerLeftRow_after_bound base sites row sourcePort⟩ :
          Fin (caiFuCor76PowerLeafLeftRow base sites row).ports.length) =
        targetPort := by
      apply Fin.ext
      change (caiFuPowerPrefix base sites row sourcePort).length +
        (caiFuCor76PowerLeavesAt base sites
          (row.ports.get sourcePort)).length =
        (caiFuPowerPrefix base sites row sourcePort).length
      rw [hnil]
      rfl
    simpa only [hportEq] using hnext

/-- The greatest matching request index supplies the first new leaf
after its old edge. -/
theorem caiFuPowerLeftRow_old_last
    (base : RawCode) (sites : List (Fin base.edgeCount))
    (row : Row base.edgeCount) (sourcePort : Fin row.ports.length)
    (last : Fin sites.length)
    (hsite : sites[last.val] = row.ports.get sourcePort)
    (hlast : ∀ later : Fin sites.length,
      last < later →
        sites[later.val] ≠ row.ports.get sourcePort) :
    ∃ targetPort : Fin
        (caiFuCor76PowerLeafLeftRow base sites row).ports.length,
      (caiFuCor76PowerLeafLeftRow base sites row).ports.get
          targetPort =
        caiFuCor76PowerOldEdge base sites.length
          (row.ports.get sourcePort) ∧
      (caiFuCor76PowerLeafLeftRow base sites row).nextPort
          targetPort =
        caiFuCor76PowerNewEdge base sites.length last := by
  obtain ⟨rest, hleaves⟩ :=
    caiFuPowerLeavesAt_head_of_last base sites
      (row.ports.get sourcePort) last hsite hlast
  let expanded := caiFuCor76PowerLeafLeftRow base sites row
  let pre := caiFuPowerPrefix base sites row sourcePort
  let post := caiFuPowerSuffix base sites row sourcePort
  let old := caiFuCor76PowerOldEdge base sites.length
    (row.ports.get sourcePort)
  let leaf := caiFuCor76PowerNewEdge base sites.length last
  have hports : expanded.ports =
      pre ++ old :: leaf :: (rest ++ post) := by
    rw [caiFuPowerLeftRow_split base sites row sourcePort,
      hleaves]
    simp [pre, post, old, leaf, List.append_assoc]
  exact caiFuRow_consecutive_port expanded pre
    (rest ++ post) old leaf hports

end SymPlGH.Bridge
