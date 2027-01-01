module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPSignedNandOddRotation

/-!
# Order of unary attachment sites in the signed-NAND source

An earlier unary occurrence at a variable is already in that variable's
physical cyclic row when a later unary is inserted. The later site is
the last port of that unaryPrefix, so it cannot precede the earlier unary
port. This remains true for isolated variables and repeated unaries.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem.CSP
open PlanarHom.Complexity
open SymPlGH.GHStatement

/-- A later unary at the same source variable attaches at or after the
earlier unary's newly printed port. -/
theorem caiFuSignedNandUnaryLeafSite_later_ge
    (g : MixedCode) (hg : g.Valid 1 1)
    (earlier later : Fin g.unaries.length)
    (hbefore : earlier.val < later.val)
    (hsame : g.unaries[earlier.val].1 =
      g.unaries[later.val].1)
    (site : ℕ)
    (hsite : caiFuSignedNandUnaryLeafSite g hg later =
      some site) :
    2 * g.edges.length + earlier.val ≤ site := by
  let vertex := caiFuSignedNandUnaryVertex g hg later
  let unary := (caiFuSignedNandUnaryRowsProgram.run g)[vertex.val]'(by
    rw [caiFuSignedNandUnaryRowsProgram_length]
    exact vertex.isLt)
  let unaryPrefix := unary.filter (fun id =>
    decide (id < 2 * g.edges.length + later.val))
  have hscopeBound :
      2 * g.edges.length + earlier.val <
        (mixedToBinaryUnaryRaw g).scopeOccurrenceRow.length := by
    rw [caiFuSignedNand_scopeOccurrenceRow_length]
    omega
  have hscope :
      (mixedToBinaryUnaryRaw g).scopeOccurrenceRow[
        2 * g.edges.length + earlier.val] = vertex.val := by
    have h := caiFuSignedNand_unaryScopeID g earlier
    rw [List.getElem?_eq_getElem hscopeBound] at h
    exact (Option.some.inj h).trans hsame
  have hmemUnary :
      2 * g.edges.length + earlier.val ∈ unary := by
    exact (caiFuSignedNandUnaryRowsProgram_mem
      g vertex _).mpr ⟨by omega, ⟨hscopeBound, hscope⟩⟩
  have hmemPrefix :
      2 * g.edges.length + earlier.val ∈ unaryPrefix := by
    exact List.mem_filter.mpr ⟨hmemUnary, decide_eq_true (by omega)⟩
  have hprefixNonempty : unaryPrefix ≠ [] := List.ne_nil_of_mem hmemPrefix
  have hsitePrefix : unaryPrefix.getLast? = some site := by
    have hprior := caiFuSignedNandUnaryPriorPorts_eq g hg later
    change caiFuSignedNandUnaryPriorPorts g hg later =
      (caiFuSignedNandLREdgeRows g)[vertex.val]'(by
        rw [caiFuSignedNandLREdgeRows_length]
        exact vertex.isLt) ++ unaryPrefix at hprior
    have hlast := List.getLast?_append_of_ne_nil
      ((caiFuSignedNandLREdgeRows g)[vertex.val]'(by
        rw [caiFuSignedNandLREdgeRows_length]
        exact vertex.isLt)) hprefixNonempty
    unfold caiFuSignedNandUnaryLeafSite at hsite
    rw [hprior, hlast] at hsite
    exact hsite
  obtain ⟨hne, hlast⟩ :=
    List.mem_getLast?_eq_getLast (by
      rw [hsitePrefix]
      exact Option.mem_def.mpr rfl)
  have hsorted : unaryPrefix.SortedLT :=
    ((caiFuSignedNandUnaryRowsProgram_sorted g vertex).pairwise.filter
      _).sortedLT
  have hpair : unaryPrefix.Pairwise (· ≤ ·) :=
    hsorted.pairwise.imp Nat.le_of_lt
  have hle :
      2 * g.edges.length + earlier.val ≤ unaryPrefix.getLast hne :=
    hpair.rel_getLast hmemPrefix
  simpa only [hlast] using hle

/-- Two attached unary occurrences never reuse a physical map dart.
At different source variables their scope names differ; at one
variable the later site follows the earlier new unary port. -/
theorem caiFuSignedNandUnaryLeafSite_ne
    (g : MixedCode) (hg : g.Valid 1 1)
    (earlier later : Fin g.unaries.length)
    (hbefore : earlier.val < later.val)
    (first second : ℕ)
    (hfirst : caiFuSignedNandUnaryLeafSite g hg earlier =
      some first)
    (hsecond : caiFuSignedNandUnaryLeafSite g hg later =
      some second) :
    first ≠ second := by
  intro heq
  have hsourceFirst :=
    caiFuSignedNandUnaryLeafSite_source g hg earlier first hfirst
  have hsourceSecond :=
    caiFuSignedNandUnaryLeafSite_source g hg later second hsecond
  subst second
  have hsame : g.unaries[earlier.val].1 =
      g.unaries[later.val].1 := by
    exact Option.some.inj (hsourceFirst.2.symm.trans
      hsourceSecond.2)
  have hlarge := caiFuSignedNandUnaryLeafSite_later_ge
    g hg earlier later hbefore hsame first hsecond
  omega

/-- The numeric marker controls use distinct attached left darts,
although some controls may instead create isolated leaf components. -/
theorem caiFuSignedNandUnaryControls_pairwise
    (g : MixedCode) (hg : g.Valid 1 1) :
    (List.ofFn fun index : Fin g.unaries.length =>
      match caiFuSignedNandUnaryLeafSite g hg index with
      | none => (false, 0)
      | some site => (true, 2 * site)).Pairwise
        (fun first second =>
          first.1 = false ∨ second.1 = false ∨ first.2 ≠ second.2) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.length_ofFn, List.getElem_ofFn] at hi hj ⊢
  let first : Fin g.unaries.length := ⟨i, hi⟩
  let second : Fin g.unaries.length := ⟨j, hj⟩
  change
    (match caiFuSignedNandUnaryLeafSite g hg first with
      | none => (false, 0)
      | some site => (true, 2 * site)).1 = false ∨
    (match caiFuSignedNandUnaryLeafSite g hg second with
      | none => (false, 0)
      | some site => (true, 2 * site)).1 = false ∨
    (match caiFuSignedNandUnaryLeafSite g hg first with
      | none => (false, 0)
      | some site => (true, 2 * site)).2 ≠
    (match caiFuSignedNandUnaryLeafSite g hg second with
      | none => (false, 0)
      | some site => (true, 2 * site)).2
  cases hfirst : caiFuSignedNandUnaryLeafSite g hg first with
  | none => simp
  | some firstSite =>
      cases hsecond : caiFuSignedNandUnaryLeafSite g hg second with
      | none => simp
      | some secondSite =>
          right
          right
          change 2 * firstSite ≠ 2 * secondSite
          have hne := caiFuSignedNandUnaryLeafSite_ne
            g hg first second hij firstSite secondSite
              hfirst hsecond
          omega

end SymPlGH.Bridge
