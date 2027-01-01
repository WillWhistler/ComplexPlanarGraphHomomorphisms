module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoCopiesP

/-!
# The leaf entries with their words as a program (Section 14.10, Lemma 14.47; Lemma 14.37)

The strips are read by reference, so only the leaves of the island cores are copied: the leaf entries with their words
are the program `islandCoresP` on the windows, whose targets fit them (`islandCoresSP`, `islandCoresSP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record

variable {I : Type} {eI : BitEncoding I} (wsI : Program I WordProgram eI (listBitEncoding wordNodeBits))
  (trL : ℕ) (slLP dlLP : Program ℕ Bool NB BB) (b : ℕ) (tokP : Program I (List CToken) eI (listBitEncoding ctokenBits))

/-- **The leaf entries of an expression with the words copied for them**, as a program from its tokens, on the
windows. -/
abbrev islandCoresSP : Program I (List (ℕ × Word)) eI CsB := islandCoresP wsI trL slLP dlLP b tokP

/-- **The program prints the leaf entries of an expression with the words copied for them**, when the targets of its
leaves off the transports fit the windows. -/
theorem islandCoresSP_run {L : PlanarCounting.Statement.ExactFieldPresentation} {R₀ : RecordDatum L}
    (c : CExpr R₀.signature) (i : I) (hc : tokP.run i = c.tokens)
    (hleaf : ∀ e ∈ wordNodesFrom c 0 0, ∀ l s t, e.2.2 = .table l s t → l ≠ trL → slLP.run l = false →
      dlLP.run l = true → ((wsI.run i).word t.1).length ≤ b) :
    (islandCoresSP wsI trL slLP dlLP b tokP).run i = islandCores (wsI.run i) trL slLP.run dlLP.run c :=
  islandCoresP_run wsI trL slLP dlLP b tokP c i hc hleaf

end SymPlGH.Paper.Section14Record
