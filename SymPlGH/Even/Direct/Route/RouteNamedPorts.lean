module

public import SymPlGH.Even.Direct.Route.RouteProbeProgTD
public import SymPlGH.Even.Direct.Typed.TypedProgramLetters
public import SymPlGH.Even.Direct.Route.RoutePortAddrs
public import SymPlGH.Even.Direct.Route.RouteHandleNamedL

/-!
# The port words of an expression on named addresses

Lemma 14.36 (the letters read by the island cores carry names of the datum).

When the words at the addresses of the ports of an expression carry letters with names in a list, so do the port
words of its word nodes (`CExpr.portWords_named_of_addrsIn`), at both orientations of every port
(`portWordAt_named`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {n : ℕ} {S : CouponSignature n}

namespace CExpr

/-- **The port words of the word nodes of an expression carry names when the words at its port addresses do**: every
port word of a word node is the word at the address of its port, read in an orientation. -/
theorem portWords_named_of_addrsIn {names : List ℕ} {ws : WordProgram} :
    ∀ c : CExpr S, c.AddrsIn (fun a => ∀ x ∈ ws.word a, x.1 ∈ names) →
      ∀ p ∈ portWords ws c, (∀ a ∈ p.1, a.1 ∈ names) ∧ ∀ a ∈ p.2, a.1 ∈ names
  | .table _ s t, hc, p, hp => by
      simp only [portWords, List.mem_singleton] at hp
      subst hp
      exact ⟨portWordAt_named hc.1, portWordAt_named hc.2⟩
  | .identity w, hc, p, hp => by
      simp only [portWords, List.mem_singleton] at hp
      subst hp
      exact ⟨portWordAt_named hc, fun _ h => absurd h List.not_mem_nil⟩
  | .cup w, hc, p, hp => by
      simp only [portWords, List.mem_singleton] at hp
      subst hp
      exact ⟨portWordAt_named hc, fun _ h => absurd h List.not_mem_nil⟩
  | .cap w, hc, p, hp => by
      simp only [portWords, List.mem_singleton] at hp
      subst hp
      exact ⟨portWordAt_named hc, fun _ h => absurd h List.not_mem_nil⟩
  | .comp f g, hc, p, hp => by
      simp only [portWords, List.mem_append] at hp
      rcases hp with hp | hp
      · exact portWords_named_of_addrsIn f hc.1 p hp
      · exact portWords_named_of_addrsIn g hc.2 p hp
  | .tensor f g, hc, p, hp => by
      simp only [portWords, List.mem_append] at hp
      rcases hp with hp | hp
      · exact portWords_named_of_addrsIn f hc.1 p hp
      · exact portWords_named_of_addrsIn g hc.2 p hp
  | .occ _, _, p, hp => by simp [portWords] at hp
  | .read _, _, p, hp => by simp [portWords] at hp
  | .select _, _, p, hp => by simp [portWords] at hp

end CExpr

end SymPlGH.Record.Direct
