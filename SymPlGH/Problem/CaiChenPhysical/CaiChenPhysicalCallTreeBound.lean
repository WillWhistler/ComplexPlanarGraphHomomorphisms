module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeCacheChain

/-!
# Call and stack-action budget for Cai–Chen type discovery

A depth-first discovery run has one call node per supported prefix
visited. A hit has no children; a miss at a complete prefix inserts
one type; a nonterminal miss schedules at most one child per domain
value. The tree below records only this control flow. Its cache rows
and exact node outcomes are certified by separate physical update
theorems. The resulting call and action counts are bounded by the
number of genuine cache insertions, without assuming every call is a
miss.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

/-- Control-flow shape of one depth-first type-discovery call. -/
inductive PhysicalTypeCallTree (d : ℕ)
  | hit
  | terminalMiss
  | branchMiss
      (children : List (PhysicalTypeCallTree d))

namespace PhysicalTypeCallTree

/-- Count all calls, including cache hits. -/
def calls {d : ℕ} : PhysicalTypeCallTree d → ℕ
  | .hit => 1
  | .terminalMiss => 1
  | .branchMiss children =>
      1 + (children.map calls).sum

/-- Count genuine cache-miss insertions. -/
def misses {d : ℕ} : PhysicalTypeCallTree d → ℕ
  | .hit => 0
  | .terminalMiss => 1
  | .branchMiss children =>
      1 + (children.map misses).sum

/-- Count one entry action per call, one push action per child edge,
and one final insertion action per nonterminal miss. -/
def actions {d : ℕ} : PhysicalTypeCallTree d → ℕ
  | .hit => 1
  | .terminalMiss => 1
  | .branchMiss children =>
      2 + children.length +
        (children.map actions).sum

/-- Each nonterminal miss schedules at most one child per domain
value, and the same condition holds recursively. -/
def Bounded {d : ℕ} : PhysicalTypeCallTree d → Prop
  | .hit => True
  | .terminalMiss => True
  | .branchMiss children =>
      children.length ≤ d ∧
        ∀ child ∈ children, Bounded child

end PhysicalTypeCallTree

end SymPlGH.Problem.CaiChen
