module

public import SymPlGH.Problem.RoutedBinaryStates

/-!
# Routing a right child through the local line word

The local labels may select an outside address of the right
child or leave that route unsupported. The live right state
still determines the address of the left child.
-/

@[expose] public section

namespace SymPlGH.Record

variable {D Beta Gamma L R S : Type*} {locals n m : ℕ}

local notation "Assignment" => (Fin (locals + (n+m)) → D)
local notation "LocalLabels" => (Fin locals → D)
local notation "Key" => (LocalLabels × (L × (Beta × R)))

variable (left : (Fin n → D) → Beta → Option L)
variable (right : (Fin m → D) → Gamma → Option (Beta × R))
variable (route : (Fin locals → D) → Option Gamma)
variable (transition : (Fin locals → D) → (L × (Beta × R)) → Option S)

variable (rightName : R → Gamma)

end SymPlGH.Record
