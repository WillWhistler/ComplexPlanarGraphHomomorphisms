module

public import SymPlGH.Even.Direct.Route.RouteCutIslands
public import SymPlGH.Even.Direct.Route.RouteIslandText

/-!
# The output words of the tables of the island cores

Lemma 14.37.

A table of a core label of an expression whose core tables lie inside its island cores sits in an island core
(`exists_island_of_coreTablesIn`). The tables of the island cores other than the transports and the strips are the
closure and local coupons, whose output words are bounded by the bound of the ports, and the leaf coupons on the words
of the leaves, each shorter than that bound (`tableWord_le_of_cores`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (SubAt)

section Cores

variable {n : ℕ} {S : CouponSignature n}

/-- **A table of a core label lies in an island core** of an expression whose core tables lie inside its island
cores. -/
theorem exists_island_of_coreTablesIn {coreL : ℕ → Bool} {island : CExpr S → Bool} {l : ℕ} {a b : ℕ × Bool}
    (hl : coreL l = true) :
    ∀ c : CExpr S, CExpr.CoreTablesIn coreL island c → COccurs (.table l a b) c →
      ∃ J, COccurs J c ∧ island J = true ∧ COccurs (.table l a b) J
  | .comp f g, h, ho => by
      by_cases hi : island (.comp f g) = true
      · exact ⟨.comp f g, .refl, hi, ho⟩
      · have hi' : island (.comp f g) = false := by simpa using hi
        cases ho with
        | compL ho =>
            obtain ⟨J, hJ, hJi, hJo⟩ := exists_island_of_coreTablesIn hl f (h.comp_left hi') ho
            exact ⟨J, .compL hJ, hJi, hJo⟩
        | compR ho =>
            obtain ⟨J, hJ, hJi, hJo⟩ := exists_island_of_coreTablesIn hl g (h.comp_right hi') ho
            exact ⟨J, .compR hJ, hJi, hJo⟩
  | .tensor f g, h, ho => by
      cases ho with
      | tens_l ho =>
          obtain ⟨J, hJ, hJi, hJo⟩ := exists_island_of_coreTablesIn hl f h.tensor_left ho
          exact ⟨J, .tens_l hJ, hJi, hJo⟩
      | tens_r ho =>
          obtain ⟨J, hJ, hJi, hJo⟩ := exists_island_of_coreTablesIn hl g h.tensor_right ho
          exact ⟨J, .tens_r hJ, hJi, hJo⟩
  | .table l' a' b', h, ho => by
      cases ho
      have h' : coreL l = false := h.table
      rw [hl] at h'
      cases h'
  | .occ _, _, ho => by cases ho
  | .read _, _, ho => by cases ho
  | .select _, _, ho => by cases ho
  | .identity _, _, ho => by cases ho
  | .cup _, _, ho => by cases ho
  | .cap _, _, ho => by cases ho

/-- **The output words of the tables of an expression other than the transports and the strips are short**
(Lemma 14.37): when the tables other than the transports lie inside the island cores (`hIn`), the
tables of the island cores are closure, local, strip or leaf coupons, the leaf coupons on the words of the leaves
(`hCore`), the output words of the closure and local entries are bounded by `K` (`hloc`) and the words of the leaves
by `K` less two (`hleaf`), the output port word of every table node of the expression other than a transport and a
strip with an entry is at most `K`, hence at most every `LW ≥ K`. -/
theorem tableWord_le_of_cores {lo : Letter → Fin n}
    (table : ℕ → (u v : Word) → Option (OExpr S (u.map lo) (v.map lo))) (ws : WordProgram) (trLabel : ℕ)
    (closeL localL stripL leafL : ℕ → Bool) (island : CExpr S → Bool) (Zs : List Word) (K LW : ℕ) (c : CExpr S)
    (hIn : CExpr.CoreTablesIn (fun l => decide (l ≠ trLabel)) island c)
    (hCore : ∀ J, COccurs J c → island J = true → ∀ l a b, COccurs (.table l a b) J →
      l ≠ trLabel ∧ ((closeL l || localL l || stripL l) = true ∨ (leafL l = true ∧ portWordAt ws b ∈ Zs)))
    (hloc : ∀ l us vs e', (closeL l || localL l) = true → table l us vs = some e' → vs.length ≤ K)
    (hleaf : ∀ Z ∈ Zs, Z.length + 2 ≤ K) (hK : K ≤ LW) :
    ∀ l a b q v, SubAt c 0 0 (.table l a b) q v → l ≠ trLabel → stripL l = false → ∀ e',
      table l (portWordAt ws a) (portWordAt ws b) = some e' → (portWordAt ws b).length ≤ LW := by
  intro l a b q v hs hl hst e' he
  obtain ⟨J, hJ, hJi, hJo⟩ := exists_island_of_coreTablesIn (decide_eq_true hl) c hIn (cOccurs_of_subAt hs)
  obtain ⟨-, hk | ⟨-, hZ⟩⟩ := hCore J hJ hJi l a b hJo
  · rw [hst, Bool.or_false] at hk
    exact (hloc l _ _ e' hk he).trans hK
  · have := hleaf _ hZ
    omega

end Cores

end SymPlGH.Record.Direct
