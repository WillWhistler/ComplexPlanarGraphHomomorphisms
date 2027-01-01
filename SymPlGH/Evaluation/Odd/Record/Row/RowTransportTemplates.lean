module

public import SymPlGH.Evaluation.Odd.Record.Row.RowTransportBlocks

/-!
# The blocks of the transports as templates

Lemma 12.9 (the support of a transport at a column is the union over the
slots of its old current and the directions of the bent strip of the fibres of these readings, at the pairs which the
read table sends to a line), with the quotient lemma (Lemma 12.4).

When the test of the pairs enters the fibres of the directions (the fibre of a pair at a column is, on the domain, the
part where the direction takes the value of the pair and the pair passes the test), the block of the transport is the
union at every column over all the pairs of the conjunctions of the fibre of the slot and the fibre of the pair, a block
of a fixed shape (`transportTBlock`), and it denotes the support and the output classes of the node
(`denotesAt_transportTBlock`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Evaluation.Summation (FramePiece DenotesAt)

section Template

variable {r₀ : ℕ} (nb nC : ℕ) {N q : ℕ} {dom : (Fin N → Fin q) → Prop} {lab : ℕ → (Fin N → Fin q) → Fin r₀}
  {rel : ℕ → (Fin N → Fin q) → Prop}

/-- **The block of a transport of a fixed shape**: at a column, for every slot `a` and every value `b` of the
direction, the conjunction of the fibre `fA a` of the slot and the fibre `fO col a b` of the pair; at a column and a
class the entry `oIdx col K` of the word table of the output. -/
def transportTBlock (m nP : ℕ) (fA : Fin m → ℕ) (fO : Fin nb → Fin m → Fin nP → ℕ) (oIdx : Fin nb → Fin nC → ℕ) :
    SymPlGH.Evaluation.Summation.FoldDefs r₀ :=
  unionBlock nb nC
    (fun col => (List.finRange m).flatMap fun a => (List.finRange nP).map fun b => (([] : List ℕ), [fA a, fO col a b]))
    (fun col K => [([], [oIdx col K])])

/-- The block of a transport of a fixed shape has the width of a row. -/
theorem length_transportTBlock (m nP : ℕ) (fA : Fin m → ℕ) (fO : Fin nb → Fin m → Fin nP → ℕ)
    (oIdx : Fin nb → Fin nC → ℕ) : (transportTBlock (r₀ := r₀) nb nC m nP fA fO oIdx).length = rowWidth nb nC :=
  length_unionBlock nb nC _ _

/-- The block of a transport of a fixed shape is a union block. -/
theorem transportTBlock_unions (m nP : ℕ) (fA : Fin m → ℕ) (fO : Fin nb → Fin m → Fin nP → ℕ)
    (oIdx : Fin nb → Fin nC → ℕ) : ∀ df ∈ transportTBlock (r₀ := r₀) nb nC m nP fA fO oIdx, df.2 = none :=
  unionBlock_unions nb nC _ _

/-- **The block of a transport of a fixed shape denotes its support and its output classes** (Lemma 14.36): at
every column its support is, on the domain, the tuples at which a slot `a` reads its fibre and the direction takes a
value `b` with the pair passing the test `ok`; the fibres `fA a` are those of the slots and the fibres `fO col a b`
those of the directions passing the test on the domain, and the output class at a column and a class is the entry
`oIdx col K`, all naming definitions before the block. -/
theorem denotesAt_transportTBlock {B m nP : ℕ} (ok : Fin nb → Fin m → Fin nP → Prop)
    (P : Fin m → (Fin N → Fin q) → Prop) (dir : Fin nb → (Fin N → Fin q) → Fin (nP + 1)) (fA : Fin m → ℕ)
    (fO : Fin nb → Fin m → Fin nP → ℕ) (oIdx : Fin nb → Fin nC → ℕ)
    {sv : Fin nb → (Fin N → Fin q) → Prop} {ov : Fin nb → Fin nC → (Fin N → Fin q) → Prop}
    (hfA : ∀ a, fA a < B) (hfO : ∀ col a b, fO col a b < B) (hoIdx : ∀ col K, oIdx col K < B)
    (hB : BlockRel nb nC (rel := rel) B sv ov)
    (hrule : ∀ col z, sv col z ↔ dom z ∧ ∃ a b, P a z ∧ dir col z = b.castSucc ∧ ok col a b)
    (hA : ∀ a z, dom z → (rel (fA a) z ↔ P a z))
    (hOk : ∀ col a b z, dom z → (rel (fO col a b) z ↔ dir col z = b.castSucc ∧ ok col a b))
    (hO : ∀ col K z, ov col K z ↔ dom z ∧ rel (oIdx col K) z) :
    DenotesAt dom lab B (transportTBlock (r₀ := r₀) nb nC m nP fA fO oIdx) rel := by
  refine denotesAt_unionBlock nb nC (fun col pc hpc => ?_) (fun col K pc hpc => ?_) hB (fun col z => ?_)
    (fun col K z => ?_)
  · simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hpc
    obtain ⟨a, b, rfl⟩ := hpc
    refine ⟨rfl, fun j hj => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl
    · exact hfA a
    · exact hfO col a b
  · rw [List.mem_singleton.mp hpc]
    exact ⟨rfl, fun j hj => by rw [List.mem_singleton.mp hj]; exact hoIdx col K⟩
  · rw [hrule col z]
    refine and_congr_right fun hz => ⟨?_, ?_⟩
    · rintro ⟨a, b, hP, hd, hok⟩
      refine ⟨([], [fA a, fO col a b]), ?_, fun j hj => ?_⟩
      · simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
        exact ⟨a, b, rfl⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl
        · exact (hA a z hz).mpr hP
        · exact (hOk col a b z hz).mpr ⟨hd, hok⟩
    · rintro ⟨pc, hpc, hall⟩
      simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hpc
      obtain ⟨a, b, rfl⟩ := hpc
      obtain ⟨hd, hok⟩ := (hOk col a b z hz).mp (hall _ (by simp))
      exact ⟨a, b, (hA a z hz).mp (hall _ (by simp)), hd, hok⟩
  · rw [hO col K z]
    refine and_congr_right fun _ => ⟨fun h => ⟨_, List.mem_singleton_self _, fun j hj => ?_⟩, ?_⟩
    · rw [List.mem_singleton.mp hj]
      exact h
    · rintro ⟨pc, hpc, hall⟩
      rw [List.mem_singleton.mp hpc] at hall
      exact hall _ List.mem_cons_self

end Template

end SymPlGH.Evaluation.Odd.Record
