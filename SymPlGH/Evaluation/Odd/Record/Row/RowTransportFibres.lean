module

public import SymPlGH.Evaluation.Odd.Record.LabelFibreDefs

/-!
# The fibres of the directions of the transports passing the read table

Lemma 12.9 (the support of a transport at a column is the union over the
slots of its old current and the directions of the bent strip of the fibres of these readings, at the pairs which the
read table sends to a line, a test free of the tuple), with the quotient lemma (Lemma 12.4).

A test of the values of a direction free of the tuple enters the fibres of the direction through their values: at a
value passing the test the fibre is that of the direction at the value, at a value failing it the fibre is that of the
last value, off the support (`okItems`, the fibre of the value `v` of the key at `i` at the index `okIdx`). On the
support the fibre is the part of the domain where the direction takes the value and the value passes the test
(`foldRel_okIdx`); the fibres have the facts of the fold as the fibres of the directions (`preFacts_okFibres`), and
the fibre of a value of a key sits after the fibres of the earlier keys (`okIdx_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Core
open SymPlGH.Evaluation.Summation (FramePiece FoldDef FoldDefs FibreRef FoldRel)

section Tests

variable {n q r : ℕ} {ι : Type} (keys : List ι) (jB ℓ : ι → ℕ) (nP : ℕ) (enc : Fin (nP + 1) → Fin r)
  (okv : ι → Fin nP → Bool)

/-- **The items of the fibres of the directions passing a test**: for every key, its support definition, its label and,
at every value other than the last, the code of the value when it passes the test and the code of the last value when
it fails. -/
def okItems : List (ℕ × ℕ × List (Fin r)) :=
  keys.map fun k => (jB k, ℓ k, (List.finRange nP).map fun v => if okv k v then enc v.castSucc else enc (Fin.last nP))

/-- The index of the fibre of the value `v` of the key at `i` passing the test, the fibres placed at the index `b`. -/
def okIdx (b i : ℕ) (v : Fin nP) : ℕ := labelFibreIdx (okItems keys jB ℓ nP enc okv) b i v.val

/-- The fibres of the directions passing a test are as many as the keys times the values other than the last. -/
theorem length_okFibres : (labelFibreDefs (okItems keys jB ℓ nP enc okv)).length = keys.length * nP := by
  rw [length_labelFibreDefs, okItems, List.map_map]
  simp [Function.comp_def, List.sum_replicate, mul_comm]

/-- **The fibre of the value `v` of the key at `i` is the `i nP + v`-th after the base**: every key has a fibre at every
value other than the last. -/
theorem okIdx_eq (b : ℕ) {i : ℕ} (hi : i ≤ keys.length) (v : Fin nP) :
    okIdx keys jB ℓ nP enc okv b i v = b + i * nP + v := by
  unfold okIdx labelFibreIdx okItems
  rw [← List.map_take, List.map_map]
  simp [Function.comp_def, List.sum_replicate, Nat.min_eq_left hi]

variable (op : Fin q → Fin q → Fin q → Fin q) (dom : (Fin n → Fin q) → Prop) (lab : ℕ → (Fin n → Fin q) → Fin r)
  (dir : ι → (Fin n → Fin q) → Fin (nP + 1))

/-- **The fibres of the directions passing a test have the facts of the fold** (Section 12), as the fibres
of the directions: placed at `b` after the supports of their keys, when on the support of every key its label is its
direction read through the injective code, the support is preserved and the direction is a congruence of it. -/
theorem preFacts_okFibres (pre : FoldDefs r) (b : ℕ) (hb : ∀ k ∈ keys, jB k < b) (henc : Function.Injective enc)
    (hlab : ∀ k ∈ keys, ∀ z, dom z → dir k z ≠ Fin.last _ → lab (ℓ k) z = enc (dir k z))
    (hsupp : ∀ k ∈ keys, ∀ z, FoldRel dom (fun _ _ => False) lab pre (jB k) z ↔ dom z ∧ dir k z ≠ Fin.last _)
    (hpres : ∀ k ∈ keys, PreservesRelation op (fun z => dom z ∧ dir k z ≠ Fin.last _))
    (hcong : ∀ k ∈ keys, LabelCongruence op (fun z => dom z ∧ dir k z ≠ Fin.last _) (dir k)) :
    PreFacts op dom lab pre b (labelFibreDefs (okItems keys jB ℓ nP enc okv)) := by
  refine preFacts_labelFibreDefs op dom lab pre b _ ?_ ?_
  · intro it hit
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hit
    exact hb k hk
  · intro it hit
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hit
    have hrel : FoldRel dom (fun _ _ => False) lab pre (jB k) = fun z => dom z ∧ dir k z ≠ Fin.last _ := by
      funext z
      exact propext (hsupp k hk z)
    simp only
    rw [hrel]
    exact labelCongruence_of_eqOn (hcong k hk) (hpres k hk) henc fun z hz => hlab k hk z hz.1 hz.2

variable (base : ℕ → (Fin n → Fin q) → Prop)

/-- **The relation of the fibre of a value of a direction passing a test**: the part of the domain where the direction
of the key takes the value and the value passes the test, the fibres placed after the supports. -/
theorem foldRel_okIdx (pre₀ rest : FoldDefs r) {i : ℕ} (hi : i < keys.length) (v : Fin nP)
    (hb : jB keys[i] < pre₀.length) (henc : Function.Injective enc)
    (hlab : ∀ z, dom z → dir keys[i] z ≠ Fin.last _ → lab (ℓ keys[i]) z = enc (dir keys[i] z))
    (hsupp : ∀ z, FoldRel dom base lab (pre₀ ++ (labelFibreDefs (okItems keys jB ℓ nP enc okv) ++ rest)) (jB keys[i])
      z ↔ dom z ∧ dir keys[i] z ≠ Fin.last _) (z : Fin n → Fin q) :
    FoldRel dom base lab (pre₀ ++ (labelFibreDefs (okItems keys jB ℓ nP enc okv) ++ rest))
        (okIdx keys jB ℓ nP enc okv pre₀.length i v) z ↔
      dom z ∧ dir keys[i] z = v.castSucc ∧ okv keys[i] v = true := by
  have hi' : i < (okItems keys jB ℓ nP enc okv).length := by
    rw [okItems, List.length_map]
    exact hi
  have hit : (okItems keys jB ℓ nP enc okv)[i] = (jB keys[i], ℓ keys[i], (List.finRange nP).map fun v =>
      if okv keys[i] v then enc v.castSucc else enc (Fin.last nP)) :=
    List.getElem_map _
  have hj : v.val < (okItems keys jB ℓ nP enc okv)[i].2.2.length := by
    rw [hit]
    simp
  have e := foldRel_labelFibreIdx dom lab base pre₀ rest (okItems keys jB ℓ nP enc okv) hi' hj (by rw [hit]; exact hb)
  unfold okIdx
  rw [e]
  simp only [hit, List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta]
  rw [hsupp z]
  constructor
  · rintro ⟨⟨hd, hne⟩, he⟩
    rw [hlab z hd hne] at he
    cases hok : okv keys[i] v
    · rw [hok] at he
      exact absurd (henc he) hne
    · rw [hok] at he
      exact ⟨hd, henc (by simpa using he), rfl⟩
  · rintro ⟨hd, he, hok⟩
    have hne : dir keys[i] z ≠ Fin.last _ := by
      rw [he]
      exact (Fin.castSucc_lt_last v).ne
    refine ⟨⟨hd, hne⟩, ?_⟩
    rw [hlab z hd hne, he, hok]
    rfl

end Tests

end SymPlGH.Evaluation.Odd.Record
