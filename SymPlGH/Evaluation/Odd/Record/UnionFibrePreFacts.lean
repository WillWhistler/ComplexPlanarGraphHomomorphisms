module

public import SymPlGH.Evaluation.Odd.Record.Row.RowPreDefs
public import SymPlGH.Evaluation.Summation.UnionFibreDefs

/-!
# The facts of the fold at the unions of the fibres of tables

Lemma 14.36 (the decoration clause), with the facts of the definitions before
the nodes of Section 12.

The unions of the fibres of tables at a list of keys (`unionBlocks`) placed at their start have the facts of the fold
(`preFacts_unionBlocks`) when every table of a key is earlier, the relation of every union is preserved and every
fibre is the fibre of a label congruence on its table: their pieces name only the earlier fibres of their block, their
fibres the tables.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Core
open SymPlGH.Evaluation.Summation (FramePiece FoldDefs FoldDef FoldRel unionFibreDefs unionBlocks
  length_unionFibreDefs unionFibreDefs_getElem?_fibre unionFibreDefs_getElem?_union flatMap_range_drop_take
  length_unionBlocks)

variable {r : ℕ} {κ : Type} (nG nt : ℕ) (tabAt : κ → ℕ → Fin nG → ℕ) (ℓAt : κ → ℕ) (code : Fin nG → Fin r) (dk : κ)

/-- **A definition of the unions** at a list of keys is the definition of its place in its block. -/
theorem unionBlocks_getElem? (keys : List κ) (s : ℕ) {j : ℕ} (hj : j < keys.length * nt * (nG + 1)) :
    (unionBlocks nG nt tabAt ℓAt code dk keys s)[j]? =
      (unionFibreDefs nG (s + j / (nG + 1) * (nG + 1)) (tabAt (keys.getD (j / (nG + 1) / nt) dk) (j / (nG + 1) % nt))
        (ℓAt (keys.getD (j / (nG + 1) / nt) dk)) code)[j % (nG + 1)]? := by
  have hjb : j / (nG + 1) < keys.length * nt := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    exact hj
  have hf := flatMap_range_drop_take (fun j => unionFibreDefs nG (s + j * (nG + 1))
    (tabAt (keys.getD (j / nt) dk) (j % nt)) (ℓAt (keys.getD (j / nt) dk)) code) (nG + 1)
    (fun j => length_unionFibreDefs _ _ _ _ _) (keys.length * nt) (j / (nG + 1)) hjb
  have e := congrArg (fun l => l[j % (nG + 1)]?) hf
  simp only [List.getElem?_take, Nat.mod_lt _ (show 0 < nG + 1 by omega), ↓reduceIte, List.getElem?_drop] at e
  rw [← e, Nat.div_add_mod' j (nG + 1)]
  rfl

variable {n d : ℕ} {op : Fin d → Fin d → Fin d → Fin d} {dom : (Fin n → Fin d) → Prop}
  {lab : ℕ → (Fin n → Fin d) → Fin r} {pre : FoldDefs r}

/-- **The unions of the fibres of tables have the facts of the fold at their start** when every table of a key is
earlier, the relation of every union is preserved and every fibre is a fibre of a label congruence on its table. -/
theorem preFacts_unionBlocks (keys : List κ) (s₀ : ℕ) (htab : ∀ a ∈ keys, ∀ t < nt, ∀ m, tabAt a t m < s₀)
    (hclosed : ∀ i < keys.length, ∀ t < nt,
      PreservesRelation op (FoldRel dom (fun _ _ => False) lab pre (s₀ + (i * nt + t) * (nG + 1) + nG)))
    (hcong : ∀ i < keys.length, ∀ t < nt, ∀ m : Fin nG,
      LabelCongruence op (FoldRel dom (fun _ _ => False) lab pre (tabAt (keys.getD i dk) t m))
        (lab (ℓAt (keys.getD i dk)))) :
    PreFacts op dom lab pre s₀ (unionBlocks nG nt tabAt ℓAt code dk keys s₀) := by
  have hlenU := length_unionBlocks nG nt tabAt ℓAt code dk keys s₀
  -- the shape of every definition
  have shape : ∀ j (h : j < (unionBlocks nG nt tabAt ℓAt code dk keys s₀).length),
      (j % (nG + 1) < nG ∧ ∃ m : Fin nG, (unionBlocks nG nt tabAt ℓAt code dk keys s₀)[j] =
        ([], some (tabAt (keys.getD (j / (nG + 1) / nt) dk) (j / (nG + 1) % nt) m,
          ℓAt (keys.getD (j / (nG + 1) / nt) dk), code m))) ∨
      (j % (nG + 1) = nG ∧ (unionBlocks nG nt tabAt ℓAt code dk keys s₀)[j] =
        (List.ofFn fun i : Fin nG => (([] : List ℕ), [s₀ + j / (nG + 1) * (nG + 1) + (i : ℕ)]), none)) := by
    intro j h
    have e := unionBlocks_getElem? nG nt tabAt ℓAt code dk keys s₀ (j := j) (by rw [← hlenU]; exact h)
    rw [List.getElem?_eq_getElem h] at e
    have hk := Nat.mod_lt j (show 0 < nG + 1 by omega)
    by_cases hkn : j % (nG + 1) < nG
    · left
      refine ⟨hkn, ⟨j % (nG + 1), hkn⟩, ?_⟩
      have e' := unionFibreDefs_getElem?_fibre nG (s₀ + j / (nG + 1) * (nG + 1))
        (tabAt (keys.getD (j / (nG + 1) / nt) dk) (j / (nG + 1) % nt)) (ℓAt (keys.getD (j / (nG + 1) / nt) dk)) code
        ⟨j % (nG + 1), hkn⟩
      simp only at e'
      rw [e'] at e
      exact Option.some.inj e
    · right
      have hkn' : j % (nG + 1) = nG := by omega
      refine ⟨hkn', ?_⟩
      rw [hkn', unionFibreDefs_getElem?_union] at e
      exact Option.some.inj e
  have hdecomp : ∀ j, j = j / (nG + 1) * (nG + 1) + j % (nG + 1) := fun j => (Nat.div_add_mod' j (nG + 1)).symm
  have hblk : ∀ j (h : j < (unionBlocks nG nt tabAt ℓAt code dk keys s₀).length),
      j / (nG + 1) / nt < keys.length ∧ j / (nG + 1) % nt < nt := by
    intro j h
    rw [hlenU] at h
    have h1 : j / (nG + 1) < keys.length * nt := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      exact h
    have hnt : 0 < nt := by
      rcases Nat.eq_zero_or_pos nt with h0 | h0
      · rw [h0, Nat.mul_zero] at h1
        exact absurd h1 (Nat.not_lt_zero _)
      · exact h0
    exact ⟨by rw [Nat.div_lt_iff_lt_mul hnt]; exact h1, Nat.mod_lt _ hnt⟩
  refine ⟨fun j h pc hpc => ?_, fun j h ref href => ?_, fun j h hn => ?_, fun j h ref href => ?_⟩
  · rcases shape j h with ⟨-, m, e⟩ | ⟨hk, e⟩
    · rw [e] at hpc
      simp at hpc
    · rw [e] at hpc
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hpc
      refine ⟨rfl, fun i' hi' => ?_⟩
      simp only [List.mem_singleton] at hi'
      have h1 := hdecomp j
      have h2 := i.isLt
      rw [hk] at h1
      generalize j / (nG + 1) * (nG + 1) = Q at h1 hi'
      omega
  · rcases shape j h with ⟨-, m, e⟩ | ⟨-, e⟩
    · rw [e] at href
      simp only [Option.mem_def, Option.some.injEq] at href
      rw [← href]
      obtain ⟨hi, ht⟩ := hblk j h
      rw [List.getD_eq_getElem _ _ hi]
      exact Nat.lt_of_lt_of_le (htab _ (List.getElem_mem hi) _ ht _) (Nat.le_add_right _ _)
    · rw [e] at href
      simp at href
  · rcases shape j h with ⟨-, m, e⟩ | ⟨hk, -⟩
    · rw [e] at hn
      simp at hn
    · obtain ⟨hi, ht⟩ := hblk j h
      have hj : j = (j / (nG + 1) / nt * nt + j / (nG + 1) % nt) * (nG + 1) + nG := by
        rw [Nat.div_add_mod' (j / (nG + 1)) nt]
        have h1 := hdecomp j
        rw [hk] at h1
        exact h1
      have e : s₀ + j = s₀ + (j / (nG + 1) / nt * nt + j / (nG + 1) % nt) * (nG + 1) + nG := by
        rw [Nat.add_assoc, ← hj]
      rw [e]
      exact hclosed _ hi _ ht
  · rcases shape j h with ⟨-, m, e⟩ | ⟨-, e⟩
    · rw [e] at href
      simp only [Option.mem_def, Option.some.injEq] at href
      rw [← href]
      obtain ⟨hi, ht⟩ := hblk j h
      exact hcong _ hi _ ht m
    · rw [e] at href
      simp at href

end SymPlGH.Evaluation.Odd.Record
