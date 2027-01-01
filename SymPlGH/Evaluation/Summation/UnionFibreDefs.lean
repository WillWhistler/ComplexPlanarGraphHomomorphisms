module

public import SymPlGH.Evaluation.Summation.FrameFold

/-!
# A union of fibres of tables

See Lemma 14.36 (the decoration clause: the union over the values `k` of a label of the fibre `{τ = k}` intersected
with the table at the member `k`: at a decoration each value fibre is intersected with the child table at the composed
key, and their union is taken), with the definitions by unions and by fibres of Lemma 12.9.

At a start `s`, one fibre definition per value `i < nG`, the fibre of the label `ℓ` at the code of `i` on the table
`tabAt i`, then one definition, the union of the fibres (`unionFibreDefs`). Placed at `s` among the definitions of a
fold with every table earlier, the union is the domain where some table `tabAt i` holds with the label `ℓ` at the code
of `i` (`foldRel_unionFibre`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Summation

section Union

variable {r : ℕ} (nG s : ℕ) (tabAt : Fin nG → ℕ) (ℓ : ℕ) (code : Fin nG → Fin r)

/-- **The union of the fibres of tables** at the start `s`: the fibre of the label `ℓ` at the code of every value on
its table, then the union of these fibres. -/
def unionFibreDefs : FoldDefs r :=
  (List.ofFn fun i : Fin nG => (([] : List FramePiece), some (tabAt i, ℓ, code i))) ++
    [(List.ofFn fun i : Fin nG => (([] : List ℕ), [s + (i : ℕ)]), none)]

/-- The union fibre definitions have one entry per fibre and one for the union. -/
theorem length_unionFibreDefs : (unionFibreDefs nG s tabAt ℓ code).length = nG + 1 := by
  simp [unionFibreDefs]

/-- The definition at index `i < nG` is the fibre definition with table `tabAt i` and code `code
    i`. -/
theorem unionFibreDefs_getElem?_fibre (i : Fin nG) :
    (unionFibreDefs nG s tabAt ℓ code)[(i : ℕ)]? = some ([], some (tabAt i, ℓ, code i)) := by
  unfold unionFibreDefs
  rw [List.getElem?_append_left (by simp)]
  simp

/-- The definition at index `nG` is the union of the `nG` fibre relations, with no fibre reference. -/
theorem unionFibreDefs_getElem?_union :
    (unionFibreDefs nG s tabAt ℓ code)[nG]? =
      some (List.ofFn fun i : Fin nG => (([] : List ℕ), [s + (i : ℕ)]), none) := by
  unfold unionFibreDefs
  rw [List.getElem?_append_right (by simp)]
  simp

variable {n d : ℕ} (dom : (Fin n → Fin d) → Prop) (base : ℕ → (Fin n → Fin d) → Prop)
  (lab : ℕ → (Fin n → Fin d) → Fin r)

/-- **The union of the fibres of tables** placed at `s` among the definitions of a fold, every table earlier: the
domain where a table `tabAt i` holds and the label `ℓ` is the code of `i`. -/
theorem foldRel_unionFibre (defs : FoldDefs r)
    (hblk : (defs.drop s).take (nG + 1) = unionFibreDefs nG s tabAt ℓ code) (hlen : s + nG < defs.length)
    (htab : ∀ i, tabAt i < s) (z : Fin n → Fin d) :
    FoldRel dom base lab defs (s + nG) z ↔
      dom z ∧ ∃ i : Fin nG, FoldRel dom base lab defs (tabAt i) z ∧ lab ℓ z = code i := by
  have hget : ∀ k, k ≤ nG → defs[s + k]? = (unionFibreDefs nG s tabAt ℓ code)[k]? := by
    intro k hk
    have e := congrArg (fun l => l[k]?) hblk
    simp only [List.getElem?_take, List.getElem?_drop, show k < nG + 1 by omega, ↓reduceIte] at e
    exact e
  have hfib : ∀ i : Fin nG, FoldRel dom base lab defs (s + i) =
      fun z => FoldRel dom base lab defs (tabAt i) z ∧ lab ℓ z = code i := by
    intro i
    have hi : s + i < defs.length := by omega
    have e := hget i (by omega)
    rw [unionFibreDefs_getElem?_fibre, List.getElem?_eq_getElem hi] at e
    refine foldRel_fibre dom base lab defs hi (ref := (tabAt i, ℓ, code i)) ?_ ?_
    · rw [Option.some.inj e]
    · have := htab i
      simp only
      omega
  have e := hget nG le_rfl
  rw [unionFibreDefs_getElem?_union, List.getElem?_eq_getElem hlen] at e
  rw [foldRel_eq dom base lab defs hlen, Option.some.inj e, foldDefRel_none]
  simp only [DefRel, FramePieceRel, List.mem_ofFn]
  constructor
  · rintro ⟨pc, ⟨i, rfl⟩, hd, -, hz⟩
    simp only [List.mem_singleton, forall_eq] at hz
    refine ⟨hd, i, ?_⟩
    rw [getD_foldRels_take dom base lab defs (by omega) (by omega), hfib i] at hz
    exact hz
  · rintro ⟨hd, i, hz⟩
    refine ⟨_, ⟨i, rfl⟩, hd, by simp, ?_⟩
    simp only [List.mem_singleton, forall_eq]
    rw [getD_foldRels_take dom base lab defs (by omega) (by omega), hfib i]
    exact hz

end Union

/-! ## The blocks of the unions at a list of keys -/

section Blocks

/-- **A block of a concatenation of pieces of one length** is its piece. -/
theorem flatMap_range_drop_take {α : Type} (f : ℕ → List α) (w : ℕ) (hw : ∀ j, (f j).length = w) (n : ℕ) :
    ∀ k < n, (((List.range n).flatMap f).drop (k * w)).take w = f k := by
  have hlen : ∀ m, ((List.range m).flatMap f).length = m * w := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp [hw, Nat.succ_mul]
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
      intro k hk
      rw [List.range_succ, List.flatMap_append]
      by_cases hkn : k < n
      · have h1 : k * w + w ≤ ((List.range n).flatMap f).length := by
          rw [hlen]
          have := Nat.mul_le_mul_right w hkn
          rw [Nat.succ_mul] at this
          omega
        rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by
          rw [List.length_drop]; omega)]
        exact ih k hkn
      · have hk' : k = n := by omega
        subst hk'
        rw [List.drop_append_of_le_length (by rw [hlen]), List.drop_eq_nil_of_le (by rw [hlen]), List.nil_append]
        simp [hw]

variable {r : ℕ} {κ : Type} (nG nt : ℕ) (tabAt : κ → ℕ → Fin nG → ℕ) (ℓAt : κ → ℕ) (code : Fin nG → Fin r) (dk : κ)

/-- **The unions of the fibres of tables at a list of keys**, from the start `s`: for every key and every table
`t < nt`, the union at the start `s + j · (nG + 1)` of its number `j = i · nt + t`, of the fibres of the label of the
key on the tables of the key at `t`. -/
def unionBlocks (keys : List κ) (s : ℕ) : FoldDefs r :=
  (List.range (keys.length * nt)).flatMap fun j =>
    unionFibreDefs nG (s + j * (nG + 1)) (tabAt (keys.getD (j / nt) dk) (j % nt)) (ℓAt (keys.getD (j / nt) dk)) code

/-- The union blocks have one entry per key. -/
theorem length_unionBlocks (keys : List κ) (s : ℕ) :
    (unionBlocks nG nt tabAt ℓAt code dk keys s).length = keys.length * nt * (nG + 1) := by
  unfold unionBlocks
  rw [List.length_flatMap]
  induction (keys.length * nt) with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih]; simp [length_unionFibreDefs, Nat.succ_mul]

/-- **The block of a key and a table** among the unions placed at `s₀`: the union of the fibres of the label of the
key on its tables at the table, at its start. -/
theorem unionBlocks_block (defs : FoldDefs r) (keys : List κ) (s₀ : ℕ)
    (hblk : (defs.drop s₀).take (keys.length * nt * (nG + 1)) = unionBlocks nG nt tabAt ℓAt code dk keys s₀)
    {i t : ℕ} (hi : i < keys.length) (ht : t < nt) :
    (defs.drop (s₀ + (i * nt + t) * (nG + 1))).take (nG + 1) =
      unionFibreDefs nG (s₀ + (i * nt + t) * (nG + 1)) (tabAt keys[i] t) (ℓAt keys[i]) code := by
  have hj : i * nt + t < keys.length * nt := by
    have := Nat.mul_le_mul_right nt (Nat.succ_le_of_lt hi)
    rw [Nat.succ_mul] at this
    omega
  have hle : (i * nt + t) * (nG + 1) + (nG + 1) ≤ keys.length * nt * (nG + 1) := by
    have := Nat.mul_le_mul_right (nG + 1) (Nat.succ_le_of_lt hj)
    rw [Nat.succ_mul] at this
    exact this
  have hf := flatMap_range_drop_take (fun j => unionFibreDefs nG (s₀ + j * (nG + 1))
    (tabAt (keys.getD (j / nt) dk) (j % nt)) (ℓAt (keys.getD (j / nt) dk)) code) (nG + 1)
    (fun j => length_unionFibreDefs _ _ _ _ _) (keys.length * nt) (i * nt + t) hj
  have hdiv : (i * nt + t) / nt = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ht, Nat.zero_add]
  have hmod : (i * nt + t) % nt = t := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]
  simp only [hdiv, hmod, List.getD_eq_getElem _ _ hi] at hf
  rw [← hf]
  change _ = ((unionBlocks nG nt tabAt ℓAt code dk keys s₀).drop ((i * nt + t) * (nG + 1))).take (nG + 1)
  rw [← hblk, List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop, Nat.add_comm]

variable {n d : ℕ} (dom : (Fin n → Fin d) → Prop) (base : ℕ → (Fin n → Fin d) → Prop)
  (lab : ℕ → (Fin n → Fin d) → Fin r)

/-- **The union at a key and a table** among the unions placed at `s₀`, every table of a key earlier: the domain
where a table of the key at the table holds with the label of the key at the code of its value. -/
theorem foldRel_unionBlocks (defs : FoldDefs r) (keys : List κ) (s₀ : ℕ)
    (hblk : (defs.drop s₀).take (keys.length * nt * (nG + 1)) = unionBlocks nG nt tabAt ℓAt code dk keys s₀)
    (hlen : s₀ + keys.length * nt * (nG + 1) ≤ defs.length) (htab : ∀ a ∈ keys, ∀ t < nt, ∀ m, tabAt a t m < s₀)
    {i t : ℕ} (hi : i < keys.length) (ht : t < nt) (z : Fin n → Fin d) :
    FoldRel dom base lab defs (s₀ + (i * nt + t) * (nG + 1) + nG) z ↔
      dom z ∧ ∃ m : Fin nG, FoldRel dom base lab defs (tabAt keys[i] t m) z ∧ lab (ℓAt keys[i]) z = code m := by
  have hj : i * nt + t < keys.length * nt := by
    have := Nat.mul_le_mul_right nt (Nat.succ_le_of_lt hi)
    rw [Nat.succ_mul] at this
    omega
  have hle : (i * nt + t) * (nG + 1) + (nG + 1) ≤ keys.length * nt * (nG + 1) := by
    have := Nat.mul_le_mul_right (nG + 1) (Nat.succ_le_of_lt hj)
    rw [Nat.succ_mul] at this
    exact this
  exact foldRel_unionFibre nG _ (tabAt keys[i] t) (ℓAt keys[i]) code dom base lab defs
    (unionBlocks_block nG nt tabAt ℓAt code dk defs keys s₀ hblk hi ht) (by omega)
    (fun m => Nat.lt_of_lt_of_le (htab _ (List.getElem_mem hi) _ ht m) (Nat.le_add_right _ _)) z

end Blocks

end SymPlGH.Evaluation.Summation
