module

public import SymPlGH.Paper.Section14WrapCrossGateCupTyped

/-!
# The readers of the read layers of a crossing wrap, position by position (Lemma 14.51, Lemma 14.36)

In the proof of Lemma 14.51 every letter of the string `Y` of a crossing wrap keeps its number through the crossings
with the colour wires, so at matched slots every reader of the letter at the position `k` of `Y` (or of its dual) in
the gate reads the number `ns k` of the right end of that position. The readers are counted in the order of the reader
slots (`readSlots`), and a string may repeat a letter, so the condition is stated position by position.

* `LayerReads f e ℓ`: the reader at the place `m` of the reader slots of `e` reads `f m`;
* `layerReads_comp`, `layerReads_tensor`, `layerReads_castSource`, `layerReads_of_vals`: its passage;
* `CupLayerReads ns`: nested read cups, two readers per letter, the letter at the position `k` from the outside in
  reading `ns k` (`bandCupsReads_of_cupLayerReads`: the form `BandCupsReads`);
* `crossReadsPat`, `CrossLayerReads n ns`: the read cups and read caps of the crossings, each on `Y Y^∨` (the cup,
  `readsOn` order) and `Y^∨ Y` (the cap), one pair after another (`crossAllReads_of_crossLayerReads`: at one letter,
  the form `CrossAllReads`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Evaluation.Odd.Record SymPlGH.Record.Direct SymPlGH.Paper.StepsDiscs

section Layer

variable {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ}

/-- **The readers of a labelled expression read given numbers, place by place**: the reader at the place `m` of the
reader slots reads `f m`. -/
def LayerReads (f : ℕ → ℕ) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels G readers e) : Prop :=
  ∀ m s, (readSlots e)[m]? = some s → valsAt e ℓ s = f m

/-- **The same reader slots and reader values** give the same condition. -/
theorem layerReads_of_vals {n' : ℕ} {S' : CouponSignature n'} {readers' : Fin n' → ℕ} {u v : List (Fin n)}
    {u' v' : List (Fin n')} {e : Expr S u v} {e' : Expr S' u' v'} {ℓ : Expr.Labels G readers e}
    {ℓ' : Expr.Labels G readers' e'} (hs : readSlots e' = readSlots e) (hv : labelVals e' ℓ' = labelVals e ℓ)
    {f : ℕ → ℕ} (h : LayerReads f e ℓ) : LayerReads f e' ℓ' := by
  intro m s hm
  have := h m s (by rw [← hs]; exact hm)
  unfold valsAt at this ⊢
  rw [hv]
  exact this

/-- The reader slots of a composite or a tensor product, at a place. -/
private theorem getElem?_slots_append {la lb : List ℕ} {k₁ k₂ : ℕ} {m s : ℕ}
    (h : (la.map (· + k₁) ++ lb.map (· + k₂))[m]? = some s) :
    (∃ s', la[m]? = some s' ∧ s = s' + k₁) ∨
      (la.length ≤ m ∧ ∃ s', lb[m - la.length]? = some s' ∧ s = s' + k₂) := by
  by_cases hm : m < la.length
  · left
    rw [List.getElem?_append_left (by simpa using hm), List.getElem?_map] at h
    cases hl : la[m]? with
    | none => rw [hl] at h; cases h
    | some s' => rw [hl] at h; exact ⟨s', rfl, (Option.some.inj h).symm⟩
  · right
    rw [List.getElem?_append_right (by simpa using (Nat.le_of_not_lt hm)), List.length_map,
      List.getElem?_map] at h
    refine ⟨Nat.le_of_not_lt hm, ?_⟩
    cases hl : lb[m - la.length]? with
    | none => rw [hl] at h; cases h
    | some s' => rw [hl] at h; exact ⟨s', rfl, (Option.some.inj h).symm⟩

private theorem getElem?_slots_left {la lb : List ℕ} {k₁ k₂ : ℕ} {m s : ℕ} (h : la[m]? = some s) :
    (la.map (· + k₁) ++ lb.map (· + k₂))[m]? = some (s + k₁) := by
  rw [List.getElem?_append_left (by simpa using (List.getElem?_eq_some_iff.mp h).1), List.getElem?_map, h]
  rfl

private theorem getElem?_slots_right {la lb : List ℕ} {k₁ k₂ : ℕ} {m s : ℕ} (h : lb[m]? = some s) :
    (la.map (· + k₁) ++ lb.map (· + k₂))[m + la.length]? = some (s + k₂) := by
  rw [List.getElem?_append_right (by simp), List.length_map, Nat.add_sub_cancel, List.getElem?_map, h]
  rfl

/-- **A composite**: the readers of the first arm, then those of the second. -/
theorem layerReads_comp {f : ℕ → ℕ} {u v w : List (Fin n)} (a : Expr S u v) (b : Expr S v w)
    (ℓ : Expr.Labels G readers (Expr.comp a b)) :
    LayerReads f (Expr.comp a b) ℓ ↔
      LayerReads f a ℓ.2.1 ∧ LayerReads (fun m => f (m + (readSlots a).length)) b ℓ.2.2 := by
  have hs : readSlots (Expr.comp a b) = (readSlots a).map (· + 1) ++ (readSlots b).map (· + (1 + Expr.arity a)) :=
    rfl
  constructor
  · intro h
    refine ⟨fun m s hm => ?_, fun m s hm => ?_⟩
    · have := h m _ (by rw [hs]; exact getElem?_slots_left hm)
      rwa [valsAt_comp_left a b ℓ (readSlots_lt a _ (List.mem_of_getElem? hm))] at this
    · have := h _ _ (by rw [hs]; exact getElem?_slots_right hm)
      rwa [valsAt_comp_right a b ℓ] at this
  · rintro ⟨ha, hb⟩ m s hm
    rw [hs] at hm
    rcases getElem?_slots_append hm with ⟨s', h', rfl⟩ | ⟨hle, s', h', rfl⟩
    · rw [valsAt_comp_left a b ℓ (readSlots_lt a _ (List.mem_of_getElem? h'))]
      exact ha m s' h'
    · rw [valsAt_comp_right a b ℓ, hb _ _ h']; exact congrArg f (Nat.sub_add_cancel hle)

/-- **A tensor product**: the readers of the left factor, then those of the right. -/
theorem layerReads_tensor {f : ℕ → ℕ} {u v u' v' : List (Fin n)} (a : Expr S u v) (b : Expr S u' v')
    (ℓ : Expr.Labels G readers (Expr.tensor a b)) :
    LayerReads f (Expr.tensor a b) ℓ ↔
      LayerReads f a ℓ.2.1 ∧ LayerReads (fun m => f (m + (readSlots a).length)) b ℓ.2.2 := by
  have hs : readSlots (Expr.tensor a b) =
      (readSlots a).map (· + 1) ++ (readSlots b).map (· + (1 + Expr.arity a)) := rfl
  constructor
  · intro h
    refine ⟨fun m s hm => ?_, fun m s hm => ?_⟩
    · have := h m _ (by rw [hs]; exact getElem?_slots_left hm)
      rwa [valsAt_tensor_left a b ℓ (readSlots_lt a _ (List.mem_of_getElem? hm))] at this
    · have := h _ _ (by rw [hs]; exact getElem?_slots_right hm)
      rwa [valsAt_tensor_right a b ℓ] at this
  · rintro ⟨ha, hb⟩ m s hm
    rw [hs] at hm
    rcases getElem?_slots_append hm with ⟨s', h', rfl⟩ | ⟨hle, s', h', rfl⟩
    · rw [valsAt_tensor_left a b ℓ (readSlots_lt a _ (List.mem_of_getElem? h'))]
      exact ha m s' h'
    · rw [valsAt_tensor_right a b ℓ, hb _ _ h']; exact congrArg f (Nat.sub_add_cancel hle)

/-- **A cast of the source**, at heterogeneously equal labels. -/
theorem layerReads_castSource {f : ℕ → ℕ} {u u' v : List (Fin n)} (hu : u = u') (e : Expr S u v)
    (ℓ : Expr.Labels G readers (castSource hu e)) (ℓ' : Expr.Labels G readers e) (he : HEq ℓ ℓ') :
    LayerReads f (castSource hu e) ℓ ↔ LayerReads f e ℓ' := by
  subst hu
  cases he
  exact Iff.rfl

/-- **A cast of the target**, at heterogeneously equal labels. -/
theorem layerReads_castTarget {f : ℕ → ℕ} {u v v' : List (Fin n)} (hv : v = v') (e : Expr S u v)
    (ℓ : Expr.Labels G readers (castTarget hv e)) (ℓ' : Expr.Labels G readers e) (he : HEq ℓ ℓ') :
    LayerReads f (castTarget hv e) ℓ ↔ LayerReads f e ℓ' := by
  subst hv
  cases he
  exact Iff.rfl

/-- Numbers equal at every place give the same condition. -/
theorem layerReads_congr {f g : ℕ → ℕ} {u v : List (Fin n)} {e : Expr S u v} {ℓ : Expr.Labels G readers e}
    (hfg : ∀ m < (readSlots e).length, f m = g m) (h : LayerReads f e ℓ) : LayerReads g e ℓ :=
  fun m s hm => (h m s hm).trans (hfg m (List.getElem?_eq_some_iff.mp hm).1)

/-- At numbers constant on the places the condition is `CrossAllReads`. -/
theorem crossAllReads_of_layerReads {j : ℕ} {f : ℕ → ℕ} {u v : List (Fin n)} {e : Expr S u v}
    {ℓ : Expr.Labels G readers e} (hf : ∀ m < (readSlots e).length, f m = j) (h : LayerReads f e ℓ) :
    CrossAllReads j e ℓ := by
  intro m hm
  obtain ⟨k, hk, hkm⟩ := List.getElem_of_mem hm
  rw [h k m (by rw [List.getElem?_eq_getElem hk, hkm]), hf k hk]

/-- `CrossAllReads` is the condition at constant numbers. -/
theorem layerReads_of_crossAllReads {j : ℕ} {u v : List (Fin n)} {e : Expr S u v} {ℓ : Expr.Labels G readers e}
    (h : CrossAllReads j e ℓ) : LayerReads (fun _ => j) e ℓ :=
  fun _ _ hm => h _ (List.mem_of_getElem? hm)

/-! ## Nested read cups -/

/-- **The readers of nested read cups read the numbers of their positions**: two readers per letter, the letter at
the position `k` (from the outside in) reading `ns k`. -/
def CupLayerReads (ns : ℕ → ℕ) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels G readers e) : Prop :=
  LayerReads (fun m => ns (m / 2)) e ℓ

variable {ι : Type} {fa fb : ι → Fin n} (rc : ∀ x, Expr S [] [fa x, fb x])

/-- **Nested read cups with two readers per letter**: the position-by-position condition is `BandCupsReads`. -/
theorem bandCupsReads_of_cupLayerReads (hrc : ∀ x, (readSlots (rc x)).length = 2) :
    ∀ (Xs : List ι) (ns : ℕ → ℕ) (ν : Expr.Labels G readers (bandCupE rc Xs)),
      CupLayerReads ns (bandCupE rc Xs) ν → BandCupsReads rc Xs ns ν
  | [], _, _, _ => trivial
  | [x], ns, ν, h => by
      change LayerReads _ (rc x) ν at h
      refine crossAllReads_of_layerReads (f := fun m => ns (m / 2)) (j := ns 0) (fun m hm => ?_) h
      rw [hrc x] at hm
      simp only [Nat.div_eq_of_lt hm]
  | x :: x' :: X, ns, ν, h => by
      change LayerReads _ (Expr.comp (rc x) (Expr.tensor (Expr.id [fa x])
        (Expr.tensor (bandCupE rc (x' :: X)) (Expr.id [fb x])))) ν at h
      obtain ⟨h1, h2⟩ := (layerReads_comp _ _ ν).mp h
      obtain ⟨-, h3⟩ := (layerReads_tensor _ _ ν.2.2).mp h2
      obtain ⟨h4, -⟩ := (layerReads_tensor _ _ ν.2.2.2.2).mp h3
      refine ⟨crossAllReads_of_layerReads (fun m hm => ?_) h1,
        bandCupsReads_of_cupLayerReads hrc (x' :: X) _ _ (layerReads_congr (fun m _ => ?_) h4)⟩
      · rw [hrc x] at hm
        simp only [Nat.div_eq_of_lt hm]
      · simp only [readSlots, List.length_nil, Nat.add_zero, hrc x]
        congr 1
        omega

/-! ## The read cups and read caps of the crossings -/

/-- **The numbers read by the read layers of the crossings of a string of `n` letters**, place by place: the read cup
of the string reads `Y Y^∨` (the position `k`, then the positions from `n - 1` down to `0`), the read cap reads
`Y^∨ Y` (the positions from `n - 1` down to `0`, then the position `k`), one pair after another. -/
def crossReadsPat (n : ℕ) (ns : ℕ → ℕ) (m : ℕ) : ℕ :=
  if m % (4 * n) < n then ns (m % (4 * n))
  else if m % (4 * n) < 2 * n then ns (2 * n - 1 - m % (4 * n))
  else if m % (4 * n) < 3 * n then ns (3 * n - 1 - m % (4 * n))
  else ns (m % (4 * n) - 3 * n)

/-- **The readers of the read layers of the crossings of a string read the numbers of their positions** (Lemma
14.51): for a string of `len` letters, the reader at the place `m` reads `crossReadsPat len ns m`. -/
def CrossLayerReads (len : ℕ) (ns : ℕ → ℕ) {u v : List (Fin n)} (e : Expr S u v)
    (ℓ : Expr.Labels G readers e) : Prop :=
  LayerReads (crossReadsPat len ns) e ℓ

/-- At one letter every place reads the number of the letter. -/
theorem crossReadsPat_one (ns : ℕ → ℕ) (m : ℕ) : crossReadsPat 1 ns m = ns 0 := by
  unfold crossReadsPat
  have h : m % (4 * 1) < 4 := Nat.mod_lt _ (by norm_num)
  split_ifs <;> congr 1 <;> omega

/-- **At one letter** the condition is `CrossAllReads` at the number of the letter. -/
theorem crossAllReads_of_crossLayerReads {ns : ℕ → ℕ} {u v : List (Fin n)} {e : Expr S u v}
    {ℓ : Expr.Labels G readers e} (h : CrossLayerReads 1 ns e ℓ) : CrossAllReads (ns 0) e ℓ :=
  crossAllReads_of_layerReads (fun m _ => crossReadsPat_one ns m) h

/-- **At one letter** `CrossAllReads` at the number of the letter gives the condition. -/
theorem crossLayerReads_of_crossAllReads {ns : ℕ → ℕ} {u v : List (Fin n)} {e : Expr S u v}
    {ℓ : Expr.Labels G readers e} (h : CrossAllReads (ns 0) e ℓ) : CrossLayerReads 1 ns e ℓ :=
  layerReads_congr (fun m _ => (crossReadsPat_one ns m).symm) (layerReads_of_crossAllReads h)

end Layer

end SymPlGH.Paper.Section14Record
