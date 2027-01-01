module

public import SymPlGH.Paper.Section14RecordPlusEntryValueProgramsPath

/-!
# The regions of the bands of an expression (Section 14.10, Lemma 14.47; Lemma 14.37)

The letters of the input of the second arm `g` of a composite are read by the leaves reached from `g` through the first
arms of composites and both arms of tensor products: the **region** of the composite. Listed from left to right with
the lengths of their inputs and the product of the factors of the tensor products whose first arms lead to them
(`regionL`), they give the pair of the band of every letter `k`: the leaf whose input holds the letter `k`
(`cumLookup`) carries `pathV` (`cumLookup_regionL`).

One pass over the expression lists all its leaves, left to right, each with its number, its right lift, its region
(the composite, by its place in `compInfo`, or `none` for the region of the whole expression), its product and its
tokens (`emitT`). The leaves of the region of the composite `i` are those labelled `some i` (`filterMap_emitT_compInfo`),
those of the whole expression those labelled `none` (`filterMap_emitT_root`); the leaves with their numbers and right
lifts are `leafInfo` (`map_emitT`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Regions

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a} {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))}
  (hτ : SlotTwist T A act R₀.readerCount hreaders τ) {d : ℕ} (code : RT.Perms ↪ Fin d)
  (inProgram outP : CExpr R₀.signature → H) (ws : WordProgram)

/-- The number of composites of an expression. -/
def nComps {n : ℕ} {S : CouponSignature n} : CExpr S → ℕ
  | .comp f g => nComps f + nComps g + 1
  | .tensor f g => nComps f + nComps g
  | _ => 0

/-- **The leaves of a region** from the node `c` at the right lift `ρ`, its first variable `vb` and the product `acc`
of the factors above it: left to right, the length of the input of each leaf with its product. -/
def regionL (y : List (Fin d)) : H → ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H → CExpr R₀.signature →
    List (ℕ × RT.Perms ⋊[actHom hτ.act hτ.mul] H)
  | ρ, vb, acc, .tensor f g =>
      regionL y (permLift (outP g) ρ) vb (tensorFactor hτ code inProgram outP y ρ f g vb * acc) f ++
        regionL y ρ (vb + nVars f) acc g
  | ρ, vb, acc, .comp f _ => regionL y ρ vb acc f
  | _, _, acc, c => [(inLen ws c, acc)]

/-- **The entry of a list of lengths holding the place `k`**, the places counted along the lengths. -/
def cumLookup {V : Type} : List (ℕ × V) → ℕ → Option V
  | [], _ => none
  | (l, a) :: rest, k => if k < l then some a else cumLookup rest (k - l)

theorem cumLookup_append {V : Type} : ∀ (l₁ l₂ : List (ℕ × V)) (k : ℕ),
    cumLookup (l₁ ++ l₂) k =
      if k < (l₁.map Prod.fst).sum then cumLookup l₁ k else cumLookup l₂ (k - (l₁.map Prod.fst).sum)
  | [], l₂, k => by simp [cumLookup]
  | (l, a) :: rest, l₂, k => by
      simp only [List.cons_append, cumLookup, List.map_cons, List.sum_cons]
      by_cases hk : k < l
      · simp [hk, show k < l + (rest.map Prod.fst).sum by omega]
      · simp only [hk, ite_false]
        rw [cumLookup_append rest l₂ (k - l)]
        by_cases h2 : k - l < (rest.map Prod.fst).sum
        · simp [h2, show k < l + (rest.map Prod.fst).sum by omega]
        · simp [h2, show ¬ k < l + (rest.map Prod.fst).sum by omega, Nat.sub_sub]

theorem sum_regionL (y : List (Fin d)) : ∀ (ρ : H) (vb : ℕ) (acc : RT.Perms ⋊[actHom hτ.act hτ.mul] H)
    (c : CExpr R₀.signature), ((regionL hτ code inProgram outP ws y ρ vb acc c).map Prod.fst).sum = inLen ws c
  | ρ, vb, acc, .tensor f g => by
      simp [regionL, inLen, sum_regionL y _ _ _ f, sum_regionL y _ _ _ g]
  | ρ, vb, acc, .comp f g => by simp [regionL, inLen, sum_regionL y _ _ _ f]
  | _, _, _, .occ _ | _, _, _, .read _ | _, _, _, .select _ | _, _, _, .table _ _ _ | _, _, _, .identity _
  | _, _, _, .cup _ | _, _, _, .cap _ => by simp [regionL]

/-- **The leaf of a region holding the letter `k` carries the pair of the band of the letter**, times the product
above the region. -/
theorem cumLookup_regionL (y : List (Fin d)) : ∀ (ρ : H) (vb : ℕ) (acc : RT.Perms ⋊[actHom hτ.act hτ.mul] H)
    (c : CExpr R₀.signature) (k : ℕ),
    cumLookup (regionL hτ code inProgram outP ws y ρ vb acc c) k =
      if k < inLen ws c then some (pathV hτ code inProgram outP ws y ρ c vb k * acc) else none
  | ρ, vb, acc, .tensor f g, k => by
      simp only [regionL]
      rw [cumLookup_append, sum_regionL, cumLookup_regionL y _ _ _ f, cumLookup_regionL y _ _ _ g]
      by_cases hk : k < inLen ws f
      · simp [hk, inLen, pathV, mul_assoc, show k < inLen ws f + inLen ws g by omega]
      · simp only [hk, ite_false, inLen, pathV]
        by_cases h2 : k - inLen ws f < inLen ws g
        · simp [h2, show k < inLen ws f + inLen ws g by omega]
        · simp [h2, show ¬ k < inLen ws f + inLen ws g by omega]
  | ρ, vb, acc, .comp f g, k => by
      simp only [regionL, inLen, pathV]
      exact cumLookup_regionL y ρ vb acc f k
  | _, _, _, .occ _, k | _, _, _, .read _, k | _, _, _, .select _, k | _, _, _, .table _ _ _, k
  | _, _, _, .identity _, k | _, _, _, .cup _, k | _, _, _, .cap _, k => by
      simp [regionL, cumLookup, pathV]

/-- **Shifting the variables is dropping the text tuple.** -/
theorem regionL_drop (y : List (Fin d)) (m : ℕ) : ∀ (ρ : H) (vb : ℕ) (acc : RT.Perms ⋊[actHom hτ.act hτ.mul] H)
    (c : CExpr R₀.signature),
    regionL hτ code inProgram outP ws y ρ (m + vb) acc c = regionL hτ code inProgram outP ws (y.drop m) ρ vb acc c
  | ρ, vb, acc, .tensor f g => by
      have ht : tensorFactor hτ code inProgram outP y ρ f g (m + vb) = tensorFactor hτ code inProgram outP (y.drop m) ρ f g vb := by
        simp only [tensorFactor, List.drop_drop, Nat.add_assoc]
      simp only [regionL, ht, regionL_drop y m _ vb _ f, Nat.add_assoc, regionL_drop y m _ (vb + nVars f) _ g]
  | ρ, vb, acc, .comp f g => by simp only [regionL, regionL_drop y m ρ vb acc f]
  | _, _, _, .occ _ | _, _, _, .read _ | _, _, _, .select _ | _, _, _, .table _ _ _ | _, _, _, .identity _
  | _, _, _, .cup _ | _, _, _, .cap _ => rfl

/-! ## The leaves with their regions -/

variable (H) in
/-- A leaf with its region: its number, its right lift, its region, its product and its tokens. -/
abbrev LeafE (V : Type) := ℕ × H × Option ℕ × V × List CToken

/-- **The leaves of an expression with their regions**, left to right: at the right lift `ρ`, the first variable `vb`,
the first leaf `o`, the region `b` and its product `acc` above the node, and the place `rank` of its first composite
in `compInfo`. The second arm of the composite of place `rank` opens the region `some rank`. -/
def emitT (y : List (Fin d)) : H → ℕ → ℕ → Option ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H → ℕ →
    CExpr R₀.signature → List (LeafE H (RT.Perms ⋊[actHom hτ.act hτ.mul] H))
  | ρ, vb, o, b, acc, rank, .comp f g =>
      emitT y ρ vb o b acc (rank + 1) f ++
        emitT y ρ (vb + nVars f) (o + leafCount f) (some rank) 1 (rank + 1 + nComps f) g
  | ρ, vb, o, b, acc, rank, .tensor f g =>
      emitT y (permLift (outP g) ρ) vb o b (tensorFactor hτ code inProgram outP y ρ f g vb * acc) rank f ++
        emitT y ρ (vb + nVars f) (o + leafCount f) b acc (rank + nComps f) g
  | ρ, _, o, b, acc, _, c => [(o, ρ, b, acc, c.tokens)]

/-- The length of the input of a leaf from its tokens. -/
def lenOfToks (ts : List CToken) : ℕ :=
  match ts with
  | (0, k, _, _) :: _ => if h : k < R₀.signature.coupons then (R₀.signature.input ⟨k, h⟩).length else 0
  | (1, _, _, _) :: _ => 1
  | (2, _, s, _) :: _ => (portWordAt ws s).length
  | (3, _, w, _) :: _ => (portWordAt ws w).length
  | (5, _, w, _) :: _ => (portWordAt ws w).length + (portWordAt ws w).length
  | (6, _, _, _) :: rest => rest.length
  | _ => 0

theorem lenOfToks_leaf : ∀ c : CExpr R₀.signature, (∀ f g, c ≠ .comp f g) → (∀ f g, c ≠ .tensor f g) →
    lenOfToks (R₀ := R₀) ws c.tokens = inLen ws c
  | .occ k, _, _ => by simp [CExpr.tokens, lenOfToks, inLen, k.isLt]
  | .read _, _, _ => rfl
  | .select ls, _, _ => by simp [CExpr.tokens, lenOfToks, inLen]
  | .table _ _ _, _, _ => rfl
  | .identity _, _, _ => rfl
  | .cup _, _, _ => rfl
  | .cap _, _, _ => rfl
  | .comp f g, h, _ => absurd rfl (h f g)
  | .tensor f g, _, h => absurd rfl (h f g)

/-- The length and product of a leaf of the region `b`. -/
def selRegion (b : Option ℕ) (le : LeafE H (RT.Perms ⋊[actHom hτ.act hτ.mul] H)) :
    Option (ℕ × RT.Perms ⋊[actHom hτ.act hτ.mul] H) :=
  if le.2.2.1 = b then some (lenOfToks (R₀ := R₀) ws le.2.2.2.2, le.2.2.2.1) else none

theorem length_compInfo : ∀ (ρ : H) (c : CExpr R₀.signature) (vb o : ℕ),
    (compInfo (outP := outP) ρ c vb o).length = nComps c
  | ρ, .comp f g, vb, o => by
      simp [compInfo, nComps, length_compInfo ρ f, length_compInfo ρ g]
  | ρ, .tensor f g, vb, o => by simp [compInfo, nComps, length_compInfo _ f, length_compInfo ρ g]
  | _, .occ _, _, _ | _, .read _, _, _ | _, .select _, _, _ | _, .table _ _ _, _, _ | _, .identity _, _, _
  | _, .cup _, _, _ | _, .cap _, _, _ => rfl

/-- **The regions of the leaves**: the region above, or a composite of the expression. -/
theorem band_emitT (y : List (Fin d)) : ∀ (ρ : H) (vb o : ℕ) (b : Option ℕ)
    (acc : RT.Perms ⋊[actHom hτ.act hτ.mul] H) (rank : ℕ) (c : CExpr R₀.signature),
    ∀ le ∈ emitT hτ code inProgram outP y ρ vb o b acc rank c,
      le.2.2.1 = b ∨ ∃ r, le.2.2.1 = some r ∧ rank ≤ r ∧ r < rank + nComps c
  | ρ, vb, o, b, acc, rank, .comp f g, le, hle => by
      simp only [emitT, List.mem_append] at hle
      rcases hle with h | h
      · rcases band_emitT y _ _ _ _ _ _ f le h with h1 | ⟨r, h1, h2, h3⟩
        · exact Or.inl h1
        · exact Or.inr ⟨r, h1, by omega, by simp [nComps]; omega⟩
      · rcases band_emitT y _ _ _ _ _ _ g le h with h1 | ⟨r, h1, h2, h3⟩
        · exact Or.inr ⟨rank, h1, le_rfl, by simp [nComps]⟩
        · exact Or.inr ⟨r, h1, by omega, by simp [nComps]; omega⟩
  | ρ, vb, o, b, acc, rank, .tensor f g, le, hle => by
      simp only [emitT, List.mem_append] at hle
      rcases hle with h | h
      · rcases band_emitT y _ _ _ _ _ _ f le h with h1 | ⟨r, h1, h2, h3⟩
        · exact Or.inl h1
        · exact Or.inr ⟨r, h1, h2, by simp [nComps]; omega⟩
      · rcases band_emitT y _ _ _ _ _ _ g le h with h1 | ⟨r, h1, h2, h3⟩
        · exact Or.inl h1
        · exact Or.inr ⟨r, h1, by omega, by simp [nComps]; omega⟩
  | ρ, vb, o, b, acc, rank, .occ _, le, hle | ρ, vb, o, b, acc, rank, .read _, le, hle
  | ρ, vb, o, b, acc, rank, .select _, le, hle | ρ, vb, o, b, acc, rank, .table _ _ _, le, hle
  | ρ, vb, o, b, acc, rank, .identity _, le, hle | ρ, vb, o, b, acc, rank, .cup _, le, hle
  | ρ, vb, o, b, acc, rank, .cap _, le, hle => by
      simp only [emitT, List.mem_singleton] at hle
      subst hle
      exact Or.inl rfl

theorem filterMap_eq_nil_of {α β : Type} (f : α → Option β) (l : List α) (h : ∀ a ∈ l, f a = none) :
    l.filterMap f = [] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      rw [List.filterMap_cons, h a (List.mem_cons_self ..)]
      exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem filterMap_emitT_none (y : List (Fin d)) (ρ : H) (vb o : ℕ) (b : Option ℕ)
    (acc : RT.Perms ⋊[actHom hτ.act hτ.mul] H) (rank : ℕ) (c : CExpr R₀.signature) (b' : Option ℕ)
    (hb : b' ≠ b) (hr : ∀ r, b' = some r → r < rank ∨ rank + nComps c ≤ r) :
    (emitT hτ code inProgram outP y ρ vb o b acc rank c).filterMap (selRegion hτ ws b') = [] := by
  apply filterMap_eq_nil_of
  intro le hle
  unfold selRegion
  rcases band_emitT hτ code inProgram outP y ρ vb o b acc rank c le hle with h | ⟨r, h1, h2, h3⟩
  · rw [h]; simp [Ne.symm hb]
  · rw [h1]
    by_cases he : some r = b'
    · rcases hr r he.symm with h | h <;> omega
    · simp [he]

/-- **The leaves of the region of a node** are the leaves of `regionL`. -/
theorem filterMap_emitT_own (y : List (Fin d)) : ∀ (ρ : H) (vb o : ℕ) (b : Option ℕ)
    (acc : RT.Perms ⋊[actHom hτ.act hτ.mul] H) (rank : ℕ) (c : CExpr R₀.signature),
    (∀ r, b = some r → r < rank) →
    (emitT hτ code inProgram outP y ρ vb o b acc rank c).filterMap (selRegion hτ ws b) =
      regionL hτ code inProgram outP ws y ρ vb acc c
  | ρ, vb, o, b, acc, rank, .comp f g, hb => by
      simp only [emitT, regionL, List.filterMap_append]
      rw [filterMap_emitT_own y _ _ _ _ _ _ f (fun r hr => by have := hb r hr; omega),
        filterMap_emitT_none hτ code inProgram outP ws y _ _ _ _ _ _ g b (by
          intro h; obtain ⟨r, hr⟩ : ∃ r, b = some r := ⟨rank, h⟩
          have := hb r hr; rw [hr] at h; simp at h; omega)
          (fun r hr => Or.inl (by have := hb r hr; omega)), List.append_nil]
  | ρ, vb, o, b, acc, rank, .tensor f g, hb => by
      simp only [emitT, regionL, List.filterMap_append]
      rw [filterMap_emitT_own y _ _ _ _ _ _ f hb,
        filterMap_emitT_own y _ _ _ _ _ _ g (fun r hr => by have := hb r hr; omega)]
  | ρ, vb, o, b, acc, rank, .occ k, _ => by simp [emitT, regionL, selRegion, lenOfToks_leaf]
  | ρ, vb, o, b, acc, rank, .read _, _ => by simp [emitT, regionL, selRegion, lenOfToks_leaf]
  | ρ, vb, o, b, acc, rank, .select _, _ => by simp [emitT, regionL, selRegion, lenOfToks_leaf]
  | ρ, vb, o, b, acc, rank, .table _ _ _, _ => by simp [emitT, regionL, selRegion, lenOfToks_leaf]
  | ρ, vb, o, b, acc, rank, .identity _, _ => by simp [emitT, regionL, selRegion, lenOfToks_leaf]
  | ρ, vb, o, b, acc, rank, .cup _, _ => by simp [emitT, regionL, selRegion, lenOfToks_leaf]
  | ρ, vb, o, b, acc, rank, .cap _, _ => by simp [emitT, regionL, selRegion, lenOfToks_leaf]

/-- **The leaves of the region of the composite of place `i`** are the leaves of `regionL` at the second arm of the
composite, from its right lift and the first variable of the arm, with the product `1`. -/
theorem filterMap_emitT_compInfo (y : List (Fin d)) : ∀ (ρ : H) (vb o : ℕ) (b : Option ℕ)
    (acc : RT.Perms ⋊[actHom hτ.act hτ.mul] H) (rank : ℕ) (c : CExpr R₀.signature) (i : ℕ)
    (e : H × CExpr R₀.signature × CExpr R₀.signature × ℕ × ℕ),
    (compInfo (outP := outP) ρ c vb o)[i]? = some e → (∀ r, b = some r → r < rank) →
    (emitT hτ code inProgram outP y ρ vb o b acc rank c).filterMap (selRegion hτ ws (some (rank + i))) =
      regionL hτ code inProgram outP ws y e.1 (e.2.2.2.1 + nVars e.2.1) 1 e.2.2.1
  | ρ, vb, o, b, acc, rank, .comp f g, i, e, he, hb => by
      simp only [emitT, List.filterMap_append]
      simp only [compInfo] at he
      have hlf := length_compInfo outP ρ f vb o
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at he
          subst he
          rw [filterMap_emitT_none hτ code inProgram outP ws y _ _ _ _ _ _ f (some (rank + 0)) (by
              intro h; rw [← h] at hb; have := hb _ rfl; omega)
              (fun r hr => Or.inl (by simp at hr; omega)), List.nil_append]
          simpa using filterMap_emitT_own hτ code inProgram outP ws y ρ (vb + nVars f) (o + leafCount f) (some rank) 1
            (rank + 1 + nComps f) g (fun r hr => by simp at hr; omega)
      | succ i =>
          rw [List.getElem?_cons_succ] at he
          by_cases hi : i < nComps f
          · rw [List.getElem?_append_left (by omega)] at he
            have h1 := filterMap_emitT_compInfo y ρ vb o b acc (rank + 1) f i e he (fun r hr => by
              have := hb r hr; omega)
            rw [show rank + 1 + i = rank + (i + 1) by omega] at h1
            rw [h1, filterMap_emitT_none hτ code inProgram outP ws y _ _ _ _ _ _ g _ (by simp)
              (fun r hr => Or.inl (by simp at hr; omega)), List.append_nil]
          · rw [List.getElem?_append_right (by omega), hlf] at he
            have h1 := filterMap_emitT_compInfo y ρ (vb + nVars f) (o + leafCount f) (some rank) 1
              (rank + 1 + nComps f) g (i - nComps f) e he (fun r hr => by simp at hr; omega)
            rw [show rank + 1 + nComps f + (i - nComps f) = rank + (i + 1) by omega] at h1
            rw [h1, filterMap_emitT_none hτ code inProgram outP ws y _ _ _ _ _ _ f _ (by
              intro h; rw [← h] at hb; have := hb _ rfl; omega)
              (fun r hr => Or.inr (by simp at hr; omega)), List.nil_append]
  | ρ, vb, o, b, acc, rank, .tensor f g, i, e, he, hb => by
      simp only [emitT, List.filterMap_append]
      simp only [compInfo] at he
      have hlf := length_compInfo outP (permLift (outP g) ρ) f vb o
      by_cases hi : i < nComps f
      · rw [List.getElem?_append_left (by omega)] at he
        rw [filterMap_emitT_compInfo y _ vb o b _ rank f i e he hb,
          filterMap_emitT_none hτ code inProgram outP ws y _ _ _ _ _ _ g _ (by
            intro h; rw [← h] at hb; have := hb _ rfl; omega)
            (fun r hr => Or.inl (by simp at hr; omega)), List.append_nil]
      · rw [List.getElem?_append_right (by omega), hlf] at he
        have h1 := filterMap_emitT_compInfo y ρ (vb + nVars f) (o + leafCount f) b acc (rank + nComps f) g
          (i - nComps f) e he (fun r hr => by have := hb r hr; omega)
        rw [show rank + nComps f + (i - nComps f) = rank + i by omega] at h1
        rw [h1, filterMap_emitT_none hτ code inProgram outP ws y _ _ _ _ _ _ f _ (by
          intro h; rw [← h] at hb; have := hb _ rfl; omega)
          (fun r hr => Or.inr (by simp at hr; omega)), List.nil_append]
  | _, _, _, _, _, _, .occ _, _, _, he, _ | _, _, _, _, _, _, .read _, _, _, he, _
  | _, _, _, _, _, _, .select _, _, _, he, _ | _, _, _, _, _, _, .table _ _ _, _, _, he, _
  | _, _, _, _, _, _, .identity _, _, _, he, _ | _, _, _, _, _, _, .cup _, _, _, he, _
  | _, _, _, _, _, _, .cap _, _, _, he, _ => by simp [compInfo] at he

/-- **The leaves with their numbers, tokens and right lifts** are those of `leafInfo`. -/
theorem map_emitT (y : List (Fin d)) : ∀ (ρ : H) (vb o : ℕ) (b : Option ℕ)
    (acc : RT.Perms ⋊[actHom hτ.act hτ.mul] H) (rank : ℕ) (c : CExpr R₀.signature),
    (emitT hτ code inProgram outP y ρ vb o b acc rank c).map (fun le => (le.1, le.2.2.2.2, le.2.1)) =
      (leafInfo (outP := outP) ρ c o).map (fun e => (e.1, e.2.1.tokens, e.2.2))
  | ρ, vb, o, b, acc, rank, .comp f g => by
      simp only [emitT, leafInfo, List.map_append, map_emitT y _ _ _ _ _ _ f, map_emitT y _ _ _ _ _ _ g]
  | ρ, vb, o, b, acc, rank, .tensor f g => by
      simp only [emitT, leafInfo, List.map_append, map_emitT y _ _ _ _ _ _ f, map_emitT y _ _ _ _ _ _ g]
  | _, _, _, _, _, _, .occ _ | _, _, _, _, _, _, .read _ | _, _, _, _, _, _, .select _
  | _, _, _, _, _, _, .table _ _ _ | _, _, _, _, _, _, .identity _ | _, _, _, _, _, _, .cup _
  | _, _, _, _, _, _, .cap _ => rfl

end Regions

end SymPlGH.Paper.Section14Record
