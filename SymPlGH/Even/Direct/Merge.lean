module

public import SymPlGH.Even.Direct.Regions

/-!
# Regions that contract to deltas: identifying ribbons

Lemma 14.8: when a region contracts to a product of deltas
`Π_k [c a_k = c b_k]` (a stem of a degree-two vertex, `stem_region`), the region is removed and the
ribbons `b_k` are identified with `a_k`: the nodes that read `b_k` read `a_k` instead.

* `sumCol_deltas`: summing the ribbons `b_k` against the deltas sets each to the colour of `a_k`.
* `vertexTensor_renamePorts`: a node with renamed ports at an assignment equals the node at the
  assignment read through the renaming.
* `merge_region`: the region `U ++ R` over `bs ++ I`, where `R` contracts to the deltas, equals the
  nodes `U` with the ports `b_k` renamed to `a_k`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

variable {K : Type} [CommRing K]

/-- The product of the deltas of the listed pairs at an assignment. -/
def deltaProd (pairs : List (ℕ × ℕ)) (c : ℕ → List ℕ) : K :=
  (pairs.map fun p => if c p.1 = c p.2 then (1 : K) else 0).prod

/-- Set the colour of every `b_k` to that of `a_k`. -/
def mergeAssign (pairs : List (ℕ × ℕ)) (c : ℕ → List ℕ) : ℕ → List ℕ :=
  pairs.foldl (fun c p => Function.update c p.2 (c p.1)) c

/-- The merged assignment agrees with `c` off the merged names. -/
theorem mergeAssign_off (pairs : List (ℕ × ℕ)) (c : ℕ → List ℕ) (e : ℕ) (off : e ∉ pairs.map Prod.snd) :
    mergeAssign pairs c e = c e := by
  induction pairs generalizing c with
  | nil => rfl
  | cons p rest ih =>
      unfold mergeAssign
      simp only [List.foldl_cons]
      change mergeAssign rest (Function.update c p.2 (c p.1)) e = _
      simp only [List.map_cons,List.mem_cons,not_or] at off
      rw [ih _ off.2,Function.update_of_ne off.1]

/-- The merged assignment gives a merged name the colour of its partner. -/
theorem mergeAssign_on (pairs : List (ℕ × ℕ)) (apart : ∀ p ∈ pairs, p.1 ∉ pairs.map Prod.snd)
    (distinct : (pairs.map Prod.snd).Nodup) (c : ℕ → List ℕ) : ∀ p ∈ pairs, mergeAssign pairs c p.2 = c p.1 := by
  induction pairs generalizing c with
  | nil => intro p hp; exact absurd hp List.not_mem_nil
  | cons p rest ih =>
      intro p' hp'
      have fresh := (List.nodup_cons.mp distinct).1
      unfold mergeAssign
      simp only [List.foldl_cons]
      change mergeAssign rest (Function.update c p.2 (c p.1)) p'.2 = _
      rcases List.mem_cons.mp hp' with rfl | hp'
      · rw [mergeAssign_off rest _ _ fresh,Function.update_self]
      · have apart' : ∀ q ∈ rest, q.1 ∉ rest.map Prod.snd := fun q hq h =>
          apart q (List.mem_cons_of_mem _ hq) (List.mem_cons_of_mem _ h)
        rw [ih apart' (List.nodup_cons.mp distinct).2 _ p' hp']
        have ne : p'.1 ≠ p.2 := fun h => apart p' (List.mem_cons_of_mem _ hp') (h ▸ List.mem_cons_self)
        rw [Function.update_of_ne ne]

/-- Summing the ribbons `b_k` against the deltas `[c a_k = c b_k]` sets each `b_k` to the colour of
`a_k`. -/
theorem sumCol_deltas (dim : ℕ → ℕ) (word : ℕ → Word) (F : (ℕ → List ℕ) → K) :
    ∀ (pairs : List (ℕ × ℕ)), (∀ p ∈ pairs, p.1 ∉ pairs.map Prod.snd) → (pairs.map Prod.snd).Nodup →
      (∀ p ∈ pairs, word p.2 = word p.1) → ∀ c : ℕ → List ℕ, (∀ p ∈ pairs, Valid dim (word p.1) (c p.1)) →
        sumCol dim word (pairs.map Prod.snd) (fun c' => deltaProd pairs c' * F c') c = F (mergeAssign pairs c) := by
  intro pairs
  induction pairs with
  | nil => intro _ _ _ c _; simp [sumCol,deltaProd,mergeAssign]
  | cons p rest ih =>
      intro apart distinct words c valid
      have fresh := (List.nodup_cons.mp distinct).1
      have p12 : p.1 ≠ p.2 := fun h => apart p List.mem_cons_self (List.mem_map.mpr ⟨p,List.mem_cons_self,h.symm⟩)
      have p1rest : p.1 ∉ rest.map Prod.snd := fun h => apart p List.mem_cons_self (by
        rw [List.map_cons]; exact List.mem_cons_of_mem _ h)
      have apart' : ∀ q ∈ rest, q.1 ∉ rest.map Prod.snd := fun q hq h =>
        apart q (List.mem_cons_of_mem _ hq) (by rw [List.map_cons]; exact List.mem_cons_of_mem _ h)
      have q1p2 : ∀ q ∈ rest, q.1 ≠ p.2 := fun q hq h =>
        apart q (List.mem_cons_of_mem _ hq) (List.mem_map.mpr ⟨p,List.mem_cons_self,h.symm⟩)
      simp only [List.map_cons,sumCol]
      have step : ∀ l, sumCol dim word (rest.map Prod.snd) (fun c' => deltaProd (p :: rest) c' * F c')
          (Function.update c p.2 l) = (if c p.1 = l then 1 else 0) * F (mergeAssign rest (Function.update c p.2 l)) := by
        intro l
        have split : ∀ c' : ℕ → List ℕ, deltaProd (p :: rest) c' * F c' =
            (if c' p.1 = c' p.2 then (1 : K) else 0) * (deltaProd rest c' * F c') := by
          intro c'; simp only [deltaProd,List.map_cons,List.prod_cons]; ring
        simp only [split]
        rw [sumCol_mul_left dim word _ _ _ (fun c' e l' he => by
          rw [Function.update_of_ne (show p.1 ≠ e from fun h => p1rest (h.symm ▸ he)),
            Function.update_of_ne (show p.2 ≠ e from fun h => fresh (h.symm ▸ he))])]
        rw [ih apart' (List.nodup_cons.mp distinct).2 (fun q hq => words q (List.mem_cons_of_mem _ hq)) _
          (fun q hq => by rw [Function.update_of_ne (q1p2 q hq)]; exact valid q (List.mem_cons_of_mem _ hq))]
        rw [Function.update_of_ne p12,Function.update_self]
      simp only [step]
      rw [words p List.mem_cons_self]
      rw [MagicBlocks.sumOver_delta dim (word p.1) (c p.1) (valid p List.mem_cons_self)]
      rfl

/-- The renaming of the ports `b_k` to `a_k`. -/
def mergeRename (pairs : List (ℕ × ℕ)) (e : ℕ) : ℕ :=
  match pairs.find? (fun p => p.2 = e) with
  | some p => p.1
  | none => e

/-- Colouring after the merge renaming is the merged assignment. -/
theorem mergeRename_assign (pairs : List (ℕ × ℕ)) (apart : ∀ p ∈ pairs, p.1 ∉ pairs.map Prod.snd)
    (distinct : (pairs.map Prod.snd).Nodup) (c : ℕ → List ℕ) (e : ℕ) :
    c (mergeRename pairs e) = mergeAssign pairs c e := by
  unfold mergeRename
  cases hfind : pairs.find? (fun p => p.2 = e) with
  | none =>
      have off : e ∉ pairs.map Prod.snd := by
        intro h
        obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
        have := List.find?_eq_none.mp hfind p hp
        simp at this
      simp only
      rw [mergeAssign_off pairs c e off]
  | some p =>
      have hp := List.mem_of_find?_eq_some hfind
      have he : p.2 = e := by simpa using List.find?_some hfind
      simp only
      rw [← he,mergeAssign_on pairs apart distinct c p hp]

/-- The merge renaming keeps the words. -/
theorem word_mergeRename (word : ℕ → Word) (pairs : List (ℕ × ℕ)) (words : ∀ p ∈ pairs, word p.2 = word p.1) (e : ℕ) :
    word (mergeRename pairs e) = word e := by
  unfold mergeRename
  cases hfind : pairs.find? (fun p => p.2 = e) with
  | none => rfl
  | some p =>
      have hp := List.mem_of_find?_eq_some hfind
      have he : p.2 = e := by simpa using List.find?_some hfind
      simp only
      rw [← he,words p hp]

/-- **A region that contracts to deltas identifies ribbons** (Lemma 14.8: the stem of a degree-two
vertex). If `R` over `I` contracts to `Π_k [c a_k = c b_k]` and the nodes `U` read the ribbons
`b_k` but none of `I`, then `U ++ R` over `bs ++ I` equals `U` with the ports `b_k` renamed to
`a_k`. -/
theorem merge_region (A : Alphabet K) (ws : WordProgram) (word : ℕ → Word) (pairs : List (ℕ × ℕ)) (I B : List ℕ)
    (U R : List MacroVertex)
    (apart : ∀ p ∈ pairs, p.1 ∉ pairs.map Prod.snd) (distinct : (pairs.map Prod.snd).Nodup)
    (words : ∀ p ∈ pairs, word p.2 = word p.1) (aB : ∀ p ∈ pairs, p.1 ∈ B)
    (bB : ∀ p ∈ pairs, p.2 ∉ B)
    (away : ∀ v ∈ U, ∀ e ∈ I, e ∉ v.2.map Prod.fst)
    (hR : ∀ c : ℕ → List ℕ, (∀ e, e ∈ B ∨ e ∈ pairs.map Prod.snd → Valid A.dim (word e) (c e)) →
      regionValue A ws word I R c = deltaProd pairs c)
    (c : ℕ → List ℕ) (valid : ∀ e ∈ B, Valid A.dim (word e) (c e)) :
    regionValue A ws word (pairs.map Prod.snd ++ I) (U ++ R) c =
      regionValue A ws word [] (U.map (renameNode (mergeRename pairs))) c := by
  unfold regionValue
  rw [sumCol_append]
  have inner : ∀ c₁ : ℕ → List ℕ, sumCol A.dim word I (fun c' => ((U ++ R).map (vertexTensor A ws word c')).prod) c₁ =
      (U.map (vertexTensor A ws word c₁)).prod * regionValue A ws word I R c₁ := by
    intro c₁
    simp only [List.map_append,List.prod_append]
    exact sumCol_mul_left A.dim word I _ _ (fun c' e l he => prod_update A ws word U c' e l fun v hv => away v hv e he) c₁
  simp only [inner]
  have nd := distinct
  rw [sumCol_congr A.dim word (pairs.map Prod.snd) nd _ (fun c₁ => deltaProd pairs c₁ * (U.map (vertexTensor A ws word c₁)).prod)
    c fun c₁ v₁ out₁ => by
      rw [hR c₁ fun e he => by
        rcases he with he | he
        · rw [out₁ e fun h => by obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h; exact bB p hp he]
          exact valid e he
        · exact v₁ e he]
      ring]
  rw [sumCol_deltas A.dim word _ pairs apart distinct words c fun p hp => valid p.1 (aB p hp)]
  simp only [sumCol,List.map_map]
  congr 1
  refine List.map_congr_left fun v _ => ?_
  exact (vertexTensor_rename A ws word word (mergeAssign pairs c) c v (word_mergeRename word pairs words)
    (mergeRename_assign pairs apart distinct c)).symm

end SymPlGH.Record.Direct
