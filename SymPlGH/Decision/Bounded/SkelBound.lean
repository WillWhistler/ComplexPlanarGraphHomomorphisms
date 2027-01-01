module

public import SymPlGH.Decision.Bounded.ShapeNorm
public import SymPlGH.Decision.Compile.Bal.Skel

/-!
# The numbers of a listed shape

Theorem 45.2: the size of a certificate is bounded from the sizes, index sets, words, incidences,
integer parameters and finite lists it specifies. For the shape of listed slots (`Skel.shape`) with
any queries, every natural number and list length outside the literal entries and the further identities
is at most `B` as soon as the letter sizes, the number of letters, the slot sizes, the number of slots, the
shapes of the nested slot lists, the codes and the word tokens are (`Skel.tyMax_strip_le`): the slot
indices are less than the number of slots.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Decision.Bounded

open SymPlGH.Algorithm.Language SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Run

/-- If all members of a list are at most `B`, so is its maximum. -/
theorem foldr_max_le {l : List ℕ} {B : ℕ} (h : ∀ x ∈ l, x ≤ B) : l.foldr max 0 ≤ B :=
  List.max_le_of_forall_le l B h

/-- A list of length at most `B` whose members have largest number at most `B` has largest number
    at most `B`. -/
theorem tyMax_list_le {a : Ty} {l : List a.denote} {B : ℕ} (h1 : l.length ≤ B)
    (h2 : ∀ y ∈ l, tyMax a y ≤ B) : tyMax (.list a) l ≤ B := by
  refine max_le h1 (foldr_max_le fun x hx => ?_)
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  exact h2 y hy

/-- A pair whose two components have largest number at most `B` has largest number at most `B`. -/
theorem tyMax_prod_le {a b : Ty} {x : (Ty.prod a b).denote} {B : ℕ} (h1 : tyMax a x.1 ≤ B)
    (h2 : tyMax b x.2 ≤ B) : tyMax (.prod a b) x ≤ B := max_le h1 h2

/-- Token lists bounded by `B`. -/
def TokLe (B : ℕ) (l : List ℕ) : Prop := l.length ≤ B ∧ ∀ x ∈ l, x ≤ B

/-- A token list within the token bound `B` has largest number at most `B`. -/
theorem tyMax_toks {B : ℕ} {l : List ℕ} (h : TokLe B l) : tyMax (.list .nat) l ≤ B :=
  tyMax_list_le h.1 h.2

/-- Nested lists of lengths at most `B`. -/
def NestLe {α : Type} (B : ℕ) (L : List (List α)) : Prop := L.length ≤ B ∧ ∀ l ∈ L, l.length ≤ B

/-- Numbering a list keeps its length. -/
theorem numFrom_length {α : Type} : ∀ (n : ℕ) (l : List α), (numFrom n l).length = l.length
  | _, [] => rfl
  | n, _ :: l => by simp [numFrom, numFrom_length (n + 1) l]

/-- Every number of `numFrom n l` is below `n + |l|`. -/
theorem lt_of_mem_numFrom {α : Type} {n : ℕ} {l : List α} {x : α × ℕ} (h : x ∈ numFrom n l) :
    x.2 < n + l.length := by
  obtain ⟨h1, h2⟩ := mem_numFrom h
  have := (List.getElem?_eq_some_iff.1 h2).1
  omega

/-- Every number of `numLL n L` is below `n` plus the flattened length. -/
theorem lt_of_mem_numLL {α : Type} {n : ℕ} {L : List (List α)} {row : List (α × ℕ)} {x : α × ℕ}
    (h : row ∈ numLL n L) (hx : x ∈ row) : x.2 < n + L.flatten.length := by
  obtain ⟨h1, h2⟩ := mem_numLL h hx
  have := (List.getElem?_eq_some_iff.1 h2).1
  omega

/-- Every number of `numLLL n E` is below `n` plus the doubly flattened length. -/
theorem lt_of_mem_numLLL {α : Type} {n : ℕ} {E : List (List (List α))} {R : List (List (α × ℕ))}
    {row : List (α × ℕ)} {x : α × ℕ} (h : R ∈ numLLL n E) (hr : row ∈ R) (hx : x ∈ row) :
    x.2 < n + (E.map List.flatten).flatten.length := by
  obtain ⟨h1, h2⟩ := mem_numLLL h hr hx
  have := (List.getElem?_eq_some_iff.1 h2).1
  omega

/-- Every row of `numLL n L` is a numbered member of `L`. -/
theorem exists_mem_numLL {α : Type} : ∀ {n : ℕ} {L : List (List α)} {row : List (α × ℕ)},
    row ∈ numLL n L → ∃ m, ∃ l ∈ L, row = numFrom m l
  | _, [], _, h => by simp [numLL] at h
  | n, l :: L, row, h => by
    simp only [numLL, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨n, l, List.mem_cons_self, rfl⟩
    · obtain ⟨m, l', hl', rfl⟩ := exists_mem_numLL h
      exact ⟨m, l', List.mem_cons_of_mem _ hl', rfl⟩

/-- Every member of `numLLL n E` is a numbered member of `E`. -/
theorem exists_mem_numLLL {α : Type} : ∀ {n : ℕ} {E : List (List (List α))} {R : List (List (α × ℕ))},
    R ∈ numLLL n E → ∃ m, ∃ R₀ ∈ E, R = numLL m R₀
  | _, [], _, h => by simp [numLLL] at h
  | n, R₀ :: E, R, h => by
    simp only [numLLL, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨n, R₀, List.mem_cons_self, rfl⟩
    · obtain ⟨m, R', hR', rfl⟩ := exists_mem_numLLL h
      exact ⟨m, R', List.mem_cons_of_mem _ hR', rfl⟩

end SymPlGH.Decision.Bounded

namespace SymPlGH.Decision.Compile.Bal.Skel

open SymPlGH.Algorithm.Language SymPlGH.Decision.Run SymPlGH.Decision.Bounded

/-- **The numbers of a listed shape are at most `B`.** -/
structure WithinB (k : Skel) (B : ℕ) : Prop where
  dims : TokLe B k.dims
  nsym : k.nsym ≤ B
  kdim : k.kdim ≤ B
  nslots : k.slots.length ≤ B
  sizes : ∀ t ∈ k.slots, t.1 ≤ B ∧ t.2.1 ≤ B
  sw : NestLe B k.sw
  rp : NestLe B k.rp
  al : NestLe B k.al
  ar : NestLe B k.ar
  bm : ∀ b ∈ k.bm, b.1 ≤ B ∧ b.2.1 ≤ B ∧ TokLe B b.2.2.1
  eb : k.eb.length ≤ B ∧ ∀ R ∈ k.eb, NestLe B R ∧ ∀ row ∈ R, ∀ x ∈ row, x.1 ≤ B ∧ TokLe B x.2.1
  sy : ∀ g ∈ k.sy, TokLe B g.1 ∧ TokLe B g.2.1
  cg : ∀ g ∈ k.cg, TokLe B g.1 ∧ TokLe B g.2.1

/-- The number of slots of a skeleton is `o₈` plus the total length of its arity lists. -/
theorem length_slots (k : Skel) : k.slots.length = k.o₈ + k.ar.flatten.length := by
  simp only [slots, o₈, o₇, o₆, o₅, o₄, o₃, o₂, o₁, List.length_append, List.length_map]

/-- The numbered lists of a list within `B` have largest number at most `B`. -/
theorem tyMax_numLL_le {α : Type} {B n : ℕ} {L : List (List α)} (hL : NestLe B L)
    (hn : n + L.flatten.length ≤ B) :
    tyMax (.list (.list .nat)) ((numLL n L).map (List.map Prod.snd)) ≤ B := by
  refine tyMax_list_le (by simpa [length_numLL] using hL.1) fun row hrow => ?_
  obtain ⟨row', hrow', rfl⟩ := List.mem_map.1 hrow
  obtain ⟨m, l, hl, rfl⟩ := exists_mem_numLL hrow'
  refine tyMax_list_le (by simpa [numFrom_length] using hL.2 l hl) fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  exact le_of_lt (lt_of_lt_of_le (lt_of_mem_numLL hrow' hy) hn)

/-- For a skeleton within the bound `B` and a query list with largest number at most `B`, the
    stripped shape with these queries has largest number at most `B`. -/
theorem tyMax_strip_le {k : Skel} {B : ℕ} (h : k.WithinB B)
    {qs : List (List ℕ × List ℕ × List (List ℕ))} (hq : tyMax (.list Prog.queryT) qs ≤ B) :
    tyMax Prog.shapeT (Shape.strip (k.shape.withQueries qs)) ≤ B := by
  have hlen := length_slots k
  have e₂ : k.o₂ = k.o₁ + k.sw.flatten.length := rfl
  have e₃ : k.o₃ = k.o₂ + k.rp.flatten.length := rfl
  have e₄ : k.o₄ = k.o₃ + k.bm.length := rfl
  have e₅ : k.o₅ = k.o₄ + (k.eb.map List.flatten).flatten.length := rfl
  have e₆ : k.o₆ = k.o₅ + k.sy.length := rfl
  have e₇ : k.o₇ = k.o₆ + k.cg.length := rfl
  have e₈ : k.o₈ = k.o₇ + k.al.flatten.length := rfl
  have hS := h.nslots
  -- the slot list
  have hslots : tyMax (.list Prog.slotT)
      ((k.slots.map fun t => (t.1, t.2.1, t.2.2.1)).map fun t => (t.1, t.2.1, (none : Option (List (List NumC)))))
      ≤ B := by
    refine tyMax_list_le (by simpa using hS) fun y hy => ?_
    simp only [List.map_map, List.mem_map] at hy
    obtain ⟨t, ht, rfl⟩ := hy
    obtain ⟨h1, h2⟩ := h.sizes t ht
    exact max_le h1 (max_le h2 (Nat.zero_le _))
  have hbm : tyMax (.list Prog.bmT) ((numFrom k.o₃ k.bm).map fun b => (b.1.1, b.1.2.1, b.1.2.2.1, b.2)) ≤ B := by
    refine tyMax_list_le (by simp only [List.length_map, numFrom_length]; omega) fun y hy => ?_
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
    have hb1 := lt_of_mem_numFrom hb
    have hb2 := h.bm b.1 (by simpa [map_fst_numFrom] using List.mem_map_of_mem (f := Prod.fst) hb)
    exact max_le hb2.1 (max_le hb2.2.1 (max_le (tyMax_toks hb2.2.2) (show b.2 ≤ B by omega)))
  have heb : tyMax (.list (.list (.list Prog.eblT)))
      ((numLLL k.o₄ k.eb).map (List.map (List.map fun x => (x.1.1, x.1.2.1, x.2)))) ≤ B := by
    refine tyMax_list_le (by simpa [length_numLLL] using h.eb.1) fun R hR => ?_
    obtain ⟨R', hR', rfl⟩ := List.mem_map.1 hR
    obtain ⟨m, R₀, hR₀, rfl⟩ := exists_mem_numLLL hR'
    have hb := h.eb.2 R₀ hR₀
    refine tyMax_list_le (by simpa [length_numLL] using hb.1.1) fun row hrow => ?_
    obtain ⟨row', hrow', rfl⟩ := List.mem_map.1 hrow
    obtain ⟨m', l, hl, rfl⟩ := exists_mem_numLL hrow'
    refine tyMax_list_le (by simpa [numFrom_length] using hb.1.2 l hl) fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    have hx1 := lt_of_mem_numLLL hR' hrow' hx
    have hx2 := hb.2 l hl x.1 (by simpa [map_fst_numFrom] using List.mem_map_of_mem (f := Prod.fst) hx)
    exact max_le hx2.1 (max_le (tyMax_toks hx2.2) (show x.2 ≤ B by omega))
  have hgen : ∀ (L : List (List ℕ × List ℕ × Slot)) (o : ℕ), (∀ g ∈ L, TokLe B g.1 ∧ TokLe B g.2.1) →
      o + L.length ≤ B → tyMax (.list Prog.genT) ((numFrom o L).map fun g => (g.1.1, g.1.2.1, g.2)) ≤ B := by
    intro L o hL hoL
    refine tyMax_list_le (by simp only [List.length_map, numFrom_length]; omega) fun y hy => ?_
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hy
    have hg1 := lt_of_mem_numFrom hg
    have hg2 := hL g.1 (by simpa [map_fst_numFrom] using List.mem_map_of_mem (f := Prod.fst) hg)
    exact max_le (tyMax_toks hg2.1) (max_le (tyMax_toks hg2.2) (show g.2 ≤ B by omega))
  have hsy := hgen k.sy k.o₅ h.sy (by omega)
  have hcg := hgen k.cg k.o₆ h.cg (by omega)
  have hsw := tyMax_numLL_le h.sw (n := k.o₁) (by omega)
  have hrp := tyMax_numLL_le h.rp (n := k.o₂) (by omega)
  have hal := tyMax_numLL_le h.al (n := k.o₇) (by omega)
  have har := tyMax_numLL_le h.ar (n := k.o₈) (by omega)
  exact max_le (tyMax_toks h.dims) (max_le h.nsym (max_le hslots (max_le hsw (max_le hrp (max_le hbm
    (max_le heb (max_le hsy (max_le hcg (max_le hq (max_le (Nat.zero_le _) (max_le h.kdim
      (max_le hal har))))))))))))

end SymPlGH.Decision.Compile.Bal.Skel
