module

public import SymPlGH.Decision.Bounded.SkelBound
public import SymPlGH.Decision.Bounded.BalSkelBound

/-!
# The numbers and lengths of a skeleton within its index bound

Theorem 45.2 with Sections 43 and 44. A skeleton of a bounded shape has every natural number and list
length outside its literal entries at most its index bound `B` (`SkelFacts.bound`). Its slots, the dimension of its
reference, its letter dimensions, the slots of its generators and the entries of its decompositions are therefore
bounded by `B`, the last ones in number by `B³` (`strip_bounds`). With the bounds of the parts of a value of a code
type (`tyMax_fst_le`, `tyMax_snd_le`, `tyMax_list_parts`, `tyMax_nats_le`, `tyMax_toks_le`), this bounds the
layouts a branch builds on a skeleton.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Decision.Bounded

open SymPlGH.Algorithm.Language SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Run

/-- The first component of a pair has largest number at most that of the pair. -/
theorem tyMax_fst_le {a b : Ty} {x : (Ty.prod a b).denote} {B : ℕ} (h : tyMax (.prod a b) x ≤ B) :
    tyMax a x.1 ≤ B := (le_tyMax_fst a b x).trans h

/-- The second component of a pair has largest number at most that of the pair. -/
theorem tyMax_snd_le {a b : Ty} {x : (Ty.prod a b).denote} {B : ℕ} (h : tyMax (.prod a b) x ≤ B) :
    tyMax b x.2 ≤ B := (le_tyMax_snd a b x).trans h

/-- A list with largest number at most `B` has length at most `B` and members with largest number
    at most `B`. -/
theorem tyMax_list_parts {a : Ty} {l : List a.denote} {B : ℕ} (h : tyMax (.list a) l ≤ B) :
    l.length ≤ B ∧ ∀ y ∈ l, tyMax a y ≤ B :=
  ⟨(length_le_tyMax a l).trans h, fun y hy =>
    (le_foldr_max (List.mem_map.2 ⟨y, hy, rfl⟩)).trans ((le_max_right _ _).trans h)⟩

/-- **The numbers and lengths of a skeleton within `B`**: its slots, reference, letters, generators and
decompositions. -/
theorem strip_bounds {s : Shape} {B : ℕ} (h : tyMax Prog.shapeT (Shape.strip s) ≤ B) :
    s.mats.length ≤ B ∧ s.kdim ≤ B ∧ s.dims.length ≤ B ∧ (∀ x ∈ s.dims, x ≤ B) ∧
      (∀ e ∈ s.catGens, e.2.2 ≤ B) ∧ s.eall.length ≤ B * B * B := by
  have h1 := tyMax_snd_le h
  have h2 := tyMax_snd_le h1
  have h3 := tyMax_snd_le h2
  have h4 := tyMax_snd_le h3
  have h5 := tyMax_snd_le h4
  have h6 := tyMax_snd_le h5
  have h7 := tyMax_snd_le h6
  have h8 := tyMax_snd_le h7
  have h9 := tyMax_snd_le h8
  have h10 := tyMax_snd_le h9
  have h11 := tyMax_snd_le h10
  have hdims := tyMax_list_parts (tyMax_fst_le h)
  have hmats := (tyMax_list_parts (tyMax_fst_le h2)).1
  have hcat := tyMax_list_parts (tyMax_fst_le h8)
  have heb := tyMax_list_parts (tyMax_fst_le h6)
  have hk : s.kdim ≤ B := tyMax_fst_le h11
  refine ⟨by simpa [Shape.strip, Shape.mats] using hmats, hk, hdims.1, fun x hx => hdims.2 x hx, fun e he => ?_, ?_⟩
  · exact tyMax_snd_le (tyMax_snd_le (hcat.2 e he))
  · have hin : ∀ x ∈ s.eblocks.flatten, x.length ≤ B := fun x hx => by
      obtain ⟨y, hy, hxy⟩ := List.mem_flatten.1 hx
      exact (tyMax_list_parts ((tyMax_list_parts (heb.2 y hy)).2 x hxy)).1
    have hfl : s.eblocks.flatten.length ≤ B * B :=
      (length_flatten_le s.eblocks fun y hy => (tyMax_list_parts (heb.2 y hy)).1).trans
        (Nat.mul_le_mul_right _ heb.1)
    exact (length_flatten_le s.eblocks.flatten hin).trans (Nat.mul_le_mul_right _ hfl)

/-- A list of naturals of length at most `M` with all entries at most `M` has largest number at
    most `M`. -/
theorem tyMax_nats_le {l : List ℕ} {M : ℕ} (h1 : l.length ≤ M) (h2 : ∀ x ∈ l, x ≤ M) :
    tyMax (.list .nat) l ≤ M := tyMax_list_le h1 h2

/-- A token list of length at most `M` whose three components are all at most `M` has largest
    number at most `M`. -/
theorem tyMax_toks_le {ts : List MTok} {M : ℕ} (h1 : ts.length ≤ M)
    (h2 : ∀ t ∈ ts, t.1 ≤ M ∧ t.2.1 ≤ M ∧ t.2.2 ≤ M) : tyMax (.list Prog.mtokT) ts ≤ M :=
  tyMax_list_le h1 fun t ht => tyMax_prod_le (h2 t ht).1 (tyMax_prod_le (h2 t ht).2.1 (h2 t ht).2.2)

end SymPlGH.Decision.Bounded
