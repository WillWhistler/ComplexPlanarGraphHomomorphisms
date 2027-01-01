module

public import SymPlGH.Paper.Section14PlusC3Family
public import SymPlGH.Paper.Section14PlusDiscFamilyROffPath
public import SymPlGH.Paper.Section14PlusKeyTop

/-! Occurrences of all C1 children in the pruned family. The child of a
local tensor starts at compR. Only the absorbed disc itself is pruned
when a pairing is treated as a leaf. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct
  SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsDiscs

variable {W A : Type} (leaf : Disc W A → Bool)

theorem childDiscPaths_mem : ∀ (b : Body W A) (e : Disc W A × List Step),
    e ∈ bodyDiscPaths b → e ∈ bodyPrunedFamily leaf b
  | .nil, _, h => absurd h List.not_mem_nil
  | .disc d r, _, h => by
    rw [bodyPrunedFamily, List.mem_append]
    rcases List.mem_cons.mp h with rfl | h
    · obtain ⟨l, hl⟩ := discPrunedFamily_head leaf d
      exact Or.inl (List.mem_map.mpr ⟨(d, []), by rw [hl]; exact List.mem_cons_self, rfl⟩)
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      exact Or.inr (List.mem_map.mpr ⟨e, childDiscPaths_mem r e he, rfl⟩)
  | .leg w r, _, h => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    exact List.mem_map.mpr ⟨e, childDiscPaths_mem r e he, rfl⟩

theorem childDiscPaths_local {p : List W} {lam : Option (Term W A)} {b : Body W A}
    {e : Disc W A × List Step} (he : e ∈ bodyDiscPaths b) :
    let q := if lam.isSome then Step.compR :: e.2 else e.2
    q ≠ [] ∧ (e.1, q) ∈ discPrunedFamily leaf (.local p lam b) := by
  have h := childDiscPaths_mem leaf b e he
  cases lam with
  | none => exact ⟨bodyPrunedFamily_pos_ne_nil leaf b e h, List.mem_cons_of_mem _ h⟩
  | some l => exact ⟨by simp, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e, h, rfl⟩)⟩

theorem childDiscPaths_pair {p : List W} {lam : Option (Term W A)} {b : Body W A}
    {e : Disc W A × List Step} (he : e ∈ bodyDiscPaths b) (L Y R : List W) (a : A) :
    let q := if lam.isSome then Step.compR :: e.2 else e.2
    (e.1, Step.compL :: q) ∈ discPrunedFamily leaf (.pairing (.local p lam b) L Y R a) := by
  intro q
  obtain ⟨hn, h⟩ := childDiscPaths_local leaf (p := p) (lam := lam) he
  refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(e.1, q), ?_, rfl⟩)
  split
  · exact mem_tail_of_mem_discPrunedFamily leaf _ h hn
  · exact h

variable {n : ℕ} {H : Type} [Group H] (K : Kinds W A) (σ : Fin n → H) (lo : W → Fin n)

/-- Multiplication order for offsets at a path followed by a relative subpath. -/
theorem child_rOffPath_append {u : Term W A} :
    ∀ (p : List Step) (t : Term W A), t.sub p = some u → ∀ q,
      rOffPath K σ lo t (p ++ q) = rOffPath K σ lo u q * rOffPath K σ lo t p
  | [], t, h, q => by
    simp only [Term.sub, Option.some.injEq] at h
    rw [h, List.nil_append, rOffPath_nil, mul_one]
  | st :: p, t, h, q => by
    obtain ⟨v,hv⟩ : ∃ v, t.sub [st] = some v := by
      cases t <;> cases st <;> simp only [Term.sub, reduceCtorEq] at h ⊢ <;> exact ⟨_, rfl⟩
    rw [term_sub_cons hv] at h
    simp only [List.cons_append, rOffPath, pathOffset_termStepLift_cons K σ lo hv]
    rw [← mul_assoc]
    exact congrArg (· * _) (child_rOffPath_append p v h q)

theorem child_rOffPath_local (p : List W) (lam : Option (Term W A)) (b : Body W A) (q : List Step) :
    rOffPath K σ lo (Disc.term K (.local p lam b)) (if lam.isSome then Step.compR :: q else q) =
      rOffPath K σ lo (b.term K) q := by
  cases lam with
  | none => rfl
  | some l => exact rOffPath_compR K σ lo l (b.term K) q


end SymPlGH.Paper.Section14Record
