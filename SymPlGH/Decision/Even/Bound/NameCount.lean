module

public import SymPlGH.Even.Support.Classes
public import SymPlGH.Decision.Spaces.Pair.RangeIsometry

/-!
# Counting the names of a dominated family

Theorem 42.2: each chosen simple occurs in `B`, which proves both name bounds; each
simple occurring in such a word occurs in `B`, by taking a nonzero component of the embedding between
simples.

For objects dominated by a finite family `F` (`Dominated`), finitely many pairwise inequivalent minimal native
projections `p i` on the objects number at most `∑ b, dim F b`, and each has rank at most the dimension of a
member (`names_le`): a minimal projection on a dominated object is equivalent to one of a fixed decomposition
of a member (`exists_equivalent_of_dominated`), inequivalent projections go to distinct ones, a decomposition
of a member into nonzero projections has at most its dimension many terms (`decomposition_card_le`), and
equivalent projections have one rank (`isoRank_eq_of_equivalent`).

* `card_le_of_isometry`: the domain of an isometry has at most the dimension of its target.
* `isoRank_eq_trace`, `isoRank_pos`: the rank of a projection is its trace, positive for a nonzero one.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Bound

open SymPlGH.TwoSorted SymPlGH.Even.Support SymPlGH.Even.Support.NativeObject SymPlGH.Decision.Spaces.Pair
open scoped Matrix BigOperators

/-- **The domain of an isometry has at most the dimension of its target.** -/
theorem card_le_of_isometry {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] (A : Matrix Y X ℂ)
    (h : Aᴴ * A = 1) : Fintype.card X ≤ Fintype.card Y := by
  calc Fintype.card X = (Aᴴ * A).rank := by rw [h, Matrix.rank_one]
    _ ≤ A.rank := Matrix.rank_mul_le_right _ _
    _ ≤ Fintype.card Y := Matrix.rank_le_card_height A

section Rank

variable {I : Type} [Fintype I] [DecidableEq I]

/-- **The rank of a projection is its trace.** -/
theorem isoRank_eq_trace {p : Matrix I I ℂ} (herm : pᴴ = p) (idem : p * p = p) :
    ((isoRank p : ℕ) : ℂ) = p.trace := by
  obtain ⟨h1, h2⟩ := isoMat_spec herm idem
  conv_rhs => rw [← h2]
  rw [Matrix.trace_mul_comm, h1, Matrix.trace_one, Fintype.card_fin]

/-- A nonzero self-adjoint idempotent has positive rank. -/
theorem isoRank_pos {p : Matrix I I ℂ} (herm : pᴴ = p) (idem : p * p = p) (hne : p ≠ 0) :
    0 < isoRank p := by
  rcases Nat.eq_zero_or_pos (isoRank p) with h | h
  · exfalso
    apply hne
    have : IsEmpty (Fin (isoRank p)) := by rw [h]; exact Fin.isEmpty'
    rw [← (isoMat_spec herm idem).2]
    ext x y
    simp [Matrix.mul_apply]
  · exact h

end Rank

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

/-- **Equivalent native projections have one rank** (`uᴴ u = e`, `u uᴴ = f` have one trace). -/
theorem isoRank_eq_of_equivalent {Y Z : NativeObject R} {e : Matrix Y.X Y.X ℂ} {f : Matrix Z.X Z.X ℂ}
    (he : Y.IsNativeProj e) (hf : Z.IsNativeProj f) (h : Equivalent Y Z e f) : isoRank e = isoRank f := by
  obtain ⟨u, -, h₁, h₂⟩ := h
  have : ((isoRank e : ℕ) : ℂ) = ((isoRank f : ℕ) : ℂ) := by
    rw [isoRank_eq_trace he.herm he.idem, isoRank_eq_trace hf.herm hf.idem, ← h₁, ← h₂,
      Matrix.trace_mul_comm]
  exact_mod_cast this

/-- **A decomposition of an object into nonzero native projections has its dimension as total rank**:
`∑ₖ rank fₖ = dim Y`, so it has at most `dim Y` terms and each term has rank at most `dim Y`. -/
theorem decomposition_rank_sum {Y : NativeObject R} {m : ℕ} {f : Fin m → Matrix Y.X Y.X ℂ}
    (hf : ∀ k, Y.IsMinimal (f k)) (hsum : ∑ k, f k = 1) :
    ∑ k, isoRank (f k) = Fintype.card Y.X := by
  have h : ((∑ k, isoRank (f k) : ℕ) : ℂ) = ((Fintype.card Y.X : ℕ) : ℂ) := by
    push_cast
    rw [← Matrix.trace_one, ← hsum, Matrix.trace_sum]
    exact Finset.sum_congr rfl fun k _ => isoRank_eq_trace (hf k).proj.herm (hf k).proj.idem
  exact_mod_cast h

/-- A decomposition of the identity into minimal projections has at most `dim Y` summands. -/
theorem decomposition_card_le {Y : NativeObject R} {m : ℕ} {f : Fin m → Matrix Y.X Y.X ℂ}
    (hf : ∀ k, Y.IsMinimal (f k)) (hsum : ∑ k, f k = 1) : m ≤ Fintype.card Y.X := by
  rw [← decomposition_rank_sum hf hsum]
  calc m = ∑ _k : Fin m, 1 := by simp
    _ ≤ ∑ k, isoRank (f k) := Finset.sum_le_sum fun k _ =>
        isoRank_pos (hf k).proj.herm (hf k).proj.idem (hf k).ne_zero

/-- Every summand of a decomposition of the identity into minimal projections has rank at most `dim
    Y`. -/
theorem decomposition_rank_le {Y : NativeObject R} {m : ℕ} {f : Fin m → Matrix Y.X Y.X ℂ}
    (hf : ∀ k, Y.IsMinimal (f k)) (hsum : ∑ k, f k = 1) (k : Fin m) : isoRank (f k) ≤ Fintype.card Y.X := by
  rw [← decomposition_rank_sum hf hsum]
  exact Finset.single_le_sum (f := fun j => isoRank (f j)) (fun j _ => Nat.zero_le _) (Finset.mem_univ k)

/-- **The names of a dominated family** (Section 42): pairwise inequivalent minimal native projections on
objects dominated by a finite family `F` number at most `∑ b, dim F b`, and each has rank at most the
dimension of some member. -/
theorem names_le (Mi : MirrorData R) {ι β : Type} [Fintype β] (obj : ι → NativeObject R)
    (F : β → NativeObject R) (hdom : ∀ w, Dominated (obj w) F) {n : ℕ} (Z : Fin n → ι)
    (p : ∀ i, Matrix (obj (Z i)).X (obj (Z i)).X ℂ) (hmin : ∀ i, (obj (Z i)).IsMinimal (p i))
    (hdist : ∀ i j, Equivalent (obj (Z i)) (obj (Z j)) (p i) (p j) → i = j) :
    n ≤ ∑ b, Fintype.card (F b).X ∧ ∀ i, ∃ b, isoRank (p i) ≤ Fintype.card (F b).X := by
  classical
  choose m q hq _ hsum using fun b => exists_decomposition Mi (F b)
  have hm : ∀ b, m b ≤ Fintype.card (F b).X := fun b => decomposition_card_le (hq b) (hsum b)
  choose b k hbk using fun i => exists_equivalent_of_dominated Mi (hdom (Z i)) (hmin i) m q hq hsum
  let f : Fin n → Σ b, Fin (m b) := fun i => ⟨b i, k i⟩
  have hf : ∀ i, Equivalent (obj (Z i)) (F (f i).1) (p i) (q (f i).1 (f i).2) := hbk
  have finj : Function.Injective f := by
    intro i j h
    have hi := hf i
    rw [h] at hi
    exact hdist i j (Equivalent.trans (hmin i).proj (hmin j).proj hi (Equivalent.symm Mi (hf j)))
  refine ⟨?_, fun i => ⟨b i, ?_⟩⟩
  · calc n = Fintype.card (Fin n) := (Fintype.card_fin n).symm
      _ ≤ Fintype.card (Σ b, Fin (m b)) := Fintype.card_le_of_injective f finj
      _ = ∑ b, m b := by simp
      _ ≤ ∑ b, Fintype.card (F b).X := Finset.sum_le_sum fun b _ => hm b
  · rw [isoRank_eq_of_equivalent (hmin i).proj (hq _ _).proj (hbk i)]
    exact decomposition_rank_le (hq _) (hsum _) _

end SymPlGH.Decision.Even.Bound
