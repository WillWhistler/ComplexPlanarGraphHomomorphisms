module

public import SymPlGH.Paper.OddMomentSharp.B.Enumeration
public import SymPlGH.Paper.OddMomentSharp.B.Coefficients
public import SymPlGH.Paper.OddMomentBounds.PaperBounds

/-!
# A finite list of representatives on strings of the colour wire

Step 2 of the proof of Theorem 43.9, for vectors on strings of the colour wire `W` (with a basis indexed by `ι`).
A vector on a string of length `n` is a function `(Fin n → ι) → ℂ` (`StrVec`). The three operations are the given
tensors and the number `1` on the empty string (`oneVec`), the juxtaposition `u ⊗ w` (`juxtVec`) and a vector with
a wire bent round it, `∑_x e_x ⊗ u ⊗ e_x` (`bendVec`).

The wire `Z` (with a basis indexed by `ιZ`) passes each string, by a matrix `c n` for the strings of length `n`.
We assume what Section 17 gives for the vectors formed by the three operations and normalisation: their
projections `v v^*` commute with the passages (`Passes`), and their restricted passages lie in a finite set of at
most `N` maps of `Z`. Then (`exists_representatives`) there is a list of at most `N` unit vectors, the
representatives, with pairwise distinct restricted passages and strings of length at most `g · 2 ^ N`, such that
every vector `v` of (R1) to (R3) (`OneStep`: a given tensor, the number `1`, a juxtaposition of two
representatives, a representative with a wire bent round it) vanishes or is `A r` for a representative `r` and
the coefficient `A = v r^*`, which commutes with the passages, and whose two strings have at most `3 g · 2 ^ N`
wires together. The cup has two wires.

At the paper's numbers (`exists_representatives_paper`), `N = n_rep = repCount T m`, the strings of the given
tensors have length at most `l_giv = 5`, the representatives length at most `l_rep = repLen T m` and the
coefficients at most `l_pre = preLen T m` wires in their two strings together.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace SymPlGH.Paper.OddMomentSharp

open Matrix SymPlGH.Paper.OddMomentBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A vector on a string of the colour wire: its length `n` and its entries, indexed by the basis strings
`Fin n → ι`. -/
abbrev StrVec (ι : Type*) := Σ n : ℕ, (Fin n → ι) → ℂ

/-- The number `1` on the empty string. -/
def oneVec : StrVec ι := ⟨0, fun _ => 1⟩

/-- The juxtaposition `u ⊗ w` of two vectors on strings of the colour wire. -/
def juxtVec (u w : StrVec ι) : StrVec ι :=
  ⟨u.1 + w.1, fun x => u.2 (fun i => x (Fin.castAdd w.1 i)) * w.2 (fun j => x (Fin.natAdd u.1 j))⟩

/-- A vector with a wire bent round it, `∑_x e_x ⊗ u ⊗ e_x`: the first and the last wire carry the same basis
vector. -/
def bendVec (u : StrVec ι) : StrVec ι :=
  ⟨u.1 + 2, fun x => if x 0 = x (Fin.last (u.1 + 1)) then u.2 (fun i => x i.castSucc.succ) else 0⟩

/-- The normalised vector, on the same string. -/
def nrmStrVec (u : StrVec ι) : StrVec ι := ⟨u.1, nrmVec u.2⟩

variable {ιZ : Type*} [Fintype ιZ] [DecidableEq ιZ]

/-- The bound of the restricted passages from a finite set of at most `N` maps that contains them. -/
theorem exists_finset_of_set {α : Type*} {P : Set α} {N : ℕ} (hP : P.Finite) (hN : Nat.card P ≤ N)
    {Q : α → Prop} (hQ : ∀ a, Q a → a ∈ P) : ∃ S : Finset α, S.card ≤ N ∧ ∀ a, Q a → a ∈ S :=
  ⟨hP.toFinset, by rwa [← Nat.card_eq_card_finite_toFinset], fun a ha => hP.mem_toFinset.2 (hQ a ha)⟩

/-- **A finite list of representatives** (Step 2 of Theorem 43.9, for any bound `N` of the number of restricted
passages and any bound `g ≥ 2` of the strings of the given tensors). The vectors formed from the given tensors and
the number `1` by juxtaposition, bending and normalisation are assumed to have projections that commute with the
passages `c`, and restricted passages in a set of at most `N` maps. Then there are at most `N` representatives:
unit vectors, formed, with pairwise distinct restricted passages, on strings of length at most `g · 2 ^ N`. Each
vector `v` of (R1) to (R3) vanishes or is `A r` for a representative `r`, with the coefficient `A = v r^*`, which
commutes with the passages and has at most `3 g · 2 ^ N` wires in its two strings together. -/
theorem exists_representatives (c : ∀ n : ℕ, Matrix ((Fin n → ι) × ιZ) (ιZ × (Fin n → ι)) ℂ)
    (given : List (StrVec ι)) {g N : ℕ} (hg : 2 ≤ g) (hgiven : ∀ σ ∈ given, σ.1 ≤ g)
    (hproj : ∀ u, Formed (oneVec :: given) juxtVec bendVec nrmStrVec u →
      Passes (c u.1) (c u.1) (vecMulVec u.2 (star u.2)))
    (hfin : ∃ S : Finset (Matrix ιZ ιZ ℂ), S.card ≤ N ∧
      ∀ u, Formed (oneVec :: given) juxtVec bendVec nrmStrVec u → u.2 ≠ 0 → rpass (c u.1) u.2 ∈ S) :
    ∃ reps : List (StrVec ι), reps.length ≤ N ∧ (reps.map fun r => rpass (c r.1) r.2).Nodup ∧
      (∀ r ∈ reps, Formed (oneVec :: given) juxtVec bendVec nrmStrVec r ∧ star r.2 ⬝ᵥ r.2 = 1 ∧
        r.1 ≤ g * 2 ^ N) ∧
      (∀ v, OneStep (oneVec :: given) juxtVec bendVec reps v →
        v.2 = 0 ∨ ∃ r ∈ reps, Passes (c r.1) (c v.1) (vecMulVec v.2 (star r.2)) ∧
          vecMulVec v.2 (star r.2) *ᵥ r.2 = v.2 ∧ r.1 + v.1 ≤ 3 * (g * 2 ^ N)) ∧
      2 ≤ 3 * (g * 2 ^ N) := by
  classical
  obtain ⟨S, hSN, hS⟩ := hfin
  have hgiven' : ∀ v ∈ oneVec :: given, (v : StrVec ι).1 ≤ g := by
    intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact Nat.zero_le _
    · exact hgiven v hv
  have hnrm : ∀ v : StrVec ι, v.2 ≠ 0 → (nrmStrVec v).2 ≠ 0 ∧
      rpass (c (nrmStrVec v).1) (nrmStrVec v).2 = rpass (c v.1) v.2 ∧ (nrmStrVec v).1 ≤ v.1 :=
    fun v hv => ⟨nrmVec_ne_zero hv, rpass_nrmVec _ hv, le_rfl⟩
  obtain ⟨L, hLc, hLd, hLr, hLs⟩ := exists_saturated_list (len := Sigma.fst) (S := S)
    (key := fun r : StrVec ι => rpass (c r.1) r.2) (nz := fun r : StrVec ι => r.2 ≠ 0) hg hgiven'
    (fun _ _ => le_rfl) (fun _ => le_rfl) hnrm hS
  have hpow : g * 2 ^ S.card ≤ g * 2 ^ N := Nat.mul_le_mul_left g (Nat.pow_le_pow_right (by norm_num) hSN)
  have hgl : g ≤ g * 2 ^ N := Nat.le_mul_of_pos_right g (Nat.two_pow_pos _)
  have hunit : ∀ r ∈ L, star r.2 ⬝ᵥ r.2 = 1 := by
    intro r hr
    obtain ⟨-, hnz, ⟨v, rfl⟩, -⟩ := hLr r hr
    have hv : v.2 ≠ 0 := by
      intro h0
      apply hnz
      change nrmVec v.2 = 0
      rw [h0]
      unfold nrmVec
      rw [smul_zero]
    exact star_nrmVec_dotProduct hv
  refine ⟨L, hLc.trans hSN, hLd, fun r hr => ⟨(hLr r hr).1, hunit r hr, (hLr r hr).2.2.2.trans hpow⟩, ?_,
    by omega⟩
  intro v hv
  by_cases hv0 : v.2 = 0
  · exact Or.inl hv0
  · right
    obtain ⟨r, hr, hkey⟩ := hLs v hv hv0
    have hrf := (hLr r hr).1
    have hvf := hv.formed _ _ _ nrmStrVec fun r hr => (hLr r hr).1
    have hlen : v.1 ≤ 2 * (g * 2 ^ N) :=
      oneStep_len_le Sigma.fst hg hgl hgiven' (fun _ _ => le_rfl) (fun _ => le_rfl)
        (fun r hr => (hLr r hr).2.2.2.trans hpow) hv
    refine ⟨r, hr, coefficient_passes (hproj r hrf) (hproj v hvf) (hunit r hr) hv0 hkey.symm,
      vecMulVec_mulVec_unit (hunit r hr), ?_⟩
    have := (hLr r hr).2.2.2.trans hpow
    omega

/-- **A finite list of representatives at the numbers of Theorem 43.9.** As `exists_representatives`, for given
tensors on strings of length at most `l_giv = 5` and at most `n_rep = repCount T m` restricted passages: at most
`n_rep` representatives, on strings of length at most `l_rep = repLen T m`, and coefficients, and the cup, with
at most `l_pre = preLen T m` wires in their two strings together. -/
theorem exists_representatives_paper (T m : ℕ)
    (c : ∀ n : ℕ, Matrix ((Fin n → ι) × ιZ) (ιZ × (Fin n → ι)) ℂ)
    (given : List (StrVec ι)) (hgiven : ∀ σ ∈ given, σ.1 ≤ givenLen)
    (hproj : ∀ u, Formed (oneVec :: given) juxtVec bendVec nrmStrVec u →
      Passes (c u.1) (c u.1) (vecMulVec u.2 (star u.2)))
    (hfin : ∃ S : Finset (Matrix ιZ ιZ ℂ), S.card ≤ repCount T m ∧
      ∀ u, Formed (oneVec :: given) juxtVec bendVec nrmStrVec u → u.2 ≠ 0 → rpass (c u.1) u.2 ∈ S) :
    ∃ reps : List (StrVec ι), reps.length ≤ repCount T m ∧ (reps.map fun r => rpass (c r.1) r.2).Nodup ∧
      (∀ r ∈ reps, Formed (oneVec :: given) juxtVec bendVec nrmStrVec r ∧ star r.2 ⬝ᵥ r.2 = 1 ∧
        r.1 ≤ repLen T m) ∧
      (∀ v, OneStep (oneVec :: given) juxtVec bendVec reps v →
        v.2 = 0 ∨ ∃ r ∈ reps, Passes (c r.1) (c v.1) (vecMulVec v.2 (star r.2)) ∧
          vecMulVec v.2 (star r.2) *ᵥ r.2 = v.2 ∧ r.1 + v.1 ≤ preLen T m) ∧
      2 ≤ preLen T m :=
  exists_representatives c given (by decide) hgiven hproj hfin

end SymPlGH.Paper.OddMomentSharp
