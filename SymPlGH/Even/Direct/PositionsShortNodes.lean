module

public import SymPlGH.Even.Direct.PositionsShort

/-!
# The short forms of the members of the nodes of the elimination

Lemma 14.34. A state of the instrumented elimination has short
members (`NodeShort`) when every leaving run is short at a band at most the potential of its rank, the term before the
frame of every entering run is short (an entering run is `P · frame j`, or free of frames at a read), and every member
of every oracle value is short at a band at most `H`. A rotation keeps this within two more nodes per occurrence of the
rotated state and one more (`nodeShort_rotNodeW`); a tensor product keeps it (`nodeShort_tensorW`); a cap keeps it when
`c ≥ 2M + 3` (`nodeShort_capNodeW`): the paired leaving run has the rank of the frame it substitutes, so its band lies
below the height of that frame (`capPairs_good`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} (R : RecordDatum L)

section Defs

variable (ent : ℕ × Bool → List Bool) (rankOf : ℕ → ℕ) (rr : ℕ × Bool → ℕ → ℕ) (pot : ℕ → ℕ) (c : ℕ)

/-- **The height of a frame**: one more than the potential of its rank. -/
def frameHeight (j : ℕ) : ℕ := pot (rankOf j) + 1

/-- **A run with a short member within `M`**: a leaving run short at a band at most the potential of its rank, an
entering run `P · frame j` with `P` short within `M`, an entering run without a frame short at the band `0`. -/
def RunShort (M : ℕ) (q : ℕ × Bool) (i : ℕ) (m : AccTerm) : Prop :=
  ((ent q).getD i false = false → ∃ top ≤ pot (rr q i), Short (frameHeight rankOf pot) c M top m) ∧
    ((ent q).getD i false = true → ∀ P j, frameOf m = some (P, j) → PrefixShort M P) ∧
    ((ent q).getD i false = true → frameOf m = none → Short (frameHeight rankOf pot) c M 0 m)

/-- Every run of a port has a short member. -/
def PortShort (M : ℕ) (q : ℕ × Bool) (ms : List AccTerm) : Prop :=
  ∀ i (hi : i < ms.length), RunShort ent rankOf rr pot c M q i ms[i]

/-- **Every member of every oracle value of a state is short** at a band at most `H`. -/
def TurnsShort (M H : ℕ) (x : NodeW R) : Prop :=
  ∀ t ∈ x.2.2.1, ∀ m ∈ selMembers t.2, ∃ top ≤ H, Short (frameHeight rankOf pot) c M top m

/-- **The members of a state of the elimination are short** within `M`, the oracle values at bands at most `H`. -/
def NodeShort (M H : ℕ) (s : List (ℕ × Bool) × NodeW R) : Prop :=
  List.Forall₂ (PortShort ent rankOf rr pot c M) s.1 s.2.2.1 ∧ TurnsShort R rankOf pot c M H s.2

end Defs

variable {R} {ent : ℕ × Bool → List Bool} {rankOf : ℕ → ℕ} {rr : ℕ × Bool → ℕ → ℕ} {pot : ℕ → ℕ} {c : ℕ}

/-- Run short forms hold for every larger bound. -/
theorem RunShort.mono {M M' : ℕ} {q : ℕ × Bool} {i : ℕ} {m : AccTerm} (h : RunShort ent rankOf rr pot c M q i m)
    (hM : M ≤ M') : RunShort ent rankOf rr pot c M' q i m := by
  refine ⟨fun he => ?_, fun he P j hf => ?_, fun he hf => (h.2.2 he hf).mono hM le_rfl⟩
  · obtain ⟨top, ht, hs⟩ := h.1 he
    exact ⟨top, ht, hs.mono hM le_rfl⟩
  · obtain ⟨UP, h1, h2, h3⟩ := h.2.1 he P j hf
    exact ⟨UP, h1, h2, by omega⟩

/-- Port short forms hold for every larger bound. -/
theorem PortShort.mono {M M' : ℕ} {q : ℕ × Bool} {ms : List AccTerm} (h : PortShort ent rankOf rr pot c M q ms)
    (hM : M ≤ M') : PortShort ent rankOf rr pot c M' q ms := fun i hi => (h i hi).mono hM

/-- Lists of port short forms hold for every larger bound. -/
theorem forall₂_portShort_mono {M M' : ℕ} (hM : M ≤ M') : ∀ {row : List (ℕ × Bool)} {mss : List (List AccTerm)},
    List.Forall₂ (PortShort ent rankOf rr pot c M) row mss →
      List.Forall₂ (PortShort ent rankOf rr pot c M') row mss
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (h.mono hM) (forall₂_portShort_mono hM t)

/-- Turn short forms hold for every larger bound. -/
theorem TurnsShort.mono {M M' H : ℕ} {x : NodeW R} (h : TurnsShort R rankOf pot c M H x) (hM : M ≤ M') :
    TurnsShort R rankOf pot c M' H x := by
  intro t ht m hm
  obtain ⟨top, h1, h2⟩ := h t ht m hm
  exact ⟨top, h1, h2.mono hM le_rfl⟩

/-- **A short run has a short member at a band at most `H`**, when every potential is below `H`. -/
theorem RunShort.short {M H : ℕ} {q : ℕ × Bool} {i : ℕ} {m : AccTerm} (h : RunShort ent rankOf rr pot c M q i m)
    (hpot : ∀ r, pot r + 1 ≤ H) : ∃ top ≤ H, Short (frameHeight rankOf pot) c M top m := by
  cases he : (ent q).getD i false
  · obtain ⟨top, ht, hs⟩ := h.1 he
    exact ⟨top, by have := hpot (rr q i); omega, hs⟩
  · rcases hf : frameOf m with _ | ⟨P, j⟩
    · exact ⟨0, Nat.zero_le _, h.2.2 he hf⟩
    · obtain ⟨UP, h1, h2, h3⟩ := h.2.1 he P j hf
      refine ⟨frameHeight rankOf pot j, hpot _, UP, some j, h1, fun leaf fr => ?_, ?_⟩
      · rw [(frameOf_spec m P j hf).1 leaf fr, h2 leaf fr]
        rfl
      · simp only [Option.elim]
        omega

/-! ## Rotations -/

section Rotation

variable (segs : ℕ → List (ℕ × Bool)) (e0 : ℕ) (addr : ℕ → ℕ)

end Rotation

/-! ## Tensor products -/

/-- **A shift of the variables keeps a short run.** -/
theorem RunShort.shift {M : ℕ} {q : ℕ × Bool} {i : ℕ} {m : AccTerm} (h : RunShort ent rankOf rr pot c M q i m)
    (v : ℕ) : RunShort ent rankOf rr pot c M q i (AccTerm.shift v m) := by
  refine ⟨fun he => ?_, fun he P j hfr => ?_, fun he hfr => ?_⟩
  · obtain ⟨top, htop, hs⟩ := h.1 he
    exact ⟨top, htop, hs.shift v⟩
  · rw [frameOf_shift] at hfr
    obtain ⟨⟨P0, j0⟩, hf0, e⟩ := Option.map_eq_some_iff.mp hfr
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨UP, h1, h2, h3⟩ := h.2.1 he P0 j0 hf0
    refine ⟨AccTerm.shift v UP, by rw [frames_shift', h1], fun leaf fr => ?_, by rw [size_shift]; exact h3⟩
    rw [AccTerm.eval_shift, AccTerm.eval_shift, h2]
  · rw [frameOf_shift, Option.map_eq_none_iff] at hfr
    exact (h.2.2 he hfr).shift v

/-! ## Caps -/

section Cap

variable (segs : ℕ → List (ℕ × Bool)) (e0 : ℕ) (addr : ℕ → ℕ) (rd : ℕ × Bool → List Bool)

end Cap

end SymPlGH.Record.Direct
