module

public import SymPlGH.Paper.Section14RecordKitWhite
public import SymPlGH.Decision.Even.Open.SeedKit
public import SymPlGH.Even.Direct.Leaf.LeafLaw

/-!
# The kit of the evaluation at the matrix of the datum, and the boxes of the entrance

The wire types of the kit at the matrix of the datum (Lemma 14.13, Step 6) are the class wires `W_{s,j}` of the two
sides (`strBlock`), the strings `Z_f` of the readouts of the weights (`zBlock`) and the duals of the currents of the
vacua (`bankBlock`), each a string of letters of the table based at the source one (`routeBlocks`, `routeBanks`).
The listed readouts are the readouts `k_f` of the weights and the readouts of (B2) at the vacua.

The boxes of the entrance (the proof of Lemma 14.21) are those of the table: the class vectors `v_{j,x}`, the boxes
`J_j` sending `v_{j,x}` to `v_{1,x} ⊗ v_{p(j),x}` (E2), the box of an edge joining the class wires of half-degree one to
`e · C(x,y)²` (E4), and for every weight `f` the box `B_f` leaving `f(x) v_{j,x}` (E3) (`routeEntKit`, `routeVCoupon`).
`routeEntKit_laws` and `routeVCoupon_law` prove the identities (E1) to (E4).

Lemmas 14.13 and 14.21, proof of Lemma 14.23.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14RecordKit

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Paper.WireSystemRoute SymPlGH.Decision.Even.Exist SymPlGH.Decision.Even.Open
open SymPlGH.Decision.Even.Cert (dimsOf)
open scoped BigOperators

/-! ## The numbering of the wire types -/

/-- The wire type of the class wire `W_{s,j}`. -/
def strBlock (s : Bool) (j : ℕ) : ℕ := 4 * (2 * j + s.toNat)

/-- The wire type of the string `Z_f` of the readout of the vertex state `n` of the side `s`. -/
def zBlock (s : Bool) (n : ℕ) : ℕ := 4 * (2 * n + s.toNat) + 1

/-- The wire type of the vacuum `ω` of the bank of the side `s`. -/
def bankBlock (s : Bool) (ω : ℕ) : ℕ := 4 * (2 * ω + s.toNat) + 2

/-- The side of a number: its parity. -/
def sideOf (k : ℕ) : Bool := decide (k % 2 = 1)

theorem block_digits (s : Bool) (j t : ℕ) (ht : t < 4) :
    (4 * (2 * j + s.toNat) + t) % 4 = t ∧ (4 * (2 * j + s.toNat) + t) / 4 / 2 = j ∧
      sideOf ((4 * (2 * j + s.toNat) + t) / 4) = s := by
  have hs := Bool.toNat_le s
  refine ⟨by omega, by omega, ?_⟩
  unfold sideOf
  cases s <;> simp <;> omega

theorem strBlock_digits (s : Bool) (j : ℕ) :
    strBlock s j % 4 = 0 ∧ strBlock s j / 4 / 2 = j ∧ sideOf (strBlock s j / 4) = s := by
  simpa [strBlock] using block_digits s j 0 (by omega)

theorem zBlock_digits (s : Bool) (n : ℕ) :
    zBlock s n % 4 = 1 ∧ zBlock s n / 4 / 2 = n ∧ sideOf (zBlock s n / 4) = s :=
  block_digits s n 1 (by omega)

theorem bankBlock_digits (s : Bool) (ω : ℕ) :
    bankBlock s ω % 4 = 2 ∧ bankBlock s ω / 4 / 2 = ω ∧ sideOf (bankBlock s ω / 4) = s :=
  block_digits s ω 2 (by omega)

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q}
  {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
      D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
    {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)]
    [DecidableEq (ClassVariant D DL DR C)]

/-- The replay table of the route at its typing. -/
local notation "𝕋" => routeTable X (routeTyping X)

/-- **The strings of the wire types**: the class wires, the strings of the readouts of the weights and the duals of
the currents of the vacua; every other number names the empty string. -/
def routeWl (c : ℕ) : Word :=
  if c % 4 = 0 then
    (if 1 ≤ c / 4 / 2 ∧ c / 4 / 2 ≤ (routeEnt X).N then (routeEnt X).str (sideOf (c / 4)) (c / 4 / 2) else [])
  else if c % 4 = 1 then
    (if c / 4 / 2 < (routeEnt X).fieldCount (sideOf (c / 4)) then
      (routeEnt X).zword (sideOf (c / 4)) (c / 4 / 2) else [])
  else if c % 4 = 2 then
    (if c / 4 / 2 ∈ (𝕋).vacua (sideOf (c / 4)) then
      [((routeExtraction X).vacLetter (c / 4 / 2), true)] else [])
  else []

variable {X}

theorem routeWl_str {s : Bool} {j : ℕ} (h₁ : 1 ≤ j) (h₂ : j ≤ (routeEnt X).N) :
    routeWl X (strBlock s j) = (routeEnt X).str s j := by
  obtain ⟨a, b, c⟩ := strBlock_digits s j
  simp only [routeWl, a, b, c, ↓reduceIte, h₁, h₂, and_self]

theorem routeWl_z {s : Bool} {n : ℕ} (h : n < (routeEnt X).fieldCount s) :
    routeWl X (zBlock s n) = (routeEnt X).zword s n := by
  obtain ⟨a, b, c⟩ := zBlock_digits s n
  simp only [routeWl, a, b, c, h, ↓reduceIte, one_ne_zero]

theorem routeWl_bank {s : Bool} {ω : ℕ} (h : ω ∈ (𝕋).vacua s) :
    routeWl X (bankBlock s ω) = [((routeExtraction X).vacLetter ω, true)] := by
  obtain ⟨a, b, c⟩ := bankBlock_digits s ω
  simp only [routeWl, a, b, c, h, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]

variable (X)

theorem routeWl_old (c : ℕ) : ∀ a ∈ routeWl X c, a.1 ∈ (routeLetters X).oldLetters := by
  intro a ha
  unfold routeWl at ha
  split_ifs at ha with h₁ h₂ h₃ h₄ h₅ h₆
  · exact (routeEnt X).strOld _ _ a ha
  · exact absurd ha List.not_mem_nil
  · exact (routeEnt X).zOld _ _ a ha
  · exact absurd ha List.not_mem_nil
  · rw [List.mem_singleton.1 ha]; exact (routeExtraction X).letterOld _ _ h₆
  · exact absurd ha List.not_mem_nil
  · exact absurd ha List.not_mem_nil

theorem routeWl_based (c : ℕ) : PathChain (routeLetters X).letterPath 1 (routeWl X c) := by
  unfold routeWl
  split_ifs with h₁ h₂ h₃ h₄ h₅ h₆
  · exact (routeEnt X).strBased _ _ h₂.1 h₂.2
  · rfl
  · exact (routeEnt X).zBased _ _ h₄
  · rfl
  · exact (routeExtraction X).vacLetter_pathChain h₆ true
  · rfl
  · rfl

/-- A bound for the numbers of the listed wire types. -/
def routeBound : ℕ :=
  (routeEnt X).N + (routeEnt X).fieldCount false + (routeEnt X).fieldCount true + ((𝕋).vacua false).sum +
    ((𝕋).vacua true).sum + 1

/-- The listed readouts of a side: `2 n` the readout of the weights of the vertex state `n`, `2 ω + 1` the readout of
(B2) at the vacuum `ω`. -/
def routeDecs (s : Bool) : List ℕ :=
  (List.range ((routeEnt X).fieldCount s)).map (2 * ·) ++ ((𝕋).vacua s).map (2 * · + 1)

theorem mem_routeDecs {s : Bool} {d : ℕ} (hd : d ∈ routeDecs X s) :
    (d % 2 = 0 ∧ d / 2 < (routeEnt X).fieldCount s) ∨ (d % 2 = 1 ∧ d / 2 ∈ (𝕋).vacua s) := by
  simp only [routeDecs, List.mem_append, List.mem_map, List.mem_range] at hd
  rcases hd with ⟨n, hn, rfl⟩ | ⟨ω, hω, rfl⟩
  · left; refine ⟨by omega, ?_⟩; rwa [show 2 * n / 2 = n by omega]
  · right; refine ⟨by omega, ?_⟩; rwa [show (2 * ω + 1) / 2 = ω by omega]

theorem le_sum_of_mem {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => exact absurd h List.not_mem_nil
  | cons b l ih =>
      rcases List.mem_cons.1 h with rfl | h
      · simp
      · simp only [List.sum_cons]; have := ih h; omega

/-- **The wire types and the listed readouts of the kit at the matrix of the datum.** -/
def routeBlocks : KitBlocks X where
  wl := routeWl X
  nb := 8 * routeBound X + 8
  old := routeWl_old X
  based := routeWl_based X
  decs := routeDecs X
  label s d := if d % 2 = 0 then (routeEnt X).dec s (d / 2) else (routeExtraction X).vacDecoder (d / 2)
  block s d := if d % 2 = 0 then zBlock s (d / 2) else bankBlock s (d / 2)
  labelMem s d hd := by
    rcases mem_routeDecs X hd with ⟨h₁, _⟩ | ⟨h₁, h₂⟩
    · simp only [h₁, ↓reduceIte]; exact (routeEnt X).decMem s _
    · simp only [h₁, one_ne_zero, ↓reduceIte]; exact (routeExtraction X).decoderMem s _ h₂
  blockLt s d hd := by
    have hs := Bool.toNat_le s
    rcases mem_routeDecs X hd with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · simp only [h₁, ↓reduceIte, zBlock]
      have : (routeEnt X).fieldCount s ≤ routeBound X := by cases s <;> simp [routeBound] <;> omega
      omega
    · simp only [h₁, one_ne_zero, ↓reduceIte, bankBlock]
      have := le_sum_of_mem h₂
      have : ((𝕋).vacua s).sum ≤ routeBound X := by cases s <;> simp [routeBound] <;> omega
      omega
  blockNe s d hd := by
    show routeWl X (if d % 2 = 0 then zBlock s (d / 2) else bankBlock s (d / 2)) ≠ []
    rcases mem_routeDecs X hd with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · simp only [h₁, ↓reduceIte, routeWl_z h₂]
      exact (routeEnt X).zwordNe s _ h₂
    · simp only [show ¬ d % 2 = 0 by omega, ↓reduceIte, routeWl_bank h₂]
      simp

/-- **The base vectors of the kit at the matrix of the datum.** -/
def routeBanks : KitBanks (routeBlocks X) where
  banks s := ((𝕋).vacua s).map (bankBlock s)
  vacOf c := c / 4 / 2
  bankVac s b hb := by
    obtain ⟨ω, hω, rfl⟩ := List.mem_map.1 hb
    rw [(bankBlock_digits s ω).2.1]
    exact hω
  bankWord s b hb := by
    obtain ⟨ω, hω, rfl⟩ := List.mem_map.1 hb
    rw [(bankBlock_digits s ω).2.1]
    exact routeWl_bank hω
  bankAll s ω hω := ⟨bankBlock s ω, List.mem_map_of_mem hω, (bankBlock_digits s ω).2.1⟩
  fold s b hb := by
    obtain ⟨ω, hω, rfl⟩ := List.mem_map.1 hb
    refine ⟨2 * ω + 1, List.mem_append_right _ (List.mem_map_of_mem hω), ?_, ?_⟩
    · show (if (2 * ω + 1) % 2 = 0 then _ else _) = _
      rw [if_neg (by omega), show (2 * ω + 1) / 2 = ω by omega]
    · show (if (2 * ω + 1) % 2 = 0 then _ else _) = _
      rw [if_neg (by omega), show (2 * ω + 1) / 2 = ω by omega, (bankBlock_digits s ω).2.1]

end Route

end SymPlGH.Paper.Section14RecordKit
