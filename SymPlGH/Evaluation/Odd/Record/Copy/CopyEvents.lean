module

public import SymPlGH.Evaluation.Odd.Record.CopiesChain
public import SymPlGH.Evaluation.Odd.Record.CombChainHeight

/-!
# The coordinates of the generator copies as one fold of events

Lemma 15.24 (a list of generator states is joined in its given order by the corner tables; a local
contraction forming a table from saved tables is a sum of polynomially many products of bounded
length at binary nodes).

The coordinates of a list of joined generator copies (`copiesCoords`) are one fold over a list of events
(`foldl_copyEvents`): the start of a copy, which spreads the coordinates over the suffixes of its expansion
(`copyInit`), and the levels of the record, each one letter of the copy (`copyStepL`, the step `copyStep` read from one
entry of the record). Along the events the coordinates keep one coordinate bound whose binary sizes grow additively,
by the sizes of the bounds of the expansions and of the coordinates of the levels (`copyEvents_bd`); so every state of
the fold has encoded size at most `copyCap` (`copyEvents_size_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Statement
open scoped BigOperators

namespace CChain

/-! ## The events -/

section Events

variable {K : Type} [Field K] (d : ℕ)

/-- **One letter of a copy at a level with the flags `σ` and the coordinates `Γ`**: `copyStep` at one entry of the
record. -/
def copyStepL (σ : List ℕ) (Γ : List (List K)) (Y : List (List K)) : List (List K) :=
  (List.range (Y.length / d)).map fun s => vadd σ.length ((List.range d).map fun g =>
    lcomb σ.length (Y.getD (g + d * s) []) fun e => Γ.getD (candIdx d e g) [])

/-- An event of the fold of the copies: the start of a copy with its expansion (tag `true`) or one level with its
entry of the record (tag `false`). -/
abbrev CopyEv (K : Type) := (Bool × List K) × Entry K

/-- **One event of the fold of the copies.** -/
def evStep (e : CopyEv K) (Y : List (List K)) : List (List K) :=
  if e.1.1 then copyInit e.1.2 (Y.getD 0 []) else copyStepL d e.2.1 e.2.2 Y

/-- **The events of the copies** `0, …, n − 1` over the record `hist`: the start of the copy `i` with its expansion
`β i`, then the `r i` levels of the record from `lvl r 0 i`. -/
def copyEvents (hist : List (Entry K)) (r : ℕ → ℕ) (β : ℕ → List K) (n : ℕ) : List (CopyEv K) :=
  (List.range n).flatMap fun i => ((true, β i), ([], [])) ::
    (List.range (r i)).map fun j => ((false, []), hist.getD (lvl r 0 i + j) ([], []))

/-- Folding the copy levels. -/
theorem foldl_copyLevels (hist : List (Entry K)) (p : ℕ) (β ζ : List K) :
    ∀ m, ((List.range m).map fun j => (((false, []), hist.getD (p + j) ([], [])) : CopyEv K)).foldl
      (fun Y e => evStep d e Y) (copyIter d hist p β ζ 0) = copyIter d hist p β ζ m
  | 0 => rfl
  | m + 1 => by
    rw [List.range_succ, List.map_append, List.foldl_append, foldl_copyLevels hist p β ζ m]
    rfl

/-- **The fold of the events of the copies computes their coordinates** (Section 15). -/
theorem foldl_copyEvents (hist : List (Entry K)) (r : ℕ → ℕ) (β : ℕ → List K) (ζ₀ : List K) :
    ∀ n, ((copyEvents hist r β n).foldl (fun Y e => evStep d e Y) [ζ₀]).getD 0 [] = copiesCoords d hist r β 0 ζ₀ n
  | 0 => rfl
  | n + 1 => by
    have hev : copyEvents hist r β (n + 1) = copyEvents hist r β n ++ (((true, β n), ([], [])) ::
        (List.range (r n)).map fun j => (((false, []), hist.getD (lvl r 0 n + j) ([], [])) : CopyEv K)) := by
      simp only [copyEvents, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
    have hinit : ∀ Y : List (List K), evStep d ((true, β n), ([], [])) Y = copyInit (β n) (Y.getD 0 []) :=
      fun _ => rfl
    rw [hev, List.foldl_append, List.foldl_cons, hinit, foldl_copyEvents hist r β ζ₀ n]
    exact congrArg (fun Y => Y.getD 0 []) (foldl_copyLevels d hist (lvl r 0 n) (β n) _ (r n))

end Events

/-! ## The bounds of the events -/

section Bounds

variable {dP : ℕ} (P : Presentation dP)

local notation "C" => commonDenominator P.structureValues
local notation "S" => commonNumeratorBound P.structureValues

variable {P}

/-- A sum of bounded coordinates is bounded. -/
theorem coordinateBound_listSum {D B : ℕ} (hD : 0 < D) :
    ∀ l : List P.K, (∀ x ∈ l, P.CoordinateBound D B x) → P.CoordinateBound D (l.length * B) l.sum
  | [], _ => by simpa using P.coordinateBound_zero D 0 hD
  | x :: l, h => by
    have ih := coordinateBound_listSum hD l fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx := (h x List.mem_cons_self).add_same_denominator P ih
    rw [List.sum_cons, List.length_cons]
    exact hx.mono_numerator P (le_of_eq (by ring))

/-- **A combination of rows** has the bound of the coefficients times the rows, times the number of coefficients. -/
theorem lcomb_bd {Dv Bv DΓ BΓ vl : ℕ} (n : ℕ) (v : List P.K) (row : ℕ → List P.K) (hv : LBd P Dv Bv v)
    (hvl : v.length ≤ vl) (hrow : ∀ e, LBd P DΓ BΓ (row e)) (hpos : 0 < DΓ) :
    LBd P (Dv * DΓ * C) (vl * (P.dimension * P.dimension * Bv * BΓ * S)) (lcomb n v row) := by
  have hC : 0 < C := commonDenominator_pos _
  refine ⟨Nat.mul_pos (Nat.mul_pos hv.1 hpos) hC, fun x hx => ?_⟩
  simp only [lcomb, List.mem_map, List.mem_range] at hx
  obtain ⟨c, -, rfl⟩ := hx
  rw [list_sum_range]
  have h := Presentation.CoordinateBound.finset_sum P (Finset.range v.length) (fun e => v.getD e 0 * (row e).getD c 0)
    (Dv * DΓ * C) (P.dimension * P.dimension * Bv * BΓ * S) (Nat.mul_pos (Nat.mul_pos hv.1 hpos) hC)
    fun e _ => (hv.getD e).mul P ((hrow e).getD c)
  rw [Finset.card_range] at h
  exact h.mono_numerator P (Nat.mul_le_mul_right _ hvl)

/-- **A sum of vectors** has their bound times their number. -/
theorem vadd_bd {D B m : ℕ} (n : ℕ) (vs : List (List P.K)) (hvs : ∀ v ∈ vs, LBd P D B v) (hm : vs.length ≤ m)
    (hD : 0 < D) : LBd P D (m * B) (vadd n vs) := by
  refine ⟨hD, fun x hx => ?_⟩
  simp only [vadd, List.mem_map, List.mem_range] at hx
  obtain ⟨c, -, rfl⟩ := hx
  have h := coordinateBound_listSum hD (vs.map fun v => v.getD c 0) fun y hy => by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
    exact (hvs v hv).getD c
  rw [List.length_map] at h
  exact h.mono_numerator P (Nat.mul_le_mul_right _ hm)

/-- **One coordinate bound and one length bound for all vectors of a state.** -/
def YBd (D B vl : ℕ) (Y : List (List P.K)) : Prop := ∀ v ∈ Y, LBd P D B v ∧ v.length ≤ vl

/-- The rows of bounded data are bounded. -/
theorem YBd.getD {D B vl : ℕ} {Y : List (List P.K)} (h : YBd D B vl Y) (hD : 0 < D) (i : ℕ) :
    LBd P D B (Y.getD i []) ∧ (Y.getD i []).length ≤ vl := by
  by_cases hi : i < Y.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]
    exact ⟨⟨hD, fun x hx => by simp at hx⟩, by simp⟩

/-- **The start of a copy**: the bound of the expansion times the bound of the coordinates. -/
theorem copyInit_bd {Dβ Bβ D B vl : ℕ} (β ζ : List P.K) (hβ : LBd P Dβ Bβ β) (hζ : LBd P D B ζ)
    (hζl : ζ.length ≤ vl) :
    YBd (Dβ * D * C) (P.dimension * P.dimension * Bβ * B * S) vl (copyInit β ζ) ∧
      (copyInit β ζ).length = β.length := by
  have hC : 0 < C := commonDenominator_pos _
  refine ⟨fun v hv => ?_, by simp [copyInit]⟩
  simp only [copyInit, List.mem_map] at hv
  obtain ⟨b, hb, rfl⟩ := hv
  refine ⟨⟨Nat.mul_pos (Nat.mul_pos hβ.1 hζ.1) hC, fun x hx => ?_⟩, by simpa using hζl⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact (hβ.2 b hb).mul P (hζ.2 y hy)

/-- **One letter of a copy**: the bound of the state times the bound of the coordinates of the level, times the
number of members and the length of the vectors. -/
theorem copyStepL_bd {D B DΓ BΓ vl : ℕ} (d : ℕ) (σ : List ℕ) (Γ : List (List P.K)) (Y : List (List P.K))
    (hY : YBd D B vl Y) (hD : 0 < D) (hΓ : ∀ row ∈ Γ, LBd P DΓ BΓ row) (hpos : 0 < DΓ) (hσ : σ.length ≤ vl) :
    YBd (D * DΓ * C) (d * (vl * (P.dimension * P.dimension * B * BΓ * S))) vl (copyStepL d σ Γ Y) ∧
      (copyStepL d σ Γ Y).length ≤ Y.length := by
  have hC : 0 < C := commonDenominator_pos _
  refine ⟨fun v hv => ?_, ?_⟩
  · simp only [copyStepL, List.mem_map, List.mem_range] at hv
    obtain ⟨s, -, rfl⟩ := hv
    refine ⟨vadd_bd _ _ (fun w hw => ?_) (by simp) (Nat.mul_pos (Nat.mul_pos hD hpos) hC), by simp [vadd]; exact hσ⟩
    obtain ⟨g, -, rfl⟩ := List.mem_map.mp hw
    exact lcomb_bd _ _ _ (hY.getD hD _).1 (hY.getD hD _).2 (fun e => rowBd_getD hΓ hpos _) hpos
  · simp only [copyStepL, List.length_map, List.length_range]
    exact Nat.div_le_self _ _

/-- The bound of the events of a fold of the copies: an expansion bounded within the size increments `sD`, `sB` and of
length at most `yl`, or a level with coordinates bounded within the increments and at most `vl` members. -/
def EvBd (d vl yl sD sB : ℕ) (e : CopyEv P.K) : Prop :=
  (e.1.1 = true → ∃ Dβ Bβ : ℕ, LBd P Dβ Bβ e.1.2 ∧ Nat.size Dβ + Nat.size C ≤ sD ∧
    Nat.size (P.dimension * P.dimension * Bβ * S) ≤ sB ∧ e.1.2.length ≤ yl) ∧
  (e.1.1 = false → ∃ DΓ BΓ : ℕ, (∀ row ∈ e.2.2, LBd P DΓ BΓ row) ∧ 0 < DΓ ∧ Nat.size DΓ + Nat.size C ≤ sD ∧
    Nat.size (d * (vl * (P.dimension * P.dimension * BΓ * S))) ≤ sB ∧ e.2.1.length ≤ vl)

/-- **One event keeps the bound of the state, the binary sizes growing by the increments.** -/
theorem evStep_bd {d vl yl sD sB D B : ℕ} (e : CopyEv P.K) (he : EvBd d vl yl sD sB e) (Y : List (List P.K))
    (hY : YBd D B vl Y) (hD : 0 < D) (hYl : Y.length ≤ yl) :
    ∃ D' B' : ℕ, YBd D' B' vl (evStep d e Y) ∧ 0 < D' ∧ (evStep d e Y).length ≤ yl ∧
      Nat.size D' ≤ Nat.size D + sD ∧ Nat.size B' ≤ Nat.size B + sB := by
  have hC : 0 < C := commonDenominator_pos _
  rcases hb : e.1.1 with _ | _
  · obtain ⟨DΓ, BΓ, hΓ, hpos, hsD, hsB, hσ⟩ := he.2 hb
    have hev : evStep d e Y = copyStepL d e.2.1 e.2.2 Y := by simp [evStep, hb]
    obtain ⟨h1, h2⟩ := copyStepL_bd d e.2.1 e.2.2 Y hY hD hΓ hpos hσ
    refine ⟨D * DΓ * C, d * (vl * (P.dimension * P.dimension * B * BΓ * S)), hev ▸ h1,
      Nat.mul_pos (Nat.mul_pos hD hpos) hC, hev ▸ h2.trans hYl, ?_, ?_⟩
    · have := size_mul_le' (D * DΓ) C
      have := size_mul_le' D DΓ
      omega
    · have e1 : d * (vl * (P.dimension * P.dimension * B * BΓ * S)) =
          B * (d * (vl * (P.dimension * P.dimension * BΓ * S))) := by ring
      rw [e1]
      have := size_mul_le' B (d * (vl * (P.dimension * P.dimension * BΓ * S)))
      omega
  · obtain ⟨Dβ, Bβ, hβ, hsD, hsB, hβl⟩ := he.1 hb
    have hev : evStep d e Y = copyInit e.1.2 (Y.getD 0 []) := by simp [evStep, hb]
    obtain ⟨h1, h2⟩ := copyInit_bd e.1.2 (Y.getD 0 []) hβ (hY.getD hD 0).1 (hY.getD hD 0).2
    refine ⟨Dβ * D * C, P.dimension * P.dimension * Bβ * B * S, hev ▸ h1,
      Nat.mul_pos (Nat.mul_pos hβ.1 hD) hC, by rw [hev, h2]; exact hβl, ?_, ?_⟩
    · have := size_mul_le' (Dβ * D) C
      have := size_mul_le' Dβ D
      omega
    · have e1 : P.dimension * P.dimension * Bβ * B * S = B * (P.dimension * P.dimension * Bβ * S) := by ring
      rw [e1]
      have := size_mul_le' B (P.dimension * P.dimension * Bβ * S)
      omega

/-- **Along the events the state keeps one bound**, with binary sizes growing by the increments at every event. -/
theorem copyEvents_bd {d vl yl sD sB D₀ B₀ : ℕ} (evs : List (CopyEv P.K)) (hev : ∀ e ∈ evs, EvBd d vl yl sD sB e)
    (Y₀ : List (List P.K)) (hY₀ : YBd D₀ B₀ vl Y₀) (hD₀ : 0 < D₀) (hYl : Y₀.length ≤ yl) :
    ∀ m ≤ evs.length, ∃ D B : ℕ, YBd D B vl ((evs.take m).foldl (fun Y e => evStep d e Y) Y₀) ∧ 0 < D ∧
      ((evs.take m).foldl (fun Y e => evStep d e Y) Y₀).length ≤ yl ∧
      Nat.size D ≤ Nat.size D₀ + m * sD ∧ Nat.size B ≤ Nat.size B₀ + m * sB
  | 0, _ => ⟨D₀, B₀, hY₀, hD₀, hYl, by simp, by simp⟩
  | m + 1, hm => by
    obtain ⟨D, B, hY, hD, hl, hsD, hsB⟩ := copyEvents_bd evs hev Y₀ hY₀ hD₀ hYl m (by omega)
    have hmlt : m < evs.length := by omega
    rw [List.take_add_one, List.getElem?_eq_getElem hmlt, Option.toList_some, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    obtain ⟨D', B', hY', hD', hl', hsD', hsB'⟩ := evStep_bd evs[m] (hev _ (List.getElem_mem hmlt)) _ hY hD hl
    exact ⟨D', B', hY', hD', hl', by rw [Nat.succ_mul]; omega, by rw [Nat.succ_mul]; omega⟩

variable (P) in
/-- **The cap of the fold of the copies**: the encoded size of a state of at most `yl` vectors of length at most `vl`
with a bound of binary sizes at most `z`. -/
def copyCap (yl vl z : ℕ) : ℕ :=
  2 * (yl * (2 * (vl * (2 * (P.dimension * (3 * (z + z + 1) + 4) + 1) + 1) + 1) + 1) + 1)

/-- **Every state of the fold of the copies fits the cap.** -/
theorem copyEvents_size_le {d vl yl sD sB D₀ B₀ : ℕ} (evs : List (CopyEv P.K))
    (hev : ∀ e ∈ evs, EvBd d vl yl sD sB e) (Y₀ : List (List P.K)) (hY₀ : YBd D₀ B₀ vl Y₀) (hD₀ : 0 < D₀)
    (hYl : Y₀.length ≤ yl) {z : ℕ} (hz : Nat.size D₀ + evs.length * sD + (Nat.size B₀ + evs.length * sB) ≤ z) :
    ∀ m ≤ evs.length, (listBitEncoding (listBitEncoding P.bitEncoding)).size
      ((evs.take m).foldl (fun Y e => evStep d e Y) Y₀) ≤ copyCap P yl vl z := by
  intro m hm
  obtain ⟨D, B, hY, -, hl, hsD, hsB⟩ := copyEvents_bd evs hev Y₀ hY₀ hD₀ hYl m hm
  have hsD' : Nat.size D ≤ z := by
    have := Nat.mul_le_mul_right sD hm
    omega
  have hsB' : Nat.size B ≤ z := by
    have := Nat.mul_le_mul_right sB hm
    omega
  have hentry : ∀ v ∈ (evs.take m).foldl (fun Y e => evStep d e Y) Y₀, ∀ x ∈ v,
      P.bitEncoding.size x ≤ 2 * (P.dimension * (3 * (z + z + 1) + 4) + 1) := by
    intro v hv x hx
    refine (P.fieldSize_le_of_coordinateBound ((hY v hv).1.2 x hx)).trans ?_
    have h2 : 3 * (Nat.size B + Nat.size D + 1) + 4 ≤ 3 * (z + z + 1) + 4 := by omega
    have h3 := Nat.mul_le_mul_left P.dimension h2
    omega
  have hvec : ∀ v ∈ (evs.take m).foldl (fun Y e => evStep d e Y) Y₀, (listBitEncoding P.bitEncoding).size v ≤
      2 * (vl * (2 * (P.dimension * (3 * (z + z + 1) + 4) + 1) + 1) + 1) := by
    intro v hv
    refine (listBitEncoding_size_le _ v _ (hentry v hv)).trans ?_
    have := Nat.mul_le_mul_right (2 * (P.dimension * (3 * (z + z + 1) + 4) + 1) + 1) (hY v hv).2
    omega
  refine (listBitEncoding_size_le _ _ _ hvec).trans ?_
  unfold copyCap
  have := Nat.mul_le_mul_right (2 * (vl * (2 * (P.dimension * (3 * (z + z + 1) + 4) + 1) + 1) + 1) + 1) hl
  omega

end Bounds

end CChain

end SymPlGH.Evaluation.Odd.Record
