module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.TestValid
public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.Relabel

/-!
# Product states of placed blocks

See Section 15.

A block list placed by a strictly increasing map keeps the order of the sites of each block, so its
product state on the test word is the product state on the word read through the placement, times
the parity of the twisted sites (`productValueL_placed`). Two placed lists side by side differ from
the product of their states by the parities of the crossing pairs (`productValueL_append'`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Tests

open Twist Koszul
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} {S : SiteAlphabet}

/-- The Koszul sign is unchanged by relabelling positions along a strictly increasing map. -/
theorem kz_map_strictMono (q : ℕ → ZMod 2) {f : ℕ → ℕ} (hf : StrictMono f) :
    ∀ l : List ℕ, kz q (l.map f) = kz (fun p => q (f p)) l
  | [] => rfl
  | x :: l => by
    simp only [List.map_cons, kz, kz_map_strictMono q hf l, List.map_map]
    congr 2
    refine List.map_congr_left fun y _ => ?_
    simp [Function.comp, hf.lt_iff_lt]

/-- The Koszul exponent depends only on the parities at the listed positions. -/
theorem kz_congr (q q' : ℕ → ZMod 2) : ∀ l : List ℕ, (∀ p ∈ l, q p = q' p) → kz q l = kz q' l
  | [], _ => rfl
  | x :: l, h => by
    simp only [kz]
    rw [kz_congr q q' l fun p hp => h p (List.mem_cons_of_mem _ hp)]
    congr 2
    refine List.map_congr_left fun y hy => ?_
    rw [h x List.mem_cons_self, h y (List.mem_cons_of_mem _ hy)]

/-- The letters of the word read through a placement. -/
def pull (n : ℕ) (f : ℕ → ℕ) (y : List ℕ) : List ℕ := (List.range n).map fun p => y.getD (f p) 0

/-- Reading a pulled list at `p` reads the original at `f p`. -/
theorem getD_pull (n : ℕ) (f : ℕ → ℕ) (y : List ℕ) {p : ℕ} (hp : p < n) :
    (pull n f y).getD p 0 = y.getD (f p) 0 := by
  simp [pull, List.getD_eq_getElem?_getD, hp]

/-- The concatenation of two block lists: crossing pairs times the two states. -/
theorem productValueL_append' (spinors : SpinorList L S) (u : List (Fin S.types))
    (L₁ L₂ : List (Block spinors.size)) (y : List ℕ) :
    productValueL spinors u (L₁ ++ L₂) y = signOf L (crossR (parL u y) (positions L₁) (positions L₂)) *
      productValueL spinors u L₁ y * productValueL spinors u L₂ y := by
  unfold productValueL
  have hpos : positions (L₁ ++ L₂) = positions L₁ ++ positions L₂ := by simp [positions]
  rw [hpos, kz_append, List.map_append, List.prod_append, Doubling.signOf_add, Doubling.signOf_add]
  ring

/-- The twist exponent of a block is the sum of the parities at its twisted positions. -/
theorem twistExp_block (w : List (Fin S.types)) (τ : ℕ → Bool) (ℓ : List ℕ) :
    ∀ (ps : List ℕ) (ts : List (Fin S.types)), ps.map (fun p => w[p]?) = ts.map some →
      twistExp ts (fun i => τ (ps.getD i 0)) (ps.map fun p => ℓ.getD p 0) =
        (ps.map fun p => if τ p then parL w ℓ p else 0).sum
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | p :: ps, t :: ts, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨hp, hps⟩ := h
    have ih := twistExp_block w τ ℓ ps ts hps
    obtain ⟨lt, rfl⟩ : ∃ lt : p < w.length, w[p] = t := by
      rw [List.getElem?_eq_some_iff] at hp; exact ⟨hp.1, hp.2⟩
    rw [twistExp]
    simp only [List.map_cons, List.sum_cons, List.headD_cons, List.tail_cons]
    rw [show (fun j : Fin ts.length => τ ((p :: ps).getD (j.succ : ℕ) 0)) =
      (fun i : Fin ts.length => τ (ps.getD i 0)) from rfl, ih]
    congr 1
    simp [parL, lt]

/-- A sum over the positions of the blocks is the sum over the blocks. -/
theorem sum_positions {m : ℕ} (bl : List (Block m)) (g : ℕ → ZMod 2) :
    ((positions bl).map g).sum = (bl.map fun β => (β.2.map g).sum).sum := by
  induction bl with
  | nil => rfl
  | cons β bl ih =>
    rw [show positions (β :: bl) = β.2 ++ positions bl by simp [positions], List.map_append,
      List.sum_append, ih]
    simp

/-- **A placed block list**: the product state read through the placement, times the parity of
the twisted sites. -/
theorem productValueL_placed (spinors : SpinorList L S) (τ : ℕ → Bool) {f : ℕ → ℕ} (hf : StrictMono f)
    {w W : List (Fin S.types)} {bl : List (Block spinors.size)} (fit : BlocksFit spinors w bl)
    (hW : ∀ p, p < w.length → W[f p]? = w[p]?) (y : List ℕ) :
    productValueL (twistSpinors spinors) W (bl.map (placeBlock spinors τ f)) y =
      signOf L ((positions bl).map fun p => if τ p then parL w (pull w.length f y) p else 0).sum *
        productValueL spinors w bl (pull w.length f y) := by
  have lt : ∀ p ∈ positions bl, p < w.length := Doubling.blocks_fit_lt spinors fit
  have hpar : ∀ p ∈ positions bl, parL W y (f p) = parL w (pull w.length f y) p := by
    intro p hp
    have hpl := lt p hp
    have e := hW p hpl
    have hfW : f p < W.length := by
      by_contra h; rw [List.getElem?_eq_none (by omega)] at e
      rw [List.getElem?_eq_getElem hpl] at e; simp at e
    have e' : W[f p] = w[p] := by
      rw [List.getElem?_eq_getElem hfW, List.getElem?_eq_getElem hpl] at e; exact Option.some.inj e
    have gp := getD_pull w.length f y hpl
    simp only [List.getD_eq_getElem?_getD] at gp
    simp [parL, hfW, hpl, e', gp]
  unfold productValueL
  rw [positions_placed, kz_map_strictMono _ hf, kz_congr _ _ _ hpar, List.map_map]
  have hcoeff : ∀ β ∈ bl, (twistSpinors spinors).coeff (placeBlock spinors τ f β).1
      ((placeBlock spinors τ f β).2.map fun p => y.getD p 0) =
      signOf L ((β.2.map fun p => if τ p then parL w (pull w.length f y) p else 0).sum) *
        spinors.coeff β.1 (β.2.map fun p => (pull w.length f y).getD p 0) := by
    intro β hβ
    have hl : (β.2.map f).map (fun p => y.getD p 0) = β.2.map fun p => (pull w.length f y).getD p 0 := by
      rw [List.map_map]
      refine List.map_congr_left fun p hp => ?_
      simp only [Function.comp]
      rw [getD_pull _ _ _ (lt p (List.mem_flatMap.mpr ⟨β, hβ, hp⟩))]
    simp only [placeBlock]
    rw [hl, coeff_tIdx, twistExp_block w τ _ β.2 _ (fit.2 β hβ)]
  have hprod : (bl.map ((fun β : Block (twistSpinors spinors).size => (twistSpinors spinors).coeff β.1
      (β.2.map fun p => y.getD p 0)) ∘ placeBlock spinors τ f)).prod =
      signOf L ((positions bl).map fun p => if τ p then parL w (pull w.length f y) p else 0).sum *
        (bl.map fun β => spinors.coeff β.1 (β.2.map fun p => (pull w.length f y).getD p 0)).prod := by
    rw [List.map_congr_left (f := (fun β : Block (twistSpinors spinors).size => (twistSpinors spinors).coeff β.1
      (β.2.map fun p => y.getD p 0)) ∘ placeBlock spinors τ f) (fun β hβ => hcoeff β hβ), List.prod_map_mul,
      Doubling.prod_signOf]
    congr 2
    exact (sum_positions bl _).symm
  rw [hprod]
  ring

end Tests

end SymPlGH.Evaluation.Odd.Overlap
